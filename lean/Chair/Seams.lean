import Chair.GroupGeometry
import Chair.ParentDefs

/-!
# Transmission across a parent seam (§5)

Orient and translate two arbitrary parent panels that meet face to face.
The four child squares coincide as sets even if the tangential directions
are permuted or reversed. Matching child marks therefore give the same
set of marked centers on the two sides. Each center occurs only once,
so the number of marks, and hence the recovered parent mark, agrees.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Rotations Chair.Transmission

private theorem binary_faces {p q : Pose} :
    binaryBetween p q = true ↔
      ∀ f ∈ place p, ∀ g ∈ place q, f.center = g.center → add f.normal g.normal = zero →
        marked f.num = marked g.num := by
  rw [binaryBetween, List.all_eq_true]
  constructor
  · intro h f hf g hg he ho
    have hm : (f.num,g.num) ∈ across p q :=
      List.mem_flatMap.mpr ⟨f,hf,List.mem_filterMap.mpr ⟨g,hg,if_pos ⟨he,ho⟩⟩⟩
    exact beq_iff_eq.mp (h _ hm)
  · intro h e he
    obtain ⟨f,hf,hm⟩ := List.mem_flatMap.mp he
    obtain ⟨g,hg,eq⟩ := List.mem_filterMap.mp hm
    split at eq
    · rename_i ha
      cases eq
      exact beq_iff_eq.mpr (h f hf g hg ha.1 ha.2)
    · contradiction

private theorem opposite_swap {x y : Vec} (h : add x y = zero) : add y x = zero := by
  rw [show add y x = add x y by simp [add, Int.add_comm], h]

private theorem binary_swap {p q : Pose} (h : binaryBetween p q = true) :
    binaryBetween q p = true := by
  apply binary_faces.mpr
  intro f hf g hg he ho
  exact (binary_faces.mp h g hg f hf he.symm (opposite_swap ho)).symm

private theorem lift_face {p : Pose} {f : Face} (g : Pose) (hf : f ∈ place p) :
    (⟨cell g f.center, act g.h f.normal, f.num⟩ : Face) ∈ place (composePose g p) := by
  obtain ⟨⟨⟨v,n⟩,i⟩,he,rfl⟩ := List.mem_map.mp hf
  refine List.mem_map.mpr ⟨_,he,?_⟩
  change (⟨cell (composePose g p) (add v n), act (act g.h p.h) n, i⟩ : Face) =
    ⟨cell g (cell p (add v n)), act g.h (act p.h n), i⟩
  rw [compose_cell, act_compose]

private theorem panel_normals : ∀ e ∈ panels.zipIdx 1, e.1.2 ∈ normals := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem rotated_tangents : ∀ r ∈ rotations, ∀ n ∈ normals,
    ((tangents n).map (act r)).Perm (tangents (act r n)) ∧
    ((tangents n).map (act r)).Perm (tangents (sub zero (act r n))) := by
  rw [catalogue_correct.1]
  decide +kernel

private theorem expanded_offset (a : Vec) (p : Pose) (x t : Vec) :
    cell (expand a p) (add (twice x) t) =
      add (add (twice a) (twice (cell p x))) (act p.h t) := by
  simp only [cell, expand, twice, act_add]
  simp only [add, Vec.mk.injEq]
  omega

variable {a v w n m : Vec} {p q : Pose} {i j : Nat}

/-- Every small square of the first panel occurs on the second panel
at exactly the same position in the child grid. -/
private theorem same_square (a : Vec) (hp : p.h ∈ rotations) (hq : q.h ∈ rotations)
    (hn : n ∈ normals) (hm : m ∈ normals)
    (he : cell p (add v n) = cell q (add w m)) (ho : add (act p.h n) (act q.h m) = zero)
    {x : Vec} (hx : x ∈ squares v n) :
    ∃ y ∈ squares w m, cell (expand a q) y = cell (expand a p) x := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  have eq : sub zero (act q.h m) = act p.h n := by
    have neg {r s : Vec} (h : add r s = zero) : sub zero s = r := by
      cases r
      simp only [add, sub, zero, Vec.mk.injEq] at h ⊢
      omega
    exact neg ho
  have h₁ := (rotated_tangents p.h hp n hn).1
  have h₂ := (rotated_tangents q.h hq m hm).2
  rw [eq] at h₂
  have hh := h₁.trans h₂.symm
  obtain ⟨u,hu,eu⟩ := List.mem_map.mp (hh.mem_iff.mp (List.mem_map_of_mem ht))
  refine ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,?_⟩
  rw [expanded_offset, expanded_offset, he, eu]

/-- World coordinates of the marked child squares over a parent panel. -/
private def markedCenters (a : Vec) (p : Pose) (v n : Vec) : List Vec :=
  (((onPanel v n).filter fun f => marked f.num).map Face.center).map (cell (expand a p))

private theorem marked_spec (a : Vec) (hp : p.h ∈ rotations)
    (hv : ((v,n),i) ∈ panels.zipIdx 1) :
    (markedCenters a p v n).Nodup ∧
    (markedCenters a p v n).length = (if marked i then 2 else 1) := by
  obtain ⟨_,hn,hperm,hlen⟩ := transmission _ hv
  have nd : ((onPanel v n).map Face.center).Nodup := hperm.symm.nodup hn
  constructor
  · exact List.Pairwise.map _ (fun _ _ ne e => ne (cell_inj (g := expand a p) hp e))
      (nd.sublist (List.filter_sublist.map Face.center))
  · simpa only [markedCenters, List.length_map] using hlen

private theorem transfer_marks (hp : p.h ∈ rotations) (hq : q.h ∈ rotations)
    (hv : ((v,n),i) ∈ panels.zipIdx 1) (hw : ((w,m),j) ∈ panels.zipIdx 1)
    (he : cell p (add v n) = cell q (add w m)) (ho : add (act p.h n) (act q.h m) = zero)
    (matchChildren : ∀ k ∈ K, ∀ l ∈ K,
      binaryBetween (composePose (expand a p) k) (composePose (expand a q) l) = true) :
    markedCenters a p v n ⊆ markedCenters a q w m := by
  intro z hz
  obtain ⟨_,hx,rfl⟩ := List.mem_map.mp hz
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hpanel,hmark⟩ := List.mem_filter.mp hf
  simp only [onPanel, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem] at hpanel
  obtain ⟨y,hy,ey⟩ := same_square a hp hq (panel_normals _ hv) (panel_normals _ hw)
    he ho hpanel.2.2
  have perm := (transmission _ hw).2.2.1
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr hy)
  refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨hg,?_⟩,rfl⟩,ey⟩
  simp only [onPanel, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem] at hg
  obtain ⟨k,hk,hfk⟩ := List.mem_flatMap.mp hpanel.1
  obtain ⟨l,hl,hgl⟩ := List.mem_flatMap.mp hg.1
  have opp : add (act p.h f.normal) (act q.h g.normal) = zero := by
    rw [hpanel.2.1,hg.2.1,ho]
  have eq := binary_faces.mp (matchChildren k hk l hl)
    _ (lift_face _ hfk) _ (lift_face _ hgl) ey.symm opp
  exact eq.symm.trans hmark

/-- Agreement of all child seams forces agreement of the binary parent
panels. The two parent poses share a grid origin, with arbitrary rotations. -/
theorem parent_match (hp : p.h ∈ rotations) (hq : q.h ∈ rotations)
    (matchChildren : ∀ k ∈ K, ∀ l ∈ K,
      binaryBetween (composePose (expand a p) k) (composePose (expand a q) l) = true) :
    binaryBetween p q = true := by
  apply binary_faces.mpr
  intro f hf g hg he ho
  obtain ⟨⟨⟨v,n⟩,i⟩,hv,rfl⟩ := List.mem_map.mp hf
  obtain ⟨⟨⟨w,m⟩,j⟩,hw,rfl⟩ := List.mem_map.mp hg
  change cell p (add v n) = cell q (add w m) at he
  change add (act p.h n) (act q.h m) = zero at ho
  change marked i = marked j
  have h₁ := transfer_marks hp hq hv hw he ho matchChildren
  have h₂ := transfer_marks (a := a) hq hp hw hv he.symm (opposite_swap ho)
    (fun l hl k hk => binary_swap (matchChildren k hk l hl))
  obtain ⟨nd₁,sz₁⟩ := marked_spec a hp hv
  obtain ⟨nd₂,sz₂⟩ := marked_spec a hq hw
  have perm : (markedCenters a p v n).Perm (markedCenters a q w m) := by
    apply List.perm_iff_count.mpr
    intro x
    simp only [nd₁.count, nd₂.count, show x ∈ markedCenters a p v n ↔ x ∈ markedCenters a q w m
      from ⟨fun h => h₁ h,fun h => h₂ h⟩]
  have eq := sz₁.symm.trans (perm.length_eq.trans sz₂)
  cases hi : marked i <;> cases hj : marked j <;> simp [hi,hj] at eq ⊢

end Chair.Census
