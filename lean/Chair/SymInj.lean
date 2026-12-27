import Chair.SignedMoves

/-! # A grid symmetry is determined by its linear part (§6) -/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

theorem nodup_bound {xs ys : List Vec} (hx : xs.Nodup) (hs : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hx
    have hx := hs (List.mem_cons_self (a := x) (l := xs))
    have ht : xs ⊆ ys.erase x := by
      intro a ha
      have ne : a ≠ x := by rintro rfl; exact hn ha
      exact (List.mem_erase_of_ne ne).mpr (hs (List.mem_cons_of_mem x ha))
    have h := ih hd ht
    rw [List.length_erase_of_mem hx] at h
    have nz := List.length_pos_of_mem hx
    rw [List.length_cons]
    omega

variable {T : Pose → Prop} {g h : Pose}

theorem MarkedSym.bare (m : MarkedSym T g) : BareSym T g := by
  have step (p : Pose) :
      (cells (properPose (composePose g p))).Perm ((cells p).map (cell g)) := by
    apply (proper_cells _).trans
    simp only [cells,List.map_map,Function.comp_def,funext (compose_cell g p)]
    exact .refl _
  refine ⟨m.1,fun xs => ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,e⟩
    exact ⟨_,(m.2 _).mpr ⟨p,hp,rfl⟩,(step p).trans (e.map _)⟩
  · rintro ⟨q,hq,e⟩
    obtain ⟨p,hp,rfl⟩ := (m.2 q).mp hq
    have he := ((step p).symm.trans e).map (cell (inversePose g))
    refine ⟨p,hp,?_⟩
    simpa [List.map_map,Function.comp_def,signed_undo m.1] using he

theorem bare_inj (t : GridTiling rotations binaryBetween T)
    (hg : BareSym T g) (hh : BareSym T h) (e : g.h = h.h) : g = h := by
  have d : sub g.d h.d = zero := by
    apply t.no_unmarked_period
    intro xs
    let ys := xs.map (cell (inversePose h))
    have a : ys.map (cell h) = xs := by
      simp [ys, List.map_map, Function.comp_def, signed_redo hh.1]
    have b : ys.map (cell g) = xs.map (add (twice (sub g.d h.d))) := by
      have f (x : Vec) : cell g (cell (inversePose h) x) =
          add (twice (sub g.d h.d)) x := by
        have he := signed_redo hh.1 x
        have eq (a b : Vec) : a = b ↔ a.x = b.x ∧ a.y = b.y ∧ a.z = b.z := by
          cases a; cases b; simp [Vec.mk.injEq]
        rw [eq] at he ⊢
        simp only [cell,e,add,twice,sub] at he ⊢
        omega
      simp [ys,List.map_map,Function.comp_def,f]
    have he := (hh.2 ys).symm.trans (hg.2 ys)
    rw [a,b] at he
    exact he
  cases g
  cases h
  simp only [sub,zero,Vec.mk.injEq] at d
  simp only [Pose.mk.injEq]
  refine ⟨e,?_⟩
  rename_i _ u _ v
  cases u
  cases v
  simp only [Vec.mk.injEq] at *
  omega

theorem marked_inj (t : GridTiling rotations binaryBetween T)
    (hg : MarkedSym T g) (hh : MarkedSym T h) (e : g.h = h.h) : g = h :=
  bare_inj t hg.bare hh.bare e

theorem bare_bound (t : GridTiling rotations binaryBetween T) (gs : List Pose)
    (nd : gs.Nodup) (m : ∀ g ∈ gs, BareSym T g) : gs.length ≤ 48 := by
  have hn : (gs.map Pose.h).Nodup := List.pairwise_map.mpr
    (nd.imp_of_mem fun _a _b ne e => ne (bare_inj t (m _ _a) (m _ _b) e))
  have hs : gs.map Pose.h ⊆ allFrames := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    exact (m g hg).1
  simpa only [List.length_map,show allFrames.length = 48 by decide +kernel] using nodup_bound hn hs

end Chair.Census
