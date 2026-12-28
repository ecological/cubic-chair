import Chair.BallTest
import Chair.Transfers
import Chair.Extension
import Chair.Completion

/-! # The 56-cube exchange on every legal binary grid

Each edit matches a unique reciprocal edit on a neighbor. Uniqueness of
ownership before the exchange both produces the partner and rules out
collisions after the exchange. No finiteness of the tiling is assumed.
-/
namespace Chair.BallPacking
open Chair.Dissection Chair.Contacts Chair.Rotations Chair.Census
open Chair.BallSteps (Cell paper)
open Chair.Transfers (moved)

def localVec (u : Vec) := sub u (twice (twice ones))
def edits : List (Vec × Vec) :=
  ((moved true).map localVec).zip ((moved false).map localVec)
def doubled (p : Pose) : Pose := ⟨p.h,twice p.d⟩
def atSite (p : Pose) := cell (doubled p)
def link (p : Pose) (x y : Vec) : Prop :=
  ∃ e ∈ edits, atSite p e.1 = x ∧ atSite p e.2 = y
def before (p : Pose) (x : Vec) := ∃ v ∈ doubledChair, atSite p v = x
def after (p : Pose) (x : Vec) := ∃ a ∈ paper, atSite p (small a) = x

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem edits_table :
    edits.length = 8 ∧ (paper.map small).Nodup ∧ paper.length = 56 ∧
    (∀ e ∈ edits, e.1 ∈ doubledChair ∧ ∀ f ∈ edits, e.1 = f.1 → e.2 = f.2) ∧
    (paper.map small).Perm
      (doubledChair.filter (fun x => x ∉ edits.map Prod.fst) ++ edits.map Prod.snd) := by
  decide +kernel

private theorem reciprocal_table : ∀ e ∈ edits, ∃ v ∈ ring,
    ∀ r ∈ ordinary ++ exceptional, v ∈ cells r →
      ∃ f ∈ edits, atSite r f.1 = e.2 ∧ atSite r f.2 = e.1 := by
  decide +kernel

private theorem atSite_comp (p q : Pose) (v : Vec) :
    atSite (composePose p q) v = atSite p (atSite q v) := by
  have e : doubled (composePose p q) = composePose (doubled p) (doubled q) := by
    simp only [doubled,composePose,twice,act_add]
    simp only [Pose.mk.injEq,add,Vec.mk.injEq]
    exact ⟨trivial,by omega⟩
  rw [atSite,e,compose_cell]
  rfl

variable {p q : Pose} {T : Pose → Prop} {x y z : Vec}

private theorem ring_neighbor (t : GridTiling rotations binaryBetween T)
    (h : T root) {v : Vec} (hv : v ∈ ring) :
    ∃ r, T r ∧ v ∈ cells r ∧ r ∈ ordinary ++ exceptional := by
  have hs : Site v := (show ∀ u ∈ ring, Site u by unfold Site; decide +kernel) _ hv
  obtain ⟨r,hr,m⟩ := t.cover _ hs
  obtain ⟨out,w,hw,n,hn,e⟩ := (mem_ring_iff _).mp hv
  have ne : root ≠ r := by
    rintro rfl
    rw [show cells root = V by decide +kernel] at m
    exact out m
  have adj : adjacent root r = true := by
    simp only [adjacent,List.any_eq_true,List.contains_iff_mem,show cells root = V by decide +kernel]
    exact ⟨w,hw,n,hn,e.symm ▸ m⟩
  have a := t.contact_in_extension h hr ne adj
  rw [show relative root r = r by rw [relative,show inversePose root = root by decide]; simp [composePose,root,act,coord,add]] at a
  exact ⟨r,hr,m,a⟩

theorem reciprocal (t : GridTiling rotations binaryBetween T)
    (hp : T p) (h : link p x y) : ∃ q, T q ∧ link q y x := by
  obtain ⟨e,he,rfl,rfl⟩ := h
  obtain ⟨v,hv,g⟩ := reciprocal_table _ he
  obtain ⟨u,hroot⟩ := t.around_root hp
  obtain ⟨r,hr,hm,hc⟩ := ring_neighbor u hroot hv
  obtain ⟨f,hf,a,b⟩ := g r hc hm
  exact ⟨_,around_original (t.frame _ hp) hr,f,hf,by rw [atSite_comp,a],by rw [atSite_comp,b]⟩


private theorem blocks (hp : p.h ∈ rotations) (x : Vec) :
    before p x ↔ ∃ v ∈ cells p, ∃ s ∈ corners, add (twice v) s = x := by
  have h := expanded_group_footprint zero hp x
  rw [← group_footprint,show expand zero p = doubled p by simp [doubled,expand,zero,add]] at h
  have e (u : Vec) : add (twice zero) u = u := by simp [twice,zero,add]
  simp only [e,List.mem_map] at h
  exact h

private theorem split_site (hx : Site x) :
    ∃ v, Site v ∧ ∃ s ∈ corners, add (twice v) s = x := by
  let v : Vec := ⟨2*(x.x/4)+1,2*(x.y/4)+1,2*(x.z/4)+1⟩
  have h (i j k : Int) (a : i = -1 ∨ i = 1) (b : j = -1 ∨ j = 1)
      (c : k = -1 ∨ k = 1) : (⟨i,j,k⟩ : Vec) ∈ corners := by
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rcases c with rfl|rfl <;> decide
  refine ⟨v,by simp only [Site,v]; omega,sub x (twice v),?_,?_⟩
  · simp only [Site] at hx
    simp only [sub,v,twice,add]
    apply h <;> omega
  · cases x; simp only [sub,add,Vec.mk.injEq]; omega

private theorem before_unique (t : GridTiling rotations binaryBetween T)
    (hp : T p) (hq : T q) (a : before p x) (b : before q x) : p = q := by
  obtain ⟨u,hu,s,hs,es⟩ := (blocks (t.frame _ hp) _).mp a
  obtain ⟨v,hv,r,hr,er⟩ := (blocks (t.frame _ hq) _).mp b
  have bounds : ∀ w ∈ corners, -1 ≤ w.x ∧ w.x ≤ 1 ∧ -1 ≤ w.y ∧ w.y ≤ 1 ∧
      -1 ≤ w.z ∧ w.z ≤ 1 := by decide
  have g := bounds _ hs
  have f := bounds _ hr
  have a' := site_of_mem (t.frame _ hp) hu
  have b' := site_of_mem (t.frame _ hq) hv
  have eq : u = v := by
    have e := es.trans er.symm
    cases u; cases v
    simp only [twice,add,Vec.mk.injEq,Site] at a' b' e ⊢
    omega
  exact Classical.byContradiction fun ne => t.separate _ hp _ hq ne _ hu (eq.symm ▸ hv)

private theorem link_before (h : link p x y) : before p x := by
  obtain ⟨e,he,hx,_⟩ := h
  exact ⟨_,(edits_table.2.2.2.1 _ he).1,hx⟩

private theorem link_function (hp : p.h ∈ rotations) (h : link p x y) (g : link p x z) :
    y = z := by
  obtain ⟨e,he,hx,rfl⟩ := h
  obtain ⟨f,hf,fx,rfl⟩ := g
  have eq := cell_inj (g := doubled p) hp (hx.trans fx.symm)
  rw [(edits_table.2.2.2.1 _ he).2 f hf eq]

theorem after_iff (hp : p.h ∈ rotations) :
    after p x ↔ (before p x ∧ ¬ ∃ y, link p x y) ∨ ∃ y, link p y x := by
  have iff : after p x ↔ ∃ v ∈ paper.map small, atSite p v = x := by
    constructor
    · rintro ⟨a,ha,rfl⟩; exact ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,rfl⟩
    · rintro ⟨v,hv,rfl⟩; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv; exact ⟨a,ha,rfl⟩
  rw [iff]
  simp only [edits_table.2.2.2.2.mem_iff, List.mem_append, List.mem_filter,
    decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨v,⟨hv,n⟩|⟨e,he,rfl⟩,rfl⟩
    · left
      refine ⟨⟨_,hv,rfl⟩,?_⟩
      rintro ⟨_,e,he,eq,_⟩
      exact n ⟨e,he,cell_inj (g := doubled p) hp eq⟩
    · exact .inr ⟨_,e,he,rfl,rfl⟩
  · rintro (⟨⟨v,hv,rfl⟩,n⟩|⟨_,e,he,_,rfl⟩)
    · refine ⟨v,.inl ⟨hv,?_⟩,rfl⟩
      rintro ⟨e,he,rfl⟩
      exact n ⟨_,e,he,rfl,rfl⟩
    · exact ⟨_,.inr ⟨e,he,rfl⟩,rfl⟩


private theorem after_unique (t : GridTiling rotations binaryBetween T)
    (hp : T p) (hq : T q) (a : after p x) (b : after q x) : p = q := by
  rcases (after_iff (t.frame _ hp)).mp a with ⟨u,no⟩|⟨y,hy⟩ <;>
    rcases (after_iff (t.frame _ hq)).mp b with ⟨v,nt⟩|⟨z,hz⟩
  · exact before_unique t hp hq u v
  · obtain ⟨r,hr,e⟩ := reciprocal t hq hz
    have eq := before_unique t hp hr u (link_before e)
    exact False.elim (no ⟨z,eq.symm ▸ e⟩)
  · obtain ⟨r,hr,e⟩ := reciprocal t hp hy
    have eq := before_unique t hq hr v (link_before e)
    exact False.elim (nt ⟨y,eq.symm ▸ e⟩)
  · obtain ⟨r,hr,e⟩ := reciprocal t hp hy
    obtain ⟨s,hs,g⟩ := reciprocal t hq hz
    have eq := before_unique t hr hs (link_before e) (link_before g)
    subst s
    have yz := link_function (t.frame _ hr) e g
    subst z
    exact before_unique t hp hq (link_before hy) (link_before hz)

/-- Every registered binary tiling gives a partition into exact copies
of the edited chair at pitch two. Sites are doubled small-cube centers. -/
theorem partition (t : GridTiling rotations binaryBetween T) (x : Vec) (hx : Site x) :
    ∃ p, T p ∧ after p x ∧ ∀ q, T q → after q x → q = p := by
  obtain ⟨v,hv,s,hs,e⟩ := split_site hx
  obtain ⟨p,hp,m⟩ := t.cover v hv
  have b := (blocks (t.frame _ hp) x).mpr ⟨v,m,s,hs,e⟩
  suffices ∃ q, T q ∧ after q x by
    obtain ⟨q,hq,h⟩ := this
    exact ⟨q,hq,h,fun _ hr g => after_unique t hr hq g h⟩
  by_cases h : ∃ y, link p x y
  · obtain ⟨y,hy⟩ := h
    obtain ⟨q,hq,f⟩ := reciprocal t hp hy
    exact ⟨q,hq,(after_iff (t.frame _ hq)).mpr (.inr ⟨y,f⟩)⟩
  · exact ⟨p,hp,(after_iff (t.frame _ hp)).mpr (.inl ⟨b,h⟩)⟩

end Chair.BallPacking
