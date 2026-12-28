import ChairReal.BallInitialData
import ChairReal.BallSearch

/-!
# Every demanded site has an owner on its candidate list

An actual owner hits the demand with some occupied site. Its frame and
that site fix the translation. In the alternative case from the finite
check, two distinct members of the neighborhood share an occupied site,
contrary to separation.
-/

namespace Chair.BallTopology.Search
open Chair.BallSteps Chair.Census Chair.Dissection Chair.Contacts Chair.BallPacking

private theorem root_eq (x : Vec) : cell root x = x := by
  simp [cell,root,twice,act,Dissection.coord,add]

/-- No actual owner of the specified demand is omitted. -/
theorem choice_of_owner {T : Pose → Prop} (h : Neighborhood T)
    {d : Cell} (hd : d ∈ demands) {p : Pose} (hp : T p) (ownsSite : owns p (small d)) :
    p ∈ choices d := by
  simp only [owns,List.any_eq_true,beq_iff_eq] at ownsSite
  obtain ⟨a,ha,hit⟩ := ownsSite
  have mem : small a ∈ sites := List.mem_map.mpr ⟨a,ha,rfl⟩
  rcases Initial.accounted hd (h.signed _ hp) mem with listed|⟨u,hu,v,hv,e⟩
  · have eq : place p.h (small d) (small a) = p := by
      rw [← hit]
      obtain ⟨r,⟨x,y,z⟩⟩ := p
      simp only [place,cell,twice,sub,add,Pose.mk.injEq,Vec.mk.injEq]
      exact ⟨trivial,by omega⟩
    rwa [eq] at listed
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
    have shared : cell root (small b) = cell p (small c) := by
      rw [root_eq]
      rw [← hit] at e
      simp only [cell,twice,sub,add,small,Vec.mk.injEq] at e ⊢
      omega
    have eq := h.apart _ h.origin _ hp _ hb _ hc shared
    rw [← eq,root_eq] at hit
    have ad : a = d := by
      apply (Cell.mk.injEq ..).mpr
      simp only [small,Vec.mk.injEq] at hit
      omega
    exact False.elim ((demand_table.2.2 d hd).1 (ad ▸ ha))

theorem initial_choices (T : Pose → Prop) (h : Neighborhood T) (d : Cell) (hd : d ∈ demands) :
    ∃ p ∈ choices d, T p ∧ owns p (small d) := by
  obtain ⟨p,hp,_,a,ha,hit⟩ := h.fill _ h.origin d hd
  rw [root_eq] at hit
  have own : owns p (small d) :=
    List.any_eq_true.mpr ⟨a,ha,beq_iff_eq.mpr hit⟩
  exact ⟨p,choice_of_owner h hd hp own,hp,own⟩

end Chair.BallTopology.Search
