import Chair.SymInj

/-!
# The marked symmetry bound on the registered grid (§6)

Use the left action of a single coordinate cycle on the 48 signed frames.
Two symmetry frames differing by that cycle would induce a symmetry with
this linear part. Its cube is a translation. Period descent forces that
translation to vanish, giving a fixed odd cell center. Its chair would
then have to keep its proper frame under the cycle, which is impossible.
The three translates of the symmetry frames are therefore disjoint.
The same argument inside the 24 rotations bounds the proper symmetries.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

variable {T : Pose → Prop}

private def cycleR : Vec := ⟨2,3,1⟩

private def roll (v : Vec) : Vec := ⟨v.y,v.z,v.x⟩

private theorem cycle_rot : cycleR ∈ rotations := by decide +kernel

private theorem cycle_free : ∀ h ∈ rotations, act cycleR h ≠ h := by
  decide +kernel

private theorem third_power (d : Vec) (p : Pose) :
    let u : Pose := ⟨cycleR,d⟩
    let s := d.x + d.y + d.z
    composePose u (composePose u (composePose u p)) =
      ⟨p.h, add p.d ⟨s,s,s⟩⟩ := by
  change (⟨roll (roll (roll p.h)),
    add d (roll (add d (roll (add d (roll p.d)))))⟩ : Pose) = _
  simp only [roll,add,Pose.mk.injEq,Vec.mk.injEq]
  exact ⟨True.intro,by omega,by omega,by omega⟩

private theorem no_cycle (t : GridTiling rotations binaryBetween T) (d : Vec)
    (h : ∀ p, T p ↔ T (composePose ⟨cycleR,d⟩ p)) : False := by
  let u : Pose := ⟨cycleR,d⟩
  let s := d.x + d.y + d.z
  let v : Vec := ⟨s,s,s⟩
  have step (p : Pose) : T p ↔ T ⟨p.h,add p.d v⟩ := by
    have h3 := (h p).trans ((h (composePose u p)).trans
      (h (composePose u (composePose u p))))
    unfold u at h3
    rw [third_power] at h3
    exact h3
  have hv : v = zero := by
    apply t.no_center_period
    intro x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨_,(step p).mp hp,rfl⟩
    · rintro ⟨⟨r,y⟩,hr,e⟩
      change y = _ at e
      subst y
      exact ⟨⟨r,x⟩,(step ⟨r,x⟩).mpr hr,rfl⟩
  have hs : d.x + d.y + d.z = 0 := congrArg Vec.x hv
  let x : Vec := ⟨1,1-2*d.x,1-2*d.x-2*d.y⟩
  have site : Site x := by simp only [Site,x]; omega
  have fixed : cell u x = x := by
    change add (twice d) (roll x) = x
    simp only [twice,add,roll,x,Vec.mk.injEq]
    omega
  obtain ⟨p,hp,hx⟩ := t.cover x site
  have ne : composePose u p ≠ p := fun e =>
    cycle_free p.h (t.frame p hp) (congrArg Pose.h e)
  apply t.separate p hp _ ((h p).mp hp) ne.symm x hx
  obtain ⟨w,hw,e⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨w,hw,by rw [compose_cell,e]; exact fixed⟩

/-- Compare two symmetry actions on the same tile. Their linear parts
cannot differ by a left cyclic permutation. -/
private theorem distinct_roll (t : GridTiling rotations binaryBetween T)
    {g h : Pose} (hg : MarkedSym T g) (hh : MarkedSym T h) : g.h ≠ roll h.h := by
  intro he
  let d := sub g.d (roll h.d)
  let u : Pose := ⟨cycleR,d⟩
  have hu : u.h ∈ rotations := cycle_rot
  have fact : g = composePose u h := by
    change g = ⟨roll h.h,add (sub g.d (roll h.d)) (roll h.d)⟩
    rw [← he]
    simp [sub,add]
  have transport (q : Pose) (hq : T q) :
      properPose (composePose g q) = composePose u (properPose (composePose h q)) := by
    have hqr := (mem_allFrames_iff _).mpr (.inl ((mem_rotations_iff _).mp (t.frame _ hq)))
    have ff : (composePose h q).h ∈ allFrames := signed_product _ hh.1 _ hqr
    rw [fact,pose_assoc,proper_move hu _ ff]
  apply no_cycle t d
  intro p
  constructor
  · intro hp
    obtain ⟨q,hq,e⟩ := (hh.2 p).mp hp
    exact (hg.2 _).mpr ⟨q,hq,(transport q hq).trans (congrArg (composePose u) e)⟩
  · intro hp
    obtain ⟨q,hq,e⟩ := (hg.2 _).mp hp
    rw [transport q hq] at e
    have eq := congrArg (composePose (inversePose u)) e
    change composePose (inversePose u) (composePose u _) =
      composePose (inversePose u) (composePose u p) at eq
    rw [pose_cancel hu,pose_cancel hu] at eq
    exact (hh.2 p).mpr ⟨q,hq,eq⟩

private theorem roll_inj {x y : Vec} (h : roll x = roll y) : x = y :=
  congrArg (fun z => roll (roll z)) h

private theorem roll_nodup {rs : List Vec} (nd : rs.Nodup) : (rs.map roll).Nodup :=
  List.pairwise_map.mpr (nd.imp fun ne eq => ne (roll_inj eq))

private theorem triple_nodup {rs : List Vec} (nd : rs.Nodup)
    (apart : ∀ x ∈ rs, ∀ y ∈ rs, x ≠ roll y) :
    (rs ++ rs.map roll ++ (rs.map roll).map roll).Nodup := by
  have one : (rs ++ rs.map roll).Nodup := by
    refine List.nodup_append.mpr ⟨nd,roll_nodup nd,?_⟩
    intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact apart _ hx _ hz
  refine List.nodup_append.mpr ⟨one,roll_nodup (roll_nodup nd),?_⟩
  intro x hx y hy eq
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  rcases List.mem_append.mp hx with hx|hx
  · exact apart _ hv _ hx (congrArg roll eq.symm)
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact apart _ hu _ hv (roll_inj eq)

private theorem triple_bound (t : GridTiling rotations binaryBetween T)
    (gs : List Pose) (nd : gs.Nodup) (m : ∀ g ∈ gs, MarkedSym T g)
    (frames : List Vec) (closed : ∀ x ∈ frames, roll x ∈ frames)
    (inFrame : ∀ g ∈ gs, g.h ∈ frames) : 3 * gs.length ≤ frames.length := by
  let rs := gs.map Pose.h
  have distinct : rs.Nodup :=
    List.pairwise_map.mpr (nd.imp_of_mem fun {_ _} hx hy ne eq =>
      ne (marked_inj t (m _ hx) (m _ hy) eq))
  have apart : ∀ x ∈ rs, ∀ y ∈ rs, x ≠ roll y := by
    intro x hx y hy
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hy
    exact distinct_roll t (m _ hg) (m _ hh)
  have sub : rs ⊆ frames := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    exact inFrame _ hg
  have mapped {L : List Vec} (h : L ⊆ frames) : L.map roll ⊆ frames := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact closed y (h hy)
  have sub3 : rs ++ rs.map roll ++ (rs.map roll).map roll ⊆ frames := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact sub hx
      · exact mapped sub hx
    · exact mapped (mapped sub) hx
  have bound := nodup_bound (triple_nodup distinct apart) sub3
  simp only [rs,List.length_append,List.length_map] at bound
  omega

/-- Every list of distinct marked symmetries has at most sixteen entries.
At most eight have proper linear part. No group closure of the supplied
list and no prior assumption of finiteness of the group are needed. -/
theorem marked_bound {T : Pose → Prop} (t : GridTiling rotations binaryBetween T)
    (gs : List Pose) (nd : gs.Nodup) (m : ∀ g ∈ gs, MarkedSym T g) :
    gs.length ≤ 16 ∧ (gs.filter fun g => determinant g.h == 1).length ≤ 8 := by
  have total := triple_bound t gs nd m allFrames
    (fun x hx => signed_product cycleR (by decide +kernel) x hx) (fun g hg => (m _ hg).1)
  have proper := triple_bound t (gs.filter fun g => determinant g.h == 1)
    (nd.filter _) (fun g hg => m g (List.mem_filter.mp hg).1) rotations
    (fun x hx => rotation_product cycleR cycle_rot x hx)
    (fun _ hg => (mem_rotations_iff _).mpr (beq_iff_eq.mp (List.mem_filter.mp hg).2))
  rw [show allFrames.length = 48 by decide +kernel] at total
  rw [catalogue_correct.2] at proper
  omega

end Chair.Census
