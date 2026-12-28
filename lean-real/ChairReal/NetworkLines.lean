import ChairReal.NetworkAxis
import Chair.LocalFinite

/-!
# An unsigned unit-cube axis propagates along a straight line

Project an open set of starting points onto the forward face. Locally
only finitely many cubes occur. Their closed sections cover the face,
so one of them contains the projections of an open set. Moving a little
in the direction normal to one of its active faces shows, by equality in
the coordinate distance bound, that the normals agree up to sign.
This gives a full unit step. Perturb the intermediate point within an
open set to iterate without assuming that the line misses edges.
-/
noncomputable section
namespace Chair.Network
open Chair.Spatial Chair.Spatial.RealSpace Chair.Rotations Chair.Dissection Set

/-- The image of the closed unit cube under a Euclidean isometry. -/
abbrev block (g : E3 ≃ᵢ E3) := g '' Lattice.voxel zero

private theorem axis_coord (i j : Fin 3) :
    axis i j = if j = i then 1 else 0 := rfl

private theorem axis_length (i : Fin 3) : ‖axis i‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [axis_coord]

theorem block_mem {g : E3 ≃ᵢ E3} {x : E3} :
    x ∈ block g ↔ ∀ i, 0 ≤ g.symm x i ∧ g.symm x i ≤ 1 := by
  have e : x ∈ block g ↔ g.symm x ∈ Lattice.voxel zero :=
    ⟨by rintro ⟨y,h,rfl⟩; rwa [g.symm_apply_apply],fun h => ⟨_,h,g.apply_symm_apply _⟩⟩
  rw [e]
  simp [Lattice.voxel,gridPoint,component,zero]

theorem block_closed (g : E3 ≃ᵢ E3) : IsClosed (block g) := by
  have e : block g = ⋂ i, (fun x : E3 => g.symm x i) ⁻¹' Icc 0 1 := by
    ext x
    simp only [block_mem,mem_iInter,mem_preimage,mem_Icc]
  rw [e]
  exact isClosed_iInter fun i =>
    isClosed_Icc.preimage ((EuclideanSpace.proj i).continuous.comp g.symm.continuous)

private theorem shift_pair {U : Set E3} (op : IsOpen U) {y : E3} (hy : y ∈ U)
    (f : ℝ → E3) (cont : Continuous f) (hf : f 0 = y) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ f s ∈ U ∧ f (-s) ∈ U := by
  have m : (0 : ℝ) ∈ f ⁻¹' U := by rwa [mem_preimage,hf]
  obtain ⟨ε,he,hb⟩ := Metric.isOpen_iff.mp (op.preimage cont) 0 m
  obtain ⟨s,hs,lt⟩ := exists_between (lt_min he zero_lt_one)
  refine ⟨s,hs,(lt_min_iff.mp lt).2,hb ?_,hb ?_⟩ <;>
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_pos hs] using
      (lt_min_iff.mp lt).1

theorem block_inside {g : E3 ≃ᵢ E3} {x : E3} :
    x ∈ interior (block g) ↔ ∀ i, 0 < g.symm x i ∧ g.symm x i < 1 := by
  constructor
  · intro hx i
    obtain ⟨s,hs,_,p,m⟩ := shift_pair isOpen_interior hx
      (fun t => g (g.symm x + t • axis i))
      (g.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
      (by simp)
    have a := block_mem.mp (interior_subset p) i
    have b := block_mem.mp (interior_subset m) i
    simp only [g.symm_apply_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,axis_coord,
      if_true,mul_one] at a b
    constructor <;> linarith
  · intro hx
    let U := ⋂ i, (fun y : E3 => g.symm y i) ⁻¹' Ioo 0 1
    have op : IsOpen U := isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage ((EuclideanSpace.proj i).continuous.comp g.symm.continuous)
    apply interior_maximal _ op (mem_iInter.mpr hx)
    exact fun _ hy => block_mem.mpr fun i => Ioo_subset_Icc_self (mem_iInter.mp hy i)

/-- A closed unit cube is the closure of its interior. -/
theorem block_dense {g : E3 ≃ᵢ E3} {x : E3} (h : x ∈ g '' Lattice.voxel zero) :
    x ∈ closure (interior (g '' Lattice.voxel zero)) := by
  by_contra hd
  let z := euclid (fun _ => (1:ℝ)/2)
  let f := fun t : ℝ => g (g.symm x + t • (z - g.symm x))
  have cont : Continuous f :=
    g.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨s,hs,lt,p,_⟩ := shift_pair isClosed_closure.isOpen_compl hd f cont (by simp [f])
  apply p
  apply subset_closure
  rw [block_inside]
  intro i
  have b := block_mem.mp h i
  simp only [f,g.symm_apply_apply,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  change 0 < g.symm x i + s * ((1:ℝ)/2 - g.symm x i) ∧
    g.symm x i + s * ((1:ℝ)/2 - g.symm x i) < 1
  constructor
  · nlinarith [mul_nonneg b.1 (sub_nonneg.mpr lt.le)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr b.2) (sub_nonneg.mpr lt.le)]

private def delta (g : E3 ≃ᵢ E3) (v : E3) : E3 := g.symm v - g.symm 0

private theorem shift (g : E3 ≃ᵢ E3) (v x : E3) (t : ℝ) :
    g.symm (x + t • v) = g.symm x + t • delta g v := by
  obtain ⟨c,rfl⟩ := placement_bijective.2 g
  ext i
  change c.coord (fun j => x j + t * v j) i = c.coord (fun j => x j) i +
    t * (c.coord (fun j => v j) i - c.coord (fun _ => 0) i)
  simp only [Cube.coord,Chair.Orthant.dot]
  ring

private theorem delta_norm (g : E3 ≃ᵢ E3) (v : E3) : ‖delta g v‖ = ‖v‖ := by
  rw [delta,← dist_eq_norm,g.symm.dist_eq,dist_zero_right]

private theorem axis_iff (g : E3 ≃ᵢ E3) (v : E3) :
    HasAxis g v ↔ ∃ i, delta g v = axis i ∨ delta g v = -axis i := by
  constructor
  · rintro ⟨i,h|h⟩
    · have e := h (g.symm 0) 1
      simp only [g.apply_symm_apply,one_smul,zero_add] at e
      exact ⟨i,.inl (by rw [delta,← e,g.symm_apply_apply,add_sub_cancel_left])⟩
    · have e := h (g.symm 0) (-1)
      simp only [g.apply_symm_apply,neg_one_smul,zero_sub,neg_neg] at e
      exact ⟨i,.inr (by rw [delta,← e,g.symm_apply_apply,add_sub_cancel_left])⟩
  · rintro ⟨i,h|h⟩
    · refine ⟨i,.inl fun x t => g.symm.injective ?_⟩
      rw [g.symm_apply_apply,shift,g.symm_apply_apply,h]
    · refine ⟨i,.inr fun x t => g.symm.injective ?_⟩
      rw [g.symm_apply_apply,sub_eq_add_neg,← neg_smul,shift,g.symm_apply_apply,h,
        neg_smul,smul_neg,neg_neg]

variable {F : Family} {g k : E3 ≃ᵢ E3} {v x : E3}

/-- Recenter the finite-net lemma at any point of space. -/
private theorem near_cover (h : Lattice.Tiles (Lattice.voxel zero) F) (x : E3) :
    ∃ (U : Set E3) (L : List (E3 ≃ᵢ E3)), IsOpen U ∧ x ∈ U ∧
      (∀ f ∈ L, f ∈ F) ∧ ∀ y ∈ U, ∃ f ∈ L, y ∈ block f := by
  let z := euclid (fun _ => (1:ℝ)/2)
  let a := IsometryEquiv.addRight (x - z)
  let place (c : Cube ℝ) := (placement c).trans a
  have eq (c : Cube ℝ) (y : Chair.Orthant.Ray ℝ) :
      (place c).symm (a (euclid y)) = euclid (c.coord y) := by
    change (placement c).symm (a.symm (a (euclid y))) = _
    rw [a.symm_apply_apply,placement_symm_apply]
  have inj : Function.Injective place := by
    intro c d hd
    apply placement_bijective.1
    exact IsometryEquiv.ext fun y => a.injective (congrArg (fun f : E3 ≃ᵢ E3 => f y) hd)
  let T (c : Cube ℝ) := place c ∈ F
  have inside (c : Cube ℝ) (y : Chair.Orthant.Ray ℝ) (hc : c.inside y) :
      a (euclid y) ∈ interior (block (place c)) := by
    rw [block_inside,eq]
    exact hc
  obtain ⟨L,members,hit⟩ := local_finite T (fun c hc d hd ne y cy dy =>
    Set.disjoint_left.mp (h.2 _ hc _ hd (fun e => ne (inj e))) (inside c y cy) (inside d y dy))
  refine ⟨_,L.map place,isOpen_interior,show x ∈ interior (block a) from ?_,?_,?_⟩
  · have ax : a.symm x = z := by
      rw [a.symm_apply_eq]
      change x = z + (x - z)
      abel
    rw [block_inside,ax]
    intro i
    change 0 < (1:ℝ)/2 ∧ (1:ℝ)/2 < 1
    norm_num
  · intro f hf
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hf
    exact members _ hc
  · intro y hy
    obtain ⟨w,rfl⟩ := a.surjective y
    obtain ⟨u,rfl⟩ := euclid.surjective w
    obtain ⟨f,hf,cover⟩ := h.1 (a (euclid u))
    obtain ⟨c,hc⟩ := placement_bijective.2 (f.trans a.symm)
    have p : place c = f := by
      ext1 b
      simp only [place,IsometryEquiv.trans_apply,hc,a.apply_symm_apply]
    refine ⟨f,List.mem_map.mpr ⟨c,hit c (show place c ∈ F from p.symm ▸ hf) ⟨u,?_,?_⟩,p⟩,cover⟩
    · rw [block_inside,a.symm_apply_apply] at hy
      exact hy
    · rw [← p,block_mem,eq] at cover
      exact cover

private theorem finite_patch (L : List (E3 ≃ᵢ E3)) (B : (E3 ≃ᵢ E3) → Set E3)
    (cl : ∀ f, IsClosed (B f)) {U : Set E3} (op : IsOpen U) (m : U.Nonempty)
    (cover : ∀ y ∈ U, ∃ f ∈ L, y ∈ B f) :
    ∃ f ∈ L, ∃ V : Set E3, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ V ⊆ B f := by
  induction L generalizing U with
  | nil =>
    obtain ⟨y,hy⟩ := m
    obtain ⟨_,k,_⟩ := cover _ hy
    simp at k
  | cons f L ih =>
    by_cases sub : U ⊆ B f
    · exact ⟨f,List.mem_cons_self,U,op,m,Subset.rfl,sub⟩
    obtain ⟨y,hy,n⟩ := Set.not_subset.mp sub
    have cov : ∀ z ∈ U \ B f, ∃ d ∈ L, z ∈ B d := by
      intro z hz
      obtain ⟨d,hd,hz'⟩ := cover _ hz.1
      rcases List.mem_cons.mp hd with rfl|hd
      · exact False.elim (hz.2 hz')
      · exact ⟨d,hd,hz'⟩
    obtain ⟨d,hd,V,o,v,s,b⟩ := ih (op.sdiff (cl f)) ⟨y,hy,n⟩ cov
    exact ⟨d,List.mem_cons_of_mem f hd,V,o,v,fun _ h => (s h).1,b⟩

/-- Distance from an interior point to the forward face along the chosen axis. -/
private structure Reach (g : E3 ≃ᵢ E3) (v : E3) (r : E3 → ℝ) : Prop where
  cont : Continuous r
  lip : ∀ y z, |r y - r z| ≤ dist y z
  face : ∀ y ∈ interior (block g),
    (0 < r y ∧ r y < 1) ∧ y + r y • v ∉ interior (block g) ∧
      ∀ s : ℝ, r y - 1 < s → s < r y → y + s • v ∈ interior (block g)

private theorem reach (hv : HasAxis g v) : ∃ r, Reach g v r := by
  obtain ⟨i,hi⟩ := (axis_iff g v).mp hv
  have c : Continuous (fun y => g.symm y i) :=
    (EuclideanSpace.proj i).continuous.comp g.symm.continuous
  have b (y z : E3) : |g.symm y i - g.symm z i| ≤ dist y z := by
    simpa only [Real.dist_eq,g.symm.dist_eq] using PiLp.dist_apply_le (g.symm y) (g.symm z) i
  rcases hi with hi|hi
  · refine ⟨fun y => 1 - g.symm y i,continuous_const.sub c,?_,?_⟩
    · intro y z
      simp only [sub_sub_sub_cancel_left]
      rw [abs_sub_comm]
      exact b _ _
    · intro y hy
      have u := block_inside.mp hy
      have yi := u i
      refine ⟨by constructor <;> linarith,?_,?_⟩
      · intro bad
        have q := block_inside.mp bad i
        simp [shift,hi,axis_coord] at q
      · intro s lo up
        rw [block_inside,shift,hi]
        intro j
        by_cases e : j = i
        · subst j
          simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,axis_coord,if_true,mul_one]
          constructor <;> linarith
        · simpa [axis_coord,e] using u j
  · refine ⟨fun y => g.symm y i,c,b,?_⟩
    intro y hy
    have u := block_inside.mp hy
    refine ⟨u i,?_,?_⟩
    · intro bad
      have q := block_inside.mp bad i
      simp [shift,hi,axis_coord] at q
    · intro s lo up
      rw [block_inside,shift,hi]
      intro j
      by_cases e : j = i
      · subst j
        simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.neg_apply,smul_eq_mul,
          axis_coord,if_true,mul_neg,mul_one]
        constructor <;> linarith
      · simpa [axis_coord,e] using u j

private theorem forward_patch (h : Lattice.Tiles (Lattice.voxel zero) F)
    {r : E3 → ℝ} (hr : Reach g v r) {U : Set E3} (op : IsOpen U)
    (m : U.Nonempty) (u : U ⊆ interior (block g)) :
    ∃ k ∈ F, k ≠ g ∧ ∃ V : Set E3, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ y ∈ V, y + r y • v ∈ block k := by
  classical
  let P := fun y => y + r y • v
  have pc : Continuous P := continuous_id.add (hr.cont.smul continuous_const)
  obtain ⟨x,hx⟩ := m
  obtain ⟨W,L,wp,wx,mem,cover⟩ := near_cover h (P x)
  let K := L.filter (fun f => decide (f ≠ g))
  let C := ⋃ f ∈ (↑K.toFinset : Set (E3 ≃ᵢ E3)), block f
  have cl : IsClosed C :=
    K.toFinset.finite_toSet.isClosed_biUnion (fun f _ => block_closed f)
  have sub : W \ C ⊆ block g := by
    intro y hy
    obtain ⟨f,hf,b⟩ := cover _ hy.1
    by_cases e : f = g
    · rwa [← e]
    · have k : f ∈ K := List.mem_filter.mpr ⟨hf,decide_eq_true e⟩
      exact False.elim (hy.2 (mem_iUnion₂.mpr ⟨f,List.mem_toFinset.mpr k,b⟩))
  have cov : ∀ y ∈ U ∩ P ⁻¹' W, ∃ f ∈ K, y ∈ P ⁻¹' block f := by
    intro y hy
    have hit : P y ∈ C := by
      by_contra miss
      exact (hr.face y (u hy.1)).2.1 (interior_maximal sub (wp.sdiff cl) ⟨hy.2,miss⟩)
    obtain ⟨f,hf,hb⟩ := mem_iUnion₂.mp hit
    exact ⟨f,List.mem_toFinset.mp hf,hb⟩
  obtain ⟨f,hf,V,o,b,s,j⟩ := finite_patch K (fun f => P ⁻¹' block f)
    (fun f => (block_closed f).preimage pc) (op.inter (wp.preimage pc)) ⟨x,hx,wx⟩ cov
  obtain ⟨l,e⟩ := List.mem_filter.mp hf
  exact ⟨f,mem _ l,of_decide_eq_true e,V,o,b,fun _ y => (s y).1,fun _ y => j y⟩

private theorem separated (h : Lattice.Tiles (Lattice.voxel zero) F)
    (hg : g ∈ F) (hk : k ∈ F) (ne : g ≠ k)
    (hx : x ∈ interior (block g)) : x ∉ block k := by
  intro b
  obtain ⟨y,u,w⟩ := mem_closure_iff.mp (block_dense b) _ isOpen_interior hx
  exact Set.disjoint_left.mp (h.2 _ hg _ hk ne) u w

private theorem saturated (d : E3) (len : ‖d‖ = 1) (i : Fin 3) (hi : 1 ≤ |d i|) :
    d = axis i ∨ d = -axis i := by
  have eq : |d i| = 1 := le_antisymm (by
    simpa only [Real.norm_eq_abs,len] using PiLp.norm_apply_le d i) hi
  have sq := congrArg (fun a : ℝ => a ^ 2) eq
  dsimp only at sq
  rw [sq_abs,one_pow] at sq
  have other (j : Fin 3) (hj : j ≠ i) : d j = 0 := by
    have t : ∑ l ∈ ({j,i} : Finset (Fin 3)), (d l) ^ 2 ≤ ∑ l, (d l) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ => sq_nonneg _)
    rw [← EuclideanSpace.real_norm_sq_eq,len] at t
    simp [hj,sq] at t
    nlinarith
  rcases le_total 0 (d i) with pos|neg
  · rw [abs_of_nonneg pos] at eq
    left
    ext j
    by_cases e : j = i
    · simp [axis_coord,e,eq]
    · simp [axis_coord,e,other j e]
  · rw [abs_of_nonpos neg] at eq
    right
    ext j
    by_cases e : j = i
    · simp [axis_coord,e]
      linarith
    · simp [axis_coord,e,other j e]

/-- A relatively open contact forces parallel face normals. Moving in
the direction of an active coordinate costs exactly the distance moved.
A projection onto a plane oblique to it could not cancel this change. -/
private theorem normal {r : E3 → ℝ} (hr : Reach g v r)
    {U : Set E3} (op : IsOpen U) (hx : x ∈ U)
    (sub : ∀ y ∈ U, y + r y • v ∈ block k) (i : Fin 3)
    (act : k.symm (x + r x • v) i = 0 ∨ k.symm (x + r x • v) i = 1) :
    1 ≤ |delta k v i| := by
  let f := fun t : ℝ => k (k.symm x + t • axis i)
  have cont : Continuous f :=
    k.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have z : f 0 = x := by simp [f]
  obtain ⟨s,hs,_,p,m⟩ := shift_pair op hx f cont z
  have bound (t : ℝ) : |r (f t) - r x| ≤ |t| := by
    apply (hr.lip _ _).trans
    have d : dist (f t) x = dist (f t) (f 0) := by rw [z]
    rw [d]
    simp only [f,k.dist_eq,zero_smul,add_zero,dist_eq_norm,add_sub_cancel_left,
      norm_smul,axis_length,Real.norm_eq_abs,mul_one]
    exact le_rfl
  have val (t : ℝ) (ht : f t ∈ U) :
      0 ≤ k.symm x i + t + r (f t) * delta k v i ∧
      k.symm x i + t + r (f t) * delta k v i ≤ 1 := by
    have hit := block_mem.mp (sub _ ht) i
    rw [shift] at hit
    have e : k.symm (f t) = k.symm x + t • axis i := k.symm_apply_apply _
    rw [e] at hit
    simpa [axis_coord] using hit
  by_contra! bad
  have e (t : ℝ) (h : |t| = s) : |(r (f t) - r x) * delta k v i| < s := by
    rw [abs_mul]
    have l := mul_le_mul_of_nonneg_right (bound t) (abs_nonneg (delta k v i))
    rw [h] at l
    exact l.trans_lt (by simpa using mul_lt_mul_of_pos_left bad hs)
  rw [shift] at act
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at act
  rcases act with lo|up
  · have lt := (abs_lt.mp (e (-s) (by rw [abs_neg,abs_of_pos hs]))).2
    linarith [(val _ m).1]
  · have lt := (abs_lt.mp (e s (abs_of_pos hs))).1
    linarith [(val _ p).2]

private theorem outgoing (h : Lattice.Tiles (Lattice.voxel zero) F)
    (hg : g ∈ F) (hk : k ∈ F) (ne : k ≠ g) (hv : HasAxis g v)
    {r : E3 → ℝ} (hr : Reach g v r) {U : Set E3} (op : IsOpen U)
    (hx : x ∈ U) (b : x ∈ interior (block g))
    (sub : ∀ y ∈ U, y + r y • v ∈ block k) :
    HasAxis k v ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (x + r x • v) + s • v ∈ block k := by
  let z := x + r x • v
  have hz : z ∈ block k := sub _ hx
  have neg (s : ℝ) (l : -1 < s) (u : s < 0) : z + s • v ∉ block k := by
    unfold z
    rw [add_assoc,← add_smul]
    exact separated h hg hk ne.symm ((hr.face _ b).2.2 _ (by linarith) (by linarith))
  have edge : z ∉ interior (block k) := by
    intro e
    obtain ⟨s,hs,lt,_,m⟩ := shift_pair isOpen_interior e (fun t => z + t • v)
      (continuous_const.add (continuous_id.smul continuous_const)) (by simp)
    exact neg _ (by linarith : -1 < -s) (neg_lt_zero.mpr hs) (interior_subset m)
  have active : ∃ i, k.symm z i = 0 ∨ k.symm z i = 1 := by
    by_contra! hn
    apply edge
    rw [block_inside]
    intro i
    have w := block_mem.mp hz i
    exact ⟨lt_of_le_of_ne w.1 (hn i).1.symm,lt_of_le_of_ne w.2 (hn i).2⟩
  obtain ⟨i,act⟩ := active
  have length : ‖delta k v‖ = 1 := by
    rw [delta_norm,← delta_norm g]
    obtain ⟨j,d|d⟩ := (axis_iff _ _).mp hv
    · rw [d,axis_length]
    · rw [d,norm_neg,axis_length]
  have dir := saturated _ length i (normal hr op hx sub i act)
  have slab (s : ℝ) (good : 0 ≤ k.symm z i + s * delta k v i ∧
      k.symm z i + s * delta k v i ≤ 1) : z + s • v ∈ block k := by
    rw [block_mem,shift]
    intro j
    by_cases e : j = i
    · subst j
      exact good
    · have zero : delta k v j = 0 := by rcases dir with d|d <;> simp [d,axis_coord,e]
      simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,zero,mul_zero,add_zero] using
        block_mem.mp hz j
  refine ⟨(axis_iff _ _).mpr ⟨i,dir⟩,?_⟩
  have avoid := neg (-1/2) (by norm_num) (by norm_num)
  have signed : delta k v i = 1 ∨ delta k v i = -1 := by
    rcases dir with d|d <;> simp [d,axis_coord]
  intro s lo up
  apply slab
  rcases act with a|a <;> rcases signed with d|d
  · simp [a,d,lo,up]
  · exact False.elim (avoid (slab _ (by norm_num [a,d])))
  · exact False.elim (avoid (slab _ (by norm_num [a,d])))
  · rw [a,d]
    constructor <;> linarith

/-- For an arbitrary open set of starting points, some start can move
up to one unit into a cube carrying the same axis. -/
private theorem one_step (h : Lattice.Tiles (Lattice.voxel zero) F)
    (hg : g ∈ F) (hv : HasAxis g v) {U : Set E3} (op : IsOpen U)
    (m : U.Nonempty) (u : U ⊆ interior (block g))
    (t : ℝ) (lo : 0 ≤ t) (up : t ≤ 1) :
    ∃ f ∈ F, HasAxis f v ∧ ∃ y ∈ U, y + t • v ∈ block f := by
  obtain ⟨r,hr⟩ := reach hv
  obtain ⟨f,hf,ne,V,o,⟨y,hy⟩,s,b⟩ := forward_patch h hr op m u
  have a := u (s hy)
  have rpos := (hr.face y a).1
  by_cases lt : t < r y
  · exact ⟨g,hg,hv,y,s hy,interior_subset ((hr.face y a).2.2 t (by linarith) lt)⟩
  obtain ⟨ax,member⟩ := outgoing h hg hf ne hv hr o hy a b
  have hit := member (t - r y) (by linarith) (by linarith)
  rw [add_assoc,← add_smul,add_sub_cancel] at hit
  exact ⟨f,hf,ax,y,s hy,hit⟩

private theorem forward_line (h : Lattice.Tiles (Lattice.voxel zero) F)
    (hg : g ∈ F) (hk : k ∈ F) (hv : HasAxis g v) (hx : x ∈ interior (block g))
    (t : ℝ) (lo : 0 ≤ t) (ht : x + t • v ∈ interior (block k))
    (n : ℕ) (up : t ≤ n) : HasAxis k v := by
  induction n generalizing g x t with
  | zero =>
    have z : t = 0 := by simpa using le_antisymm up (by simpa)
    rw [z,zero_smul,add_zero] at ht
    have e : k = g := by
      by_contra ne
      exact separated h hk hg ne ht (interior_subset hx)
    rwa [e]
  | succ n ih =>
    let U := interior (block g) ∩ (fun y : E3 => y + t • v) ⁻¹' interior (block k)
    have op : IsOpen U := isOpen_interior.inter
      (isOpen_interior.preimage (continuous_id.add continuous_const))
    have m : U.Nonempty := ⟨x,hx,ht⟩
    have s : U ⊆ interior (block g) := inter_subset_left
    by_cases lt : t ≤ 1
    · obtain ⟨f,hf,ax,y,hy,b⟩ := one_step h hg hv op m s t lo lt
      have e : k = f := by
        by_contra ne
        exact separated h hk hf ne hy.2 b
      rwa [e]
    · obtain ⟨f,hf,ax,y,hy,b⟩ := one_step h hg hv op m s 1 zero_le_one le_rfl
      let W := (fun z : E3 => z + (t - 1) • v) ⁻¹' interior (block k)
      have wo : IsOpen W := isOpen_interior.preimage (continuous_id.add continuous_const)
      have m' : y + (1:ℝ) • v ∈ W := by
        change y + (1:ℝ) • v + (t - 1) • v ∈ interior (block k)
        rw [add_assoc,← add_smul,add_sub_cancel]
        exact hy.2
      obtain ⟨z,w,u⟩ := mem_closure_iff.mp (block_dense b) _ wo m'
      rw [Nat.cast_succ] at up
      exact ih hf ax u (t - 1) (by linarith) w (by linarith)

private theorem reverse_axis (hv : HasAxis g v) : HasAxis g (-v) := by
  obtain ⟨i,h|h⟩ := hv
  · exact ⟨i,.inr (fun x t => by rw [h,smul_neg,sub_neg_eq_add])⟩
  · exact ⟨i,.inl (fun x t => by rw [h,smul_neg,sub_eq_add_neg])⟩

/-- In any tiling by arbitrarily oriented closed unit cubes, an axis
of one cube is an axis of every cube met in its interior on any line
parallel to that axis through the interior of the first cube. -/
theorem axis_line {F : Family} (h : Lattice.Tiles (Lattice.voxel zero) F)
    {g k : E3 ≃ᵢ E3} (hg : g ∈ F) (hk : k ∈ F) {v : E3} (hv : HasAxis g v)
    {x : E3} (hx : x ∈ interior (g '' Lattice.voxel zero)) (t : ℝ)
    (ht : x + t • v ∈ interior (k '' Lattice.voxel zero)) : HasAxis k v := by
  rcases le_total 0 t with pos|neg
  · obtain ⟨n,hn⟩ := exists_nat_gt t
    exact forward_line h hg hk hv hx t pos ht n hn.le
  · obtain ⟨n,hn⟩ := exists_nat_gt (-t)
    have p : x + (-t) • (-v) ∈ interior (block k) := by
      rw [neg_smul,smul_neg,neg_neg]
      exact ht
    have ax := forward_line h hg hk (reverse_axis hv) hx (-t) (neg_nonneg.mpr neg) p n hn.le
    simpa only [neg_neg] using reverse_axis ax

end Chair.Network
