import ChairReal.NetworkPorts

/-! # Recognizing peg tips, socket bottoms and the intact central cubes -/

namespace Chair.Network
open Chair.Dissection Chair.Rotations Chair.Panels

open Connectivity

variable {q : ℕ}


private theorem size_odd (hq : 1 < q) (cop : q.Coprime 210) :
    11 ≤ q ∧ (q:ℤ) = 2*radius q + 1 := by
  refine ⟨Offsets.projection_lower_bound hq (Offsets.direction_projects cop),?_⟩
  obtain ⟨a,ha⟩ := Offsets.admissible_odd (q := q) (by simpa using cop)
  unfold radius
  omega

private theorem pad_add (q : ℕ) (a : Transfer) (x n : Vec) :
    add (padAt q a x) n = padAt q a (add x n) := by
  simp [padAt,atPort,add,add_assoc]

private theorem bottom_test : ∀ a ∈ tips, a ∈ transfers ∧
    ∀ m ∈ normals, m ≠ a.n → Safe a (add (a.deltaLow false) m) := by decide +kernel

/-- Every socket bottom is empty. Its other five face neighbors are intact. -/
theorem socket_faces [NeZero q] (hq : 1 < q) (cop : q.Coprime 210)
    {a : Transfer} (ha : a ∈ tips) :
    atPort q (a.code false) ∉ chair q ∧
      ∀ m ∈ normals, m ≠ a.n → add (atPort q (a.code false)) m ∈ chair q := by
  obtain ⟨large,odd⟩ := size_odd hq cop
  obtain ⟨mem,sides⟩ := bottom_test a ha
  constructor
  · have cut : atPort q (a.code false) ∈ edits q false := edit_iff.mpr ⟨a,mem,rfl⟩
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact (Finset.mem_sdiff.mp h).2 cut
    · exact Finset.disjoint_left.mp (pegs_outside large odd) (sockets_inside large odd cut) h
  · intro m hm ne
    change add (padAt q a (a.deltaLow false)) m ∈ chair q
    rw [pad_add]
    exact safe_chair large odd mem (sides m hm ne)

-- The central blocks at k = 0 have mode O. The signs of w select one of the eight.
private def centralBlock (w : Vec) : Vec :=
  ⟨if w.x < 0 then 2 else 3, if w.y < 0 then 2 else 3, if w.z < 0 then 2 else 3⟩

private def wrap (q : ℕ) (x : ℤ) := if x < 0 then x+q else x

private theorem near_center [NeZero q] (large : 11 ≤ q) {v : Vec} (hv : v ∈ V)
    {w : Vec} (hw : w.x.natAbs ≤ 4 ∧ w.y.natAbs ≤ 4 ∧ w.z.natAbs ≤ 4) :
    add (scale (halfPitch q) v) w ∈ bare q := by
  have check : ∀ i ∈ ([2,3] : List ℤ), ∀ j ∈ ([2,3] : List ℤ), ∀ k ∈ ([2,3] : List ℤ),
      (⟨i,j,k⟩ : Vec) ∈ blocks ∧ mode ⟨i,j,k⟩ = 0 := by decide +kernel
  have digit (x : ℤ) : (if x < 0 then 2 else 3) ∈ ([2,3] : List ℤ) := by
    split <;> simp
  have check' : centralBlock w ∈ blocks ∧ mode (centralBlock w) = 0 :=
    check _ (digit w.x) _ (digit w.y) _ (digit w.z)
  have hu (x : ℤ) (h : x.natAbs ≤ 4) : 0 ≤ wrap q x ∧ wrap q x < q := by
    unfold wrap
    split <;> omega
  let k := scale (radius q) ones
  let u : Vec := ⟨wrap q w.x,wrap q w.y,wrap q w.z⟩
  have inside : Inside q k := by simp [Inside,k,scale,ones,radius]; omega
  have valid : Valid q k (centralBlock w) u := by
    simp [Valid,Occupied,k,target,check'.2,sub,dot]
  have one (v x : ℤ) : lower q v (radius q*1) (if x < 0 then 2 else 3) (wrap q x) =
      halfPitch q*v+x := by
    unfold wrap lower
    split <;> ring
  have e : lowerCorner q v k (centralBlock w) u = add (scale (halfPitch q) v) w :=
    (Vec.mk.injEq ..).mpr ⟨one v.x w.x,one v.y w.y,one v.z w.z⟩
  rw [← e]
  exact inside_bare hv inside check'.1 ⟨hu _ hw.1,hu _ hw.2.1,hu _ hw.2.2⟩ valid

private theorem centers_separate : ∀ a ∈ transfers, ∀ v ∈ V, mid a ≠ v ∧
    (a.deltaLow false).x.natAbs ≤ 2 ∧ (a.deltaLow false).y.natAbs ≤ 2 ∧
      (a.deltaLow false).z.natAbs ≤ 2 := by decide +kernel

/-- A 9 × 9 × 9 box of unit cubes at each node center survives every transfer. -/
theorem heart [NeZero q] (hq : 1 < q) (cop : q.Coprime 210) {v : Vec} (hv : v ∈ V)
    {w : Vec} (hw : w.x.natAbs ≤ 4 ∧ w.y.natAbs ≤ 4 ∧ w.z.natAbs ≤ 4) :
    add (scale (halfPitch q) v) w ∈ chair q := by
  have large := (size_odd hq cop).1
  apply intact (near_center large hv hw)
  intro cut
  obtain ⟨a,ha,eq⟩ := edit_iff.mp cut
  obtain ⟨ne,ax,ay,az⟩ := centers_separate _ ha _ hv
  have one {i j x y : ℤ} (hx : x.natAbs ≤ 2) (hy : y.natAbs ≤ 4)
      (e : halfPitch q*i+x = halfPitch q*j+y) : i = j := by
    have pos : 0 ≤ halfPitch q := le_trans (by decide) (margin large)
    have g : -2 ≤ x ∧ x ≤ 2 := by omega
    have f : -4 ≤ y ∧ y ≤ 4 := by omega
    rcases lt_trichotomy i j with l|rfl|l
    · linarith [margin large,mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) pos]
    · rfl
    · linarith [margin large,mul_le_mul_of_nonneg_left (show j+1 ≤ i by omega) pos]
  exact ne ((Vec.mk.injEq ..).mpr
    ⟨one (i := (mid a).x) (j := v.x) ax hw.1 (congrArg Vec.x eq),
     one (i := (mid a).y) (j := v.y) ay hw.2.1 (congrArg Vec.y eq),
     one (i := (mid a).z) (j := v.z) az hw.2.2 (congrArg Vec.z eq)⟩)


-- In a sheet two coordinates are free. In a full block all three are.
-- In either case there are two distinct steps staying inside this block.
private def turn (x : ℤ) : ℤ := if x = 0 then 1 else -1

private theorem many_in_bare [NeZero q] (large : 11 ≤ q) {x n : Vec}
    (hx : x ∈ bare q) (h : ∀ d ∈ normals, add x d ∈ bare q → d = n) : False := by
  obtain ⟨⟨v,k,b,u⟩,hv,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨vmem,hm⟩ := Finset.mem_product.mp hv
  have hk := inside_unpack k
  have hu := inside_unpack u
  have hb := List.mem_toFinset.mp b.property
  have vo : Valid q (unpack k) b (unpack u) := (Finset.mem_filter.mp hm).2
  obtain ⟨ha,atU⟩ := (valid_iff hb hu _).mp vo
  let y := unpack u
  have same (d : Vec) (hd : d ∈ normals) (hd' : Inside q (add y d))
      (hd'' : At (mode b) (slot q (unpack k) b) (add y d)) : d = n := by
    apply h _ hd
    have e : add (unedited (v,k,b,u)) d = lowerCorner q v (unpack k) b (add y d) := by
      simp [unedited,lowerCorner,lower,y,add,add_assoc]
    rw [e]
    exact inside_bare (List.mem_toFinset.mp vmem) hk hb hd' ((valid_iff hb hd' _).mpr ⟨ha,hd''⟩)
  have one (i : ℤ) (hi : 0 ≤ i ∧ i < q) : 0 ≤ i+turn i ∧ i+turn i < q := by
    unfold turn
    split <;> omega
  have xm (ne : mode b ≠ 1) : (⟨turn y.x,0,0⟩ : Vec) = n := by
    apply same
    · unfold turn; split <;> decide
    · simpa only [add,add_zero,Inside,y] using And.intro (one _ hu.1) hu.2
    · simpa [At,ne,y,add] using atU
  have ym (ne : mode b ≠ 2) : (⟨0,turn y.y,0⟩ : Vec) = n := by
    apply same
    · unfold turn; split <;> decide
    · simpa only [add,add_zero,Inside,y] using And.intro hu.1 (And.intro (one _ hu.2.1) hu.2.2)
    · simpa [At,ne,y,add] using atU
  have zm (ne : mode b ≠ 3) : (⟨0,0,turn y.z⟩ : Vec) = n := by
    apply same
    · unfold turn; split <;> decide
    · simpa only [add,add_zero,Inside,y] using And.intro hu.1 (And.intro hu.2.1 (one _ hu.2.2))
    · simpa [At,ne,y,add] using atU
  have nonzero (i : ℤ) : turn i ≠ 0 := by unfold turn; split <;> decide
  by_cases e : mode b = 1
  · exact nonzero y.y (congrArg Vec.y ((ym (by omega)).trans (zm (by omega)).symm))
  by_cases f : mode b = 2
  · exact nonzero y.x (congrArg Vec.x ((xm e).trans (zm (by omega)).symm))
  exact nonzero y.x (congrArg Vec.x ((xm e).trans (ym f).symm))

set_option maxHeartbeats 15000000 in
-- A surviving neighbor of any removed cube has at least two safe neighbors
-- on the pad itself. This certificate checks all 32 × 6 candidate positions.
private theorem near_cut : ∀ a ∈ transfers, ∀ d ∈ normals,
    let y := sub (a.deltaLow false) d
    Beyond a y ∨ (∃ b ∈ transfers, b.code false = (mid a,y)) ∨
      ∃ i ∈ normals, ∃ j ∈ normals, i ≠ j ∧ Safe a (add y i) ∧ Safe a (add y j) := by
  decide +kernel

private theorem many_intact [NeZero q] (large : 11 ≤ q) (odd : (q:ℤ) = 2*radius q+1)
    {x n : Vec} (hx : x ∈ bare q) (uncut : x ∉ edits q false)
    (h : ∀ m ∈ normals, add x m ∈ chair q → m = n) : False := by
  apply many_in_bare (n := n) large hx
  intro d hd hb
  by_cases cut : add x d ∈ edits q false
  · obtain ⟨a,ha,eq⟩ := edit_iff.mp cut
    let y := sub (a.deltaLow false) d
    have e : x = padAt q a y := by
      have t := congrArg (fun u => sub u d) eq.symm
      apply (Vec.mk.injEq ..).mpr
      simpa [padAt,atPort,y,add,sub,sub_eq_add_neg,add_assoc] using t
    rw [e] at hx uncut h
    rcases near_cut _ ha _ hd with beyond | ⟨b,hm,code⟩ | ⟨i,hi,j,hj,ne,s,t⟩
    · exact (beyond_not_mem large odd beyond hx).elim
    · exact (uncut (edit_iff.mpr ⟨b,hm,congrArg (atPort q) code⟩)).elim
    · have left := h i hi (by rw [pad_add]; exact safe_chair large odd ha s)
      have right := h j hj (by rw [pad_add]; exact safe_chair large odd ha t)
      exact (ne (left.trans right.symm)).elim
  exact h d hd (intact hb cut)

private theorem outward : ∀ a ∈ transfers, a.n ∈ normals ∧ sub zero a.n ∈ normals ∧
    (a ∈ tips ∨ ∃ b ∈ transfers, b.code true = (mid a,add (a.deltaLow true) a.n)) := by
  decide +kernel

/-- A cube with at most one face neighbor is a peg tip. Its face neighbor
lies in the direction opposite to the port normal. -/
theorem tip_degree [NeZero q] (hq : 1 < q) (cop : q.Coprime 210) {x n : Vec}
    (hx : x ∈ chair q) (hn : n ∈ normals)
    (h : ∀ m ∈ normals, add x m ∈ chair q → m = n) :
    ∃ a ∈ tips, x = atPort q (a.code true) ∧ add a.n n = zero := by
  obtain ⟨large,odd⟩ := size_odd hq cop
  rcases Finset.mem_union.mp hx with intact | peg
  · obtain ⟨hb,hu⟩ := Finset.mem_sdiff.mp intact
    exact (many_intact large odd hb hu h).elim
  obtain ⟨a,ha,rfl⟩ := edit_iff.mp peg
  obtain ⟨ho,hi,tip⟩ := outward _ ha
  have inward : sub zero a.n = n := by
    apply h _ hi
    rw [pad_add,show add (a.deltaLow true) (sub zero a.n) = sub (a.deltaLow true) a.n by
      simp [sub,add,zero,sub_eq_add_neg]]
    rcases attached _ ha with s | ⟨⟨b,hb,e⟩,_⟩
    · exact safe_chair large odd ha s
    · exact Finset.mem_union_right _ (edit_iff.mpr ⟨b,hb,congrArg (atPort q) e⟩)
  have opp : add a.n n = zero := by rw [← inward]; simp [add,sub,zero]
  rcases tip with mem | ⟨b,hb,e⟩
  · exact ⟨a,mem,rfl,opp⟩
  · have out : a.n = n := by
      apply h _ ho
      rw [pad_add]
      exact Finset.mem_union_right _ (edit_iff.mpr ⟨b,hb,congrArg (atPort q) e⟩)
    have bad : ∀ m ∈ normals, add m m ≠ zero := by decide
    rw [out] at opp
    exact (bad _ hn opp).elim

end Chair.Network
