import ChairReal.NetworkNodes

/-!
# Whole-face connectivity of the edited polycube

A label that agrees across a shared face propagates through a rectangle.
This connects each sheet and each occupied solid block. A spanning tree
joins them within a cell, and perpendicular sheets join neighboring cells.
The proof then extends labels across the cut columns by short detours on
the pads. Every added cube has a path back to an intact pad cube.
-/

namespace Chair.Network
open Chair.Dissection Chair.Rotations Chair.Panels

/-- A finite path in A by unit steps along the coordinate axes. -/
inductive FacePath (A : Finset Vec) : Vec → Vec → Prop where
  | here {x} : x ∈ A → FacePath A x x
  | step {x y z} : FacePath A x y → z ∈ A → sub z y ∈ normals → FacePath A x z

def FaceConnected (A : Finset Vec) : Prop :=
  A.Nonempty ∧ ∀ x ∈ A, ∀ y ∈ A, FacePath A x y

namespace Connectivity

variable {q : ℕ}

private def Consistent (P : Vec → Prop) (f : Vec → Prop) : Prop :=
  ∀ x, P x → ∀ y, P y → sub y x ∈ normals → f y = f x

private theorem opposite {x y : Vec} (h : sub x y ∈ normals) : sub y x ∈ normals := by
  have test : ∀ a ∈ normals, sub zero a ∈ normals := by decide +kernel
  simpa [sub,zero] using test _ h

private theorem trace {A : Finset Vec} {x} :
    Consistent (· ∈ A) (FacePath A x) := by
  intro a ha b hb h
  exact propext ⟨fun f => .step f ha (opposite h), fun f => .step f hb h⟩

private def Bt (a b x : ℤ) := (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)
private def Box (a b x : Vec) := Bt a.x b.x x.x ∧ Bt a.y b.y x.y ∧ Bt a.z b.z x.z

private theorem run (g : ℤ → Prop) (a b : ℤ)
    (step : ∀ i, Bt a b i → Bt a b (i+1) → g (i+1) = g i) :
    g a = g b := by
  have along (s : ℤ) (n : ℕ) (h : ∀ i, s ≤ i → i < s+n → g (i+1) = g i) :
      g s = g (s+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,h (s+n) (by omega) (by omega)]
      exact ih (fun i hi hj => h i hi (by omega))
  rcases le_total a b with h|h
  · have e : a+(b-a).toNat = b := by omega
    exact (along a (b-a).toNat (by intros; apply step <;> unfold Bt <;> omega)).trans
      (congrArg g e)
  · have e : b+(a-b).toNat = a := by omega
    exact ((along b (a-b).toNat (by intros; apply step <;> unfold Bt <;> omega)).trans
      (congrArg g e)).symm

private theorem box {P f : Vec → Prop} (h : Consistent P f) (a b : Vec)
    (ok : ∀ x, Box a b x → P x) : f a = f b := by
  have xx := run (fun i => f ⟨i,a.y,a.z⟩) a.x b.x fun i hi hj =>
    h _ (ok _ ⟨hi,by simp only [Bt]; omega,by simp only [Bt]; omega⟩)
      _ (ok _ ⟨hj,by simp only [Bt]; omega,by simp only [Bt]; omega⟩)
      (by simp [sub,normals])
  have yy := run (fun i => f ⟨b.x,i,a.z⟩) a.y b.y fun i hi hj =>
    h _ (ok _ ⟨by simp only [Bt]; omega,hi,by simp only [Bt]; omega⟩)
      _ (ok _ ⟨by simp only [Bt]; omega,hj,by simp only [Bt]; omega⟩)
      (by simp [sub,normals])
  have zz := run (fun i => f ⟨b.x,b.y,i⟩) a.z b.z fun i hi hj =>
    h _ (ok _ ⟨by simp only [Bt]; omega,by simp only [Bt]; omega,hi⟩)
      _ (ok _ ⟨by simp only [Bt]; omega,by simp only [Bt]; omega,hj⟩)
      (by simp [sub,normals])
  exact xx.trans (yy.trans zz)

private theorem box_inside {a b x : Vec} (ha : Inside q a) (hb : Inside q b)
    (hx : Box a b x) : Inside q x := by
  unfold Inside at ha hb ⊢
  simp only [Box,Bt] at hx
  omega

def Valid (q : ℕ) (k b u : Vec) :=
  Occupied q (sub k (scale (radius q) ones)) b u

def Active (q : ℕ) (k b : Vec) :=
  0 < mode b ∨ Valid q k b zero

def slot (q : ℕ) (k b : Vec) : ℤ :=
  let t := dot (weight b) (sub k (scale (radius q) ones)) % q
  if 3 ≤ coord (mode b) b then t else (q:ℤ)-1-t

def At (m t : ℤ) (u : Vec) : Prop :=
  (m = 1 → u.x = t) ∧ (m = 2 → u.y = t) ∧ (m = 3 → u.z = t)

private theorem slot_range (pos : 0 < q) (k b : Vec) : 0 ≤ slot q k b ∧ slot q k b < q := by
  have p : (0:ℤ) < q := by omega
  generalize ht : dot (weight b) (sub k (scale (radius q) ones)) = t
  have := Int.emod_nonneg t p.ne'
  have := Int.emod_lt_of_pos t p
  simp only [slot,ht]
  split <;> omega

private theorem mode_range : ∀ b ∈ blocks, -1 ≤ mode b ∧ mode b ≤ 3 := by decide +kernel

theorem valid_iff {b u : Vec} (hb : b ∈ blocks) (hu : Inside q u) (k : Vec) :
    Valid q k b u ↔ Active q k b ∧ At (mode b) (slot q k b) u := by
  obtain ⟨lo,hi⟩ := mode_range _ hb
  have eq (x y : ℤ) (hy : 0 ≤ y ∧ y < q) : (q:ℤ) ∣ x-y ↔ y = x%q := by
    rw [← Int.modEq_iff_dvd, Int.ModEq, Int.emod_eq_of_lt hy.1 hy.2]
  have h : mode b = -1 ∨ mode b = 0 ∨ mode b = 1 ∨ mode b = 2 ∨ mode b = 3 := by omega
  unfold Inside at hu
  rcases h with h|h|h|h|h <;> simp [Active,Valid,Occupied,At,slot,target,h,coord]
  all_goals split_ifs <;> rw [eq _ _ (by omega)]; omega

theorem inside_bare [NeZero q] {v k b u : Vec} (hv : v ∈ V) (hk : Inside q k)
    (hb : b ∈ blocks) (hu : Inside q u) (ok : Valid q k b u) :
    lowerCorner q v k b u ∈ bare q := by
  obtain ⟨i,rfl⟩ := unpack_surjective _ hk
  obtain ⟨j,rfl⟩ := unpack_surjective _ hu
  let a : Index q := (i,⟨b,List.mem_toFinset.mpr hb⟩,j)
  exact Finset.mem_image.mpr ⟨(v,a),Finset.mem_product.mpr
    ⟨List.mem_toFinset.mpr hv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok⟩⟩,rfl⟩

private def ref (q : ℕ) (v k b : Vec) :=
  let t := slot q k b
  lowerCorner q v k b ⟨t,t,t⟩

private theorem in_block [NeZero q] {f : Vec → Prop} (h : Consistent (· ∈ bare q) f)
    {v k b u : Vec} (hv : v ∈ V) (hk : Inside q k) (hb : b ∈ blocks)
    (hu : Inside q u) (ha : Active q k b) (hx : At (mode b) (slot q k b) u) :
    f (lowerCorner q v k b u) = f (ref q v k b) := by
  let t := slot q k b
  let P := fun x => Inside q x ∧ At (mode b) t x
  let g := fun x => f (lowerCorner q v k b x)
  have good : ∀ x, P x → lowerCorner q v k b x ∈ bare q := fun _ a =>
    inside_bare hv hk hb a.1 ((valid_iff hb a.1 k).mpr ⟨ha,a.2⟩)
  have hg : Consistent P g := by
    intro x px y py e
    apply h _ (good _ px) _ (good _ py)
    simpa [lowerCorner,lower,sub] using e
  have ht := slot_range (NeZero.pos q) k b
  apply box hg u ⟨t,t,t⟩
  intro x hbox
  refine ⟨box_inside hu ⟨ht,ht,ht⟩ hbox,?_⟩
  simp only [Box,Bt] at hbox
  change At (mode b) t u at hx
  unfold At at *
  omega


-- Select the same transverse coordinates on both sides of a block face.
private def Transverse (m n : ℤ) (r : Vec) : Prop :=
  ((m = 1 ∨ n = 1) → r.x = 0) ∧ ((m = 2 ∨ n = 2) → r.y = 0) ∧
    ((m = 3 ∨ n = 3) → r.z = 0)
private instance (m n r) : Decidable (Transverse m n r) := by unfold Transverse; infer_instance

private def tie (q : ℕ) (d i m s t : ℤ) : ℤ :=
  if d = 0 then (if i = m then s else t) else if d = 1 then (q:ℤ)-1 else 0

private def contact (q : ℕ) (r : Vec) (m s t : ℤ) : Vec :=
  ⟨tie q r.x 1 m s t,tie q r.y 2 m s t,tie q r.z 3 m s t⟩

private theorem tie_inside (p : 0 < q) {s t : ℤ} (hs : 0 ≤ s ∧ s < q) (ht : 0 ≤ t ∧ t < q)
    (r : Vec) (m : ℤ) : Inside q (contact q r m s t) := by
  have l (d i : ℤ) : 0 ≤ tie q d i m s t ∧ tie q d i m s t < q := by
    unfold tie
    split_ifs <;> omega
  exact ⟨l _ _,l _ _,l _ _⟩

private theorem contacts (q : ℕ) {m n s t : ℤ} {r : Vec} (tr : Transverse m n r)
    (eq : m = n → s = t) :
    At m s (contact q r m s t) ∧ At n t (contact q (sub zero r) m s t) := by
  obtain ⟨x,y,z⟩ := tr
  constructor
  · exact ⟨fun h => by simp [contact,tie,x (.inl h),h],
      fun h => by simp [contact,tie,y (.inl h),h],fun h => by simp [contact,tie,z (.inl h),h]⟩
  · have one (d : ℤ) (hd : d = 0) : tie q (0-d) n m s t = t := by
      by_cases e : m = n
      · simp [tie,hd,e,eq e]
      · simp [tie,hd,Ne.symm e]
    exact ⟨fun h => by subst n; exact one _ (x (.inr rfl)),
      fun h => by subst n; exact one _ (y (.inr rfl)),
      fun h => by subst n; exact one _ (z (.inr rfl))⟩

private def big (k b : Vec) := add (scale 6 k) b

private theorem contact_step (q : ℕ) (v k l b c : Vec) {r : Vec}
    (hr : r ∈ normals) (er : sub (big l c) (big k b) = r) (m s t : ℤ) :
    sub (lowerCorner q v l c (contact q (sub zero r) m s t))
      (lowerCorner q v k b (contact q r m s t)) = r := by
  have range : ∀ u ∈ normals, (u.x = 0 ∨ u.x = 1 ∨ u.x = -1) ∧
      (u.y = 0 ∨ u.y = 1 ∨ u.y = -1) ∧ (u.z = 0 ∨ u.z = 1 ∨ u.z = -1) := by decide
  have bound := range _ hr
  have tie_eq {a d e f g j : ℤ} (i : ℤ) (hj : j = 0 ∨ j = 1 ∨ j = -1)
      (he : 6*e+g-(6*d+f) = j) :
      lower q a e g (tie q (0-j) i m s t) - lower q a d f (tie q j i m s t) = j := by
    have mul := congrArg (fun x => (q:ℤ)*x) he
    rcases hj with rfl|rfl|rfl <;> simp [tie,lower] <;> linarith only [mul]
  have a := congrArg Vec.x er
  have d := congrArg Vec.y er
  have g := congrArg Vec.z er
  exact (Vec.mk.injEq ..).mpr ⟨tie_eq (a := v.x) (d := k.x) (e := l.x) (f := b.x) (g := c.x)
    1 bound.1 a,tie_eq (a := v.y) (d := k.y) (e := l.y) (f := b.y) (g := c.y)
    2 bound.2.1 d,tie_eq (a := v.z) (d := k.z) (e := l.z) (f := b.z) (g := c.z)
    3 bound.2.2 g⟩

private theorem join [NeZero q] {f : Vec → Prop} (h : Consistent (· ∈ bare q) f)
    {v k l b c r : Vec} (hv : v ∈ V) (hk : Inside q k) (hl : Inside q l)
    (hb : b ∈ blocks) (hc : c ∈ blocks) (ha : Active q k b) (hd : Active q l c)
    (hr : r ∈ normals) (er : sub (big l c) (big k b) = r) (tr : Transverse (mode b) (mode c) r)
    (eq : mode b = mode c → slot q k b = slot q l c) :
    f (ref q v k b) = f (ref q v l c) := by
  have p := NeZero.pos q
  obtain ⟨a,d⟩ := contacts q tr eq
  have hu := tie_inside p (slot_range p k b) (slot_range p l c) r (mode b)
  have hw := tie_inside p (slot_range p k b) (slot_range p l c) (sub zero r) (mode b)
  rw [← in_block h hv hk hb hu ha a,← in_block h hv hl hc hw hd d]
  apply Eq.symm
  apply h _ (inside_bare hv hk hb hu ((valid_iff hb hu _).mpr ⟨ha,a⟩))
    _ (inside_bare hv hl hc hw ((valid_iff hc hw _).mpr ⟨hd,d⟩))
  rw [contact_step _ _ _ _ _ _ hr er]
  exact hr


-- Entry (height,parent) for each of the 216 blocks in lexicographic order.
-- Every parent is a sheet. Nonsheets are leaves that are used only when full.
private def tree : List (List (List (ℕ × Vec))) := [
  [[(1,⟨0,0,1⟩), (0,⟨0,0,1⟩), (1,⟨0,0,1⟩), (2,⟨0,0,2⟩), (3,⟨0,0,3⟩), (4,⟨0,0,4⟩)],
   [(6,⟨0,2,0⟩), (1,⟨0,0,1⟩), (2,⟨0,0,2⟩), (5,⟨1,1,3⟩), (6,⟨0,1,3⟩), (7,⟨0,1,4⟩)],
   [(5,⟨1,2,0⟩), (2,⟨0,1,1⟩), (3,⟨0,1,2⟩), (6,⟨1,2,3⟩), (9,⟨0,2,5⟩), (8,⟨0,1,5⟩)],
   [(6,⟨0,2,0⟩), (7,⟨0,3,0⟩), (8,⟨0,3,1⟩), (13,⟨1,3,3⟩), (12,⟨1,3,4⟩), (9,⟨0,2,5⟩)],
   [(7,⟨0,3,0⟩), (8,⟨0,4,0⟩), (9,⟨0,4,1⟩), (14,⟨0,5,3⟩), (13,⟨0,3,4⟩), (10,⟨0,3,5⟩)],
   [(8,⟨0,4,0⟩), (13,⟨0,5,2⟩), (12,⟨1,5,2⟩), (13,⟨0,5,2⟩), (14,⟨0,5,3⟩), (11,⟨0,4,5⟩)]],
  [[(6,⟨1,0,1⟩), (5,⟨1,0,2⟩), (4,⟨1,1,2⟩), (3,⟨0,0,3⟩), (4,⟨0,0,4⟩), (9,⟨2,0,5⟩)],
   [(7,⟨0,1,0⟩), (2,⟨0,1,1⟩), (3,⟨0,1,2⟩), (4,⟨1,0,3⟩), (5,⟨1,0,4⟩), (10,⟨1,0,5⟩)],
   [(4,⟨1,2,1⟩), (3,⟨0,2,1⟩), (4,⟨1,2,1⟩), (5,⟨1,1,3⟩), (10,⟨0,2,4⟩), (11,⟨1,2,4⟩)],
   [(9,⟨1,3,1⟩), (8,⟨0,3,1⟩), (11,⟨1,4,2⟩), (12,⟨1,3,4⟩), (11,⟨1,3,5⟩), (10,⟨0,3,5⟩)],
   [(10,⟨1,3,0⟩), (9,⟨0,4,1⟩), (10,⟨0,4,2⟩), (15,⟨0,4,3⟩), (12,⟨1,4,5⟩), (11,⟨0,4,5⟩)],
   [(11,⟨1,4,0⟩), (14,⟨0,5,1⟩), (11,⟨1,4,2⟩), (16,⟨1,4,3⟩), (17,⟨1,5,3⟩), (16,⟨2,5,5⟩)]],
  [[(7,⟨1,0,0⟩), (8,⟨2,0,0⟩), (5,⟨2,1,2⟩), (4,⟨1,0,3⟩), (5,⟨1,0,4⟩), (8,⟨2,1,5⟩)],
   [(8,⟨1,1,0⟩), (9,⟨2,1,0⟩), (4,⟨1,1,2⟩), (7,⟨2,1,4⟩), (6,⟨2,0,4⟩), (7,⟨2,1,4⟩)],
   [(5,⟨1,2,0⟩), (10,⟨2,1,1⟩), (5,⟨1,2,2⟩), (6,⟨1,2,3⟩), (11,⟨1,2,4⟩), (8,⟨2,1,5⟩)],
   [(10,⟨2,3,1⟩), (9,⟨1,3,1⟩), (10,⟨2,3,1⟩), (13,⟨1,3,3⟩), (14,⟨2,4,4⟩), (11,⟨1,3,5⟩)],
   [(13,⟨2,5,0⟩), (14,⟨2,4,0⟩), (15,⟨2,4,1⟩), (16,⟨1,4,3⟩), (13,⟨2,4,5⟩), (12,⟨1,4,5⟩)],
   [(12,⟨1,5,0⟩), (15,⟨1,5,1⟩), (12,⟨1,5,2⟩), (15,⟨2,5,4⟩), (14,⟨2,4,4⟩), (15,⟨2,5,4⟩)]],
  [[(8,⟨2,0,0⟩), (11,⟨3,1,1⟩), (12,⟨3,1,2⟩), (11,⟨3,0,4⟩), (10,⟨3,0,5⟩), (9,⟨2,0,5⟩)],
   [(9,⟨3,0,0⟩), (10,⟨3,1,0⟩), (11,⟨3,1,1⟩), (14,⟨4,1,3⟩), (11,⟨3,0,4⟩), (12,⟨3,1,4⟩)],
   [(10,⟨3,1,0⟩), (13,⟨4,2,1⟩), (12,⟨3,1,2⟩), (13,⟨3,2,4⟩), (12,⟨3,1,4⟩), (13,⟨3,2,4⟩)],
   [(17,⟨3,3,1⟩), (16,⟨3,4,1⟩), (17,⟨3,3,1⟩), (20,⟨3,4,3⟩), (19,⟨4,3,4⟩), (18,⟨3,4,5⟩)],
   [(16,⟨3,4,1⟩), (15,⟨3,5,1⟩), (18,⟨4,4,2⟩), (19,⟨3,4,4⟩), (18,⟨3,4,5⟩), (17,⟨3,5,5⟩)],
   [(13,⟨2,5,0⟩), (14,⟨3,5,0⟩), (15,⟨3,5,1⟩), (20,⟨3,4,3⟩), (19,⟨3,4,4⟩), (16,⟨2,5,5⟩)]],
  [[(9,⟨3,0,0⟩), (12,⟨3,0,1⟩), (15,⟨5,0,2⟩), (12,⟨4,0,4⟩), (11,⟨4,0,5⟩), (10,⟨3,0,5⟩)],
   [(10,⟨4,0,0⟩), (11,⟨4,1,0⟩), (16,⟨4,0,2⟩), (13,⟨4,0,3⟩), (12,⟨4,0,4⟩), (13,⟨3,1,5⟩)],
   [(11,⟨4,1,0⟩), (12,⟨4,2,0⟩), (17,⟨4,1,2⟩), (18,⟨4,2,4⟩), (17,⟨4,2,5⟩), (16,⟨5,2,5⟩)],
   [(16,⟨5,3,0⟩), (17,⟨4,3,0⟩), (18,⟨4,3,1⟩), (21,⟨4,4,3⟩), (18,⟨5,3,4⟩), (19,⟨4,4,5⟩)],
   [(17,⟨3,4,0⟩), (16,⟨4,5,1⟩), (17,⟨4,5,2⟩), (20,⟨5,4,3⟩), (19,⟨4,4,5⟩), (18,⟨4,5,5⟩)],
   [(14,⟨3,5,0⟩), (15,⟨4,5,0⟩), (16,⟨4,5,1⟩), (21,⟨5,5,3⟩), (20,⟨3,5,4⟩), (17,⟨3,5,5⟩)]],
  [[(10,⟨4,0,0⟩), (13,⟨4,0,1⟩), (14,⟨5,0,1⟩), (15,⟨5,0,2⟩), (16,⟨5,0,3⟩), (11,⟨4,0,5⟩)],
   [(15,⟨5,2,0⟩), (16,⟨5,1,0⟩), (17,⟨5,1,1⟩), (14,⟨4,1,3⟩), (17,⟨5,0,4⟩), (14,⟨4,1,5⟩)],
   [(14,⟨5,2,1⟩), (13,⟨4,2,1⟩), (14,⟨5,2,1⟩), (15,⟨5,1,3⟩), (18,⟨5,1,4⟩), (15,⟨5,1,5⟩)],
   [(15,⟨5,2,0⟩), (18,⟨4,3,1⟩), (19,⟨5,4,2⟩), (18,⟨5,3,4⟩), (17,⟨5,3,5⟩), (16,⟨5,2,5⟩)],
   [(16,⟨5,3,0⟩), (19,⟨5,3,1⟩), (18,⟨4,4,2⟩), (19,⟨5,4,4⟩), (18,⟨5,4,5⟩), (17,⟨5,3,5⟩)],
   [(15,⟨4,5,0⟩), (20,⟨5,5,2⟩), (19,⟨5,4,2⟩), (20,⟨5,5,2⟩), (21,⟨5,5,3⟩), (18,⟨4,5,5⟩)]]]

private def branch (b : Vec) :=
  (((tree.getD b.x.toNat []).getD b.y.toNat []).getD b.z.toNat (0,zero))

private def hub : Vec := ⟨0,0,1⟩

set_option maxHeartbeats 6000000 in
private theorem edges : ∀ b ∈ blocks, b ≠ hub →
    let c := (branch b).2
    c ∈ blocks ∧ 0 < mode c ∧ (branch c).1 < (branch b).1 ∧ sub c b ∈ normals ∧
      Transverse (mode b) (mode c) (sub c b) ∧
      (mode b = mode c → weight b = weight c ∧
        (3 ≤ coord (mode b) b ↔ 3 ≤ coord (mode c) c)) := by decide +kernel

private theorem via_tree [NeZero q] {f : Vec → Prop} (h : Consistent (· ∈ bare q) f)
    {v k : Vec} (hv : v ∈ V) (hk : Inside q k) (n : ℕ)
    {b : Vec} (hb : b ∈ blocks) (ha : Active q k b) (bound : (branch b).1 ≤ n) :
    f (ref q v k b) = f (ref q v k hub) := by
  induction n generalizing b with
  | zero =>
    by_cases e : b = hub
    · rw [e]
    have := (edges _ hb e).2.2.1
    omega
  | succ n ih =>
    by_cases e : b = hub
    · rw [e]
    obtain ⟨hc,pos,lt,hr,tr,eq⟩ := edges _ hb e
    refine Eq.trans (join h hv hk hk hb hc ha (.inl pos) hr ?_ tr ?_) (ih hc (.inl pos) (by omega))
    · simp [sub,big,add]
    · intro hm
      obtain ⟨hw,hi⟩ := eq hm
      simp only [slot,hw,hi]

private def boundary (a : ℤ) : ℤ := if a = 0 then 1 else if a = 1 then 5 else 0
private def exitBlock (r : Vec) : Vec := ⟨boundary r.x,boundary r.y,boundary r.z⟩

private theorem exits : ∀ r ∈ normals,
    let b := exitBlock r
    let c := exitBlock (sub zero r)
    b ∈ blocks ∧ c ∈ blocks ∧ 0 < mode b ∧ 0 < mode c ∧ mode b ≠ mode c ∧
      Transverse (mode b) (mode c) r ∧ add (scale 6 r) (sub c b) = r := by decide +kernel

private def originCell (q : ℕ) := scale (radius q) ones

private theorem central (pos : 0 < q) : Inside q (originCell q) := by
  simp [Inside,originCell,scale,ones,radius]
  omega

private def rootPoint (q : ℕ) (v : Vec) := ref q v (originCell q) hub

private theorem in_node [NeZero q] {f : Vec → Prop} (h : Consistent (· ∈ bare q) f)
    {v k b u : Vec} (hv : v ∈ V) (hk : Inside q k)
    (hb : b ∈ blocks) (hu : Inside q u) (ho : Valid q k b u) :
    f (lowerCorner q v k b u) = f (rootPoint q v) := by
  have via {l a : Vec} (hl : Inside q l) (hmem : a ∈ blocks) (act : Active q l a) :=
    via_tree h hv hl _ hmem act le_rfl
  have hcell : Consistent (Inside q) (fun l => f (ref q v l hub)) := by
    intro i hi j hj hr
    obtain ⟨a,c,ma,mc,ne,tr,eq⟩ := exits _ hr
    dsimp only
    rw [← via hj c (.inl mc),← via hi a (.inl ma)]
    refine (join h hv hi hj a c (.inl ma) (.inl mc) hr ?_ tr (fun h => (ne h).elim)).symm
    simp only [sub,add,scale,big,Vec.mk.injEq] at eq ⊢
    omega
  obtain ⟨active,hx⟩ := (valid_iff hb hu k).mp ho
  rw [in_block h hv hk hb hu active hx,via hk hb active]
  exact box hcell k (originCell q) (fun _ => box_inside hk (central (NeZero.pos q)))


-- All local paths on a pad use offsets whose coordinates lie between −4 and 3.
def Small (x : Vec) : Prop :=
  (-4 ≤ x.x ∧ x.x ≤ 3) ∧ (-4 ≤ x.y ∧ x.y ≤ 3) ∧ -4 ≤ x.z ∧ x.z ≤ 3
instance (x) : Decidable (Small x) := by unfold Small; infer_instance

def Pad (n x : Vec) : Prop := Small x ∧ dot n (dbl x) < 0
instance (n x) : Decidable (Pad n x) := by unfold Pad; infer_instance

private def side (x : ℤ) : ℤ := if x < 0 then 1 else 0
private def cornerBit (x : Vec) : Vec := ⟨side x.x,side x.y,side x.z⟩
private def blockOn (n b : Vec) := sub (add (scale 3 n) ⟨3,3,3⟩) b
private def padCell (q : ℕ) (n : Vec) := add (scale (radius q) n) (originCell q)

private theorem pad_table {n x : Vec} (hn : n ∈ normals) (h : Pad n x) :
    let b := blockOn n (cornerBit x)
    b ∈ blocks ∧ mode b = -1 ∧ dot (weight b) n = 1 := by
  have one (z : ℤ) : side z ∈ ([0,1] : List ℤ) := by
    unfold side
    split <;> simp
  have t : ∀ a ∈ normals, ∀ i ∈ ([0,1] : List ℤ),
      ∀ j ∈ ([0,1] : List ℤ), ∀ k ∈ ([0,1] : List ℤ),
      dot a (sub ones (twice ⟨i,j,k⟩)) < 0 →
        let b := blockOn a ⟨i,j,k⟩
        b ∈ blocks ∧ mode b = -1 ∧ dot (weight b) a = 1 := by decide +kernel
  apply t _ hn _ (one _) _ (one _) _ (one _)
  have hd := h.2
  simp only [normals,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [dot,dbl,twice,sub,add,ones,side] at hd ⊢ <;> split_ifs <;> omega

private theorem pad_eq (odd : (q:ℤ) = 2*radius q+1) (v n x : Vec) :
    atPort q (add v n,x) =
      lowerCorner q v (padCell q n) (blockOn n (cornerBit x)) (add x (scale q (cornerBit x))) := by
  have e : (q:ℤ)*(2*radius q+1) = (q:ℤ)^2 := by rw [← odd,sq]
  have one (a r u : ℤ) :
      halfPitch q*(a+r)+u = lower q a (radius q*r+radius q*1) (3*r+3-side u) (u+q*side u) := by
    unfold lower halfPitch
    linarith only [congrArg (fun t => t*r) e]
  exact (Vec.mk.injEq ..).mpr ⟨one v.x n.x x.x,one v.y n.y x.y,one v.z n.z x.z⟩

private theorem pad_valid (large : 11 ≤ q) (odd : (q:ℤ) = 2*radius q+1)
    {n x : Vec} (hn : n ∈ normals) (pad : Pad n x) :
    Inside q (padCell q n) ∧ blockOn n (cornerBit x) ∈ blocks ∧
      Inside q (add x (scale q (cornerBit x))) ∧
      Valid q (padCell q n) (blockOn n (cornerBit x)) (add x (scale q (cornerBit x))) := by
  obtain ⟨hb,hm,hd⟩ := pad_table hn pad
  refine ⟨?_,hb,?_,?_⟩
  · simp only [normals,List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [padCell,originCell,Inside,add,scale,ones] <;> omega
  · have one (u : ℤ) (hu : -4 ≤ u ∧ u ≤ 3) : 0 ≤ u+q*side u ∧ u+q*side u < q := by
      unfold side
      split <;> simp <;> omega
    exact ⟨one _ pad.1.1,one _ pad.1.2.1,one _ pad.1.2.2⟩
  · have key (w : Vec) :
        dot w (sub (padCell q n) (scale (radius q) ones)) = radius q * dot w n := by
      simp [dot,padCell,originCell,scale,add,sub]
      ring
    rw [Valid,Occupied,key,hd]
    simp [target,hm,radius]

private theorem pad_mem [NeZero q] (large : 11 ≤ q) (odd : (q:ℤ) = 2*radius q+1)
    {v n x : Vec} (hv : v ∈ V) (hn : n ∈ normals) (pad : Pad n x) :
    atPort q (add v n,x) ∈ bare q := by
  obtain ⟨hk,hb,hu,ho⟩ := pad_valid large odd hn pad
  rw [pad_eq odd]
  exact inside_bare hv hk hb hu ho

private theorem pad_label [NeZero q] {f : Vec → Prop} (h : Consistent (· ∈ bare q) f)
    (large : 11 ≤ q) (odd : (q:ℤ) = 2*radius q+1)
    {v n x : Vec} (hv : v ∈ V) (hn : n ∈ normals) (pad : Pad n x) :
    f (atPort q (add v n,x)) = f (rootPoint q v) := by
  obtain ⟨hk,hb,hu,ho⟩ := pad_valid large odd hn pad
  rw [pad_eq odd]
  exact in_node h hv hk hb hu ho

private theorem at_step (q : ℕ) (a x y : Vec) :
    sub (atPort q (a,y)) (atPort q (a,x)) = sub y x := by simp [atPort,add,sub]

private theorem touching [NeZero q] {f : Vec → Prop} (h : Consistent (· ∈ bare q) f)
    (large : 11 ≤ q) (odd : (q:ℤ) = 2*radius q+1)
    {v w n : Vec} (hv : v ∈ V) (hw : w ∈ V) (hn : n ∈ normals)
    (eq : w = add v (twice n)) : f (rootPoint q v) = f (rootPoint q w) := by
  have test : ∀ a ∈ normals, sub zero a ∈ normals ∧
      Pad a (sub zero (cornerBit (sub zero a))) ∧
      Pad (sub zero a) (add (sub zero (cornerBit (sub zero a))) a) := by decide +kernel
  obtain ⟨hm,ha,hb⟩ := test _ hn
  rw [← pad_label h large odd hv hn ha,← pad_label h large odd hw hm hb]
  apply Eq.symm
  apply h _ (pad_mem large odd hv hn ha) _ (pad_mem large odd hw hm hb)
  rw [show add w (sub zero n) = add v n by simp [eq,add,sub,twice,zero]; omega,at_step]
  simpa [sub,add] using hn

private def first : Vec := ⟨-1,-1,-1⟩
private def height (v : Vec) : ℕ := (v.x+v.y+v.z+3).toNat

private theorem along_nodes [NeZero q] {f : Vec → Prop} (h : Consistent (· ∈ bare q) f)
    (large : 11 ≤ q) (odd : (q:ℤ) = 2*radius q+1) (m : ℕ)
    {v : Vec} (hv : v ∈ V) (hm : height v ≤ m) :
    f (rootPoint q v) = f (rootPoint q first) := by
  have test : ∀ v ∈ V, v ≠ first → ∃ n ∈ normals,
      add v (twice n) ∈ V ∧ height (add v (twice n)) < height v := by decide +kernel
  induction m generalizing v with
  | zero =>
    by_cases e : v = first
    · rw [e]
    obtain ⟨_,_,_,lt⟩ := test _ hv e
    omega
  | succ m ih =>
    by_cases e : v = first
    · rw [e]
    obtain ⟨n,hn,hw,lt⟩ := test _ hv e
    exact (touching h large odd hv hw hn rfl).trans (ih hw (by omega))

private theorem bare_label [NeZero q] {f : Vec → Prop} (h : Consistent (· ∈ bare q) f)
    (large : 11 ≤ q) (odd : (q:ℤ) = 2*radius q+1) {x : Vec} (hx : x ∈ bare q) :
    f x = f (rootPoint q first) := by
  obtain ⟨⟨v,k,b,u⟩,hv,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨a,d⟩ := Finset.mem_product.mp hv
  have vmem := List.mem_toFinset.mp a
  have active : Valid q (unpack k) b (unpack u) := (Finset.mem_filter.mp d).2
  exact (in_node h vmem (inside_unpack _) (List.mem_toFinset.mp b.property)
    (inside_unpack _) active).trans (along_nodes h large odd _ vmem le_rfl)


-- Edits are confined to small, pairwise separated neighborhoods of port centers.
def mid (a : Transfer) := add a.v a.n
def padAt (q : ℕ) (a : Transfer) (x : Vec) := atPort q (mid a,x)
private def cut (q : ℕ) (a : Transfer) := padAt q a (a.deltaLow false)

theorem margin (large : 11 ≤ q) : 8 ≤ halfPitch q := by
  have p : (11:ℤ) ≤ q := by omega
  unfold halfPitch
  nlinarith

private theorem port_unique (large : 11 ≤ q) {c d x y : Vec} (hx : Small x) (hy : Small y)
    (eq : atPort q (c,x) = atPort q (d,y)) : (c,x) = (d,y) := by
  have one {a b i j : ℤ} (hi : -4 ≤ i ∧ i ≤ 3) (hj : -4 ≤ j ∧ j ≤ 3)
      (e : halfPitch q * a + i = halfPitch q * b + j) : a = b ∧ i = j := by
    have hh := margin large
    have pos : 0 ≤ halfPitch q := by omega
    rcases lt_trichotomy a b with h|rfl|h
    · linarith [mul_le_mul_of_nonneg_left (show a+1 ≤ b by omega) pos]
    · omega
    · linarith [mul_le_mul_of_nonneg_left (show b+1 ≤ a by omega) pos]
  obtain ⟨a,e⟩ := one (a := c.x) (b := d.x) hx.1 hy.1 (congrArg Vec.x eq)
  obtain ⟨b,g⟩ := one (a := c.y) (b := d.y) hx.2.1 hy.2.1 (congrArg Vec.y eq)
  obtain ⟨r,s⟩ := one (a := c.z) (b := d.z) hx.2.2 hy.2.2 (congrArg Vec.z eq)
  exact Prod.ext ((Vec.mk.injEq ..).mpr ⟨a,b,r⟩) ((Vec.mk.injEq ..).mpr ⟨e,g,s⟩)

theorem edit_iff {o : Bool} {x : Vec} :
    x ∈ edits q o ↔ ∃ a ∈ transfers, padAt q a (a.deltaLow o) = x := by
  constructor
  · intro h
    obtain ⟨_,hc,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    exact ⟨a,ha,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨_,ha,rfl⟩),rfl⟩

private theorem cut_data : ∀ a ∈ transfers,
    a.v ∈ V ∧ a.n ∈ normals ∧ Small (a.deltaLow false) ∧
    ∀ b ∈ transfers, Transfer.code false a = Transfer.code false b → a = b := by decide +kernel

private theorem cut_unique (large : 11 ≤ q) {a b : Transfer} (ha : a ∈ transfers)
    (hb : b ∈ transfers) (eq : cut q a = cut q b) : a = b :=
  (cut_data _ ha).2.2.2 _ hb
    (port_unique large (cut_data _ ha).2.2.1 (cut_data _ hb).2.2.1 eq)

def Safe (a : Transfer) (x : Vec) : Prop :=
  Pad a.n x ∧ ∀ b ∈ transfers, Transfer.code false b ≠ (mid a,x)

instance (a x) : Decidable (Safe a x) := by unfold Safe; infer_instance

private theorem safe_mem [NeZero q] (large : 11 ≤ q) (odd : (q:ℤ) = 2*radius q+1)
    {a : Transfer} (ha : a ∈ transfers) {x : Vec} (s : Safe a x) :
    padAt q a x ∈ bare q ∧ padAt q a x ∉ edits q false := by
  obtain ⟨hv,hn,_⟩ := cut_data _ ha
  refine ⟨pad_mem large odd hv hn s.1,?_⟩
  intro h
  obtain ⟨b,hb,eq⟩ := edit_iff.mp h
  exact s.2 _ hb (port_unique large (cut_data _ hb).2.2.1 s.1.1 eq)

def Miss (c x v : ℤ) : Prop :=
  v+2 ≤ c ∨ c+2 ≤ v ∨ (v+1 = c ∧ 0 ≤ x) ∨ (v-1 = c ∧ x < 0)

instance (c x v) : Decidable (Miss c x v) := by unfold Miss; infer_instance

def Beyond (a : Transfer) (x : Vec) : Prop :=
  Small x ∧ ∀ v ∈ V, Miss (mid a).x x.x v.x ∨ Miss (mid a).y x.y v.y ∨ Miss (mid a).z x.z v.z

instance (a x) : Decidable (Beyond a x) := by unfold Beyond; infer_instance

private theorem missed (large : 11 ≤ q) (odd : (q:ℤ) = 2*radius q+1)
    {v k b u c x : ℤ} (hk : 0 ≤ k ∧ k < q) (hb : 0 ≤ b ∧ b < 6)
    (hu : 0 ≤ u ∧ u < q) (hx : -4 ≤ x ∧ x ≤ 3) (m : Miss c x v) :
    lower q v k b u ≠ halfPitch q*c + x := by
  have p : (0:ℤ) ≤ q := by omega
  have r := margin large
  have lo : 0 ≤ (q:ℤ)*(6*k+b) := mul_nonneg p (by omega)
  have hi := mul_le_mul_of_nonneg_left (show 6*k+b ≤ 6*(q:ℤ)-1 by omega) p
  have box : halfPitch q*v - halfPitch q ≤ lower q v k b u ∧
      lower q v k b u < halfPitch q*v + halfPitch q := by
    rw [low_eq odd]
    unfold halfPitch
    constructor <;> linarith
  have pos : 0 ≤ halfPitch q := by omega
  intro e
  rcases m with h|h|⟨h,t⟩|⟨h,t⟩
  · linarith [mul_le_mul_of_nonneg_left h pos]
  · linarith [mul_le_mul_of_nonneg_left h pos]
  · rw [← h] at e
    linarith
  · rw [← h] at e
    linarith

theorem beyond_not_mem [NeZero q] (large : 11 ≤ q) (odd : (q:ℤ) = 2*radius q+1)
    {a : Transfer} {x : Vec} (h : Beyond a x) : padAt q a x ∉ bare q := by
  intro e
  obtain ⟨⟨v,k,b,u⟩,hv,eq⟩ := Finset.mem_image.mp e
  have hk := inside_unpack k
  have hb := block_digits b.property
  have hu := inside_unpack u
  rcases h.2 _ (List.mem_toFinset.mp (Finset.mem_product.mp hv).1) with ax | ay | az
  · exact missed large odd hk.1 hb.1 hu.1 h.1.1 ax (congrArg Vec.x eq)
  · exact missed large odd hk.2.1 hb.2.1 hu.2.1 h.1.2.1 ay (congrArg Vec.y eq)
  · exact missed large odd hk.2.2 hb.2.2 hu.2.2 h.1.2.2 az (congrArg Vec.z eq)


-- Move every removed cube one transverse step to a surviving cube.
-- A neighbor normally needs a two-step detour. The opposite transverse
-- direction uses four steps via the other transverse axis.
private def tangent (n : Vec) : Vec := if n.x = 0 then ⟨1,0,0⟩ else ⟨0,1,0⟩
private def other (n : Vec) : Vec := if n.z = 0 then ⟨0,0,1⟩ else ⟨0,1,0⟩
private def anchor (a : Transfer) := add (a.deltaLow false) (tangent a.n)

private def via (a : Transfer) (d : Vec) : List Vec :=
  let w := other a.n
  let x := a.deltaLow false
  if d = sub zero (tangent a.n) then
    [add (anchor a) w,add x w,add (add x d) w]
  else [add (anchor a) d]

private def pathOK (a : Transfer) (y : Vec) : Vec → List Vec → Bool
  | x,[] => decide (sub y x ∈ normals)
  | x,z::l => decide (Safe a z ∧ sub z x ∈ normals) && pathOK a y z l

set_option maxHeartbeats 12000000 in
private theorem detours : ∀ a ∈ transfers, Safe a (anchor a) ∧ ∀ d ∈ normals,
    let y := add (a.deltaLow false) d
    Beyond a y ∨
    (∃ b ∈ transfers, Transfer.code false b = (mid a,y) ∧ sub (anchor b) (anchor a) ∈ normals) ∨
    (Safe a y ∧ pathOK a y (anchor a) (via a d)) := by decide +kernel

theorem intact [NeZero q] {x : Vec} (h : x ∈ bare q) (u : x ∉ edits q false) :
    x ∈ chair q :=
  Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,u⟩)

theorem safe_chair [NeZero q] (large : 11 ≤ q) (odd : (q:ℤ) = 2*radius q+1)
    {a : Transfer} (ha : a ∈ transfers) {x : Vec} (s : Safe a x) :
    padAt q a x ∈ chair q := by
  obtain ⟨h,u⟩ := safe_mem large odd ha s
  exact intact h u

private theorem follow [NeZero q] {f : Vec → Prop} (h : Consistent (· ∈ chair q) f)
    (large : 11 ≤ q) (odd : (q:ℤ) = 2*radius q+1)
    {a : Transfer} (ha : a ∈ transfers) {y : Vec} (hy : Safe a y)
    {x : Vec} (hx : Safe a x) (l : List Vec) (ok : pathOK a y x l) :
    f (padAt q a y) = f (padAt q a x) := by
  have step {r s : Vec} (hr : Safe a r) (hs : Safe a s) (e : sub s r ∈ normals) :
      f (padAt q a s) = f (padAt q a r) := by
    apply h _ (safe_chair large odd ha hr) _ (safe_chair large odd ha hs)
    rwa [padAt,padAt,at_step]
  induction l generalizing x with
  | nil => exact step hx hy (of_decide_eq_true ok)
  | cons z l ih =>
    obtain ⟨e,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hz,n⟩ := of_decide_eq_true e
    exact (ih hz tail).trans (step hx hz n)


open Classical in
private noncomputable def extend (q : ℕ) (f : Vec → Prop) (x : Vec) : Prop :=
  if h : ∃ a ∈ transfers, cut q a = x then f (padAt q h.choose (anchor h.choose))
  else f x

private theorem unchanged {x : Vec} (h : x ∉ edits q false) (f : Vec → Prop) :
    extend q f x = f x := by
  have n : ¬∃ a ∈ transfers, cut q a = x := fun e => h (edit_iff.mpr e)
  exact dif_neg n

private theorem extended_cut (large : 11 ≤ q) (f : Vec → Prop)
    {a : Transfer} (ha : a ∈ transfers) :
    extend q f (cut q a) = f (padAt q a (anchor a)) := by
  have ex : ∃ b ∈ transfers, cut q b = cut q a := ⟨a,ha,rfl⟩
  have e := cut_unique large ex.choose_spec.1 ha ex.choose_spec.2
  rw [extend,dif_pos ex,e]

private theorem across_cut [NeZero q] {f : Vec → Prop} (h : Consistent (· ∈ chair q) f)
    (large : 11 ≤ q) (odd : (q:ℤ) = 2*radius q+1)
    {x y : Vec} (hx : x ∈ edits q false) (hy : y ∈ bare q) (d : sub y x ∈ normals) :
    extend q f y = extend q f x := by
  obtain ⟨a,ha,rfl⟩ := edit_iff.mp hx
  let z := sub y (cut q a)
  let u := add (a.deltaLow false) z
  have e : padAt q a u = y := by
    have t (r w b : Vec) : add r (add w (sub b (add r w))) = b := by
      cases b
      simp only [add,sub,Vec.mk.injEq]
      omega
    exact t (scale (halfPitch q) (mid a)) (a.deltaLow false) y
  change extend q f y = extend q f (cut q a)
  rw [extended_cut large f ha,← e]
  obtain ⟨sa,paths⟩ := detours _ ha
  rcases paths z d with beyond | ⟨b,hb,code,step⟩ | ⟨su,path⟩
  · exact (beyond_not_mem large odd beyond (e.symm ▸ hy)).elim
  · have c : cut q b = padAt q a u := congrArg (atPort q) code
    rw [← c,extended_cut large f hb]
    apply h _ (safe_chair large odd ha sa) _ (safe_chair large odd hb (detours _ hb).1)
    have me : mid b = mid a := congrArg Prod.fst code
    rwa [padAt,padAt,me,at_step]
  · rw [unchanged (safe_mem large odd ha su).2]
    exact follow h large odd ha su sa _ path

private theorem extend_consistent [NeZero q] {f : Vec → Prop} (h : Consistent (· ∈ chair q) f)
    (large : 11 ≤ q) (odd : (q:ℤ) = 2*radius q+1) :
    Consistent (· ∈ bare q) (extend q f) := by
  intro x hx y hy d
  by_cases ax : x ∈ edits q false
  · exact across_cut h large odd ax hy d
  by_cases ay : y ∈ edits q false
  · exact (across_cut h large odd ay hx (opposite d)).symm
  rw [unchanged ax,unchanged ay]
  exact h _ (intact hx ax) _ (intact hy ay) d


-- A peg reaches an uncut pad cube after one or two inward steps.
theorem attached : ∀ a ∈ transfers,
    let u := sub (a.deltaLow true) a.n
    Safe a u ∨ ((∃ b ∈ transfers, Transfer.code true b = (mid a,u)) ∧ Safe a (sub u a.n)) := by
  decide +kernel

private theorem all_equal [NeZero q] {f : Vec → Prop} (h : Consistent (· ∈ chair q) f)
    (large : 11 ≤ q) (odd : (q:ℤ) = 2*radius q+1) {x : Vec} (hx : x ∈ chair q) :
    f x = extend q f (rootPoint q first) := by
  have onBare {y : Vec} (hy : y ∈ bare q) (n : y ∉ edits q false) :
      f y = extend q f (rootPoint q first) :=
    (unchanged n f).symm.trans (bare_label (extend_consistent h large odd) large odd hy)
  rcases Finset.mem_union.mp hx with hy|hy
  · exact onBare (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2
  obtain ⟨a,ha,rfl⟩ := edit_iff.mp hy
  have step {z : Vec} (hz : padAt q a z ∈ chair q) (hu : padAt q a (sub z a.n) ∈ chair q) :
      f (padAt q a z) = f (padAt q a (sub z a.n)) := by
    apply h _ hu _ hz
    rw [padAt,padAt,at_step,show sub z (sub z a.n) = a.n by simp [sub]]
    exact (cut_data _ ha).2.1
  have base {z : Vec} (hz : padAt q a z ∈ chair q) (s : Safe a (sub z a.n)) :
      f (padAt q a z) = extend q f (rootPoint q first) := by
    obtain ⟨hb,hn⟩ := safe_mem large odd ha s
    exact (step hz (intact hb hn)).trans (onBare hb hn)
  rcases attached _ ha with s | ⟨⟨b,hb,eq⟩,s⟩
  · exact base hx s
  · have midMem : padAt q a (sub (a.deltaLow true) a.n) ∈ chair q :=
      Finset.mem_union_right _ (edit_iff.mpr ⟨b,hb,congrArg (atPort q) eq⟩)
    exact (step hx midMem).trans (base midMem s)

end Connectivity

open Connectivity

/-- Before the exchanges, any two cubes in the seven nodes are joined by
whole faces. This also supplies paths between adjacent periods of U. -/
theorem bare_face_path {q : ℕ} [NeZero q] (large : 11 ≤ q)
    (odd : (q:ℤ) = 2*radius q+1) {x y : Vec} (hx : x ∈ bare q) (hy : y ∈ bare q) :
    FacePath (bare q) x y := by
  have e : FacePath (bare q) x y = FacePath (bare q) x x :=
    (bare_label trace large odd hy).trans (bare_label trace large odd hx).symm
  rw [e]
  exact .here hx

/-- The actual edited set of lower corners is nonempty and connected by
whole unit faces, uniformly over all admissible moduli. -/
theorem chair_connected {q : ℕ} [NeZero q] (hq : 1 < q) (cop : q.Coprime 210) :
    FaceConnected (chair q) := by
  have large := Offsets.projection_lower_bound hq (Offsets.direction_projects cop)
  have odd : (q:ℤ) = 2*radius q+1 := by
    obtain ⟨a,ha⟩ := Offsets.admissible_odd (q := q) (by simpa using cop)
    unfold radius
    omega
  constructor
  · apply Finset.card_pos.mp
    rw [chair_count hq cop]
    positivity
  · intro x hx y hy
    have e : FacePath (chair q) x y = FacePath (chair q) x x :=
      (all_equal trace large odd hy).trans (all_equal trace large odd hx).symm
    rw [e]
    exact .here hx

end Chair.Network
