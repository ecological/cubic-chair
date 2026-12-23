import Std

/-!
# From a cell partition to a left tiling (Corollary 1)

Use pairs (translation, frame) with multiplication
(s,R)(x,B) = (s+Rx,RB). We isolate the two elementary implications
for a general action. Here X denotes the cell lattice, H the frame group.
Instantiating the action, bridging from closed unit cubes in Euclidean
space, and proving asymmetry of every partition are separate tasks.
-/

namespace Chair.GroupCells
variable {X H : Type} (act : X × H → X → X) (comp : H → H → H)
  (L : X → Prop) (T : X × H → Prop)

def mul (g t : X × H) : X × H := (act g t.1, comp g.2 t.2)

def image (t : X × H) (x : X) : Prop := ∃ a, L a ∧ act t a = x

def inTranslate (t y : X × H) : Prop :=
  ∃ f : X × H, L f.1 ∧ mul act comp t f = y

theorem fibre (onto : ∀ r b, ∃ c, comp r c = b) (t y : X × H) :
    inTranslate act comp L t y ↔ image act L t y.1 := by
  constructor
  · rintro ⟨f,h,e⟩
    exact ⟨f.1,h,congrArg Prod.fst e⟩
  · rintro ⟨x,h,e⟩
    obtain ⟨c,hc⟩ := onto t.2 y.2
    exact ⟨(x,c), h, Prod.ext e hc⟩

def UniqueOwner (P : X × H → Prop) : Prop :=
  ∃ t, T t ∧ P t ∧ ∀ u, T u → P u → u = t

theorem partition_iff (idFrame : H) (onto : ∀ r b, ∃ c, comp r c = b) :
    (∀ y, UniqueOwner T (fun t => inTranslate act comp L t y)) ↔
    (∀ x, UniqueOwner T (fun t => image act L t x)) := by
  simp only [fibre act comp L onto]
  exact ⟨fun h x => h (x,idFrame), fun h y => h y.1⟩

/-- Left stabilizers carry the cell images of the family onto themselves. -/
theorem stabilizer_action
    (action : ∀ g t a, act (mul act comp g t) a = act g (act t a))
    (g : X × H)
    (stable : ∀ u, T u ↔ ∃ t, T t ∧ mul act comp g t = u) :
    (∀ t, T t → T (mul act comp g t)) ∧
    (∀ u, T u → ∃ t, T t ∧ ∀ x, image act L u x ↔
      ∃ y, image act L t y ∧ act g y = x) := by
  constructor
  · exact fun t ht => (stable _).mpr ⟨t,ht,rfl⟩
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := (stable u).mp hu
    refine ⟨t,ht,?_⟩
    intro x
    constructor
    · rintro ⟨a,ha,he⟩
      exact ⟨act t a, ⟨a,ha,rfl⟩, (action g t a).symm.trans he⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,he⟩
      exact ⟨a,ha,(action g t a).trans he⟩

end Chair.GroupCells
