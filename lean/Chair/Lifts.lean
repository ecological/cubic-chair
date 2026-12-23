import Chair.Contacts

/-!
# Global frame choices on a connected contact graph (Appendix B)

Vertices index chairs and an edge stores the pose of the second chair in
the proper frame of the first. The two choices per vertex are the identity
and the switch J. The graph can be infinite. The geometric identification
of all such lifts, connectivity of the graph of an actual tiling, and
recovery of the permitted list of contacts remain separate obligations.
-/

namespace Chair.Lifts
open Chair.Dissection Chair.Contacts

variable {Vertex : Type u} (edge : Vertex → Vertex → Pose → Prop)

inductive Walk (a : Vertex) : Vertex → Prop where
  | start : Walk a a
  | step {b c : Vertex} {p : Pose} : Walk a b → edge b c p → Walk a c

def Legal (choice : Vertex → Bool) : Prop :=
  ∀ a b p, edge a b p → lifts p (choice a) (choice b) = true

theorem no_exception {a b : Vertex} {p : Pose} (hab : edge a b p)
    (he : p ∈ exceptional) (choice : Vertex → Bool) : ¬ Legal edge choice := by
  intro h
  have bad := (exception_check p he).2.2 (choice a) (choice b)
  rw [h a b p hab] at bad
  contradiction

theorem exactly_two (rootVertex : Vertex) (connected : ∀ v, Walk edge rootVertex v)
    (contacts : ∀ a b p, edge a b p → p ∈ ordinary) :
    (∀ choice : Vertex → Bool, Legal edge choice ↔
      choice = (fun _ => false) ∨ choice = (fun _ => true)) ∧
    (fun _ : Vertex => false) ≠ (fun _ => true) ∧
    (∀ a b p, edge a b p → arrowMatch p = true) := by
  have localRule (a b : Vertex) (p : Pose) (h : edge a b p) :=
    (ordinary_check.2.2 p (contacts a b p h)).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro choice
    constructor
    · intro h
      have same (v : Vertex) : choice v = choice rootVertex := by
        have path := connected v
        induction path with
        | start => rfl
        | @step b c p _ he ih =>
          exact ((localRule b c p he _ _).mp (h b c p he)).symm.trans ih
      cases e : choice rootVertex with
      | false => exact Or.inl (funext fun v => (same v).trans e)
      | true => exact Or.inr (funext fun v => (same v).trans e)
    · rintro (rfl|rfl) a b p h <;> exact (localRule a b p h _ _).mpr rfl
  · intro h
    have bad : false = true := congrFun h rootVertex
    contradiction
  · intro a b p h
    exact (ordinary_check.2.2 p (contacts a b p h)).2.2.1

end Chair.Lifts
