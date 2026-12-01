import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Connected.Clopen

/-!
# Irreducible separators of compact manifolds

Source: https://mathoverflow.net/questions/309780
Credit: @cfopuser
-/

namespace OMA.S_mo_309780

universe u

/-- A closed subset whose complement is disconnected. -/
def IsSeparator {X : Type u} [TopologicalSpace X] (s : Set X) : Prop :=
  IsClosed s ∧ ¬ IsPreconnected sᶜ

/-- A separator that contains no proper closed separator. -/
def IsIrreducibleSeparator {X : Type u} [TopologicalSpace X] (s : Set X) : Prop :=
  IsSeparator s ∧ ∀ t : Set X, t ⊆ s → IsSeparator t → t = s

/-- Both questions for a compact connected topological manifold without boundary. -/
theorem main :
    ∀ (n : ℕ) (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [CompactSpace X] [ConnectedSpace X],
      (∀ s : Set X, IsSeparator s → ∃ t : Set X, t ⊆ s ∧ IsIrreducibleSeparator t) ∧
      (∀ s : Set X, IsIrreducibleSeparator s → Finite (ConnectedComponents ↥s)) := by
  sorry

end OMA.S_mo_309780
