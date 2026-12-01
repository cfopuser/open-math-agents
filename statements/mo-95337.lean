import Mathlib.RepresentationTheory.Induced
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Basic

/-!
# Inducing subgroups of a finite monomial group

Source: https://mathoverflow.net/questions/95337/subgroups-of-m-groups
Credit: @cfopuser

Tobias Kildetoft asks whether each irreducible complex character of a finite
M-group can be induced from a linear character of a subgroup that is itself an
M-group. We work with representations up to equivalence. Over the complex
numbers this is equivalent to equality of characters for finite groups.
-/

namespace OMA.S_mo_95337

/-- The subgroup affords a one-dimensional representation inducing to `ρ`. -/
def InducesLinear {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (H : Subgroup G) (ρ : Representation ℂ G V) : Prop :=
  ∃ σ : Representation ℂ H ℂ,
    Nonempty (Representation.Equiv ρ (Representation.ind H.subtype σ))

/-- Every irreducible complex representation is monomial. Every finite-dimensional
complex vector space admits coordinates on some `Fin n`. -/
def IsMGroup (G : Type*) [Group G] : Prop :=
  ∀ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)), ρ.IsIrreducible →
    ∃ H : Subgroup G, InducesLinear H ρ

theorem main : ∀ (G : Type*) [Group G] [Finite G], IsMGroup G →
    ∀ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)), ρ.IsIrreducible →
      ∃ H : Subgroup G, IsMGroup H ∧ InducesLinear H ρ := by
  sorry

end OMA.S_mo_95337
