import Mathlib

/-!
# Bonnesen's inequality for nonsimple curves

Source: https://mathoverflow.net/questions/100941/bonnesens-inequality-for-non-simple-curves
Credit: @cfopuser

For a nonsimple trace, the enclosed region here is the union of the bounded
connected components of its complement. Each such region contributes its
area once. The first question uses the length traveled by a closed path.
The second uses the one-dimensional Hausdorff measure of a connected set.
A path may traverse part of its trace more than once.
-/

namespace OMA.S_mo_100941

open MeasureTheory Set
open scoped NNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def enclosed (K : Set Plane) : Set Plane :=
  {x | x ∉ K ∧ Bornology.IsBounded (connectedComponentIn Kᶜ x)}

noncomputable def inradius (U : Set Plane) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∃ c : Plane, Metric.ball c r ⊆ U}

noncomputable def circumradius (U : Set Plane) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ c : Plane, U ⊆ Metric.closedBall c r}

def bonnesen (K : Set Plane) (length : ℝ) : Prop :=
  let U := enclosed K
  Real.pi ^ 2 * (circumradius U - inradius U) ^ 2 ≤
    length ^ 2 - 4 * Real.pi * (volume U).toReal

def curveAssertion : Prop :=
  ∀ (z : Plane) (γ : Path z z), BoundedVariationOn γ univ →
    bonnesen (range γ) (eVariationOn γ univ).toReal

/-- Finite geometric length and a countable Lipschitz covering up to a
set of one-dimensional Hausdorff measure zero. -/
def rectifiable (K : Set Plane) : Prop :=
  Measure.hausdorffMeasure 1 K < ⊤ ∧
    ∃ f : ℕ → ℝ → Plane, (∀ j, ∃ C : ℝ≥0, LipschitzWith C (f j)) ∧
      Measure.hausdorffMeasure 1 (K \ ⋃ j, range (f j)) = 0

def setAssertion : Prop :=
  ∀ K : Set Plane, IsConnected K → rectifiable K →
    bonnesen K (Measure.hausdorffMeasure 1 K).toReal

/-- The two proposed extensions, for closed curves and for connected sets. -/
theorem main : curveAssertion ∧ setAssertion := by
  sorry

end OMA.S_mo_100941
