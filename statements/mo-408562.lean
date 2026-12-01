import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.Path
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Separating components in good and 1-planar drawings

Source: https://mathoverflow.net/questions/408562
Credit: @cfopuser

The two questions concern a new drawing of a finite simple graph in the plane.
An edge of a component of the vertex-deleted graph has both ends outside the
separator. We use the usual topological graph drawing conventions: vertices
are distinct, edge interiors avoid vertices, and interior meetings are proper
crossings of two edges.
-/

namespace OMA.S_mo_408562

abbrev Plane := ℝ × ℝ

/-- Edge traces are indexed by unordered vertex pairs. Only graph edges are used. -/
structure Drawing {V : Type*} (G : SimpleGraph V) where
  point : V → Plane
  point_injective : Function.Injective point
  trace : Sym2 V → Set Plane
  arc : ∀ u v, G.Adj u v →
    ∃ γ : Path (point u) (point v), Function.Injective γ ∧ Set.range γ = trace s(u, v)
  vertex_on_edge : ∀ e ∈ G.edgeSet, ∀ v, point v ∈ trace e ↔ v ∈ e

variable {V : Type*} {G : SimpleGraph V}

def edgeInterior (D : Drawing G) (e : Sym2 V) : Set Plane :=
  D.trace e \ Set.range D.point

/-- In local plane coordinates, a crossing looks like two coordinate axes. -/
def CrossesAt (A B : Set Plane) (x : Plane) : Prop :=
  ∃ h : OpenPartialHomeomorph Plane Plane, x ∈ h.source ∧ h x = (0, 0) ∧
    ∀ y ∈ h.source, (y ∈ A ↔ (h y).2 = 0) ∧ (y ∈ B ↔ (h y).1 = 0)

/-- Distinct edges meet in their interiors at most once. Each such meeting is
a proper crossing of independent edges and involves exactly those two edges. -/
def Good (D : Drawing G) : Prop :=
  ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f →
    (edgeInterior D e ∩ edgeInterior D f).Subsingleton ∧
    ∀ x ∈ edgeInterior D e ∩ edgeInterior D f,
      (∀ v ∈ e, v ∉ f) ∧ CrossesAt (D.trace e) (D.trace f) x ∧
      ∀ g ∈ G.edgeSet, x ∈ edgeInterior D g → g = e ∨ g = f

/-- Every edge contains at most one crossing point in total. -/
def AtMostOneCrossing (D : Drawing G) : Prop :=
  ∀ e ∈ G.edgeSet, Set.Subsingleton {x | x ∈ edgeInterior D e ∧
    ∃ f ∈ G.edgeSet, f ≠ e ∧ x ∈ edgeInterior D f}

/-- Deleting the separator leaves vertices in different components. -/
def Separates (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ u v : {w : V // w ∉ S}, ¬ (G.induce {w : V | w ∉ S}).Reachable u v

/-- Edges belonging to distinct components after deleting the separator do not cross. -/
def ComponentsDrawnApart (D : Drawing G) (S : Finset V) : Prop :=
  ∀ a b c d : {w : V // w ∉ S}, G.Adj a.val b.val → G.Adj c.val d.val →
    ¬ (G.induce {w : V | w ∉ S}).Reachable a c →
    Disjoint (edgeInterior D s(a.val, b.val)) (edgeInterior D s(c.val, d.val))

/-- The unrestricted redrawing question and its 1-planar counterpart. -/
theorem main :
    ∀ (V : Type) [Finite V] (G : SimpleGraph V) (S : Finset V),
      S.card ≤ 2 → Separates G S →
      (∃ D : Drawing G, Good D ∧ ComponentsDrawnApart D S) ∧
      ((∃ D : Drawing G, Good D ∧ AtMostOneCrossing D) →
        ∃ D : Drawing G, Good D ∧ AtMostOneCrossing D ∧ ComponentsDrawnApart D S) := by
  sorry

end OMA.S_mo_408562
