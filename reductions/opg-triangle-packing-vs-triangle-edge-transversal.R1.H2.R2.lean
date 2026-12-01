import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R1

-- Credit: @cfopuser
namespace OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R2

/-- The union of the edges of a maximal packing meets every triangle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ s ∈ T, t ≠ s → (t ∩ s).card ≤ 1) → T.card ≤ k) →
    ∃ F : Finset (Sym2 V), F.card ≤ 3 * k ∧
      (G.deleteEdges (F : Set (Sym2 V))).CliqueFree 3

/-- For each edge of F, keep up to b+1 triangles containing it. Distinct
triangles on that edge have disjoint pairs of remaining edges. Thus any
cover of size at most b either takes the common edge or meets every triangle
on it among those retained. Each retained triangle adds at most two edges
besides its edge in F. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (F : Finset (Sym2 V)) (b : ℕ),
    (G.deleteEdges (F : Set (Sym2 V))).CliqueFree 3 →
    ∃ (H : SimpleGraph V) (E : Finset (Sym2 V)),
      H ≤ G ∧ H.edgeSet ⊆ (E : Set (Sym2 V)) ∧ E.card ≤ F.card * (2 * b + 3) ∧
      ∀ S : Finset (Sym2 V), S.card ≤ b →
        (H.deleteEdges (S : Set (Sym2 V))).CliqueFree 3 →
        (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

/-- For each packing bound k, only a bounded number of edges remain. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    2 ≤ k →
    (∃ E : Finset (Sym2 V), G.edgeSet ⊆ (E : Set (Sym2 V)) ∧
      E.card ≤ 3 * k * (4 * k + 3)) →
    (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ s ∈ T, t ≠ s → (t ∩ s).card ≤ 1) → T.card ≤ k) →
    ∃ S : Finset (Sym2 V), S.card ≤ 2 * k ∧
      (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

theorem main : H1 → H2 → H3 →
    OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1.H2 := by
  intro hmaximal hretain hbounded V _ _ G k hk hpack
  obtain ⟨F, hF, hcover⟩ := hmaximal V G k hpack
  obtain ⟨H, E, hHG, hE, hsize, hlift⟩ := hretain V G F (2 * k) hcover
  have hsmall : E.card ≤ 3 * k * (4 * k + 3) := calc
    E.card ≤ F.card * (2 * (2 * k) + 3) := hsize
    _ ≤ (3 * k) * (2 * (2 * k) + 3) := Nat.mul_le_mul_right _ hF
    _ = 3 * k * (4 * k + 3) := by ring
  obtain ⟨S, hS, hfree⟩ := hbounded V H k hk ⟨E, hE, hsmall⟩
    (fun T htri hdisjoint => hpack T
      (fun t ht => SimpleGraph.IsNClique.mono hHG (htri t ht)) hdisjoint)
  exact ⟨S, hS, hlift S hS hfree⟩

end OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R2
