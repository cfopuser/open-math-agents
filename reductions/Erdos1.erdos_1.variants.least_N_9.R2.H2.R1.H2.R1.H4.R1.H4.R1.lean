import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Removing the two largest elements leaves seven entries with four forbidden
positive differences between subset sums. Packing disjoint reflected translates
tightens the lower bound on the total of the seven entries. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H4_R1

open Finset

/-- Packing two translates of a seven-element subset-sum set forces a long range. -/
private theorem width_ge_351 {C D : Finset ℕ} {δ W : ℕ}
    (hunion : D = C ∪ C.image (fun x => x + δ))
    (hcard : D.card = 256)
    (hbound : ∀ x ∈ D, x ≤ W)
    (hreflect : ∀ x ∈ D, W - x ∈ D)
    (hdis : Disjoint D (C.image (fun x => x + 160))) : 351 ≤ W := by
  let L := W - 160
  let lo := D.filter (fun x => x ≤ L)
  let hi := D.filter (fun x => 160 ≤ x)
  let base := C.filter (fun x => x ≤ L)
  have hwidth : 255 ≤ W := by
    have hsub : D ⊆ range (W + 1) := fun x hx =>
      mem_range.mpr (Nat.lt_succ_of_le (hbound x hx))
    have hle := card_le_card hsub
    rw [hcard, card_range] at hle
    omega
  have hL : L + 160 = W := by dsimp [L]; omega
  have hrefImage : lo.image (fun x => W - x) = hi := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := mem_image.mp hx
      obtain ⟨hyD, hyL⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hxy ▸ hreflect y hyD, ?_⟩
      omega
    · intro hx
      obtain ⟨hxD, h160⟩ := mem_filter.mp hx
      have hxW := hbound x hxD
      exact mem_image.mpr ⟨W - x, mem_filter.mpr ⟨hreflect x hxD, by omega⟩, by omega⟩
  have heq : lo.card = hi.card := by
    rw [← hrefImage, card_image_iff.mpr]
    intro x hx y hy hxy
    have hxW := hbound x (mem_filter.mp hx).1
    have hyW := hbound y (mem_filter.mp hy).1
    dsimp only at hxy
    omega
  have hlow : lo.card ≤ base.card + base.card := by
    have hsub : lo ⊆ base ∪ base.image (fun x => x + δ) := by
      intro x hx
      obtain ⟨hxD, hxL⟩ := mem_filter.mp hx
      rw [hunion, mem_union] at hxD
      rcases hxD with hxC | hxS
      · exact mem_union_left _ (mem_filter.mpr ⟨hxC, hxL⟩)
      · obtain ⟨y, hyC, rfl⟩ := mem_image.mp hxS
        exact mem_union_right _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨hyC, by omega⟩, rfl⟩)
    exact (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hcap : hi.card + base.card ≤ L + 1 := by
    let shifted := base.image (fun x => x + 160)
    have hshift : shifted.card = base.card := by
      refine card_image_iff.mpr ?_
      intro x _ y _ hxy
      dsimp only at hxy
      omega
    have hdis' : Disjoint hi shifted := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      change x ∈ base.image (fun z => z + 160) at hy
      obtain ⟨z, hz, hzx⟩ := mem_image.mp hy
      exact disjoint_left.mp hdis (mem_filter.mp hx).1
        (mem_image.mpr ⟨z, (mem_filter.mp hz).1, hzx⟩)
    have hsub : hi ∪ shifted ⊆ Icc 160 W := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨hxD, hx160⟩ := mem_filter.mp hx
        exact mem_Icc.mpr ⟨hx160, hbound x hxD⟩
      · change x ∈ base.image (fun z => z + 160) at hx
        obtain ⟨z, hz, hzx⟩ := mem_image.mp hx
        have hzL := (mem_filter.mp hz).2
        exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdis', hshift, Nat.card_Icc] at hc
    omega
  have hthree : 3 * lo.card ≤ 2 * (L + 1) := by omega
  have hW : 320 ≤ W := by
    by_cases hlarge : 320 ≤ W
    · exact hlarge
    have hLsmall : L ≤ 159 := by omega
    exfalso
    let mid := D.filter (fun x => L < x ∧ x < 160)
    have hmc : mid.card ≤ 159 - L := by
      have hsub : mid ⊆ Icc (L + 1) 159 := by
        intro x hx
        have h := (mem_filter.mp hx).2
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      have hc := card_le_card hsub
      rw [Nat.card_Icc] at hc
      omega
    have hsub : D ⊆ lo ∪ hi ∪ mid := by
      intro x hx
      by_cases hxl : x ≤ L
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, hxl⟩))
      by_cases hxh : 160 ≤ x
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx, hxh⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hx, by omega, by omega⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hcc : (lo ∪ hi).card ≤ lo.card + hi.card := card_union_le _ _
    rw [hcard] at hc
    have hml := Nat.sub_add_cancel hLsmall
    omega
  have hsub : D ⊆ lo ∪ hi := by
    intro x hx
    by_cases hxl : x ≤ L
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, hxl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, by omega⟩)
  have hc : D.card ≤ lo.card + hi.card := (card_le_card hsub).trans (card_union_le _ _)
  rw [hcard] at hc
  omega

/-- The width bound directly from the three forbidden differences and reflection. -/
private theorem width_ge_351_of_gaps {C : Finset ℕ} {δ y T : ℕ} (hyδ : y + δ = 160)
    (hcard : C.card = 128) (hbound : ∀ x ∈ C, x ≤ T)
    (hreflect : ∀ x ∈ C, T - x ∈ C)
    (hgap : ∀ x ∈ C, ∀ z ∈ C, x + δ ≠ z ∧ x + y ≠ z ∧ x + 160 ≠ z) :
    351 ≤ T + δ := by
  let D := C ∪ C.image (fun x => x + δ)
  have hdis : Disjoint C (C.image (fun x => x + δ)) := by
    refine disjoint_left.mpr ?_
    intro z hz hs
    obtain ⟨x, hx, heq⟩ := mem_image.mp hs
    exact (hgap x hx z hz).1 heq
  have hshift : (C.image (fun x => x + δ)).card = C.card := by
    refine card_image_iff.mpr ?_
    intro x _ z _ heq
    dsimp only at heq
    omega
  refine width_ge_351 (D := D) rfl ?_ ?_ ?_ ?_
  · change (C ∪ C.image (fun x => x + δ)).card = 256
    rw [card_union_of_disjoint hdis, hshift, hcard]
  · intro z hz
    rcases mem_union.mp hz with hz | hz
    · exact (hbound z hz).trans (Nat.le_add_right T δ)
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact Nat.add_le_add_right (hbound x hx) _
  · intro z hz
    rcases mem_union.mp hz with hz | hz
    · have hzT := hbound z hz
      exact mem_union_right _ (mem_image.mpr ⟨T - z, hreflect z hz, by omega⟩)
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      have heq : T + δ - (x + δ) = T - x := by omega
      exact mem_union_left _ (heq ▸ hreflect x hx)
  · refine disjoint_left.mpr ?_
    intro w hw h160
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h160
    rcases mem_union.mp hw with hw | hw
    · exact (hgap x hx (x + 160) hw).2.2 rfl
    · obtain ⟨z, hz, heq⟩ := mem_image.mp hw
      exact (hgap x hx z hz).2.1 (by omega)

/-- Two outer translates and the reflected central translate force width at least 383. -/
private theorem width_ge_383 {C D : Finset ℕ} {δ W : ℕ}
    (hW : 320 ≤ W)
    (hunion : D = C ∪ C.image (fun x => x + δ))
    (hcard : D.card = 256)
    (hbound : ∀ x ∈ D, x ≤ W)
    (hreflect : ∀ x ∈ D, W - x ∈ D)
    (hdis : Disjoint D (C.image (fun x => x + 160)))
    (hmidD : Disjoint D ((C.filter (fun x => x ≤ W - 320)).image (fun x => W - 160 - x)))
    (hmidC : Disjoint (C.image (fun x => x + 160))
      ((C.filter (fun x => x ≤ W - 320)).image (fun x => W - 160 - x))) : 383 ≤ W := by
  classical
  let L := W - 160
  let lo := D.filter (fun x => x ≤ L)
  let hi := D.filter (fun x => 160 ≤ x)
  let mid := lo ∩ hi
  let base := C.filter (fun x => x ≤ L)
  let small := C.filter (fun x => x ≤ W - 320)
  let center := small.image (fun x => x + 160)
  let reflected := small.image (fun x => L - x)
  let outer := (base \ small).image (fun x => x + 160)
  have hstat : lo.card = hi.card := by
    have hIm : lo.image (fun x => W - x) = hi := by
      ext x
      constructor
      · intro hx
        obtain ⟨v, hv, hvx⟩ := mem_image.mp hx
        obtain ⟨hvD, hvL⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨hvx ▸ hreflect v hvD, by dsimp [L] at hvL; omega⟩
      · intro hx
        obtain ⟨hxD, hx160⟩ := mem_filter.mp hx
        exact mem_image.mpr ⟨W - x, mem_filter.mpr ⟨hreflect x hxD, by dsimp [L]; omega⟩,
          by have := hbound x hxD; omega⟩
    rw [← hIm, card_image_iff.mpr]
    intro x hx y hy heq
    have hxW := hbound x (mem_filter.mp hx).1
    have hyW := hbound y (mem_filter.mp hy).1
    dsimp only at heq
    omega
  have hCover : lo ∪ hi = D := by
    ext x
    simp only [lo, hi, mem_filter, mem_union]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hx
      by_cases h : x ≤ L
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, by dsimp [L] at h; omega⟩
  have hDCard : 256 + mid.card = lo.card + hi.card := by
    simpa only [hCover, hcard, mid] using card_union_add_card_inter lo hi
  have hlocap : lo.card ≤ base.card + base.card := by
    have hIncl : lo ⊆ base ∪ base.image (fun x => x + δ) := by
      intro v hv
      obtain ⟨hvD, hvL⟩ := mem_filter.mp hv
      rw [hunion, mem_union] at hvD
      rcases hvD with hC | hShift
      · exact mem_union_left _ (mem_filter.mpr ⟨hC, hvL⟩)
      · obtain ⟨w, hw, rfl⟩ := mem_image.mp hShift
        exact mem_union_right _ (mem_image.mpr ⟨w, mem_filter.mpr ⟨hw, by omega⟩, rfl⟩)
    exact (card_le_card hIncl).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hOuterD : (hi \ mid).card + mid.card = hi.card :=
    card_sdiff_add_card_eq_card (show mid ⊆ hi from fun _ h => (mem_inter.mp h).2)
  have hSmall : small ⊆ base := by
    intro x hx
    obtain ⟨hxC, hxW⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxC, by dsimp [L]; omega⟩
  have hOuterC : outer.card + small.card = base.card := by
    have hImg : outer.card = (base \ small).card := by
      apply card_image_iff.mpr
      intro x _ y _ h
      dsimp only at h
      omega
    rw [hImg]
    exact card_sdiff_add_card_eq_card hSmall
  have hOuter : (hi \ mid).card + outer.card ≤ 160 := by
    have dh : Disjoint (hi \ mid) outer := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
      exact disjoint_left.mp hdis (mem_filter.mp (mem_sdiff.mp hx).1).1
        (mem_image.mpr ⟨v, (mem_filter.mp (mem_sdiff.mp hv).1).1, rfl⟩)
    have hIncl : (hi \ mid) ∪ outer ⊆ Icc (L + 1) W := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨hhi, hn⟩ := mem_sdiff.mp hx
        have hxD := (mem_filter.mp hhi).1
        have hnL : ¬ x ≤ L := fun h => hn (mem_inter.mpr ⟨mem_filter.mpr ⟨hxD, h⟩, hhi⟩)
        exact mem_Icc.mpr ⟨by omega, hbound x hxD⟩
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
        obtain ⟨hvBase, hnSmall⟩ := mem_sdiff.mp hv
        obtain ⟨hvC, hvL⟩ := mem_filter.mp hvBase
        have hn : ¬ v ≤ W - 320 := fun h => hnSmall (mem_filter.mpr ⟨hvC, h⟩)
        dsimp [L] at hvL ⊢
        exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hCap := card_le_card hIncl
    rw [card_union_of_disjoint dh, Nat.card_Icc] at hCap
    dsimp [L] at hCap
    omega
  have hMid : mid.card + 2 * small.card ≤ W - 319 := by
    have hdis1 : Disjoint mid center := by
      apply disjoint_left.mpr
      intro x hx hC
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hC
      exact disjoint_left.mp hdis (mem_filter.mp (mem_inter.mp hx).1).1
        (mem_image.mpr ⟨v, (mem_filter.mp hv).1, rfl⟩)
    have hdis2 : Disjoint (mid ∪ center) reflected := by
      apply disjoint_left.mpr
      intro x hx hr
      rcases mem_union.mp hx with hx | hx
      · exact disjoint_left.mp hmidD (mem_filter.mp (mem_inter.mp hx).1).1 hr
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
        exact disjoint_left.mp hmidC (mem_image.mpr ⟨v, (mem_filter.mp hv).1, rfl⟩) hr
    have hcen : center.card = small.card := by
      apply card_image_iff.mpr
      intro x _ y _ h
      dsimp only at h
      omega
    have hRefl : reflected.card = small.card := by
      apply card_image_iff.mpr
      intro x hx y hy h
      have hxL := (mem_filter.mp hx).2
      have hyL := (mem_filter.mp hy).2
      dsimp [L] at h
      omega
    have hIncl : mid ∪ center ∪ reflected ⊆ Icc 160 L := by
      intro x hx
      rcases mem_union.mp hx with hInner | hR
      · rcases mem_union.mp hInner with hM | hC
        · exact mem_Icc.mpr ⟨(mem_filter.mp (mem_inter.mp hM).2).2,
            (mem_filter.mp (mem_inter.mp hM).1).2⟩
        · obtain ⟨v, hv, rfl⟩ := mem_image.mp hC
          have h := (mem_filter.mp hv).2
          dsimp [L]
          exact mem_Icc.mpr ⟨by omega, by omega⟩
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hR
        have h := (mem_filter.mp hv).2
        dsimp [L]
        exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hCap := card_le_card hIncl
    rw [card_union_of_disjoint hdis2, card_union_of_disjoint hdis1, hcen, hRefl, Nat.card_Icc] at hCap
    dsimp [L] at hCap
    omega
  omega

/-- A forbidden gap between the two outer translates supplies the reflected central pack. -/
private theorem width_ge_383_of_gaps {C : Finset ℕ} {δ y T : ℕ} (hyδ : y + δ = 160)
    (hcard : C.card = 128) (hbound : ∀ x ∈ C, x ≤ T)
    (hreflect : ∀ x ∈ C, T - x ∈ C)
    (hgap : ∀ x ∈ C, ∀ z ∈ C,
      x + δ ≠ z ∧ x + y ≠ z ∧ x + 160 ≠ z ∧ x + (160 + y) ≠ z) :
    383 ≤ T + δ := by
  let D := C ∪ C.image (fun x => x + δ)
  have hW351 := width_ge_351_of_gaps hyδ hcard hbound hreflect (fun x hx z hz =>
    ⟨(hgap x hx z hz).1, (hgap x hx z hz).2.1, (hgap x hx z hz).2.2.1⟩)
  have hdis : Disjoint C (C.image (fun x => x + δ)) := by
    apply disjoint_left.mpr
    intro z hz hS
    obtain ⟨x, hx, heq⟩ := mem_image.mp hS
    exact (hgap x hx z hz).1 heq
  have hImg : (C.image (fun x => x + δ)).card = C.card := by
    apply card_image_iff.mpr
    intro a _ b _ h
    dsimp only at h
    omega
  refine width_ge_383 (D := D) (by omega) rfl ?_ ?_ ?_ ?_ ?_ ?_
  · change (C ∪ C.image (fun x => x + δ)).card = 256
    rw [card_union_of_disjoint hdis, hImg, hcard]
  · intro z hz
    rcases mem_union.mp hz with hz | hz
    · have := hbound z hz
      omega
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact Nat.add_le_add_right (hbound x hx) _
  · intro z hz
    rcases mem_union.mp hz with hz | hz
    · have hzT := hbound z hz
      exact mem_union_right _ (mem_image.mpr ⟨T - z, hreflect z hz, by omega⟩)
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      have heq : T + δ - (x + δ) = T - x := by omega
      exact mem_union_left _ (heq ▸ hreflect x hx)
  · apply disjoint_left.mpr
    intro w hw hS
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hS
    rcases mem_union.mp hw with hw | hw
    · exact (hgap x hx _ hw).2.2.1 rfl
    · obtain ⟨z, hz, heq⟩ := mem_image.mp hw
      exact (hgap x hx z hz).2.1 (by omega)
  · apply disjoint_left.mpr
    intro w hw hRefl
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hRefl
    obtain ⟨hxC, hxW⟩ := mem_filter.mp hx
    have hxR := hreflect x hxC
    rcases mem_union.mp hw with hC | hShift
    · exact (hgap _ hC _ hxR).2.1 (by omega)
    · obtain ⟨v, hv, heq⟩ := mem_image.mp hShift
      exact (hgap v hv _ hxR).2.2.1 (by omega)
  · apply disjoint_left.mpr
    intro w hS hRefl
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hS
    obtain ⟨x, hx, heq⟩ := mem_image.mp hRefl
    obtain ⟨hxC, hxW⟩ := mem_filter.mp hx
    exact (hgap v hv _ (hreflect x hxC)).2.2.2 (by omega)

/-- The seven lower elements must have enough width after adding the top gap. -/
private theorem width_ge_383_of_subset_gaps {B : Finset ℕ} {δ y : ℕ} (hyδ : y + δ = 160)
    (hB : B.card = 7)
    (hinj : ∀ S ⊆ B, ∀ U ⊆ B, S.sum id = U.sum id → S = U)
    (hgap : ∀ S ⊆ B, ∀ U ⊆ B,
      S.sum id + δ ≠ U.sum id ∧ S.sum id + y ≠ U.sum id ∧ S.sum id + 160 ≠ U.sum id ∧
        S.sum id + (160 + y) ≠ U.sum id) : 383 ≤ B.sum id + δ := by
  let C := B.powerset.image (fun S => S.sum id)
  have hC : C.card = 128 := by
    have hi : C.card = B.powerset.card := by
      refine card_image_of_injOn ?_
      intro S hS U hU heq
      exact hinj S (mem_powerset.mp hS) U (mem_powerset.mp hU) heq
    rw [hi, card_powerset, hB]
    rfl
  refine width_ge_383_of_gaps hyδ hC ?_ ?_ ?_
  · intro x hx
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    have hsum : (B \ S).sum id + S.sum id = B.sum id := sum_sdiff (mem_powerset.mp hS)
    omega
  · intro x hx
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    have hSB := mem_powerset.mp hS
    have hsum : (B \ S).sum id + S.sum id = B.sum id := sum_sdiff hSB
    exact mem_image.mpr ⟨B \ S, mem_powerset.mpr sdiff_subset, by omega⟩
  · intro x hx z hz
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hz
    exact hgap S (mem_powerset.mp hS) U (mem_powerset.mp hU)

private theorem tail_no_gaps {A B : Finset ℕ} {y : ℕ} (hB : B ⊆ A)
    (hY : y ∈ A) (hN : 160 ∈ A) (hy : y < 160) (hyB : y ∉ B) (hNB : 160 ∉ B)
    (hn : (∀ ⦃S T : Finset ℕ⦄, S ⊆ A → T ⊆ A → S.sum id = T.sum id → S = T)) :
    ∀ S ⊆ B, ∀ T ⊆ B, (S.sum id = T.sum id → S = T) ∧
      ∀ d ∈ ({160 - y, y, 160, 160 + y} : Finset ℕ), S.sum id + d ≠ T.sum id := by
  classical
  intro S hS T hT
  have haS := hS.trans hB
  have haT := hT.trans hB
  have hyS : y ∉ S := fun h => hyB (hS h)
  have hNS : 160 ∉ S := fun h => hNB (hS h)
  have hNT : 160 ∉ T := fun h => hNB (hT h)
  have hyNe : 160 ≠ y := by omega
  have hnYS : 160 ∉ insert y S := by simp [hyNe, hNS]
  have extendY : insert y S ⊆ A := insert_subset hY haS
  have extendN : insert 160 S ⊆ A := insert_subset hN haS
  have extendNY : insert 160 (insert y S) ⊆ A := insert_subset hN extendY
  have hyT : y ∉ T := fun h => hyB (hT h)
  have extendYT : insert y T ⊆ A := insert_subset hY haT
  refine ⟨hn haS haT, ?_⟩
  intro d hd he
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with hd | hd | hd | hd <;> subst d
  · have hEq : insert 160 S = insert y T := hn extendN extendYT (by
      rw [sum_insert hNS, sum_insert hyT]
      change 160 + S.sum id = y + T.sum id
      omega)
    have hMem : 160 ∈ insert y T := hEq ▸ mem_insert_self _ _
    exact (mem_insert.mp hMem).elim hyNe hNT
  · have hEq : insert y S = T := hn extendY haT (by
      rw [sum_insert hyS]
      change y + S.sum id = T.sum id
      omega)
    have hMem : y ∈ T := hEq ▸ mem_insert_self _ _
    exact hyB (hT hMem)
  · have hEq : insert 160 S = T := hn extendN haT (by
      rw [sum_insert hNS]
      change 160 + S.sum id = T.sum id
      omega)
    have hMem : 160 ∈ T := hEq ▸ mem_insert_self _ _
    exact hNT hMem
  · have hEq : insert 160 (insert y S) = T := hn extendNY haT (by
      rw [sum_insert hnYS, sum_insert hyS]
      change 160 + (y + S.sum id) = T.sum id
      omega)
    have hMem : 160 ∈ T := hEq ▸ mem_insert_self _ _
    exact hNT hMem

/-- No seven-entry tail exists when the largest two entries are 160 and 156. -/
def H1 : Prop := ∀ B : Finset ℕ, 
  (B ⊆ Ico 1 156 ∧ B.card = 7 ∧ 156 + 223 ≤ B.sum id ∧
  87381 ≤ 160 ^ 2 + 156 ^ 2 + ∑ x ∈ B, x ^ 2 ∧
  ∀ S ⊆ B, ∀ T ⊆ B, (S.sum id = T.sum id → S = T) ∧
    ∀ d ∈ ({160 - 156, 156, 160, 160 + 156} : Finset ℕ), S.sum id + d ≠ T.sum id) → False

/-- No seven-entry tail exists when the largest two entries are 160 and 157. -/
def H2 : Prop := ∀ B : Finset ℕ, 
  (B ⊆ Ico 1 157 ∧ B.card = 7 ∧ 157 + 223 ≤ B.sum id ∧
  87381 ≤ 160 ^ 2 + 157 ^ 2 + ∑ x ∈ B, x ^ 2 ∧
  ∀ S ⊆ B, ∀ T ⊆ B, (S.sum id = T.sum id → S = T) ∧
    ∀ d ∈ ({160 - 157, 157, 160, 160 + 157} : Finset ℕ), S.sum id + d ≠ T.sum id) → False

/-- No seven-entry tail exists when the largest two entries are 160 and 158. -/
def H3 : Prop := ∀ B : Finset ℕ, 
  (B ⊆ Ico 1 158 ∧ B.card = 7 ∧ 158 + 223 ≤ B.sum id ∧
  87381 ≤ 160 ^ 2 + 158 ^ 2 + ∑ x ∈ B, x ^ 2 ∧
  ∀ S ⊆ B, ∀ T ⊆ B, (S.sum id = T.sum id → S = T) ∧
    ∀ d ∈ ({160 - 158, 158, 160, 160 + 158} : Finset ℕ), S.sum id + d ≠ T.sum id) → False

/-- No seven-entry tail exists when the largest two entries are 160 and 159. -/
def H4 : Prop := ∀ B : Finset ℕ, 
  (B ⊆ Ico 1 159 ∧ B.card = 7 ∧ 159 + 223 ≤ B.sum id ∧
  87381 ≤ 160 ^ 2 + 159 ^ 2 + ∑ x ∈ B, x ^ 2 ∧
  ∀ S ⊆ B, ∀ T ⊆ B, (S.sum id = T.sum id → S = T) ∧
    ∀ d ∈ ({160 - 159, 159, 160, 160 + 159} : Finset ℕ), S.sum id + d ≠ T.sum id) → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1.H4 := by
  classical
  intro h1 h2 h3 h4 A hA hm ⟨z, hz, hzmin⟩ hcard hsq _ _
  by_contra hNo
  have hn : ∀ ⦃S T : Finset ℕ⦄, S ⊆ A → T ⊆ A → S.sum id = T.sum id → S = T := by
    intro S T hS hT he
    by_contra hd
    exact hNo ⟨S, hS, T, hT, hd, he⟩
  have hne : (A.erase 160).Nonempty := ⟨z, hz⟩
  let y := (A.erase 160).max' hne
  have hy : y ∈ A.erase 160 := max'_mem _ _
  have hyA := (mem_erase.mp hy).2
  have hyNe := (mem_erase.mp hy).1
  have hyBound := mem_Icc.mp (hA hyA)
  have hzy : z ≤ y := le_max' _ _ hz
  have hylo : 156 ≤ y := hzmin.trans hzy
  have hyhi : y < 160 := by omega
  let B := (A.erase 160).erase y
  have hyB : y ∉ B := fun h => (mem_erase.mp h).1 rfl
  have hNB : 160 ∉ B := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have hB : B ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  have hBRange : B ⊆ Ico 1 y := by
    intro x hx
    have hx1 := (mem_Icc.mp (hA (hB hx))).1
    have hx2 := mem_erase.mp hx
    have hx3 : x ≤ y := le_max' _ _ hx2.2
    exact mem_Ico.mpr ⟨hx1, lt_of_le_of_ne hx3 hx2.1⟩
  have hBCard : B.card = 7 := by
    dsimp only [B]
    rw [card_erase_of_mem hy, card_erase_of_mem hm, hcard]
  have hg := tail_no_gaps hB hyA hm hyhi hyB hNB hn
  have hWidth := width_ge_383_of_subset_gaps (δ := 160 - y) (y := y)
    (by omega) hBCard (fun S hS T hT => (hg S hS T hT).1) (by
      intro S hS T hT
      have h := (hg S hS T hT).2
      exact ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩)
  have hsum : y + 223 ≤ B.sum id := by omega
  have hyInsert : insert y B = A.erase 160 := insert_erase hy
  have hBigOut : 160 ∉ insert y B := by
    rw [hyInsert]
    intro h
    exact (mem_erase.mp h).1 rfl
  have hAeq : insert 160 (insert y B) = A := by
    rw [hyInsert, insert_erase hm]
  have hq : 87381 ≤ 160 ^ 2 + y ^ 2 + ∑ x ∈ B, x ^ 2 := by
    rw [← hAeq, sum_insert hBigOut, sum_insert hyB] at hsq
    simpa only [Nat.add_assoc] using hsq
  have hTail :
      B ⊆ Ico 1 y ∧ B.card = 7 ∧ y + 223 ≤ B.sum id ∧
      87381 ≤ 160 ^ 2 + y ^ 2 + ∑ x ∈ B, x ^ 2 ∧
      ∀ S ⊆ B, ∀ T ⊆ B, (S.sum id = T.sum id → S = T) ∧
        ∀ d ∈ ({160 - y, y, 160, 160 + y} : Finset ℕ), S.sum id + d ≠ T.sum id := ⟨hBRange, hBCard, hsum, hq, hg⟩
  have hycases : y = 156 ∨ y = 157 ∨ y = 158 ∨ y = 159 := by omega
  rcases hycases with h | h | h | h
  · exact h1 B (h ▸ hTail)
  · exact h2 B (h ▸ hTail)
  · exact h3 B (h ▸ hTail)
  · exact h4 B (h ▸ hTail)

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H4_R1
