import OMAStatements.S_oeis_a295321

theorem A295321_evenCase (n N : ℕ) (hn : n = 2 * N) : ∀ k : ℕ, k ≤ n →
    3 * (∑ i ∈ Finset.Icc 1 k, i * (n - i) * ((n - i + 1) % 2))
      + 2 * (k / 2) * (k / 2 + 1) * (2 * (k / 2) + 1) = 6 * N * (k / 2) * (k / 2 + 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    rw [Finset.sum_Icc_succ_top (by omega)]
    rcases Nat.even_or_odd' k with ⟨J, rfl | rfl⟩
    · have h1 : (2 * J) / 2 = J := by omega
      have h2 : (2 * J + 1) / 2 = J := by omega
      have h3 : (n - (2 * J + 1) + 1) % 2 = 0 := by omega
      rw [h1] at ih
      rw [h2, h3]
      simp only [mul_zero, add_zero]
      exact ih

    · obtain ⟨d, hd⟩ : ∃ d, N = J + 1 + d := ⟨N - J - 1, by omega⟩
      subst hd
      have h1 : (2 * J + 1) / 2 = J := by omega
      have h2 : (2 * J + 1 + 1) / 2 = J + 1 := by omega
      have h3 : (n - (2 * J + 1 + 1) + 1) % 2 = 1 := by omega
      have h4 : n - (2 * J + 1 + 1) = 2 * d := by omega
      rw [h1] at ih
      rw [h2, h3, h4]
      linarith

theorem A295321_oddCase (n N : ℕ) (hn : n = 2 * N + 1) : ∀ k : ℕ, k ≤ n →
    3 * (∑ i ∈ Finset.Icc 1 k, i * (n - i) * ((n - i + 1) % 2))
      + 4 * ((k + 1) / 2) ^ 3
      = 6 * N * ((k + 1) / 2) ^ 2 + 3 * ((k + 1) / 2) ^ 2 + (k + 1) / 2 := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    rw [Finset.sum_Icc_succ_top (by omega)]
    rcases Nat.even_or_odd' k with ⟨J, rfl | rfl⟩
    · obtain ⟨d, hd⟩ : ∃ d, N = J + d := ⟨N - J, by omega⟩
      subst hd
      have h1 : (2 * J + 1) / 2 = J := by omega
      have h2 : (2 * J + 1 + 1) / 2 = J + 1 := by omega
      have h3 : (n - (2 * J + 1) + 1) % 2 = 1 := by omega
      have h4 : n - (2 * J + 1) = 2 * d := by omega
      rw [h1] at ih
      rw [h2, h3, h4]
      linarith
    · have h1 : (2 * J + 1 + 1) / 2 = J + 1 := by omega
      have h2 : (2 * J + 1 + 1 + 1) / 2 = J + 1 := by omega
      have h3 : (n - (2 * J + 1 + 1) + 1) % 2 = 0 := by omega
      rw [h1] at ih
      rw [h2, h3]
      simp only [mul_zero, add_zero]
      exact ih

open OMA.S_oeis_a295321

private theorem evenValue {n N j : ℕ} (hn : n = 2 * N) (hj : ((n-1)/2)/2 = j) :
    3 * (a n : ℤ) = 6 * (N : ℤ) * j * (j+1) - 2 * j * (j+1) * (2*j+1) := by
  have h := A295321_evenCase n N hn ((n-1)/2) (by omega)
  rw [hj] at h
  apply eq_sub_of_add_eq
  exact_mod_cast h

private theorem oddValue {n N j : ℕ} (hn : n = 2 * N + 1)
    (hj : ((n-1)/2+1)/2 = j) :
    3 * (a n : ℤ) = 6 * (N : ℤ) * j^2 + 3*j^2 + j - 4*j^3 := by
  have h := A295321_oddCase n N hn ((n-1)/2) (by omega)
  rw [hj] at h
  apply eq_sub_of_add_eq
  exact_mod_cast h

/-- The four cubic constituents of three times the sequence. -/
private def cubic : ℕ → ℤ → ℤ
  | 0, q => (8*q+2)*(q-1)*q
  | 1, q => 8*q^3+3*q^2+q
  | 2, q => (8*q+4)*q*(q+1)
  | _, q => (8*q+5)*(q+1)^2+(q+1)

private theorem blockValue (q r : ℕ) (hr : r < 4) :
    3 * (a (4*q+r) : ℤ) = cubic r q := by
  interval_cases r
  · cases q with
    | zero => decide
    | succ q =>
      have h := evenValue (n := 4*(q+1)+0) (N := 2*(q+1)) (j := q) (by omega) (by omega)
      rw [h]
      simp only [cubic, Nat.cast_succ, Nat.cast_mul]
      ring
  · have h := oddValue (n := 4*q+1) (N := 2*q) (j := q) (by omega) (by omega)
    rw [h]; unfold cubic; push_cast; ring
  · have h := evenValue (n := 4*q+2) (N := 2*q+1) (j := q) (by omega) (by omega)
    rw [h]; unfold cubic; push_cast; ring
  · have h := oddValue (n := 4*q+3) (N := 2*q+1) (j := q+1) (by omega) (by omega)
    rw [h]; unfold cubic; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a295321.main := by
  intro n hn
  obtain ⟨q, r, hr, hq⟩ : ∃ q r, r < 4 ∧ n = 4*q+r+14 :=
    ⟨(n-14)/4, (n-14)%4, Nat.mod_lt _ (by decide), by omega⟩
  have v (d : ℕ) (hd : d ≤ 13) :
      3*(a (n-d) : ℤ) = cubic ((r+14-d)%4) (q+(r+14-d)/4 : ℕ) := by
    rw [show n-d = 4*(q+(r+14-d)/4)+(r+14-d)%4 by omega]
    apply blockValue
    omega
  have h0 := v 0 (by decide)
  have h1 := v 1 (by decide)
  have h4 := v 4 (by decide)
  have h5 := v 5 (by decide)
  have h8 := v 8 (by decide)
  have h9 := v 9 (by decide)
  have h12 := v 12 (by decide)
  have h13 := v 13 (by decide)
  interval_cases r <;> norm_num [cubic] at h0 h1 h4 h5 h8 h9 h12 h13 <;> linarith
