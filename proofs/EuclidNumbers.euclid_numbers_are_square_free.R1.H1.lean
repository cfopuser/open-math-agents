import OMAReductions.R_EuclidNumbers_euclid_numbers_are_square_free_R1

/-! If a prime q divides Euclid n = 1 + p_0 ⋯ p_(n-1) and q < p_n, then q = p_i with
i = count Prime q < n, so q divides the product and hence divides 1, which is impossible. -/

theorem OMA.solution : OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1.H1 := by
  intro n q hq hdvd
  by_contra hlt
  push Not at hlt
  have hi := Nat.nth_count hq
  rw [← hi] at hlt
  have hd := Finset.dvd_prod_of_mem (fun i => i.nth Nat.Prime)
    (Finset.mem_range.2 ((Nat.nth_lt_nth Nat.infinite_setOf_prime).1 hlt))
  rw [hi] at hd
  unfold EuclidNumbers.Euclid at hdvd
  rw [add_comm] at hdvd
  exact hq.not_dvd_one ((Nat.dvd_add_right hd).1 hdvd)
