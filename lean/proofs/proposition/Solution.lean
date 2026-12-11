import Target

/-
Closed form: (1/2)_n / (-3/2)_n = (2n-1)(2n-3)/3, hence
M(1/2, -3/2, z) = exp z * (1 - 4/3 z + 4/3 z^2).
The quadratic factor vanishes at z0 = 1/2 + i sqrt 2 / 2, while for real x
the value exp x * (1 - 4/3 x + 4/3 x^2) is strictly positive.
-/

theorem wp_ratio (n : ℕ) :
    (ascPochhammer ℂ n).eval (1 / 2 : ℂ) =
      ((2 * (n : ℂ) - 1) * (2 * (n : ℂ) - 3) / 3) * (ascPochhammer ℂ n).eval (-3 / 2 : ℂ) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

theorem wp_Q_ne (n : ℕ) : (ascPochhammer ℂ n).eval (-3 / 2 : ℂ) ≠ 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    refine mul_ne_zero ih ?_
    intro h
    have h' : (((-3 / 2 : ℝ) + (k : ℝ) : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination h
    have h'' : ((-3 / 2 : ℝ) + (k : ℝ)) = 0 := Complex.ofReal_eq_zero.mp h'
    have h3 : ((2 * k : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h4 : 2 * k = 3 := by exact_mod_cast h3
    omega

theorem wp_term (z : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (1 / 2 : ℂ) * z ^ n /
        ((ascPochhammer ℂ n).eval (-3 / 2 : ℂ) * (n.factorial : ℂ)) =
      4 / 3 * ((n : ℂ) * ((n : ℂ) - 1) * (z ^ n / (n.factorial : ℂ)))
        - 4 / 3 * ((n : ℂ) * (z ^ n / (n.factorial : ℂ)))
        + z ^ n / (n.factorial : ℂ) := by
  rw [wp_ratio n, mul_div_mul_comm, mul_div_cancel_right₀ _ (wp_Q_ne n)]
  ring

theorem wp_hs0 (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (NormedSpace.exp z) :=
  NormedSpace.expSeries_div_hasSum_exp z

theorem wp_hs1 (z : ℂ) :
    HasSum (fun n : ℕ => (n : ℂ) * (z ^ n / (n.factorial : ℂ))) (z * NormedSpace.exp z) := by
  have h := (wp_hs0 z).mul_left z
  have h' : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * (z ^ (n + 1) / ((n + 1).factorial : ℂ)))
      (z * NormedSpace.exp z) := by
    convert h using 1
    funext n
    rw [Nat.factorial_succ]
    have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h2 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    push_cast
    field_simp
    ring
  have h'' := (hasSum_nat_add_iff
    (f := fun n : ℕ => (n : ℂ) * (z ^ n / (n.factorial : ℂ))) 1).mp h'
  convert h'' using 1
  simp

theorem wp_hs2 (z : ℂ) :
    HasSum (fun n : ℕ => (n : ℂ) * ((n : ℂ) - 1) * (z ^ n / (n.factorial : ℂ)))
      (z ^ 2 * NormedSpace.exp z) := by
  have h := (wp_hs0 z).mul_left (z ^ 2)
  have h' : HasSum (fun n : ℕ => ((n + 1 + 1 : ℕ) : ℂ) * (((n + 1 + 1 : ℕ) : ℂ) - 1) *
      (z ^ (n + 1 + 1) / ((n + 1 + 1).factorial : ℂ))) (z ^ 2 * NormedSpace.exp z) := by
    convert h using 1
    funext n
    rw [Nat.factorial_succ, Nat.factorial_succ]
    have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h2 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have h3 : ((n : ℂ) + 1 + 1) ≠ 0 := by
      have := Nat.cast_add_one_ne_zero (R := ℂ) (n + 1)
      push_cast at this
      exact this
    push_cast
    field_simp
    ring
  have h'' := (hasSum_nat_add_iff
    (f := fun n : ℕ => (n : ℂ) * ((n : ℂ) - 1) * (z ^ n / (n.factorial : ℂ))) 2).mp h'
  convert h'' using 1
  simp [Finset.sum_range_succ]

theorem wp_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => (ascPochhammer ℂ n).eval (1 / 2 : ℂ) * z ^ n /
        ((ascPochhammer ℂ n).eval (-3 / 2 : ℂ) * (n.factorial : ℂ)))
      (Complex.exp z * (1 - 4 / 3 * z + 4 / 3 * z ^ 2)) := by
  have h := (((wp_hs2 z).mul_left (4 / 3)).sub ((wp_hs1 z).mul_left (4 / 3))).add (wp_hs0 z)
  rw [Complex.exp_eq_exp_ℂ]
  convert h using 1
  all_goals first
    | (funext n; exact wp_term z n)
    | ring

theorem wp_closed (z : ℂ) :
    kummerM ((1 / 2 : ℝ) : ℂ) (((1 / 2 : ℝ) - 2 : ℝ) : ℂ) z =
      Complex.exp z * (1 - 4 / 3 * z + 4 / 3 * z ^ 2) := by
  have ha : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
  have hb : (((1 / 2 : ℝ) - 2 : ℝ) : ℂ) = (-3 / 2 : ℂ) := by push_cast; ring
  unfold kummerM
  rw [ha, hb]
  exact (wp_hasSum z).tsum_eq

theorem wp_re_pos (x : ℝ) :
    0 < (Complex.exp (x : ℂ) * (1 - 4 / 3 * (x : ℂ) + 4 / 3 * (x : ℂ) ^ 2)).re := by
  have e : Complex.exp (x : ℂ) * (1 - 4 / 3 * (x : ℂ) + 4 / 3 * (x : ℂ) ^ 2) =
      ((Real.exp x * (1 - 4 / 3 * x + 4 / 3 * x ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.ofReal_re]
  apply mul_pos (Real.exp_pos x)
  nlinarith [sq_nonneg (2 * x - 1)]

theorem wp_root :
    (1 - 4 / 3 * (1 / 2 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2) +
      4 / 3 * (1 / 2 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2) ^ 2 : ℂ) = 0 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; ring
  linear_combination (1 / 3 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * Complex.I_sq + (-1 / 3 : ℂ) * h2

theorem wp_main :
    (∀ m : ℕ, ((1 / 2 : ℝ) - 2 : ℝ) ≠ -(m : ℝ)) ∧
      ¬ (‖kummerM ((1 / 2 : ℝ) : ℂ) (((1 / 2 : ℝ) - 2 : ℝ) : ℂ)
            (1 / 2 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2)‖ ≥
          (kummerM ((1 / 2 : ℝ) : ℂ) (((1 / 2 : ℝ) - 2 : ℝ) : ℂ)
            (((1 / 2 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2 : ℂ).re : ℝ) : ℂ)).re) := by
  refine ⟨?_, ?_⟩
  · intro m h
    have h3 : ((2 * m : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h4 : 2 * m = 3 := by exact_mod_cast h3
    omega
  · rw [wp_closed, wp_closed, wp_root, mul_zero, norm_zero, ge_iff_le, not_le]
    exact wp_re_pos _

theorem wishpool_solution : wishpool_target_prop := wp_main
