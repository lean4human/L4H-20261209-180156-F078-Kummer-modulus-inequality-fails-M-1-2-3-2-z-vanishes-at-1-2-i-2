import Mathlib

/-- Kummer's confluent hypergeometric function, source Section 1:
`M(a,b,z) = ∑_{n ≥ 0} (a)_n z^n / ((b)_n n!)` with rising factorials
`(x)_n = x (x+1) ⋯ (x+n-1)` (Mathlib's `ascPochhammer`), for
`b ∉ {0,-1,-2,…}`. -/
noncomputable def kummerM (a b : ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (ascPochhammer ℂ n).eval a * z ^ n /
    ((ascPochhammer ℂ n).eval b * (n.factorial : ℂ))

/-- Proposition (prop:kummer): the inequality (2.4)
`|M(a,a-d,z)| ≥ M(a,a-d,Re z)` fails for `a = 1/2`, `d = 2`
(so `b = a - d = -3/2`, not a nonpositive integer) at `z_0 = 1/2 + i √2/2`. -/
def wishpool_target_prop : Prop :=
  let a : ℝ := 1 / 2
  let d : ℝ := 2
  let z₀ : ℂ := 1 / 2 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2
  (∀ m : ℕ, (a - d : ℝ) ≠ -(m : ℝ)) ∧
    ¬ (‖kummerM (a : ℂ) ((a - d : ℝ) : ℂ) z₀‖ ≥
        (kummerM (a : ℂ) ((a - d : ℝ) : ℂ) ((z₀.re : ℝ) : ℂ)).re)
