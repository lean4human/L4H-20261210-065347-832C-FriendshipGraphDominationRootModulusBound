import Mathlib

/-- Rather's Corollary 4.2. The root hypothesis uses the evaluation formula
for the domination polynomial of the friendship graph from Theorem 2.2. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (z : ℂ),
    (2 * z + z ^ 2) ^ n + z * (1 + z) ^ (2 * n) = 0 →
      ‖z‖ ≤ 1 + Real.sqrt ((n : ℝ) / Real.log 2)
