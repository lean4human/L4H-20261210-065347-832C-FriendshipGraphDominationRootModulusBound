import Target

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn z hz
  by_contra! hout
  let r : ℝ := Real.sqrt ((n : ℝ) / Real.log 2)
  change 1 + r < ‖z‖ at hout
  let w : ℂ := 1 + z
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    linarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (n : ℝ) / Real.log 2 := Real.sq_sqrt (by positivity)
  have hr1 : 1 ≤ r := by
    have hdiv : 1 ≤ (n : ℝ) / Real.log 2 :=
      (le_div_iff₀ hl).mpr (by linarith)
    nlinarith
  have htriangle : ‖z‖ ≤ ‖w‖ + 1 := by
    have hh := norm_sub_le w (1 : ℂ)
    norm_num [w] at hh
    exact hh
  have hwr : r < ‖w‖ := by linarith
  have hwpos : 0 < ‖w‖ := hr.trans_lt hwr
  have hw : w ≠ 0 := norm_pos_iff.mp hwpos
  have hnsq : (n : ℝ) / ‖w‖ ^ 2 < Real.log 2 := by
    have ht : r ^ 2 < ‖w‖ ^ 2 := pow_lt_pow_left₀ hwr hr (by decide)
    rw [hr2] at ht
    have hh := (div_lt_iff₀ hl).mp ht
    exact (div_lt_iff₀ (pow_pos hwpos 2)).mpr (by rwa [mul_comm])
  have hpol : (w^2 - 1)^n + z*(w^2)^n = 0 := by
    have hmain : w^2 - 1 = 2*z + z^2 := by dsimp [w]; ring
    rw [hmain, ← pow_mul]
    convert hz using 2
  have hneg : (w^2 - 1)^n = (-z)*(w^2)^n := by linear_combination hpol
  have hquot := (div_eq_iff (pow_ne_zero n (pow_ne_zero 2 hw))).2 hneg
  have hratio : (w^2 - 1) / w^2 = 1 - (w^2)⁻¹ := by
    field_simp [hw]
  rw [← div_pow, hratio] at hquot
  have hnorm : ‖z‖ = ‖1 - (w^2)⁻¹‖ ^ n := by
    have hb := congrArg norm hquot
    simpa only [norm_pow, norm_neg] using hb.symm
  have hbase : ‖1 - (w^2)⁻¹‖ ≤ 1 + (‖w‖^2)⁻¹ := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(w^2)⁻¹‖ := norm_sub_le _ _
      _ = _ := congrArg₂ (· + ·) norm_one
        ((norm_inv (w^2)).trans (congrArg Inv.inv (norm_pow w 2)))
  have hsmall : ‖z‖ < 2 := by
    calc
      _ = ‖1 - (w^2)⁻¹‖ ^ n := hnorm
      _ ≤ (1 + (‖w‖^2)⁻¹)^n := pow_le_pow_left₀ (norm_nonneg _) hbase _
      _ ≤ Real.exp ((‖w‖^2)⁻¹)^n := by
        have he : 1 + (‖w‖^2)⁻¹ ≤ Real.exp ((‖w‖^2)⁻¹) :=
          (add_comm _ _).trans_le (Real.add_one_le_exp ((‖w‖^2)⁻¹))
        exact pow_le_pow_left₀ (by positivity) he n
      _ = Real.exp ((n : ℝ) / ‖w‖^2) := by rw [div_eq_mul_inv, Real.exp_nat_mul]
      _ < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hnsq
      _ = 2 := Real.exp_log (by norm_num)
  linarith
