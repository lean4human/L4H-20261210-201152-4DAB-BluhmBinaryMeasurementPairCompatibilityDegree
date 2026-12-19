import Target

namespace Bluhm4DAB

noncomputable def threshold (k : ℕ) : ℝ :=
  ((k : ℝ) - 1 + Real.sqrt ((k : ℝ) + 1)) / (2 * (k : ℝ))

noncomputable def noise (m : ℕ) (s : ℝ) := (1-s)/(m : ℝ)

theorem threshold_formula {k : ℕ} (hk : 1 ≤ k) :
    threshold k = 1/2 + 1/(2*(1+Real.sqrt ((k : ℝ)+1))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hq := Real.sq_sqrt (show 0 ≤ (k : ℝ)+1 by positivity)
  have hq0 := Real.sqrt_nonneg ((k : ℝ)+1)
  unfold threshold
  field_simp [hk'.ne', show (1 : ℝ) + Real.sqrt ((k : ℝ)+1) ≠ 0 by positivity]
  nlinarith only [hq]

theorem threshold_mem_Icc {k : ℕ} (hk : 1 ≤ k) : threshold k ∈ Set.Icc 0 1 := by
  rw [threshold_formula hk]
  have hq := Real.sqrt_nonneg ((k : ℝ)+1)
  constructor
  · positivity
  · have : (1 : ℝ)/(2*(1+Real.sqrt ((k : ℝ)+1))) ≤ 1/2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2*(1+Real.sqrt ((k : ℝ)+1)))).2
      linarith only [hq]
    linarith

theorem threshold_above_half {k : ℕ} (hk : 1 ≤ k) : 1/2 < threshold k := by
  rw [threshold_formula hk]
  have : (0 : ℝ) < 1/(2*(1+Real.sqrt ((k : ℝ)+1))) := by positivity
  linarith only [this]

theorem threshold_below_one {k : ℕ} (hk : 1 ≤ k) : threshold k < 1 := by
  rw [threshold_formula hk]
  have hq : 0 < Real.sqrt ((k : ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  have : (1 : ℝ)/(2*(1+Real.sqrt ((k : ℝ)+1))) < 1/2 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*(1+Real.sqrt ((k : ℝ)+1)))).2
    linarith only [hq]
  linarith only [this]

/-- The sharp bound follows from the squared scalar determinant condition. -/
theorem visibility_le_threshold {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : s ≤ 1)
    (h : s ≤ 2 * Real.sqrt (noise (k+1) s * (noise (k+1) s+s))
       + ((k : ℝ)-1)*noise (k+1) s) :
    s ≤ threshold k := by
  by_cases hs₀ : s ≤ 1/2
  · exact hs₀.trans (threshold_above_half hk).le
  let a := noise (k+1) s
  let m : ℝ := (k : ℝ)+1
  let q := Real.sqrt m
  have hm : 0 < m := by dsimp [m]; positivity
  have hq : 0 < q := Real.sqrt_pos.2 hm
  have hq2 : q^2 = m := Real.sq_sqrt hm.le
  have ha : 0 ≤ a := by
    dsimp [a, noise]
    positivity
  have ham : a*m = 1-s := by
    dsimp [a, noise, m]
    push_cast
    exact div_mul_cancel₀ _ hm.ne'
  change s ≤ 2*Real.sqrt (a*(a+s)) + ((k : ℝ)-1)*a at h
  have haux : s - 1/2 + a ≤ Real.sqrt (a*(a+s)) := by
    dsimp only [m] at ham
    nlinarith only [h, ham]
  have hleft : 0 ≤ s-1/2+a := by linarith only [ha, le_of_not_ge hs₀]
  have hright : 0 ≤ a*(a+s) := mul_nonneg ha (by linarith only [ha, le_of_not_ge hs₀])
  have hsq := (sq_le_sq₀ hleft (Real.sqrt_nonneg _)).2 haux
  rw [Real.sq_sqrt hright] at hsq
  have hz : (s-1/2)^2 ≤ a*(1-s) := by nlinarith only [hsq]
  have hz' := mul_le_mul_of_nonneg_right hz hm.le
  rw [mul_right_comm, ham, ← sq] at hz'
  have hsquare : ((s-1/2)*q)^2 ≤ (1-s)^2 := by
    rw [mul_pow,hq2]
    exact hz'
  have hbound := (sq_le_sq₀ (mul_nonneg (by linarith only [le_of_not_ge hs₀]) hq.le)
      (sub_nonneg.mpr hs)).mp hsquare
  rw [threshold_formula hk]
  change s ≤ 1/2 + 1/(2*(1+q))
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ (by positivity : 0 < 2*(1+q))).mpr
  nlinarith only [hbound]

/-- The weighted square-root marginal bound is attained at the threshold. -/
theorem threshold_visibility_identity {k : ℕ} (hk : 1 ≤ k) :
    let s := threshold k
    let a := noise (k+1) s
    2 * Real.sqrt (a*(a+s)) + ((k : ℝ)-1)*a = s := by
  let s := threshold k
  let a := noise (k+1) s
  let m : ℝ := (k : ℝ)+1
  let q := Real.sqrt m
  change 2 * Real.sqrt (a*(a+s)) + ((k : ℝ)-1)*a = s
  have hm : 0 < m := by dsimp [m]; positivity
  have hq : 0 < q := Real.sqrt_pos.2 hm
  have hq2 : q^2 = m := Real.sq_sqrt hm.le
  have hs : s ≤ 1 := (threshold_mem_Icc hk).2
  have ha : 0 ≤ a := by dsimp [a, noise]; positivity
  have ham : a*m = 1-s := by
    dsimp [a, noise, m]
    push_cast
    exact div_mul_cancel₀ _ hm.ne'
  have hsformula : s = 1/2 + 1/(2*(1+q)) := threshold_formula hk
  have hd : (s-1/2)*q = 1-s := by
    rw [hsformula]
    field_simp [show (1 : ℝ)+q ≠ 0 by positivity]
    ring
  have hsquare : (s-1/2)^2 = a*(1-s) := by
    apply mul_right_cancel₀ hm.ne'
    calc
      _ = ((s-1/2)*q)^2 := by rw [mul_pow, hq2]
      _ = (1-s)^2 := by rw [hd]
      _ = _ := by rw [mul_right_comm, ham]; ring
  have hleft : 0 ≤ s-1/2+a := by linarith only [ha, threshold_above_half hk]
  have hr : Real.sqrt (a*(a+s)) = s-1/2+a := by
    rw [← Real.sqrt_sq hleft]
    congr 1
    nlinarith only [hsquare]
  rw [hr]
  dsimp only [m] at ham
  nlinarith only [ham]

theorem noisyPOVM_eq {d m : ℕ} (s : ℝ) (M : Fin m → BluhmMeasurementEffect d) (j : Fin m) :
    bluhmNoisyPOVM s M j = s • M j + noise m s • (1 : BluhmMeasurementEffect d) := by
  have hcast : (1 / (m : ℂ)) = ((1/(m : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]

  ext i j
  simp only [bluhmNoisyPOVM, noise, hcast, Matrix.add_apply, Matrix.smul_apply,
    Complex.real_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, mul_one_div]

end Bluhm4DAB
