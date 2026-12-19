import SharpScalar

open Matrix
open scoped ComplexOrder

namespace Bluhm4DAB

private theorem real_quadratic_nonneg {J : Matrix (Fin 2) (Fin 2) ℂ}
    (hJ : J.PosSemidef) (x y : ℝ) :
    0 ≤ x^2 * (J 0 0).re + y^2 * (J 1 1).re + 2*x*y*(J 0 1).re := by
  let v : Fin 2 → ℂ := ![(x : ℂ), (y : ℂ)]
  have h := (Complex.nonneg_iff.mp (hJ.dotProduct_mulVec_nonneg v)).1
  have he : (J 1 0).re = (J 0 1).re := by
    have hc := congrArg Complex.re (hJ.isHermitian.apply 0 1)
    simpa using hc
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
    v, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at h
  rw [he] at h
  convert h using 1; ring

private theorem offdiag_zero_of_diagonal_zero {J : Matrix (Fin 2) (Fin 2) ℂ}
    (hJ : J.PosSemidef) (j : Fin 2) (hzero : (J j j).re = 0) :
    ∀ i, J i j = 0 := by
  have hdiag := Complex.nonneg_iff.mp (hJ.diag_nonneg (i := j))
  have hzero' : J j j = 0 := Complex.ext hzero (by simpa using hdiag.2.symm)
  let v : Fin 2 → ℂ := Pi.single j 1
  have hq : star v ⬝ᵥ J *ᵥ v = 0 := by
    rw [show J *ᵥ v = fun i => J i j from Matrix.mulVec_single_one J j]
    simp [v, dotProduct, Pi.single_apply, hzero']
  have h := hJ.dotProduct_mulVec_zero_iff.mp hq
  rw [show J *ᵥ v = fun i => J i j from Matrix.mulVec_single_one J j] at h
  exact congrFun h

/-- The real off-diagonal entry of either summand of a diagonal positive matrix
is at most half the geometric mean of its diagonal entries. -/
theorem qubit_offdiag_bound {J L : Matrix (Fin 2) (Fin 2) ℂ}
    (hJ : J.PosSemidef) (hL : L.PosSemidef) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h0 : (J 0 0).re + (L 0 0).re = a)
    (h1 : (J 1 1).re + (L 1 1).re = b)
    (hcross : (J 0 1).re + (L 0 1).re = 0) :
    2 * (J 0 1).re ≤ Real.sqrt (a*b) := by
  by_cases ha0 : a = 0
  · have hzero : (J 0 0).re = 0 := by
      have hx := (Complex.nonneg_iff.mp (hJ.diag_nonneg (i := (0 : Fin 2)))).1
      have hy := (Complex.nonneg_iff.mp (hL.diag_nonneg (i := (0 : Fin 2)))).1
      linarith only [hx, hy, h0, ha0]
    have h10 := offdiag_zero_of_diagonal_zero hJ 0 hzero 1
    have h01 := hJ.isHermitian.apply 0 1
    rw [h10] at h01
    have hz : (J 0 1).re = 0 := by simpa using congrArg Complex.re h01.symm
    simp [ha0, hz]
  by_cases hb0 : b = 0
  · have hzero : (J 1 1).re = 0 := by
      have hx := (Complex.nonneg_iff.mp (hJ.diag_nonneg (i := (1 : Fin 2)))).1
      have hy := (Complex.nonneg_iff.mp (hL.diag_nonneg (i := (1 : Fin 2)))).1
      linarith only [hx, hy, h1, hb0]
    have h01 := offdiag_zero_of_diagonal_zero hJ 1 hzero 0
    simp [hb0, h01]
  have hJq := real_quadratic_nonneg hJ (Real.sqrt b) (-(Real.sqrt a))
  have hLq := real_quadratic_nonneg hL (Real.sqrt b) (Real.sqrt a)
  rw [neg_sq, Real.sq_sqrt hb, Real.sq_sqrt ha] at hJq
  rw [Real.sq_sqrt hb, Real.sq_sqrt ha] at hLq
  have hroot : Real.sqrt (a*b) = Real.sqrt b * Real.sqrt a := by
    rw [Real.sqrt_mul ha, mul_comm]
  have hprod : 0 < Real.sqrt (a*b) :=
    Real.sqrt_pos.2 (mul_pos (ha.lt_of_ne (Ne.symm ha0)) (hb.lt_of_ne (Ne.symm hb0)))
  apply le_of_mul_le_mul_left _ hprod
  rw [hroot]
  have hsquare : (Real.sqrt b * Real.sqrt a)^2 = b*a := by rw [mul_pow, Real.sq_sqrt hb, Real.sq_sqrt ha]
  have h0' := congrArg (b * ·) h0
  have h1' := congrArg (a * ·) h1
  have hcross' := congrArg (fun s => Real.sqrt b * Real.sqrt a * s) hcross
  nlinarith only [hJq, hLq, hsquare, h0', h1', hcross']

/-- Any compatible visibility of the specified qubit pair is at most the
published value, including visibilities at the endpoints of the interval. -/
theorem qubit_feasible_le {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : s ∈ Set.Icc 0 1)
    (h : bluhmPairCompatible (bluhmNoisyPOVM s bluhmHadamardEffect)
      (bluhmNoisyPOVM s (@bluhmComputationalEffect (k+1)))) : s ≤ threshold k := by
  obtain ⟨G, hG, hE, hF⟩ := h
  let a := noise (k+1) s
  let j₀ : Fin (k+1) := ⟨0, by omega⟩
  let j₁ : Fin (k+1) := ⟨1, by omega⟩
  have hj : j₀ ≠ j₁ := by
    intro h
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  let x (j : Fin (k+1)) := if j = j₁ then a+s else a
  let y (j : Fin (k+1)) := if j = j₀ then a+s else a
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hs.2) (Nat.cast_nonneg _)
  have hab : 0 ≤ a+s := add_nonneg ha hs.1
  have hb (j : Fin (k+1)) (i l : Fin 2) :
      (bluhmNoisyPOVM s (@bluhmComputationalEffect (k+1)) j i l).re =
        (if i = l then (if i = 0 then x j else y j) else 0) := by
    have hj₀ : j.val = 0 ↔ j = j₀ := by change j.val = j₀.val ↔ j = j₀; exact Fin.ext_iff.symm
    have hj₁ : j.val = 1 ↔ j = j₁ := by change j.val = j₁.val ↔ j = j₁; exact Fin.ext_iff.symm
    rw [noisyPOVM_eq]
    fin_cases i <;> fin_cases l <;>
      simp only [bluhmComputationalEffect, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, Complex.add_re, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Matrix.one_apply] <;>
      simp [hj₀, hj₁, x, y] <;>
      split_ifs <;> simp [a] <;> ring_nf
  have hupper (j : Fin (k+1)) :
      2*(G (0,j) 0 1).re ≤ Real.sqrt (x j*y j) := by
    have hm (i l : Fin 2) := congrArg (fun A : BluhmMeasurementEffect 2 => (A i l).re) (hF j)
    simp only [Fin.sum_univ_two, Matrix.add_apply, Complex.add_re] at hm
    refine qubit_offdiag_bound (hG.1 (0,j)) (hG.1 (1,j)) ?_ ?_ ?_ ?_ ?_
    · unfold x; split_ifs <;> assumption
    · unfold y; split_ifs <;> assumption
    · simpa [hb] using (hm 0 0).symm
    · simpa [hb] using (hm 1 1).symm
    · simpa [hb] using (hm 0 1).symm
  have hoff : (∑ j, 2*(G (0,j) 0 1).re) = s := by
    have h := congrArg (fun M : BluhmMeasurementEffect 2 => (M 0 1).re) (hE 0)
    simp [Matrix.sum_apply, Complex.re_sum, bluhmNoisyPOVM, bluhmHadamardEffect,
      Complex.real_smul] at h
    rw [← Finset.mul_sum, ← h]
    ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hupper j
  rw [hoff] at hsum
  let T : Finset (Fin (k+1)) := {j₀,j₁}
  have hT : T.card = 2 := by simp [T,hj]
  have hrest (j : Fin (k+1)) (hj' : j ∈ Finset.univ \ T) :
      Real.sqrt (x j*y j) = a := by
    have hn : j ≠ j₀ ∧ j ≠ j₁ := by
      simpa [T] using (Finset.mem_sdiff.mp hj').2
    simp [x,y,hn.1,hn.2,← sq,Real.sqrt_sq ha]
  have hc : (Finset.univ \ T).card = k-1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hT]
    omega
  have hrestSum : (∑ j ∈ Finset.univ \ T, Real.sqrt (x j*y j)) = ((k : ℝ)-1)*a := by
    rw [Finset.sum_congr rfl (fun j hj' => hrest j hj'), Finset.sum_const, hc, nsmul_eq_mul,
      Nat.cast_sub hk, Nat.cast_one]
  have hspecial : (∑ j ∈ T, Real.sqrt (x j*y j)) = 2*Real.sqrt (a*(a+s)) := by
    simp [T, x, y, hj, Ne.symm hj, Finset.sum_insert, two_mul, mul_comm]
  rw [← Finset.sum_sdiff (f := fun j => Real.sqrt (x j*y j)) (Finset.subset_univ T),
    hrestSum, hspecial, add_comm] at hsum
  exact visibility_le_threshold hk hs.2 hsum

end Bluhm4DAB
