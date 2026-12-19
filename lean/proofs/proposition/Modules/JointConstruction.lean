import SharpScalar

open Matrix
open scoped ComplexOrder

namespace Bluhm4DAB

/-- Splitting each noisy effect with a symmetric interval certificate produces
the exact joint POVM. The certificate sum gives the first noisy marginal. -/
theorem joint_of_interval_sum {d k : ℕ}
    (E : Fin 2 → BluhmMeasurementEffect d)
    (F : Fin (k+1) → BluhmMeasurementEffect d)
    (hE : bluhmIsPOVM E) (hF : bluhmIsPOVM F) (s : ℝ)
    (K : Fin (k+1) → BluhmMeasurementEffect d)
    (hK : ∀ j, (bluhmNoisyPOVM s F j - K j).PosSemidef ∧
      (bluhmNoisyPOVM s F j + K j).PosSemidef)
    (hKsum : (∑ j, K j) = s • ((2 : ℝ) • E 0 - 1)) :
    bluhmPairCompatible (bluhmNoisyPOVM s E) (bluhmNoisyPOVM s F) := by
  let B := bluhmNoisyPOVM s F
  let J (p : Fin 2 × Fin (k+1)) : BluhmMeasurementEffect d :=
    if p.1 = 0 then (1/2 : ℝ) • (B p.2 + K p.2)
    else (1/2 : ℝ) • (B p.2 - K p.2)
  have hJp (j : Fin (k+1)) : J (0,j) = (1/2 : ℝ) • (B j + K j) := ite_eq_left rfl
  have hJm (j : Fin (k+1)) : J (1,j) = (1/2 : ℝ) • (B j - K j) := ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)
  have hSumB : (∑ j, B j) = 1 := by
    simp only [B, noisyPOVM_eq, Finset.sum_add_distrib, ← Finset.smul_sum, hF.2,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    have hm : ((k+1 : ℕ) : ℝ) * noise (k+1) s = 1-s := by
      unfold noise
      rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
    rw [mul_comm (noise (k+1) s), hm]
    module
  have hFj (j : Fin (k+1)) : bluhmNoisyPOVM s F j = ∑ i, J (i,j) := by
    change B j = _
    rw [Fin.sum_univ_two, hJp, hJm]
    module
  have hE1 : E 1 = 1 - E 0 := by
    have h := hE.2
    rw [Fin.sum_univ_two] at h
    rw [← h]
    abel
  have he (i : Fin 2) : bluhmNoisyPOVM s E i = ∑ j, J (i,j) := by
    fin_cases i
    · change bluhmNoisyPOVM s E 0 = ∑ j, J (0,j)
      simp only [noisyPOVM_eq, hJp, ← Finset.smul_sum, Finset.sum_add_distrib,
        hSumB, hKsum]
      norm_num [noise]
      module
    · change bluhmNoisyPOVM s E 1 = ∑ j, J (1,j)
      simp only [noisyPOVM_eq, hJm, ← Finset.smul_sum, Finset.sum_sub_distrib,
        hSumB, hKsum, hE1]
      norm_num [noise]
      module
  refine ⟨J, ⟨?_, ?_⟩, he, hFj⟩
  · rintro ⟨i,j⟩
    fin_cases i
    · change (J (0,j)).PosSemidef
      rw [hJp]
      exact (hK j).2.smul (by norm_num)
    · change (J (1,j)).PosSemidef
      rw [hJm]
      exact (hK j).1.smul (by norm_num)
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [← hFj]
    exact hSumB

end Bluhm4DAB
