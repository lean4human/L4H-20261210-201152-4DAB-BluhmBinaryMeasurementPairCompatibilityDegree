import Target
import Mathlib

open Matrix
open scoped BigOperators ComplexOrder Matrix MatrixOrder

theorem bluhm_compatible_of_projection_pairs {m : ℕ} (s : ℝ)
    (hproj : ∀ (D : ℕ) (E : Fin 2 → BluhmMeasurementEffect D)
      (F : Fin m → BluhmMeasurementEffect D),
      bluhmIsPOVM E → bluhmIsPOVM F → (∀ j, F j * F j = F j) →
      bluhmPairCompatible (bluhmNoisyPOVM s E) (bluhmNoisyPOVM s F))
    {d : ℕ} {E : Fin 2 → BluhmMeasurementEffect d}
    {F : Fin m → BluhmMeasurementEffect d} (hE : bluhmIsPOVM E) (hF : bluhmIsPOVM F) :
    bluhmPairCompatible (bluhmNoisyPOVM s E) (bluhmNoisyPOVM s F) := by
  classical
  choose B hB using fun j =>
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hF.1 j).nonneg
  have hB' (j : Fin m) : (B j)ᴴ * B j = F j := (hB j).symm
  let e : Fin (m * d) ≃ Fin m × Fin d := finProdFinEquiv.symm
  let V : Matrix (Fin (m*d)) (Fin d) ℂ :=
    Matrix.of fun x y => B (e x).1 (e x).2 y
  let Q (j : Fin m) : BluhmMeasurementEffect (m*d) :=
    diagonal fun x => if (e x).1 = j then 1 else 0
  let C : BluhmMeasurementEffect (m*d) →ₗ[ℝ] BluhmMeasurementEffect d := {
    toFun := fun X => Vᴴ * X * V
    map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun t X => by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hC (X : BluhmMeasurementEffect (m*d)) : C X = Vᴴ * X * V := rfl
  have hQ : bluhmIsPOVM Q := by
    refine ⟨fun j => Matrix.PosSemidef.diagonal (fun x => ?_), ?_⟩
    · split_ifs <;> norm_num
    · ext x y
      by_cases h : x = y
      · subst y
        simp [Q, Matrix.sum_apply, Finset.sum_ite_eq]
      · simp [Q, Matrix.sum_apply, diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hQid (j : Fin m) : Q j * Q j = Q j := by
    dsimp only [Q]
    rw [diagonal_mul_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  have hCQ (j : Fin m) : C (Q j) = F j := by
    rw [hC]
    ext a b
    rw [Matrix.mul_apply]
    simp only [Q, Matrix.mul_diagonal, Matrix.conjTranspose_apply, V, Matrix.of_apply]
    rw [← e.symm.sum_comp]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    simp only [ite_mul, mul_ite, mul_one, mul_zero, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact congrArg (fun X : BluhmMeasurementEffect d => X a b) (hB' j)
  have hCI : C 1 = 1 := by
    rw [← hQ.2, map_sum]
    simpa only [hCQ] using hF.2
  have hV : Vᴴ * V = 1 := by
    simpa only [hC, Matrix.mul_one] using hCI
  let P : BluhmMeasurementEffect (m*d) := V * Vᴴ
  let Z : BluhmMeasurementEffect (m*d) := 1 - P
  have hPsa : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
  have hPP : P * P = P := by
    dsimp only [P]
    calc
      _ = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one]
  have hZsa : Zᴴ = Z := by simp [Z, Matrix.conjTranspose_sub, hPsa]
  have hZZ : Z * Z = Z := by simp [Z, Matrix.mul_sub, Matrix.sub_mul, hPP]
  have hZpsd : Z.PosSemidef := by
    simpa only [hZsa, hZZ] using Matrix.posSemidef_conjTranspose_mul_self Z
  let E' (i : Fin 2) : BluhmMeasurementEffect (m*d) := V * E i * Vᴴ + (1/2 : ℝ) • Z
  have hE' : bluhmIsPOVM E' := by
    refine ⟨fun i => ((hE.1 i).mul_mul_conjTranspose_same V).add
      (hZpsd.smul (by norm_num : (0 : ℝ) ≤ 1/2)), ?_⟩
    have htwo : (1/2 : ℝ) + 1/2 = 1 := by norm_num
    simp only [E', Finset.sum_add_distrib, ← Matrix.mul_sum, ← Matrix.sum_mul, hE.2,
      Matrix.mul_one, Fin.sum_univ_two, ← add_smul, htwo, one_smul]
    exact add_sub_cancel P 1
  have hCE (i : Fin 2) : C (E' i) = E i := by
    have hCP : C P = 1 := by
      rw [hC]
      dsimp only [P]
      calc
        _ = (Vᴴ * V) * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hV, Matrix.one_mul]
    have hcZ : C Z = 0 := by simp [Z, hCI, hCP]
    dsimp only [E']
    rw [map_add, map_smul, hcZ, smul_zero, add_zero, hC]
    calc
      _ = (Vᴴ * V) * E i * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.one_mul, Matrix.mul_one]
  have hnoise {n : ℕ} (M : Fin n → BluhmMeasurementEffect (m*d)) (i : Fin n) :
      C (bluhmNoisyPOVM s M i) = bluhmNoisyPOVM s (fun j => C (M j)) i := by
    unfold bluhmNoisyPOVM
    simp only [map_add, map_smul]
    have hunit : C ((1 / (n : ℂ)) • (1 : BluhmMeasurementEffect (m*d))) =
        (1 / (n : ℂ)) • (1 : BluhmMeasurementEffect d) := by
      rw [hC, Matrix.mul_smul, Matrix.smul_mul, ← hC, hCI]
    rw [hunit]
  obtain ⟨J, hJ, hleft, hright⟩ := hproj (m*d) E' Q hE' hQ hQid
  refine ⟨fun ij => C (J ij), ⟨fun ij => ?_, ?_⟩, ?_, ?_⟩
  · change (C (J ij)).PosSemidef
    rw [hC]
    exact (hJ.1 ij).conjTranspose_mul_mul_same V
  · rw [← map_sum, hJ.2, hCI]
  · intro i
    have h := congrArg C (hleft i)
    simpa only [hnoise, hCE, map_sum] using h
  · intro j
    have h := congrArg C (hright j)
    simpa only [hnoise, hCQ, map_sum] using h
