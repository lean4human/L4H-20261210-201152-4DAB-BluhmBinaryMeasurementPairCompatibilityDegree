import Mathlib

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Bluhm4DAB

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private def symmetricInterval (B : Matrix ι ι ℂ) : Set (Matrix ι ι ℂ) :=
  {K | (B - K).PosSemidef ∧ (B + K).PosSemidef}

private theorem symmetricInterval_compact (B : Matrix ι ι ℂ) :
    IsCompact (symmetricInterval B) := by
  let : FiniteDimensional ℝ (Matrix ι ι ℂ) := Module.Finite.trans ℂ _
  let : ProperSpace (Matrix ι ι ℂ) := FiniteDimensional.proper ℝ _
  apply IsCompact.of_isClosed_subset (isCompact_closedBall 0 (‖B + B‖ + ‖B‖))
  · change IsClosed
      ((fun K => B - K) ⁻¹' {A | A.PosSemidef} ∩ (fun K => B + K) ⁻¹' {A | A.PosSemidef})
    exact (Matrix.posSemidef_is_closed.preimage (by fun_prop)).inter
      (Matrix.posSemidef_is_closed.preimage (by fun_prop))
  · intro K hK
    have hK' : (B - K).PosSemidef ∧ (B + K).PosSemidef := hK
    have hle : B + K ≤ B + B := Matrix.le_iff.mpr (by simpa using hK'.1)
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖B + K‖ ≤ ‖B + B‖ :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg hle hK'.2.nonneg
    calc
      ‖K‖ = ‖B + K - B‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖B + K‖ + ‖B‖ := norm_sub_le _ _
      _ ≤ ‖B + B‖ + ‖B‖ := add_le_add hnorm le_rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem symmetricInterval_convex (B : Matrix ι ι ℂ) :
    Convex ℝ (symmetricInterval B) := by
  intro X hX Y hY a b ha hb hab
  have hX' : (B - X).PosSemidef ∧ (B + X).PosSemidef := hX
  have hY' : (B - Y).PosSemidef ∧ (B + Y).PosSemidef := hY
  have hB : a • B + b • B = B := by rw [← add_smul, hab, one_smul]
  change (B - (a • X + b • Y)).PosSemidef ∧ (B + (a • X + b • Y)).PosSemidef
  constructor
  · convert ((hX'.1.smul ha).add (hY'.1.smul hb)) using 1
    calc
      B - (a • X + b • Y) = (a • B + b • B) - (a • X + b • Y) := by rw [hB]
      _ = a • (B - X) + b • (B - Y) := by
        rw [smul_sub, smul_sub]
        abel
  · convert ((hX'.2.smul ha).add (hY'.2.smul hb)) using 1
    calc
      B + (a • X + b • Y) = (a • B + b • B) + (a • X + b • Y) := by rw [hB]
      _ = a • (B + X) + b • (B + Y) := by
        rw [smul_add, smul_add]
        abel

omit [Fintype ι] [DecidableEq ι] in
private theorem symmetricInterval_hermitian {B K : Matrix ι ι ℂ}
    (hB : B.IsHermitian) (hK : K ∈ symmetricInterval B) : K.IsHermitian := by
  have hK' : (B - K).PosSemidef ∧ (B + K).PosSemidef := hK
  simpa using hB.sub hK'.1.isHermitian

private theorem hermitian_trace_representation (f : Matrix ι ι ℂ →ₗ[ℝ] ℝ) :
    ∃ X : Matrix ι ι ℂ, X.IsHermitian ∧
      ∀ A : Matrix ι ι ℂ, A.IsHermitian → f A = (X * A).trace.re := by
  let F (i j : ι) := f (Matrix.single i j 1)
  let G (i j : ι) := f (Matrix.single i j Complex.I)
  let V : Matrix ι ι ℂ := Matrix.of fun i j => (F j i : ℂ) - (G j i : ℂ) * Complex.I
  have hf (A : Matrix ι ι ℂ) :
      f A = ∑ i, ∑ j, ((A i j).re * F i j + (A i j).im * G i j) := by
    conv_lhs => rw [matrix_eq_sum_single A]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have he : A i j = (A i j).re • (1 : ℂ) + (A i j).im • Complex.I := by
      apply Complex.ext <;> simp
    calc
      f (Matrix.single i j (A i j)) =
          f (Matrix.single i j ((A i j).re • (1 : ℂ) + (A i j).im • Complex.I)) :=
        congrArg (fun z => f (Matrix.single i j z)) he
      _ = _ := by
        rw [Matrix.single_add, ← Matrix.smul_single, ← Matrix.smul_single,
          map_add, map_smul, map_smul]
        rfl
  have hV (A : Matrix ι ι ℂ) : (V * A).trace.re = f A := by
    rw [hf, Finset.sum_comm]
    simp [V, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Complex.re_sum, Complex.mul_re, Complex.mul_im, mul_comm]
  refine ⟨(1/2 : ℝ) • (V + Vᴴ), ?_, ?_⟩
  · change ((1/2 : ℝ) • (V + Vᴴ))ᴴ = _
    simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]
  · intro A hA
    have htrace : (Vᴴ * A).trace.re = (V * A).trace.re := by
      have h : (V * A)ᴴ = A * Vᴴ := by rw [Matrix.conjTranspose_mul, hA.eq]
      rw [Matrix.trace_mul_comm, ← h, Matrix.trace_conjTranspose]
      simp
    rw [smul_mul_assoc, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add]
    simp only [Complex.smul_re, Complex.add_re, htrace, hV, smul_eq_mul]
    ring

/-- A Hermitian target belongs to the sum of finitely many symmetric PSD intervals when
every Hermitian trace test admits a feasible family meeting its value. -/
theorem bluhm_exists_sum_of_trace_support
    (B : κ → Matrix ι ι ℂ) (hB : ∀ j, (B j).PosSemidef)
    (S : Matrix ι ι ℂ) (hS : S.IsHermitian)
    (hsupport : ∀ X : Matrix ι ι ℂ, X.IsHermitian →
      ∃ K : κ → Matrix ι ι ℂ,
        (∀ j, (B j - K j).PosSemidef ∧ (B j + K j).PosSemidef) ∧
        (X * S).trace.re ≤ (X * (∑ j, K j)).trace.re) :
    ∃ K : κ → Matrix ι ι ℂ,
      (∀ j, (B j - K j).PosSemidef ∧ (B j + K j).PosSemidef) ∧
      (∑ j, K j) = S := by
  classical
  let family := Set.pi Set.univ (fun j => symmetricInterval (B j))
  let sumMatrix : (κ → Matrix ι ι ℂ) →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun := fun K => ∑ j, K j
      map_add' := fun K L => by simp [Finset.sum_add_distrib]
      map_smul' := fun a K => by simp [Finset.smul_sum] }
  let sums := sumMatrix '' family
  have hcontinuous : Continuous sumMatrix := by
    change Continuous (fun K : κ → Matrix ι ι ℂ => ∑ j, K j)
    fun_prop
  have hcompact : IsCompact sums :=
    (isCompact_univ_pi fun j => symmetricInterval_compact (B j)).image hcontinuous
  have hconvex : Convex ℝ sums :=
    (convex_pi fun j _ => symmetricInterval_convex (B j)).linear_image sumMatrix
  have hs : S ∈ sums := by
    by_contra hnot
    let : LocallyConvexSpace ℝ (Matrix ι ι ℂ) := NormedSpace.toLocallyConvexSpace
    obtain ⟨f, t, hsep, ht⟩ := geometric_hahn_banach_closed_point hconvex hcompact.isClosed hnot
    obtain ⟨X, hX, hf⟩ := hermitian_trace_representation f.toLinearMap
    obtain ⟨K, hK, hscore⟩ := hsupport X hX
    have hsum : (∑ j, K j) ∈ sums := ⟨K, Set.mem_pi.mpr (fun j _ => hK j), rfl⟩
    have hherm : (∑ j, K j).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun j _ =>
        (symmetricInterval_hermitian (hB j).isHermitian (hK j)).eq
    have hle : f S ≤ f (∑ j, K j) := by
      change f.toLinearMap S ≤ f.toLinearMap (∑ j, K j)
      rw [hf S hS, hf _ hherm]
      exact hscore
    exact (not_lt_of_ge hle) ((hsep _ hsum).trans ht)
  obtain ⟨K, hK, hsum⟩ := hs
  exact ⟨K, fun j => Set.mem_pi.mp hK j (Set.mem_univ _), hsum⟩

end Bluhm4DAB
