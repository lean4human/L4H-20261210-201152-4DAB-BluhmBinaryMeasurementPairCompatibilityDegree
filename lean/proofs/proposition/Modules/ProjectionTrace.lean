import ProjectionCertificate

open Matrix
open scoped BigOperators ComplexOrder

namespace Bluhm4DAB

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem trace_compress_pair (P X K : Matrix ι ι ℂ) :
    ((P*X*P)*K).trace = (X*(P*K*P)).trace := by
  calc
    _ = (P*(X*P*K)).trace := by simp only [Matrix.mul_assoc]
    _ = ((X*P*K)*P).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Pair the certificate with an operator that is block diagonal for the sign
projection. The identity holds for the complex trace. -/
theorem projection_certificate_trace (P Q : Matrix ι ι ℂ)
    (hP : P.IsHermitian) (hP2 : P*P = P)
    (hQ : Q.IsHermitian) (hQ2 : Q*Q = Q)
    (u δ : ℝ) (hu : 0 ≤ u) (hδ : 0 ≤ δ) :
    let R := (1 : Matrix ι ι ℂ)-P
    let T := u • (1 : Matrix ι ι ℂ) + δ • Q
    let W := u^2 • (1 : Matrix ι ι ℂ) + (2*u*δ) • Q
    ∃ K : Matrix ι ι ℂ,
      (T*T+K).PosSemidef ∧ (T*T-K).PosSemidef ∧
      ∀ X : Matrix ι ι ℂ, X*P = P*X →
        (X*K).trace = ((P*X*P-R*X*R)*W).trace := by
  dsimp only
  let R := (1 : Matrix ι ι ℂ)-P
  let W := u^2 • (1 : Matrix ι ι ℂ) + (2*u*δ) • Q
  obtain ⟨K, hp, hm, hPKP, hRKR⟩ := projection_certificate P Q hP hP2 hQ hQ2 u δ hu hδ
  have hR2 : R*R = R := by simp [R, Matrix.sub_mul, Matrix.mul_sub, hP2]
  have hPWP : P*W*P = u^2 • P + (2*u*δ) • (P*Q*P) := by
    simp only [W, Matrix.mul_add, Matrix.add_mul, smul_mul_assoc, mul_smul_comm,
      Matrix.mul_one, hP2]
  have hRWR : R*W*R = u^2 • R + (2*u*δ) • (R*Q*R) := by
    simp only [W, Matrix.mul_add, Matrix.add_mul, smul_mul_assoc, mul_smul_comm,
      Matrix.mul_one, hR2]
  change P*K*P = _ at hPKP
  change R*K*R = _ at hRKR
  rw [← hPWP] at hPKP
  rw [← hRWR] at hRKR
  refine ⟨K,hp,hm,?_⟩
  intro X hXP
  change (X*K).trace = ((P*X*P-R*X*R)*W).trace
  have hXR : X*R = R*X := by simp [R, Matrix.mul_sub, Matrix.sub_mul, hXP]
  have hsplit : P*X*P+R*X*R = X := by
    calc
      _ = X*(P+R) := by rw [← hXP, ← hXR, Matrix.mul_assoc, Matrix.mul_assoc,
        hP2, hR2, Matrix.mul_add]
      _ = _ := by simp [R]
  calc
    _ = ((P*X*P+R*X*R)*K).trace := congrArg (fun A : Matrix ι ι ℂ => (A*K).trace) hsplit.symm
    _ = (P*X*P*K).trace + (R*X*R*K).trace := by
      rw [Matrix.add_mul, Matrix.trace_add]
    _ = (P*X*P*W).trace - (R*X*R*W).trace := by
      simp only [trace_compress_pair, hPKP, hRKR, Matrix.mul_neg, Matrix.trace_neg, sub_eq_add_neg]
    _ = _ := by rw [Matrix.sub_mul (P*X*P) (R*X*R) W, Matrix.trace_sub]

private theorem hermitian_sign_projection (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    ∃ P : Matrix ι ι ℂ, P.IsHermitian ∧ P*P = P ∧ X*P = P*X ∧
      (P*X*P).PosSemidef ∧ (-((1-P)*X*(1-P))).PosSemidef := by
  classical
  let U := hX.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U
  let e := hX.eigenvalues
  let t (i : ι) : ℂ := if 0 ≤ e i then 1 else 0
  let r (i : ι) : ℂ := if 0 ≤ e i then 0 else 1
  let D : Matrix ι ι ℂ := diagonal (fun i => (e i : ℂ))
  let p := diagonal t
  let q := diagonal r
  let P := F p
  have hX' : X = F D := hX.spectral_theorem
  have hp : p.IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    dsimp [t]
    split_ifs <;> simp
  have hP : P.IsHermitian := by
    change star (F p) = F p
    rw [← map_star F]
    exact congrArg F hp.eq
  have hp2 : p*p = p := by
    dsimp only [p]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    dsimp [t]
    split_ifs <;> simp
  have hP2 : P*P = P := by
    dsimp only [P]
    rw [← map_mul, hp2]
  have hcomm : X*P = P*X := by
    rw [hX']
    change F D * F p = F p * F D
    rw [← map_mul, ← map_mul]
    congr 1
    simp only [p, D, Matrix.diagonal_mul_diagonal, mul_comm]
  have hq : 1-p = q := by
    ext i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, p, q, Matrix.diagonal_apply_eq]
      dsimp [t, r]
      split_ifs <;> norm_num
    · simp [p, q, h]
  have hR : 1-P = F q := by rw [← hq, map_sub, map_one]
  have hDplus : (p*D*p).PosSemidef := by
    simp only [p, D, Matrix.diagonal_mul_diagonal, Matrix.posSemidef_diagonal_iff]
    intro i
    by_cases h : 0 ≤ e i
    · simp [t, h]
    · simp [t, h]
  have hDminus : (-(q*D*q)).PosSemidef := by
    simp only [q, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_neg,
      Matrix.posSemidef_diagonal_iff]
    intro i
    by_cases h : 0 ≤ e i
    · simp [r, h]
    · simp [r, h, Complex.nonpos_iff, le_of_not_ge h]
  have map_psd {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : (F A).PosSemidef := by
    exact hA.mul_mul_conjTranspose_same U.val
  refine ⟨P, hP, hP2, hcomm, ?_, ?_⟩
  · rw [hX']
    change (F p * F D * F p).PosSemidef
    rw [← map_mul, ← map_mul]
    exact map_psd hDplus
  · rw [hX', hR]
    rw [← map_mul, ← map_mul, ← map_neg]
    exact map_psd hDminus

open scoped MatrixOrder in
private theorem trace_mul_psd_nonneg {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A*B).trace.re := by
  obtain ⟨V, hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hV]
  change 0 ≤ (Vᴴ*V*B).trace.re
  rw [← Matrix.trace_mul_cycle V B Vᴴ]
  exact Complex.nonneg_iff.mp (hB.mul_mul_conjTranspose_same V).trace_nonneg |>.1

private theorem trace_pair_le_parts (P X C : Matrix ι ι ℂ)
    (hP2 : P*P = P) (hcomm : X*P = P*X)
    (hXplus : (P*X*P).PosSemidef) (hXminus : (-((1-P)*X*(1-P))).PosSemidef)
    (hCp : (1+C).PosSemidef) (hCm : (1-C).PosSemidef) :
    (X*C).trace.re ≤ (P*X*P-(1-P)*X*(1-P)).trace.re := by
  let R : Matrix ι ι ℂ := 1-P
  let A := P*X*P
  let B := -(R*X*R)
  have hR2 : R*R = R := by simp [R, Matrix.sub_mul, Matrix.mul_sub, hP2]
  have hXR : X*R = R*X := by simp [R, Matrix.mul_sub, Matrix.sub_mul, hcomm]
  have hsplit : A-B = X := by
    change P*X*P - -(R*X*R) = X
    rw [sub_neg_eq_add, ← hcomm, ← hXR, Matrix.mul_assoc, Matrix.mul_assoc, hP2, hR2, ← Matrix.mul_add]
    simp [R]
  have hp := trace_mul_psd_nonneg hXplus hCm
  have hm := trace_mul_psd_nonneg hXminus hCp
  change 0 ≤ (A*(1-C)).trace.re at hp
  change 0 ≤ (B*(1+C)).trace.re at hm
  rw [Matrix.mul_sub A 1 C, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at hp
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, Complex.add_re] at hm
  have hmul : (X*C).trace.re = (A*C).trace.re - (B*C).trace.re := by
    rw [← hsplit, Matrix.sub_mul A B C, Matrix.trace_sub, Complex.sub_re]
  have hsum : (P*X*P-(1-P)*X*(1-P)).trace.re = A.trace.re+B.trace.re := by
    change (A - (R*X*R)).trace.re = _
    rw [show A-(R*X*R) = A+B by dsimp [B]; abel, Matrix.trace_add, Complex.add_re]
  linarith only [hp, hm, hmul, hsum]

/-- A projective measurement provides dual support at least as large as
the pairing with a scaled Hermitian contraction. -/
theorem projection_family_support {η : Type*} [Fintype η]
    (Q : η → Matrix ι ι ℂ) (hQ : ∀ j, (Q j).IsHermitian)
    (hQ2 : ∀ j, Q j*Q j = Q j) (hsum : ∑ j, Q j = 1)
    (u δ s : ℝ) (hu : 0 ≤ u) (hδ : 0 ≤ δ) (hs : 0 ≤ s)
    (hscale : s ≤ (Fintype.card η : ℝ)*u^2+2*u*δ)
    (C : Matrix ι ι ℂ) (hCp : (1+C).PosSemidef) (hCm : (1-C).PosSemidef)
    (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    let B (j : η) := u^2 • (1 : Matrix ι ι ℂ) + (2*u*δ+δ^2) • Q j
    ∃ K : η → Matrix ι ι ℂ,
      (∀ j, (B j+K j).PosSemidef ∧ (B j-K j).PosSemidef) ∧
      (X*(s • C)).trace.re ≤ (X*(∑ j, K j)).trace.re := by
  classical
  dsimp only
  obtain ⟨P,hP,hP2,hcomm,hplus,hminus⟩ := hermitian_sign_projection X hX
  let R : Matrix ι ι ℂ := 1-P
  let Y := P*X*P-R*X*R
  let T (j : η) := u • (1 : Matrix ι ι ℂ) + δ • Q j
  let W (j : η) := u^2 • (1 : Matrix ι ι ℂ) + (2*u*δ) • Q j
  let B (j : η) := u^2 • (1 : Matrix ι ι ℂ) + (2*u*δ+δ^2) • Q j
  let a : ℝ := (Fintype.card η : ℝ)*u^2+2*u*δ
  have hcert (j : η) :
      ∃ K, (T j*T j+K).PosSemidef ∧ (T j*T j-K).PosSemidef ∧
        (X*K).trace = (Y*W j).trace := by
    obtain ⟨K,hp,hm,ht⟩ := projection_certificate_trace P (Q j) hP hP2 (hQ j) (hQ2 j) u δ hu hδ
    exact ⟨K,hp,hm,ht X hcomm⟩
  choose K hKp hKm hpair using hcert
  have hT (j : η) : T j*T j = B j := by
    dsimp only [T, B]
    simp only [Matrix.mul_add, Matrix.add_mul, smul_mul_assoc, mul_smul_comm,
      Matrix.one_mul, Matrix.mul_one, hQ2]
    module
  have hW : (∑ j, W j) = a • (1 : Matrix ι ι ℂ) := by
    dsimp only [W, a]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hsum]
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    module
  have htraces : (X*(∑ j,K j)).trace.re = a * Y.trace.re := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    simp_rw [hpair]
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, hW, mul_smul_comm, Matrix.mul_one,
      Matrix.trace_smul, Complex.real_smul]
    simp
  have hY : Y.PosSemidef := by
    have he : Y = P*X*P + -(R*X*R) := sub_eq_add_neg _ _
    rw [he]
    exact hplus.add hminus
  have hYnonneg : 0 ≤ Y.trace.re := (Complex.nonneg_iff.mp hY.trace_nonneg).1
  have hbound := trace_pair_le_parts P X C hP2 hcomm hplus hminus hCp hCm
  change (X*C).trace.re ≤ Y.trace.re at hbound
  refine ⟨K, fun j => ?_, ?_⟩
  · constructor
    · simpa only [hT j, B] using hKp j
    · simpa only [hT j, B] using hKm j
  · rw [htraces, mul_smul_comm, Matrix.trace_smul, Complex.real_smul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact (mul_le_mul_of_nonneg_left hbound hs).trans
      (mul_le_mul_of_nonneg_right hscale hYnonneg)

omit [Fintype ι] in
/-- The binary observable of an effect and its complement is a contraction
in the form needed by the support-function bound. -/
theorem binary_effect_contraction (E : Matrix ι ι ℂ)
    (hE : E.PosSemidef) (hEc : ((1 : Matrix ι ι ℂ)-E).PosSemidef) :
    ((1 : Matrix ι ι ℂ)+((2 : ℝ) • E-1)).PosSemidef ∧
    ((1 : Matrix ι ι ℂ)-((2 : ℝ) • E-1)).PosSemidef := by
  have hplus := hE.smul (by norm_num : (0 : ℝ) ≤ 2)
  have hminus := hEc.smul (by norm_num : (0 : ℝ) ≤ 2)
  constructor
  · convert hplus using 1
    abel
  · convert hminus using 1
    module

end Bluhm4DAB
