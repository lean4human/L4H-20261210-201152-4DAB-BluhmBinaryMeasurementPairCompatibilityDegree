import Mathlib

open Matrix
open scoped ComplexOrder

namespace Bluhm4DAB

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem projection_psd {P : Matrix ι ι ℂ}
    (hP : P.IsHermitian) (hP2 : P*P = P) : P.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [hP.eq, hP2] at h

private theorem corner_polynomial (R D : Matrix ι ι ℂ)
    (hRR : R*R = R) (hRD : R*D = D) (hDR : D*R = D)
    (u δ H c : ℝ) (hH : H = 2*u+δ) (hcH : c*H = 4*u^2) :
    let B := (H+c/2) • R - c • D
    let E := D - (1/2 : ℝ) • R
    let L := (8*u^2) • R - c^2 • D
    B*D*B + E*L*E = (2*u^2) • R + (4*u*δ+δ^2) • D := by
  dsimp only
  simp only [Matrix.mul_sub, Matrix.sub_mul, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_smul, hRR, hRD, hDR, Matrix.mul_assoc]
  match_scalars <;> nlinarith only [hH, hcH, congrArg (fun x : ℝ => x^2) hH]

private theorem complement_projection (P : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hP2 : P*P = P) : (1-P).IsHermitian ∧ (1-P)*(1-P) = 1-P :=
  ⟨Matrix.isHermitian_one.sub hP, by simp [Matrix.sub_mul, Matrix.mul_sub, hP2]⟩

private theorem component (P R Q : Matrix ι ι ℂ)
    (hP : P.IsHermitian) (hR : R.IsHermitian) (hQ : Q.IsHermitian)
    (hR2 : R*R = R) (hQ2 : Q*Q = Q)
    (u δ H c : ℝ) (hH : H = 2*u+δ) (hcH : c*H = 4*u^2) (hc2 : c^2 ≤ 4*u^2) :
    let A := P*Q*P
    let D := R*Q*R
    let Z := P*Q*R
    let W := R*Q*P
    let B := (H+c/2) • R - c • D
    let C := δ^2 • A + ((2*u^2) • R + (4*u*δ+δ^2) • D) + δ • (Z*B+B*W)
    C.PosSemidef := by
  dsimp only
  let D := R*Q*R
  let B := (H+c/2) • R - c • D
  let V := δ • P + B
  let E := D - (1/2 : ℝ) • R
  let L := (8*u^2) • R - c^2 • D
  have hD : D.IsHermitian := by
    change (R*Q*R)ᴴ = R*Q*R
    simp only [Matrix.conjTranspose_mul, hQ.eq, hR.eq, ← Matrix.mul_assoc]
  have hV : V.IsHermitian := by
    change Vᴴ = V
    simp [V, B, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      hD.eq, hP.eq, hR.eq]
  have hE : E.IsHermitian := by
    change Eᴴ = E
    simp [E, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hD.eq, hR.eq]
  have hQp := projection_psd hQ hQ2
  have hQc := projection_psd (complement_projection Q hQ hQ2).1
    (complement_projection Q hQ hQ2).2
  have hDpsd : D.PosSemidef := by
    simpa only [D, hR.eq] using hQp.conjTranspose_mul_mul_same R
  have hRcomp : (R*(1-Q)*R).PosSemidef := by
    simpa only [hR.eq] using hQc.conjTranspose_mul_mul_same R
  have hL : L.PosSemidef := by
    have h₁ := hDpsd.smul (show 0 ≤ 8*u^2-c^2 by nlinarith only [hc2, sq_nonneg u])
    have h₂ := hRcomp.smul (show 0 ≤ 8*u^2 by positivity)
    have he : (8*u^2-c^2) • D + (8*u^2) • (R*(1-Q)*R) = L := by
      dsimp only [D, L]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hR2]
      module
    rw [← he]
    exact h₁.add h₂
  have hp : (V*Q*V + E*L*E).PosSemidef := by
    simpa only [hV.eq, hE.eq] using
      (hQp.conjTranspose_mul_mul_same V).add (hL.conjTranspose_mul_mul_same E)
  have hRD : R*D = D := by simp only [D, ← Matrix.mul_assoc, hR2]
  have hDR : D*R = D := by simp only [D, Matrix.mul_assoc, hR2]
  have hRB : R*B = B := by
    dsimp only [B]
    rw [Matrix.mul_sub, mul_smul_comm, mul_smul_comm, hR2, hRD]
  have hBR : B*R = B := by
    dsimp only [B]
    rw [Matrix.sub_mul, smul_mul_assoc, smul_mul_assoc, hR2, hDR]
  have h₁ : P*Q*B = P*Q*R*B := by rw [Matrix.mul_assoc (P*Q), hRB]
  have h₂ : B*Q*P = B*(R*Q*P) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBR, Matrix.mul_assoc]
  have h₃ : B*Q*B = B*D*B := by
    dsimp only [D]
    calc
      _ = (B*R)*Q*(R*B) := by rw [hBR,hRB]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hpoly : B*D*B + E*L*E = (2*u^2) • R + (4*u*δ+δ^2) • D :=
    corner_polynomial R D hR2 hRD hDR u δ H c hH hcH
  have hVQV : V*Q*V =
      δ^2 • (P*Q*P) + δ • (P*Q*R*B+B*(R*Q*P)) + B*D*B := by
    dsimp only [V]
    simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm,
      h₁, h₂, h₃, pow_two]
    module
  have he : V*Q*V + E*L*E =
      δ^2 • (P*Q*P) + ((2*u^2) • R + (4*u*δ+δ^2) • D) +
        δ • (P*Q*R*B+B*(R*Q*P)) := by
    rw [hVQV]
    rw [add_assoc, hpoly]
    abel
  rw [he] at hp
  exact hp

omit [DecidableEq ι] in
private theorem compress_mul (S X Y : Matrix ι ι ℂ) :
    S*(X*Y)*S = (S*X)*(Y*S) := by simp only [Matrix.mul_assoc]

/-- A basis-free dual certificate for the trace-norm estimate. The compression
onto each sign projection is the prescribed diagonal block. -/
theorem projection_certificate (P Q : Matrix ι ι ℂ)
    (hP : P.IsHermitian) (hP2 : P*P = P)
    (hQ : Q.IsHermitian) (hQ2 : Q*Q = Q)
    (u δ : ℝ) (hu : 0 ≤ u) (hδ : 0 ≤ δ) :
    let R := (1 : Matrix ι ι ℂ)-P
    let T := u • (1 : Matrix ι ι ℂ) + δ • Q
    ∃ K : Matrix ι ι ℂ,
      (T*T+K).PosSemidef ∧ (T*T-K).PosSemidef ∧
      P*K*P = u^2 • P + (2*u*δ) • (P*Q*P) ∧
      R*K*R = -(u^2 • R + (2*u*δ) • (R*Q*R)) := by
  dsimp only
  let R := (1 : Matrix ι ι ℂ)-P
  let T := u • (1 : Matrix ι ι ℂ) + δ • Q
  let A := P*Q*P
  let D := R*Q*R
  let Z := P*Q*R
  let W := R*Q*P
  let H := 2*u+δ
  let c := 4*u^2/H
  let l := H+c/2
  let d := 4*u*δ+δ^2
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hcH : c*H = 4*u^2 := by
    by_cases h : H = 0
    · have hu0 : u = 0 := by dsimp only [H] at h; linarith
      simp [h, hu0]
    · exact div_mul_cancel₀ _ h
  have hc : 0 ≤ c := div_nonneg (by positivity) hH
  have hc' : c ≤ 2*u := by
    rcases eq_or_lt_of_le hH with h | h
    · simp [c, ← h, hu]
    · apply (div_le_iff₀ h).mpr
      dsimp only [H]
      nlinarith only [mul_nonneg hu hδ]
  have hc2 : c^2 ≤ 4*u^2 := by
    have hsq := pow_le_pow_left₀ hc hc' 2
    nlinarith only [hsq]
  have hR : R.IsHermitian := (complement_projection P hP hP2).1
  have hR2 : R*R = R := (complement_projection P hP hP2).2
  have hPR : P*R = 0 := by simp [R, Matrix.mul_sub, hP2]
  have hRP : R*P = 0 := by simp [R, Matrix.sub_mul, hP2]
  have hI : P+R = 1 := by dsimp only [R]; abel
  have hT : T*T = u^2 • (1 : Matrix ι ι ℂ) + (2*u*δ+δ^2) • Q := by
    dsimp only [T]
    simp only [Matrix.mul_add, Matrix.add_mul, smul_mul_assoc, mul_smul_comm,
      Matrix.one_mul, Matrix.mul_one, hQ2]
    module
  have hQsum : A+D+(Z+W) = Q := by
    have h := congrArg (fun M : Matrix ι ι ℂ => M*Q*M) hI
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one] at h
    change A+W+(Z+D) = Q at h
    rw [← h]
    abel
  have hPA : P*A = A := by simp only [A, ← Matrix.mul_assoc, hP2]
  have hAP : A*P = A := by simp only [A, Matrix.mul_assoc, hP2]
  have hRA : R*A = 0 := by simp only [A, ← Matrix.mul_assoc, hRP, Matrix.zero_mul]
  have hAR : A*R = 0 := by simp only [A, Matrix.mul_assoc, hPR, Matrix.mul_zero]
  have hRD : R*D = D := by simp only [D, ← Matrix.mul_assoc, hR2]
  have hDR : D*R = D := by simp only [D, Matrix.mul_assoc, hR2]
  have hPD : P*D = 0 := by simp only [D, ← Matrix.mul_assoc, hPR, Matrix.zero_mul]
  have hDP : D*P = 0 := by simp only [D, Matrix.mul_assoc, hRP, Matrix.mul_zero]
  have hPZ : P*Z = Z := by simp only [Z, ← Matrix.mul_assoc, hP2]
  have hZP : Z*P = 0 := by simp only [Z, Matrix.mul_assoc, hRP, Matrix.mul_zero]
  have hRZ : R*Z = 0 := by simp only [Z, ← Matrix.mul_assoc, hRP, Matrix.zero_mul]
  have hZR : Z*R = Z := by simp only [Z, Matrix.mul_assoc, hR2]
  have hPW : P*W = 0 := by simp only [W, ← Matrix.mul_assoc, hPR, Matrix.zero_mul]
  have hWP : W*P = W := by simp only [W, Matrix.mul_assoc, hP2]
  have hRW : R*W = W := by simp only [W, ← Matrix.mul_assoc, hR2]
  have hWR : W*R = 0 := by simp only [W, Matrix.mul_assoc, hPR, Matrix.mul_zero]
  have hsplit (X Y : Matrix ι ι ℂ) :
      X*Q*P*Q*Y + X*Q*R*Q*Y = X*Q*Y := by
    have hs : X*Q*(P+R)*Q*Y = X*Q*Y := by rw [hI,Matrix.mul_one, Matrix.mul_assoc X Q Q, hQ2]
    simpa only [Matrix.mul_add, Matrix.add_mul] using hs
  have hAZ : A*Z + Z*D = Z := by
    have he₁ : A*Z = P*Q*(P*P)*Q*R := by
      simp only [A, Z, Matrix.mul_assoc]
    have he₂ : Z*D = P*Q*(R*R)*Q*R := by
      simp only [D, Z, Matrix.mul_assoc]
    rw [he₁, he₂, hP2, hR2]
    exact hsplit P R
  have hDW : D*W + W*A = W := by
    have he₁ : D*W = R*Q*(R*R)*Q*P := by
      simp only [D, W, Matrix.mul_assoc]
    have he₂ : W*A = R*Q*(P*P)*Q*P := by
      simp only [A, W, Matrix.mul_assoc]
    rw [he₁, he₂, hR2, hP2, add_comm]
    exact hsplit R P
  let Cp := δ^2 • A + ((2*u^2) • R + d • D) +
    δ • (l • (Z+W) - c • (Z*D+D*W))
  let Cm := δ^2 • D + ((2*u^2) • P + d • A) +
    δ • (l • (W+Z) - c • (W*A+A*Z))
  have hCp : Cp.PosSemidef := by
    have h := component P R Q hP hR hQ hR2 hQ2 u δ H c rfl hcH hc2
    dsimp only at h
    convert h using 1
    dsimp only [Cp, A, D, Z, W, l, d]
    simp only [Matrix.mul_sub, Matrix.sub_mul, smul_mul_assoc, mul_smul_comm]
    rw [show P*Q*R*R = P*Q*R from hZR, show R*(R*Q*P) = R*Q*P from hRW]
    module
  have hCm : Cm.PosSemidef := by
    have h := component R P Q hR hP hQ hP2 hQ2 u δ H c rfl hcH hc2
    dsimp only at h
    convert h using 1
    dsimp only [Cm, A, D, Z, W, l, d]
    simp only [Matrix.mul_sub, Matrix.sub_mul, smul_mul_assoc, mul_smul_comm]
    rw [show R*Q*P*P = R*Q*P from hWP, show P*(P*Q*R) = P*Q*R from hPZ]
    module
  have hcross : (Z*D+D*W)+(W*A+A*Z) = Z+W := by
    calc
      _ = (A*Z+Z*D)+(D*W+W*A) := by abel
      _ = _ := by rw [hAZ,hDW]
  have hsum : Cp+Cm = (2 : ℝ) • (T*T) := by
    calc
      _ = (δ^2+d) • (A+D)+(2*u^2) • (P+R) +
          δ • ((2*l) • (Z+W) - c • ((Z*D+D*W)+(W*A+A*Z))) := by
        dsimp only [Cp,Cm]
        module
      _ = _ := by
        rw [hI,hcross,hT,← hQsum]
        dsimp only [d,l,H]
        match_scalars <;> ring
  let K := (1/2 : ℝ) • (Cm-Cp)
  have hm : T*T+K = Cm := by
    dsimp only [K]
    have h := congrArg (fun X : Matrix ι ι ℂ => (1/2 : ℝ) • X) hsum
    have h' : T*T = (1/2 : ℝ) • (Cp+Cm) := by
      rw [h]
      module
    rw [h']
    module
  have hp : T*T-K = Cp := by
    have h : (T*T+K)+(T*T-K) = Cp+Cm := by
      rw [hsum]
      module
    rw [hm] at h
    exact add_left_cancel (h.trans (add_comm _ _))
  have hPcp : P*Cp*P = δ^2 • A := by
    dsimp only [Cp]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      smul_mul_assoc, mul_smul_comm]
    rw [compress_mul P Z D, compress_mul P D W]
    simp only [hPA, hAP, hPR, hPD, hPZ, hZP, hPW, hDP, hWP, Matrix.zero_mul, Matrix.mul_zero]
    module
  have hPcm : P*Cm*P = (2*u^2) • P + d • A := by
    dsimp only [Cm]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      smul_mul_assoc, mul_smul_comm]
    rw [compress_mul P W A, compress_mul P A Z]
    simp only [hPD, hP2, hPA, hAP, hPW, hPZ, hZP, Matrix.zero_mul, Matrix.mul_zero]
    module
  have hRcp : R*Cp*R = (2*u^2) • R + d • D := by
    dsimp only [Cp]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      smul_mul_assoc, mul_smul_comm]
    rw [compress_mul R Z D, compress_mul R D W]
    simp only [hRA, hR2, hRD, hDR, hRZ, hRW, hWR, Matrix.zero_mul, Matrix.mul_zero]
    module
  have hRcm : R*Cm*R = δ^2 • D := by
    dsimp only [Cm]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      smul_mul_assoc, mul_smul_comm]
    rw [compress_mul R W A, compress_mul R A Z]
    simp only [hRD, hDR, hRP, hRA, hRW, hWR, hRZ, hAR, hZR, Matrix.zero_mul, Matrix.mul_zero]
    module
  have hKformula (S : Matrix ι ι ℂ) : S*K*S = (1/2 : ℝ) • (S*Cm*S-S*Cp*S) := by
    dsimp only [K]
    rw [mul_smul_comm, smul_mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · change (T*T+K).PosSemidef
    rwa [hm]
  · change (T*T-K).PosSemidef
    rwa [hp]
  · change P*K*P = u^2 • P + (2*u*δ) • A
    rw [hKformula, hPcm, hPcp]
    dsimp only [d]
    module
  · change R*K*R = -(u^2 • R+(2*u*δ) • D)
    rw [hKformula, hRcm, hRcp]
    dsimp only [d]
    module

end Bluhm4DAB
