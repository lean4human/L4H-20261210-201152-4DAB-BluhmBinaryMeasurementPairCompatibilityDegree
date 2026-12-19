import Target

open Matrix
open scoped BigOperators ComplexOrder Matrix

noncomputable def bluhmQubitCompression {d : ℕ} (hd : 2 ≤ d) :
    BluhmMeasurementEffect d →ₗ[ℂ] BluhmMeasurementEffect 2 where
  toFun A := A.submatrix (Fin.castLE hd) (Fin.castLE hd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bluhmQubitCompression_one {d : ℕ} (hd : 2 ≤ d) :
    bluhmQubitCompression hd 1 = 1 :=
  Matrix.submatrix_one _ (Fin.castLE_injective hd)

theorem bluhmQubitCompression_embed {d m : ℕ} (hd : 2 ≤ d)
    (A : BluhmMeasurementEffect 2) :
    bluhmQubitCompression hd (bluhmEmbedQubitEffect d m A) = A := by
  ext i j
  show (bluhmEmbedQubitEffect d m A) (Fin.castLE hd i) (Fin.castLE hd j) = A i j
  have hij : (Fin.castLE hd i).val < 2 ∧ (Fin.castLE hd j).val < 2 := ⟨i.isLt, j.isLt⟩
  simp only [bluhmEmbedQubitEffect, Matrix.of_apply, dite_eq_left hij]
  rfl

theorem bluhmQubitCompression_noise {d m : ℕ} (hd : 2 ≤ d) (s : ℝ)
    (M : Fin m → BluhmMeasurementEffect d) (i : Fin m) :
    bluhmQubitCompression hd (bluhmNoisyPOVM s M i) =
      bluhmNoisyPOVM s (fun j => bluhmQubitCompression hd (M j)) i := by
  change bluhmQubitCompression hd
      ((s : ℂ) • M i + ((1 - s : ℝ) : ℂ) • ((1 / (m : ℂ)) • 1)) =
    (s : ℂ) • bluhmQubitCompression hd (M i) +
      ((1 - s : ℝ) : ℂ) • ((1 / (m : ℂ)) • 1)
  simp only [map_add, map_smul, bluhmQubitCompression_one]

theorem bluhmQubitCompression_compatible {d m : ℕ} (hd : 2 ≤ d)
    {E : Fin 2 → BluhmMeasurementEffect d} {F : Fin m → BluhmMeasurementEffect d}
    (h : bluhmPairCompatible E F) :
    bluhmPairCompatible (fun a => bluhmQubitCompression hd (E a))
      (fun b => bluhmQubitCompression hd (F b)) := by
  obtain ⟨J, hJ, hleft, hright⟩ := h
  refine ⟨fun ab => bluhmQubitCompression hd (J ab), ⟨fun ab => ?_, ?_⟩, ?_, ?_⟩
  · exact (hJ.1 ab).submatrix (Fin.castLE hd)
  · rw [← map_sum, hJ.2, bluhmQubitCompression_one]
  · intro a
    simpa only [map_sum] using congrArg (bluhmQubitCompression hd) (hleft a)
  · intro b
    simpa only [map_sum] using congrArg (bluhmQubitCompression hd) (hright b)

theorem bluhmQubitFeasible_of_embed {d m : ℕ} (hd : 2 ≤ d)
    {E : Fin 2 → BluhmMeasurementEffect 2} {F : Fin m → BluhmMeasurementEffect 2}
    {s : ℝ}
    (hs : s ∈ bluhmPairFeasible
      (fun a => bluhmEmbedQubitEffect d 2 (E a))
      (fun b => bluhmEmbedQubitEffect d m (F b))) :
    s ∈ bluhmPairFeasible E F := by
  refine ⟨hs.1, ?_⟩
  simpa only [bluhmQubitCompression_noise, bluhmQubitCompression_embed]
    using bluhmQubitCompression_compatible hd hs.2

theorem bluhmHadamardIsPOVM : bluhmIsPOVM bluhmHadamardEffect := by
  refine ⟨fun a => ?_, ?_⟩
  · let v (i : Fin 2) : ℂ := if a.val = 0 ∨ i.val = 0 then 1 else -1
    have heffect : bluhmHadamardEffect a =
        (1 / 2 : ℝ) • Matrix.vecMulVec v (star v) := by
      ext i j
      fin_cases a <;> fin_cases i <;> fin_cases j <;>
        norm_num [bluhmHadamardEffect, v, Matrix.vecMulVec_apply, Complex.real_smul]
    rw [heffect]
    exact (Matrix.posSemidef_vecMulVec_self_star v).smul (by norm_num)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_two, Matrix.sum_apply, bluhmHadamardEffect, Matrix.one_apply]

theorem bluhmComputationalIsPOVM {m : ℕ} (hm : 2 ≤ m) :
    bluhmIsPOVM (bluhmComputationalEffect (m := m)) := by
  let b0 : Fin m := ⟨0, by omega⟩
  let b1 : Fin m := ⟨1, by omega⟩
  let f (b : Fin m) (i : Fin 2) : ℂ :=
    if b = b0 ∧ i = 1 ∨ b = b1 ∧ i = 0 then 1 else 0
  have heffect (b : Fin m) : bluhmComputationalEffect b = Matrix.diagonal (f b) := by
    ext i j
    have hb0 : b = b0 ↔ b.val = 0 := Fin.ext_iff
    have hb1 : b = b1 ↔ b.val = 1 := Fin.ext_iff
    fin_cases i <;> fin_cases j <;>
      simp [bluhmComputationalEffect, f, hb0, hb1]
  refine ⟨fun b => ?_, ?_⟩
  · rw [heffect]
    exact .diagonal (fun i => by unfold f; split_ifs <;> norm_num)
  · ext i j
    rw [Matrix.sum_apply]
    simp only [heffect]
    fin_cases i <;> fin_cases j <;> simp [f]

theorem bluhmBlockDiagonal_posSemidef {ι κ : Type} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    cases i <;> cases j <;> simp [hA.isHermitian.apply, hB.isHermitian.apply]
  · have hs : star x = Sum.elim (star (x ∘ Sum.inl)) (star (x ∘ Sum.inr)) := by
      funext i
      cases i <;> rfl
    have hx : Matrix.fromBlocks A 0 0 B *ᵥ x =
        Sum.elim (A *ᵥ (x ∘ Sum.inl)) (B *ᵥ (x ∘ Sum.inr)) := by
      rw [← Sum.elim_comp_inl_inr x, Matrix.fromBlocks_mulVec]
      simp only [Matrix.zero_mulVec, add_zero, zero_add]
    rw [hs, hx, sumElim_dotProduct_sumElim]
    exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 _)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 _)

theorem bluhmEmbedQubitEffect_posSemidef {d m : ℕ} (hd : 2 ≤ d)
    {A : BluhmMeasurementEffect 2} (hA : A.PosSemidef) :
    (bluhmEmbedQubitEffect d m A).PosSemidef := by
  let e : Fin 2 ⊕ Fin (d - 2) ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (by omega))
  have hB : ((1 / (m : ℂ)) • (1 : Matrix (Fin (d - 2)) (Fin (d - 2)) ℂ)).PosSemidef := by
    have hz : (0 : ℂ) ≤ (1 / (m : ℂ)) := by
      rw [Complex.le_def]
      simp
    exact Matrix.PosSemidef.one.smul hz
  have h : (bluhmEmbedQubitEffect d m A).submatrix e e =
      Matrix.fromBlocks A 0 0 ((1 / (m : ℂ)) • 1) := by
    ext i j
    have hright (i : Fin (d - 2)) : (e (Sum.inr i)).val = 2 + i.val := rfl
    have hL (i : Fin 2) : (e (Sum.inl i)).val < 2 := i.isLt
    have hR (i : Fin (d - 2)) : ¬(e (Sum.inr i)).val < 2 := by rw [hright]; omega
    rcases i with i | i <;> rcases j with j | j
    · have hij : (e (Sum.inl i)).val < 2 ∧ (e (Sum.inl j)).val < 2 := ⟨hL i, hL j⟩
      simp only [Matrix.submatrix_apply, bluhmEmbedQubitEffect, Matrix.of_apply,
        dite_eq_left hij, Matrix.fromBlocks_apply₁₁]
      rfl
    · have hne : e (Sum.inl i) ≠ e (Sum.inr j) := by simp
      have hij : ¬((e (Sum.inl i)).val < 2 ∧ (e (Sum.inr j)).val < 2) := fun h => hR j h.2
      simp only [Matrix.submatrix_apply, bluhmEmbedQubitEffect, Matrix.of_apply,
        dite_eq_right hij, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
        Matrix.one_apply_ne hne, smul_zero, Matrix.zero_apply]
    · have hne : e (Sum.inr i) ≠ e (Sum.inl j) := by simp
      have hij : ¬((e (Sum.inr i)).val < 2 ∧ (e (Sum.inl j)).val < 2) := fun h => hR i h.1
      simp only [Matrix.submatrix_apply, bluhmEmbedQubitEffect, Matrix.of_apply,
        dite_eq_right hij, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply,
        Matrix.one_apply_ne hne, smul_zero, Matrix.zero_apply]
    · have hij : ¬((e (Sum.inr i)).val < 2 ∧ (e (Sum.inr j)).val < 2) := fun h => hR i h.1
      simp only [Matrix.submatrix_apply, bluhmEmbedQubitEffect, Matrix.of_apply,
        dite_eq_right hij, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
        Matrix.one_apply, e.injective.eq_iff, Sum.inr.injEq]
  exact (Matrix.posSemidef_submatrix_equiv e).mp (h ▸ bluhmBlockDiagonal_posSemidef hA hB)

theorem bluhmEmbedQubitIsPOVM {d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m)
    {M : Fin m → BluhmMeasurementEffect 2} (hM : bluhmIsPOVM M) :
    bluhmIsPOVM (fun a => bluhmEmbedQubitEffect d m (M a)) := by
  refine ⟨fun a => bluhmEmbedQubitEffect_posSemidef hd (hM.1 a), ?_⟩
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : i.val < 2 ∧ j.val < 2
  · simp only [bluhmEmbedQubitEffect, Matrix.of_apply, dite_eq_left hij]
    simpa [Matrix.sum_apply, Matrix.one_apply, Fin.ext_iff] using
      congrArg (fun A : BluhmMeasurementEffect 2 => A ⟨i.val, hij.1⟩ ⟨j.val, hij.2⟩) hM.2
  · have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [bluhmEmbedQubitEffect, Matrix.of_apply, dite_eq_right hij]
    simp [nsmul_eq_mul, Matrix.smul_apply, hmC]

theorem bluhmEmbeddedHadamardIsPOVM {d : ℕ} (hd : 2 ≤ d) :
    bluhmIsPOVM (fun a => bluhmEmbedQubitEffect d 2 (bluhmHadamardEffect a)) :=
  bluhmEmbedQubitIsPOVM hd (by decide) bluhmHadamardIsPOVM

theorem bluhmEmbeddedComputationalIsPOVM {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    bluhmIsPOVM (fun b : Fin (k + 1) =>
      bluhmEmbedQubitEffect d (k + 1) (bluhmComputationalEffect b)) :=
  bluhmEmbedQubitIsPOVM hd (by omega) (bluhmComputationalIsPOVM (by omega))
