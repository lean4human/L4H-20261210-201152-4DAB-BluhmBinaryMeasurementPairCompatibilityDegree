import Dilation
import JointConstruction
import ProjectionTrace
import QubitEmbedding
import SharpQubit
import SupportSeparation

open Matrix
open scoped ComplexOrder

namespace Bluhm4DAB

/-- The lower bound for a projective second measurement. -/
theorem projection_pair_at_threshold {d k : ℕ} (hk : 1 ≤ k)
    (E : Fin 2 → BluhmMeasurementEffect d)
    (F : Fin (k+1) → BluhmMeasurementEffect d)
    (hE : bluhmIsPOVM E) (hF : bluhmIsPOVM F)
    (hF2 : ∀ j, F j * F j = F j) :
    bluhmPairCompatible (bluhmNoisyPOVM (threshold k) E) (bluhmNoisyPOVM (threshold k) F) := by
  let s := threshold k
  let a := noise (k+1) s
  let u := Real.sqrt a
  let v := Real.sqrt (a+s)
  let δ := v-u
  let C : BluhmMeasurementEffect d := (2 : ℝ) • E 0 - 1
  let B := bluhmNoisyPOVM s F
  have hs : s ∈ Set.Icc 0 1 := threshold_mem_Icc hk
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hs.2) (Nat.cast_nonneg _)
  have huv : u ≤ v := Real.sqrt_le_sqrt (by linarith only [hs.1])
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u^2 = a := Real.sq_sqrt ha
  have hv2 : v^2 = a+s := Real.sq_sqrt (add_nonneg ha hs.1)
  have hδ : 0 ≤ δ := sub_nonneg.mpr huv
  have hcoeff : 2*u*δ+δ^2 = s := by dsimp only [δ]; nlinarith only [hu2,hv2]
  have hroot : Real.sqrt (a*(a+s)) = u*v := Real.sqrt_mul ha _
  have hbudget : s = ((k : ℝ)+1)*u^2+2*u*δ := by
    have h := threshold_visibility_identity hk
    change 2*Real.sqrt (a*(a+s))+((k : ℝ)-1)*a = s at h
    rw [hroot] at h
    rw [hu2]
    dsimp only [δ]
    nlinarith only [h,hu2]
  have hC : (C : BluhmMeasurementEffect d).IsHermitian := by
    dsimp only [C]
    exact ((hE.1 0).isHermitian.smul (by simp)).sub Matrix.isHermitian_one
  have hEc : ((1 : BluhmMeasurementEffect d) - E 0).PosSemidef := by
    have h := hE.2
    rw [Fin.sum_univ_two] at h
    rw [← h, add_sub_cancel_left]
    exact hE.1 1
  have ⟨hCp,hCm⟩ := binary_effect_contraction (E 0) (hE.1 0) hEc
  have hB (j : Fin (k+1)) : (B j).PosSemidef := by
    rw [show B j = _ from noisyPOVM_eq s F j]
    exact ((hF.1 j).smul hs.1).add (Matrix.PosSemidef.one.smul ha)
  have hSupport (X : BluhmMeasurementEffect d) (hX : X.IsHermitian) :
      ∃ K : Fin (k+1) → BluhmMeasurementEffect d,
        (∀ j, (B j-K j).PosSemidef ∧ (B j+K j).PosSemidef) ∧
        (X * (s • C)).trace.re ≤ (X * (∑ j, K j)).trace.re := by
    have hscale : s ≤ (Fintype.card (Fin (k+1)) : ℝ)*u^2+2*u*δ := by
      simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hbudget.le
    obtain ⟨K,hK,hPair⟩ := projection_family_support F (fun j => (hF.1 j).isHermitian)
      hF2 hF.2 u δ s hu hδ hs.1 hscale C hCp hCm X hX
    refine ⟨K, fun j => ?_, hPair⟩
    rw [show B j = _ from noisyPOVM_eq s F j]
    simpa only [hu2,hcoeff,add_comm (a • (1 : BluhmMeasurementEffect d)) (s • F j)] using
      (hK j).symm
  obtain ⟨K, hK, hSum⟩ := bluhm_exists_sum_of_trace_support B hB (s • C)
    (hC.smul (show IsSelfAdjoint s from star_trivial s)) hSupport
  exact joint_of_interval_sum E F hE hF s K hK hSum

theorem any_pair_feasible {d k : ℕ} (hk : 1 ≤ k)
    {E : Fin 2 → BluhmMeasurementEffect d}
    {F : Fin (k+1) → BluhmMeasurementEffect d}
    (hE : bluhmIsPOVM E) (hF : bluhmIsPOVM F) :
    threshold k ∈ bluhmPairFeasible E F := by
  refine ⟨threshold_mem_Icc hk, ?_⟩
  exact bluhm_compatible_of_projection_pairs (threshold k)
    (fun _ E F hE hF hF2 => projection_pair_at_threshold hk E F hE hF hF2) hE hF

theorem specified_pair_greatest {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    IsGreatest (bluhmPairFeasible
      (fun i => bluhmEmbedQubitEffect d 2 (bluhmHadamardEffect i))
      (fun j : Fin (k+1) => bluhmEmbedQubitEffect d (k+1) (bluhmComputationalEffect j)))
      (threshold k) := by
  refine ⟨any_pair_feasible hk (bluhmEmbeddedHadamardIsPOVM hd)
    (bluhmEmbeddedComputationalIsPOVM hd hk), ?_⟩
  intro s hs
  have hqubit := bluhmQubitFeasible_of_embed hd (E := bluhmHadamardEffect)
    (F := @bluhmComputationalEffect (k+1)) hs
  exact qubit_feasible_le hk hqubit.1 hqubit.2

end Bluhm4DAB
