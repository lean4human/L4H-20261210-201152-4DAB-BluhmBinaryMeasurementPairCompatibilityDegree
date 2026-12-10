import Mathlib

open scoped BigOperators ComplexOrder

abbrev BluhmMeasurementEffect (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- A finite complex POVM. -/
def bluhmIsPOVM {d : ℕ} {Ω : Type} [Fintype Ω]
    (M : Ω → BluhmMeasurementEffect d) : Prop :=
  (∀ a, (M a).PosSemidef) ∧ ∑ a, M a = 1

/-- The two noisy POVMs must be marginals of the same joint POVM. -/
def bluhmPairCompatible {d m : ℕ}
    (E : Fin 2 → BluhmMeasurementEffect d)
    (F : Fin m → BluhmMeasurementEffect d) : Prop :=
  ∃ J : Fin 2 × Fin m → BluhmMeasurementEffect d,
    bluhmIsPOVM J ∧
      (∀ a, E a = ∑ b, J (a, b)) ∧
      (∀ b, F b = ∑ a, J (a, b))

noncomputable def bluhmNoisyPOVM {d m : ℕ} (s : ℝ)
    (M : Fin m → BluhmMeasurementEffect d) : Fin m → BluhmMeasurementEffect d :=
  fun a => s • M a + (1 - s) • ((1 / (m : ℂ)) • (1 : BluhmMeasurementEffect d))

noncomputable def bluhmPairFeasible {d m : ℕ}
    (E : Fin 2 → BluhmMeasurementEffect d)
    (F : Fin m → BluhmMeasurementEffect d) : Set ℝ :=
  {s | s ∈ Set.Icc 0 1 ∧ bluhmPairCompatible (bluhmNoisyPOVM s E) (bluhmNoisyPOVM s F)}

noncomputable def bluhmPairCompatibilityDegree {d m : ℕ}
    (E : Fin 2 → BluhmMeasurementEffect d)
    (F : Fin m → BluhmMeasurementEffect d) : ℝ :=
  sSup (bluhmPairFeasible E F)

def bluhmPairCompatibilityDegrees (d m : ℕ) : Set ℝ :=
  {t | ∃ (E : Fin 2 → BluhmMeasurementEffect d) (F : Fin m → BluhmMeasurementEffect d),
    bluhmIsPOVM E ∧ bluhmIsPOVM F ∧ bluhmPairCompatibilityDegree E F = t}

/-- Use the leading qubit block and the uniform effect on the orthogonal complement. -/
noncomputable def bluhmEmbedQubitEffect (d m : ℕ) (A : BluhmMeasurementEffect 2) :
    BluhmMeasurementEffect d :=
  let uniform := (1 / (m : ℂ)) • (1 : BluhmMeasurementEffect d)
  Matrix.of fun i j =>
    if h : i.val < 2 ∧ j.val < 2 then A ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
    else uniform i j

/-- The two Hadamard projections in the order printed in Conjecture 6.6. -/
noncomputable def bluhmHadamardEffect (a : Fin 2) : BluhmMeasurementEffect 2 :=
  Matrix.of fun i j => if a.val = 0 ∨ i = j then (1 / 2 : ℂ) else -(1 / 2 : ℂ)

/-- The projections onto the second and first coordinate, followed by zero effects. -/
noncomputable def bluhmComputationalEffect {m : ℕ} (b : Fin m) : BluhmMeasurementEffect 2 :=
  Matrix.of fun i j =>
    if (b.val = 0 ∧ i.val = 1 ∧ j.val = 1) ∨ (b.val = 1 ∧ i.val = 0 ∧ j.val = 0) then 1
    else 0

/-- Bluhm, Evert, Klep, Magron and Nechita, Conjecture 6.6. -/
def wishpool_target_prop : Prop :=
  ∀ (d k : ℕ), 2 ≤ d → 1 ≤ k →
    let c := ((k : ℝ) - 1 + Real.sqrt ((k : ℝ) + 1)) / (2 * (k : ℝ))
    let E : Fin 2 → BluhmMeasurementEffect d :=
      fun a => bluhmEmbedQubitEffect d 2 (bluhmHadamardEffect a)
    let F : Fin (k + 1) → BluhmMeasurementEffect d :=
      fun b => bluhmEmbedQubitEffect d (k + 1) (bluhmComputationalEffect b)
    IsLeast (bluhmPairCompatibilityDegrees d (k + 1)) c ∧
      bluhmIsPOVM E ∧ bluhmIsPOVM F ∧ IsGreatest (bluhmPairFeasible E F) c
