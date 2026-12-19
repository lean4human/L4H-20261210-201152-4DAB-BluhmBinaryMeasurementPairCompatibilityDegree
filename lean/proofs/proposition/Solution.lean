import Target
import BinaryCompatibility

private theorem feasible_bddAbove {d k : ℕ}
    (E : Fin 2 → BluhmMeasurementEffect d) (F : Fin (k+1) → BluhmMeasurementEffect d) :
    BddAbove (bluhmPairFeasible E F) := ⟨1, fun _ h => h.1.2⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro d k hd hk
  let c := Bluhm4DAB.threshold k
  let E (i : Fin 2) := bluhmEmbedQubitEffect d 2 (bluhmHadamardEffect i)
  let F (j : Fin (k+1)) := bluhmEmbedQubitEffect d (k+1) (bluhmComputationalEffect j)
  change IsLeast (bluhmPairCompatibilityDegrees d (k+1)) c ∧
    bluhmIsPOVM E ∧ bluhmIsPOVM F ∧ IsGreatest (bluhmPairFeasible E F) c
  have hE := bluhmEmbeddedHadamardIsPOVM hd
  have hF := bluhmEmbeddedComputationalIsPOVM hd hk
  have hgreatest := Bluhm4DAB.specified_pair_greatest hd hk
  refine ⟨⟨?_, ?_⟩, hE, hF, hgreatest⟩
  · refine ⟨E,F,hE,hF,le_antisymm ?_ ?_⟩
    · exact csSup_le ⟨c,hgreatest.1⟩ hgreatest.2
    · exact le_csSup (feasible_bddAbove E F) hgreatest.1
  · rintro t ⟨E',F',hE',hF',rfl⟩
    exact le_csSup (feasible_bddAbove E' F')
      (Bluhm4DAB.any_pair_feasible hk hE' hF')
