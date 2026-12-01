import OMAStatements.S_oeis_a340739

open OMA.S_oeis_a340739 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a340739.main) := fun h => h 1 le_rfl <| Set.finite_empty.subset fun n ⟨hn, ha⟩ => (by
  unfold a at ha
  obtain ⟨-, hm⟩ := ha ▸ Nat.sInf_mem (Nat.nonempty_of_pos_sInf (by omega))
  simp only [Function.iterate_one, f] at hm
  rcases le_or_gt 2 (padicValNat 2 (3 * x n + 1)) with h | h
  · have := (pow_dvd_pow 2 h).trans pow_padicValNat_dvd
    unfold x at this; split_ifs at this <;> omega
  · interval_cases padicValNat 2 (3 * x n + 1) <;> unfold x at hm <;> split_ifs at hm <;> omega : False)
