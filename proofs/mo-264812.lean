import OMAStatements.S_mo_264812

theorem OMA.solution : type_of% @OMA.S_mo_264812.main := by
  refine ⟨fun 𝕜 _ _ E _ _ _ _ _ _ _ => FiniteDimensional.of_locallyCompactSpace 𝕜, ?_⟩
  refine ⟨ℕ → ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun _ => ?_⟩
  have : Finite (ℕ → ZMod 2) := Module.finite_of_finite (ZMod 2)
  exact not_finite (ℕ → ZMod 2)
