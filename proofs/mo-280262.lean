import OMAStatements.S_mo_280262
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280262.main) := by
  intro h
  obtain ⟨L, _, _, ⟨e⟩⟩ := h ℝ ℂ
  let ε : UniversalEnvelopingAlgebra ℝ L →ₐ[ℝ] ℝ := UniversalEnvelopingAlgebra.lift ℝ 0
  let ψ : ℂ →ₐ[ℝ] ℝ := ε.comp e.symm.toAlgHom
  have h1 : ψ Complex.I * ψ Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  nlinarith [mul_self_nonneg (ψ Complex.I)]
