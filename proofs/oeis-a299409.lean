import OMAStatements.S_oeis_a299409
import Mathlib

open OMA.S_oeis_a299409 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a299409.main) := by
  intro h
  have := (h 0).1.1
  push_cast at this
  have h0 : (0 : ℤ) ≤ (a 0 : ℤ) := by positivity
  omega
