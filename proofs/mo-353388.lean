import OMAStatements.S_mo_353388
import Mathlib

open OMA.S_mo_353388 in
theorem OMA.solution : type_of% @OMA.S_mo_353388.main := by
  constructor
  · intro p q r hp hq hr
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hpow : 1 ≤ p^2 := by nlinarith
    have hsub := Nat.sub_add_cancel hpow
    constructor
    · intro h
      have hlt : q < r := by
        by_contra! hn
        have hs := Nat.pow_le_pow_left hn 2
        nlinarith
      refine ⟨r-q, r+q, by omega, by omega, ?_, by omega, by omega, by omega⟩
      have hd := Nat.sub_add_cancel hlt.le
      nlinarith [congrArg (fun t : ℕ => t * (r+q)) hd]
    · rintro ⟨d,e,hd,hde,hprod,hpar,hq',hr'⟩
      have he : e = q+r := by omega
      have hd' : d + q = r := by omega
      nlinarith [congrArg (fun t : ℕ => t * (q+r)) hd',
        congrArg (fun t : ℕ => d*t) he]
  · decide
