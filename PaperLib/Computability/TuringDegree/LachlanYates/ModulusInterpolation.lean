module

public import PaperLib.Computability.TuringDegree.CEDegree
public import PaperLib.Computability.TuringDegree.SettlingModulus

import TauCeti.Computability.Approximation.CEDegree
import TauCeti.Computability.Approximation.Instability
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn

/-!
# Agreement-Stage Modulus Interpolation and Lachlan's C.E. Lower-Bound Lemma

This module proves Lemma 18 and Theorem 4 of A. H. Lachlan (1966): whenever `U` and `V` are
computably enumerable sets and `A : Set ℕ` satisfies `A ≤ᵀ U` and `A ≤ᵀ V`, synchronizing
uniformly computable Boolean approximations to `A` along their pointwise agreement stages yields
a single uniformly computable approximation whose convergence is governed simultaneously by both a
`U`-computable modulus and a `V`-computable modulus. Its instability set `W` is therefore a
computably enumerable set satisfying `A ≤ᵀ W`, `W ≤ᵀ U`, and `W ≤ᵀ V`. Consequently, any greatest
lower bound `A` of `U` and `V` among set Turing degrees (or even among c.e. lower bounds) has
computably enumerable Turing degree.

## Main declarations

- `TuringDegree.LachlanYates.exists_agreement_stage`: existence of arbitrarily large agreement
  stages between two Boolean modulus approximations to `A`.
- `TuringDegree.LachlanYates.agreementStage`, `TuringDegree.LachlanYates.agreementApprox`:
  synchronized agreement-stage selector and `{0, 1}`-valued approximation, with uniform
  computability and bilateral modulus preservation.
- `TuringDegree.LachlanYates.exists_rePred_turingReducible_between`: Lachlan's c.e. lower-bound
  interpolation theorem (`A ≤ᵀ W`, `W ≤ᵀ U`, `W ≤ᵀ V` with `W` c.e.).
- `TuringDegree.LachlanYates.exists_rePred_not_turingReducible_of_not_isCE`: Lachlan's Lemma 18
  contrapositive witnessing a c.e. lower bound `W ≤ᵀ U, V` with `¬ (W ≤ᵀ A)` whenever `deg(A)` is
  not c.e.
- `TuringDegree.LachlanYates.isCE_ofSet_of_rePred_of_forall_turingReducible`: c.e.-degree collapse
  for greatest lower bounds of pairs of c.e. sets.
-/

@[expose] public section

open scoped Computability
open TauCeti.Approximation PaperLib.Approximation

namespace TuringDegree.LachlanYates

private lemma bool_eq_of_cond_one_zero_eq {b₁ b₂ : Bool}
    (h : cond b₁ (1 : ℕ) 0 = cond b₂ (1 : ℕ) 0) : b₁ = b₂ := by
  cases b₁
  · cases b₂
    · rfl
    · cases h
  · cases b₂
    · cases h
    · rfl

/-- If `pU` and `pV` are Boolean stage approximations to `A.indicator 1` with moduli `mU` and
`mV`, then for every threshold `k` and input `x` there exists a stage `s ≥ k` at which
`pU s x = pV s x`. -/
theorem exists_agreement_stage {A : Set ℕ} {pU pV : ℕ → ℕ → Bool} {mU mV : ℕ → ℕ}
    (hmodU : IsModulus (fun s x ↦ cond (pU s x) (1 : ℕ) 0) (A.indicator 1) mU)
    (hmodV : IsModulus (fun s x ↦ cond (pV s x) (1 : ℕ) 0) (A.indicator 1) mV)
    (kx : ℕ × ℕ) :
    ∃ s : ℕ, kx.1 ≤ s ∧ pU s kx.2 = pV s kx.2 := by
  let s : ℕ := max kx.1 (max (mU kx.2) (mV kx.2))
  have hsU : mU kx.2 ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
  have hsV : mV kx.2 ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
  have heqU := isModulus_iff.mp hmodU kx.2 s hsU
  have heqV := isModulus_iff.mp hmodV kx.2 s hsV
  exact ⟨s, le_max_left _ _, bool_eq_of_cond_one_zero_eq (heqU.trans heqV.symm)⟩

/-- Least stage `s ≥ k` at which two Boolean stage approximations `pU` and `pV` agree at `x`. -/
noncomputable def agreementStage (pU pV : ℕ → ℕ → Bool)
    (hex : ∀ kx : ℕ × ℕ, ∃ s : ℕ, kx.1 ≤ s ∧ pU s kx.2 = pV s kx.2)
    (k x : ℕ) : ℕ :=
  Nat.find (hex (k, x))

/-- Definitional unfolding of `agreementStage`. -/
theorem agreementStage_def (pU pV : ℕ → ℕ → Bool)
    (hex : ∀ kx : ℕ × ℕ, ∃ s : ℕ, kx.1 ≤ s ∧ pU s kx.2 = pV s kx.2)
    (k x : ℕ) :
    agreementStage pU pV hex k x = Nat.find (hex (k, x)) := rfl

/-- The synchronized stage `agreementStage pU pV hex k x` is at least `k`. -/
theorem le_agreementStage (pU pV : ℕ → ℕ → Bool)
    (hex : ∀ kx : ℕ × ℕ, ∃ s : ℕ, kx.1 ≤ s ∧ pU s kx.2 = pV s kx.2)
    (k x : ℕ) :
    k ≤ agreementStage pU pV hex k x :=
  (Nat.find_spec (hex (k, x))).1

/-- At `agreementStage pU pV hex k x`, `pU` and `pV` take the same Boolean value on `x`. -/
theorem apply_agreementStage_eq (pU pV : ℕ → ℕ → Bool)
    (hex : ∀ kx : ℕ × ℕ, ∃ s : ℕ, kx.1 ≤ s ∧ pU s kx.2 = pV s kx.2)
    (k x : ℕ) :
    pU (agreementStage pU pV hex k x) x = pV (agreementStage pU pV hex k x) x :=
  (Nat.find_spec (hex (k, x))).2

/-- Uniform computability of `agreementStage` when `pU` and `pV` are uniformly computable. -/
theorem computable₂_agreementStage {pU pV : ℕ → ℕ → Bool}
    (hpU : Computable₂ pU) (hpV : Computable₂ pV)
    (hex : ∀ kx : ℕ × ℕ, ∃ s : ℕ, kx.1 ≤ s ∧ pU s kx.2 = pV s kx.2) :
    Computable₂ (agreementStage pU pV hex) := by
  have hle : ComputablePred fun q : (ℕ × ℕ) × ℕ ↦ q.1.1 ≤ q.2 :=
    (Primrec.nat_le.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).computablePred
  have heq : ComputablePred fun q : (ℕ × ℕ) × ℕ ↦ pU q.2 q.1.2 = pV q.2 q.1.2 :=
    (Primrec.eq.decide.to_comp.comp
      (hpU.comp Computable.snd (Computable.snd.comp Computable.fst))
      (hpV.comp Computable.snd (Computable.snd.comp Computable.fst))).computablePred
  exact (Computable.find (hle.and heq) hex).of_eq fun ⟨_, _⟩ ↦ rfl

attribute [irreducible] agreementStage

/-- Synchronized `{0, 1}`-valued approximation sampling `pU` (equivalently `pV`) at
`agreementStage pU pV hex k x`. -/
noncomputable def agreementApprox (pU pV : ℕ → ℕ → Bool)
    (hex : ∀ kx : ℕ × ℕ, ∃ s : ℕ, kx.1 ≤ s ∧ pU s kx.2 = pV s kx.2)
    (k x : ℕ) : ℕ :=
  cond (pU (agreementStage pU pV hex k x) x) 1 0

/-- Definitional unfolding of `agreementApprox`. -/
theorem agreementApprox_def (pU pV : ℕ → ℕ → Bool)
    (hex : ∀ kx : ℕ × ℕ, ∃ s : ℕ, kx.1 ≤ s ∧ pU s kx.2 = pV s kx.2)
    (k x : ℕ) :
    agreementApprox pU pV hex k x = cond (pU (agreementStage pU pV hex k x) x) 1 0 := rfl

/-- Uniform computability of `agreementApprox` when `pU` and `pV` are uniformly computable. -/
theorem computable₂_agreementApprox {pU pV : ℕ → ℕ → Bool}
    (hpU : Computable₂ pU) (hpV : Computable₂ pV)
    (hex : ∀ kx : ℕ × ℕ, ∃ s : ℕ, kx.1 ≤ s ∧ pU s kx.2 = pV s kx.2) :
    Computable₂ (agreementApprox pU pV hex) := by
  have htau : Computable₂ (agreementStage pU pV hex) := computable₂_agreementStage hpU hpV hex
  have hval : Computable (fun kx : ℕ × ℕ ↦ pU (agreementStage pU pV hex kx.1 kx.2) kx.2) :=
    hpU.comp htau Computable.snd
  exact (Computable.cond hval (Computable.const 1) (Computable.const 0)).of_eq fun _ ↦ rfl

/-- Any modulus `mU` for `pU` remains a modulus for `agreementApprox pU pV hex`. -/
theorem isModulus_agreementApprox_left {A : Set ℕ} {pU pV : ℕ → ℕ → Bool} {mU : ℕ → ℕ}
    (hex : ∀ kx : ℕ × ℕ, ∃ s : ℕ, kx.1 ≤ s ∧ pU s kx.2 = pV s kx.2)
    (hmodU : IsModulus (fun s x ↦ cond (pU s x) (1 : ℕ) 0) (A.indicator 1) mU) :
    IsModulus (agreementApprox pU pV hex) (A.indicator 1) mU := by
  refine isModulus_iff.mpr fun x k hk ↦ ?_
  have hle : mU x ≤ agreementStage pU pV hex k x :=
    hk.trans (le_agreementStage pU pV hex k x)
  rw [agreementApprox_def]
  exact isModulus_iff.mp hmodU x (agreementStage pU pV hex k x) hle

/-- Any modulus `mV` for `pV` also serves as a modulus for `agreementApprox pU pV hex`. -/
theorem isModulus_agreementApprox_right {A : Set ℕ} {pU pV : ℕ → ℕ → Bool} {mV : ℕ → ℕ}
    (hex : ∀ kx : ℕ × ℕ, ∃ s : ℕ, kx.1 ≤ s ∧ pU s kx.2 = pV s kx.2)
    (hmodV : IsModulus (fun s x ↦ cond (pV s x) (1 : ℕ) 0) (A.indicator 1) mV) :
    IsModulus (agreementApprox pU pV hex) (A.indicator 1) mV := by
  refine isModulus_iff.mpr fun x k hk ↦ ?_
  have hle : mV x ≤ agreementStage pU pV hex k x :=
    hk.trans (le_agreementStage pU pV hex k x)
  rw [agreementApprox_def, apply_agreementStage_eq pU pV hex k x]
  exact isModulus_iff.mp hmodV x (agreementStage pU pV hex k x) hle

/-- **Lachlan's C.E. Lower-Bound Interpolation Theorem (1966, Lemma 18)**: for any computably
enumerable sets `U, V : Set ℕ` and any set `A : Set ℕ` satisfying `A ≤ᵀ U` and `A ≤ᵀ V`, there
exists a computably enumerable set `W : Set ℕ` such that `A ≤ᵀ W`, `W ≤ᵀ U`, and `W ≤ᵀ V`. -/
theorem exists_rePred_turingReducible_between {U V A : Set ℕ}
    (hU : REPred (· ∈ U)) (hV : REPred (· ∈ V))
    (hAU : A.oracle ≤ᵀ U.oracle) (hAV : A.oracle ≤ᵀ V.oracle) :
    ∃ W : Set ℕ, REPred (· ∈ W) ∧
      A.oracle ≤ᵀ W.oracle ∧ W.oracle ≤ᵀ U.oracle ∧ W.oracle ≤ᵀ V.oracle := by
  obtain ⟨pU, mU, hpU, hmU, hmodU⟩ :=
    (turingReducible_iff_exists_bool_isModulus_of_rePred hU).mp hAU
  obtain ⟨pV, mV, hpV, hmV, hmodV⟩ :=
    (turingReducible_iff_exists_bool_isModulus_of_rePred hV).mp hAV
  have hex := exists_agreement_stage hmodU hmodV
  let f : ℕ → ℕ → ℕ := agreementApprox pU pV hex
  have hf : Computable₂ f := computable₂_agreementApprox hpU hpV hex
  have hmodfU : IsModulus f (A.indicator 1) mU := isModulus_agreementApprox_left hex hmodU
  have hmodfV : IsModulus f (A.indicator 1) mV := isModulus_agreementApprox_right hex hmodV
  let W : Set ℕ := instabilitySet f
  have hW_re : REPred (· ∈ W) := rePred_mem_instabilitySet hf
  have hWU : W.oracle ≤ᵀ U.oracle := hmodfU.instabilitySet_turingReducible hf hmU
  have hWV : W.oracle ≤ᵀ V.oracle := hmodfV.instabilitySet_turingReducible hf hmV
  have hAW : A.oracle ≤ᵀ W.oracle :=
    (A.turingReducible_iff_computableIn_indicator W.oracle).mpr
      (hmodfU.converges.computableIn_of_instabilitySet hf.computableIn
        (RecursiveIn.oracle W.oracle rfl))
  exact ⟨W, hW_re, hAW, hWU, hWV⟩

/-- **Contrapositive form of Lachlan's Lemma 18**: if `U` and `V` are c.e. sets, `A ≤ᵀ U`,
`A ≤ᵀ V`, and `TuringDegree.ofSet A` is not a c.e. Turing degree, then there exists a c.e. set `W`
satisfying `W ≤ᵀ U`, `W ≤ᵀ V`, and `¬ (W ≤ᵀ A)`. -/
theorem exists_rePred_not_turingReducible_of_not_isCE {U V A : Set ℕ}
    (hU : REPred (· ∈ U)) (hV : REPred (· ∈ V))
    (hAU : A.oracle ≤ᵀ U.oracle) (hAV : A.oracle ≤ᵀ V.oracle)
    (hnotCE : ¬ (TuringDegree.ofSet A).IsCE) :
    ∃ W : Set ℕ, REPred (· ∈ W) ∧
      W.oracle ≤ᵀ U.oracle ∧ W.oracle ≤ᵀ V.oracle ∧ ¬ (W.oracle ≤ᵀ A.oracle) := by
  obtain ⟨W, hW_re, hAW, hWU, hWV⟩ := exists_rePred_turingReducible_between hU hV hAU hAV
  refine ⟨W, hW_re, hWU, hWV, fun hWA ↦ hnotCE ?_⟩
  exact TuringDegree.isCE_iff.mpr ⟨W, hW_re, TuringDegree.ofSet_eq_ofSet_iff.mpr ⟨hWA, hAW⟩⟩

/-- **C.E.-Degree Collapse for Greatest Lower Bounds of C.E. Sets**: if `U` and `V` are c.e. sets,
`A ≤ᵀ U`, `A ≤ᵀ V`, and every c.e. common lower bound `W` of `U` and `V` is Turing reducible to
`A`, then `TuringDegree.ofSet A` is a c.e. Turing degree. -/
theorem isCE_ofSet_of_rePred_of_forall_turingReducible {U V A : Set ℕ}
    (hU : REPred (· ∈ U)) (hV : REPred (· ∈ V))
    (hAU : A.oracle ≤ᵀ U.oracle) (hAV : A.oracle ≤ᵀ V.oracle)
    (hglb : ∀ W : Set ℕ, REPred (· ∈ W) → W.oracle ≤ᵀ U.oracle → W.oracle ≤ᵀ V.oracle →
      W.oracle ≤ᵀ A.oracle) :
    (TuringDegree.ofSet A).IsCE := by
  obtain ⟨W, hW_re, hAW, hWU, hWV⟩ := exists_rePred_turingReducible_between hU hV hAU hAV
  have hWA : W.oracle ≤ᵀ A.oracle := hglb W hW_re hWU hWV
  exact TuringDegree.isCE_iff.mpr ⟨W, hW_re, TuringDegree.ofSet_eq_ofSet_iff.mpr ⟨hWA, hAW⟩⟩

end TuringDegree.LachlanYates
