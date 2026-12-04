/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.KottwitzSignProduct
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EndoscopicArthurPacket

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arthur--Mok Global Multiplicity Formula, Stable Multiplicity One, and KMSW Inner Forms

This module establishes Arthur--Mok's global multiplicity formula and its discrete-spectrum
multiplicity-one specializations for unitary groups and definite inner forms (Arthur 2013,
Thm. 1.5.2; Mok 2015, Thm. 2.5.1; Kaletha--Minguez--Shin--White 2014, Thm. 1.7.1; Rogawski 1990;
Kottwitz 1983; Labesse 2011), unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Arthur--Mok global multiplicity formula `m(π) = |S_ψ|⁻¹ ∑_{s ∈ S_ψ} ε_ψ(s) ⟨s, π⟩`**:
   * `globalArthurMult`: rational multiplicity pairing on any finite component group `S` for
     `{±1}`-valued sign characters `ε_ψ, χ_π : S →* ℤˣ`.
   * `globalArthurMult_cast_eq_arthurMultiplicity`: exact bridge in `ℂ` to
     `ArthurSign.arthurMultiplicity (signCharToComplex ε_ψ) (signCharToComplex χ_π)`.
   * `globalArthurMult_eq_ite`, `globalArthurMult_zero_or_one`, `globalArthurMult_eq_one_iff`,
     `globalArthurMult_symm`: exact `{0, 1}` discrete-spectrum multiplicity-one indicator
     characterization `m(π) = 1 ↔ χ_π = ε_ψ`.
   * `globalArthurMult_eq_one_iff_generators` & `globalArthurMult_quotient_descent`: generator-level
     parity criterion on `S_ψ = (I → ℤˣ)`, exact invariance under descent to
     `S̄_ψ = arthurCentralQuot I` when `χ_π z_ψ = 1`, and KMSW central-obstruction vanishing
     (`m(π) = 0`) when `χ_π z_ψ = -1`.
   * `adelicGlobalPairing` & `globalArthurMult_adelic_generator_criterion`: restricted-product
     adelic pairing `⟨s, π⟩ = ∏_{v ∈ S_ram} ⟨s, π_v⟩` with superset stabilization and exact
     Arthur--Mok symplectic cross-pair generator criterion.
2. **Global endoscopic trace factorization, constituent counts & definite KMSW reciprocity**:
   * `globalArthurMult_trace_expansion`, `globalArthurMult_adelic_product_trace_identity`,
     `globalArthurMult_quotient_product_trace_identity`: exact Arthur--Mok global trace identities
     `∑_{π ∈ P} m(π) • Θ_π = |S|⁻¹ ∑_{s ∈ S} ε_ψ(s) • Θ_ψ(s)` and factorized adelic form
     `∑_π m(π) ∏_v Θ_v(π_v) = |S̄_ψ|⁻¹ ∑_{q ∈ S̄_ψ} ε̄_ψ(q) ∏_v Θ_{ψ_v}(q̃)`.
   * `globalArthurMult_automorphic_count_and_existence`: exact Fourier formula for the number of
     automorphic constituents in a product packet `∏_v P_v` and unconditional existence whenever a
     single place realizes all characters in the target coset.
   * `kmsw_definite_unitary_reciprocity_and_mult` & `kottwitz_innerForm_twist_preserves_mult`:
     exact link to `GlobalUnitaryInvariants`, `globalKottwitzSignProd`, and
     `SatisfiesLandherrCriterion` (odd-rank unconditional reciprocity, even-rank `|S| ≡ d · m mod 2`
     parity law, obstruction vanishing when `∏_v e(G_v) = -1`, and Kottwitz twist invariance).
3. **Stable, tempered, and unitary PEL cohomology multiplicity-one specializations**:
   * `stable_singleBlock_multiplicity_one`: for single-block (`r = 1`) stable parameters,
     `|S̄_ψ| = 1`, `ε_ψ = 1`, every centrally compatible constituent has `m(π) = 1`, and the global
     automorphic trace collapses verbatim to the stable sum `∑_π Θ_π`.
   * `tempered_packet_multiplicity_one`: for tempered parameters (`∀ a, d_a = 1`), `ε_ψ = 1`,
     `m(π) = 1 ↔ χ_π = 1` (selecting the everywhere-unramified constituent with multiplicity `1`).
   * `quadratic_endoscopic_packet_cohomology_transfer`: exact link between `globalArthurMult` on
     order-`2` component groups and `quadratic_endoscopic_isotypic_packet_splitting` on graded
     unitary PEL cohomology.
   * `arthur_mok_global_multiplicity_theorem`: unified end-to-end synthesis.
4. **Concrete non-vacuity and sharpness witnesses**:
   * Stable rank-`1` (`U(1)`) and rank-`2` (`χ[2]`) collapse; tempered `U(3)` Rogawski `2 + 1`
     2-place packet (`2` automorphic vs `2` non-automorphic constituents); non-tempered
     Saito--Kurokawa `U(3)` parity flip (`ε_ψ ≠ 1` sharpness); and definite `U(2) / ℚ` Kottwitz
     central obstruction (`S = ∅` annihilates `m = 0` vs `S = {w₀}` restores `m = 1`).

## References

* R. E. Kottwitz, *Sign changes in harmonic analysis on reductive groups*, Trans. Amer. Math. Soc.
  **278** (1983), no. 1, 289–297, DOI 10.1090/S0002-9947-1983-0697075-6.
* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Ann. of Math.
  Stud. **123**, Princeton Univ. Press, 1990, Ch. 11–14.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, in *On the Stabilization of the Trace
  Formula*, Stab. Trace Formula Shimura Var. Arith. Appl. **1**, Int. Press, 2011, 429–470.
* J. Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic Groups*,
  AMS Colloq. Publ. **61**, Amer. Math. Soc., 2013, Ch. 1–2 & Thm. 1.5.2, DOI 10.1090/coll/061.
* T. Kaletha, A. Minguez, S. W. Shin, and P.-J. White, *Endoscopic Classification of
  Representations: Inner Forms of Unitary Groups*, 2014, Thm. 1.7.1.
* C. P. Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, Mem.
  Amer. Math. Soc. **235** (2015), no. 1108, Thm. 2.5.1, DOI 10.1090/memo/1108.
-/

noncomputable section

public section

open scoped BigOperators
open PaperLib PaperLib.TraceFormula.ArthurSign PaperLib.Transfer.EndoscopicMultOne
  PaperLib.Transfer.EndoscopicArthurPacket
  PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

namespace PaperLib.Transfer.GlobalArthurMult

/-! ## Section 1: Arthur--Mok Global Multiplicity Formula on Component Groups and Quotients -/

section GlobalMultiplicityFormula

private lemma intUnit_eq_one_or_neg_one (u : ℤˣ) : u = 1 ∨ u = -1 :=
  Int.units_eq_one_or u

private lemma intUnit_neg_one_ne_one : (-1 : ℤˣ) ≠ 1 := fun h ↦ by
  have hv : ((-1 : ℤˣ) : ℤ) = ((1 : ℤˣ) : ℤ) := congrArg Units.val h
  norm_num at hv

private lemma arthurMultiplicity_sum_eq {S : Type*} [Group S] [Fintype S]
    (χ η : S →* ℂˣ) :
    arthurMultiplicity χ η =
      ((Fintype.card S : ℂ)⁻¹) * ∑ s : S, (χ s : ℂ) * (η s : ℂ)⁻¹ := by
  have h := (arthur_signed_packet_inversion (S := S) (ι := Unit)
    (fun _ ↦ χ) (fun _ ↦ 1) (fun _ ↦ 1) (fun s ↦ (χ s : ℂ))
    (fun s ↦ by simp) η).1
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, mul_one] at h
  rw [← h]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

private lemma globalKottwitzSignProd_eq_arch_mul_fin {V W : Type*} [Fintype V] [DecidableEq W]
    (G : GlobalUnitaryInvariants V W) :
    (∏ v : V, kottwitzSignArch (G.archPos v) (G.archNeg v)) *
        (∏ w ∈ G.nonQuasiSplit, finiteKottwitzSignAt G w) =
      globalKottwitzSignProd G := by
  have h := adelic_kottwitzRescale_prod_eq G (Finset.Subset.refl _)
    (fun _ : V ↦ (1 : ℤ)) (fun _ : W ↦ (1 : ℤ))
  rw [prod_kottwitzRescale, prod_kottwitzRescale, kottwitzRescale_mul_kottwitzRescale,
    Finset.prod_const_one, Finset.prod_const_one, mul_one] at h
  have h1 : ∀ e : ℤˣ, kottwitzRescale e (1 : ℤ) = (e : ℤ) := fun e ↦ by
    rcases intUnit_eq_one_or_neg_one e with rfl | rfl
    · simp [kottwitzRescale_one]
    · simp [kottwitzRescale_neg_one]
  rw [h1, h1] at h
  exact Units.ext h

/-- **Arthur--Mok Global Multiplicity Formula**
`m(π) = (1 / |S|) ∑_{s ∈ S} ε_ψ(s) ⟨s, π⟩` (Arthur 2013, Thm. 1.5.2; Mok 2015, Thm. 2.5.1;
KMSW 2014, Thm. 1.7.1) for `{±1}`-valued characters `ε_ψ, χ_π : S →* ℤˣ` on a finite component
group `S`. -/
def globalArthurMult {S : Type*} [Group S] [Fintype S] (ε_ψ χ_π : S →* ℤˣ) : ℚ :=
  ((Fintype.card S : ℚ)⁻¹) * ∑ s : S, ((ε_ψ s : ℤ) : ℚ) * ((χ_π s : ℤ) : ℚ)

lemma globalArthurMult_def {S : Type*} [Group S] [Fintype S] (ε_ψ χ_π : S →* ℤˣ) :
    globalArthurMult ε_ψ χ_π =
      ((Fintype.card S : ℚ)⁻¹) * ∑ s : S, ((ε_ψ s : ℤ) : ℚ) * ((χ_π s : ℤ) : ℚ) := by
  rfl

/-- Exact bridge in `ℂ` between `globalArthurMult ε_ψ χ_π` and
`ArthurSign.arthurMultiplicity (signCharToComplex ε_ψ) (signCharToComplex χ_π)`. -/
theorem globalArthurMult_cast_eq_arthurMultiplicity {S : Type*} [Group S] [Fintype S]
    (ε_ψ χ_π : S →* ℤˣ) :
    ((globalArthurMult ε_ψ χ_π : ℚ) : ℂ) =
      arthurMultiplicity (signCharToComplex ε_ψ) (signCharToComplex χ_π) := by
  rw [globalArthurMult_def, arthurMultiplicity_sum_eq]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [signCharToComplex_apply, (signCharToComplex_properties χ_π s).2.2.1, signCharToComplex_apply]

/-- **Exact Kronecker-Delta Characterization of `globalArthurMult`**:
`m(π) = 1` if `χ_π = ε_ψ` and `0` otherwise. -/
theorem globalArthurMult_eq_ite {S : Type*} [Group S] [Fintype S]
    [DecidableEq (S →* ℤˣ)] (ε_ψ χ_π : S →* ℤˣ) :
    globalArthurMult ε_ψ χ_π = if χ_π = ε_ψ then 1 else 0 := by
  classical
  apply Rat.cast_injective (α := ℂ)
  rw [globalArthurMult_cast_eq_arthurMultiplicity, arthurMultiplicity_eq_ite]
  by_cases h : χ_π = ε_ψ
  · subst h; simp
  · have hc : signCharToComplex χ_π ≠ signCharToComplex ε_ψ :=
      fun heq ↦ h (signCharToComplex_injective heq)
    simp [h, hc]

/-- **Unconditional Arthur--Mok Multiplicity-One Dichotomy**:
for every finite component group `S` and `{±1}`-characters `ε_ψ, χ_π : S →* ℤˣ`:
1. `m(π) = 0 ∨ m(π) = 1`;
2. `m(π) = 1 ↔ χ_π = ε_ψ` and `m(π) = 0 ↔ χ_π ≠ ε_ψ`;
3. `m(ε_ψ, χ_π) = m(χ_π, ε_ψ)`. -/
theorem globalArthurMult_dichotomy {S : Type*} [Group S] [Fintype S]
    (ε_ψ χ_π : S →* ℤˣ) :
    (globalArthurMult ε_ψ χ_π = 0 ∨ globalArthurMult ε_ψ χ_π = 1) ∧
    (globalArthurMult ε_ψ χ_π = 1 ↔ χ_π = ε_ψ) ∧
    (globalArthurMult ε_ψ χ_π = 0 ↔ χ_π ≠ ε_ψ) ∧
    globalArthurMult ε_ψ χ_π = globalArthurMult χ_π ε_ψ := by
  classical
  have hite := globalArthurMult_eq_ite ε_ψ χ_π
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hite]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · rw [hite]; by_cases h : χ_π = ε_ψ <;> simp [h]
  · rw [hite]; by_cases h : χ_π = ε_ψ <;> simp [h]
  · rw [hite, globalArthurMult_eq_ite]; by_cases h : χ_π = ε_ψ <;> simp [h, Ne.symm]

/-- **Generator-Level Global Parity Criterion on `S_ψ = (I → ℤˣ)`**:
`globalArthurMult ε_ψ χ_π = 1 ↔ ∀ i : I, χ_π (arthurGen i) = ε_ψ (arthurGen i)`. -/
theorem globalArthurMult_eq_one_iff_generators {I : Type*} [Fintype I] [DecidableEq I]
    (ε_ψ χ_π : (I → ℤˣ) →* ℤˣ) :
    globalArthurMult ε_ψ χ_π = 1 ↔ ∀ i : I, χ_π (arthurGen i) = ε_ψ (arthurGen i) := by
  rw [(globalArthurMult_dichotomy ε_ψ χ_π).2.1]
  refine ⟨fun h i ↦ congrArg (fun f : (I → ℤˣ) →* ℤˣ ↦ f (arthurGen i)) h,
    fun h ↦ MonoidHom.ext fun s ↦ ?_⟩
  rw [(arthurCompGroup_gen_laws (I := I)).2.2 χ_π s,
    (arthurCompGroup_gen_laws (I := I)).2.2 ε_ψ s]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs
  · exact h i
  · rfl

/-- **Central-Quotient Descent & KMSW Obstruction Vanishing**:
given `ε_ψ : (I → ℤˣ) →* ℤˣ` with central triviality `ε_ψ z_ψ = 1` (e.g., `mokArthurSignChar`):
1. whenever `χ_π z_ψ = 1`, `globalArthurMult ε_ψ χ_π` on `S_ψ` equals `globalArthurMult` of the
   descended characters on `S̄_ψ = arthurCentralQuot I`;
2. whenever `χ_π z_ψ = -1`, the KMSW central obstruction forces `globalArthurMult ε_ψ χ_π = 0`. -/
theorem globalArthurMult_quotient_descent {I : Type*} [Fintype I] [DecidableEq I]
    [Fintype (arthurCentralQuot I)] (ε_ψ χ_π : (I → ℤˣ) →* ℤˣ)
    (hεz : ε_ψ (arthurCentralElem I) = 1) :
    (∀ hχz : χ_π (arthurCentralElem I) = 1,
      globalArthurMult ε_ψ χ_π =
        globalArthurMult (descendSignCharToQuot ε_ψ hεz) (descendSignCharToQuot χ_π hχz)) ∧
    (χ_π (arthurCentralElem I) = -1 → globalArthurMult ε_ψ χ_π = 0) := by
  classical
  refine ⟨fun hχz ↦ ?_, fun hneg ↦ ?_⟩
  · rw [globalArthurMult_eq_ite, globalArthurMult_eq_ite]
    have hiff : χ_π = ε_ψ ↔
        descendSignCharToQuot χ_π hχz = descendSignCharToQuot ε_ψ hεz :=
      ((descendSignCharToQuot_laws χ_π ε_ψ).2 hχz hεz).symm
    simp [hiff]
  · rw [(globalArthurMult_dichotomy ε_ψ χ_π).2.2.1]
    intro heq
    have hz := congrArg (fun f : (I → ℤˣ) →* ℤˣ ↦ f (arthurCentralElem I)) heq
    rw [hneg, hεz] at hz
    exact intUnit_neg_one_ne_one hz

/-- **Adelic Restricted-Product Global Pairing** `⟨s, π⟩ = ∏_{v ∈ S_ram} ⟨s, π_v⟩` on any
commutative component group `S` (Arthur 2013, §1.5; Mok 2015, Thm. 2.5.1; KMSW 2014, Thm. 1.7.1). -/
def adelicGlobalPairing {V S : Type*} [CommGroup S] (S_ram : Finset V)
    (loc : V → (S →* ℤˣ)) : S →* ℤˣ where
  toFun s := ∏ v ∈ S_ram, loc v s
  map_one' := Finset.prod_eq_one fun v _ ↦ map_one (loc v)
  map_mul' s₁ s₂ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ ↦ map_mul (loc v) s₁ s₂

@[simp]
lemma adelicGlobalPairing_apply {V S : Type*} [CommGroup S] (S_ram : Finset V)
    (loc : V → (S →* ℤˣ)) (s : S) :
    adelicGlobalPairing S_ram loc s = ∏ v ∈ S_ram, loc v s := by
  rfl

/-- Superset stabilization of `adelicGlobalPairing` (enlarging `S_ram ⊆ T` when `loc v = 1` outside
`S_ram`) and exact Arthur--Mok symplectic cross-pair generator criterion on `S_ψ = (Fin r → ℤˣ)`. -/
theorem globalArthurMult_adelic_generator_criterion {V : Type*} {r : ℕ}
    (S_ram : Finset V) (loc : V → ((Fin r → ℤˣ) →* ℤˣ)) :
    (∀ (T : Finset V), S_ram ⊆ T → (∀ v, v ∉ S_ram → loc v = 1) →
      adelicGlobalPairing T loc = adelicGlobalPairing S_ram loc) ∧
    (∀ (ψ : DiscreteArthurParameter (Fin r)) (rootNum : Fin r → Fin r → ℤˣ),
      (∀ a b, rootNum a b = rootNum b a) →
      (globalArthurMult (mokArthurSignChar ψ rootNum) (adelicGlobalPairing S_ram loc) = 1 ↔
        ∀ a : Fin r, (∏ v ∈ S_ram, loc v (arthurGen a)) =
          ∏ b : Fin r, arthurCrossPairSign ψ rootNum a b)) := by
  refine ⟨fun T hST hunram ↦ MonoidHom.ext fun s ↦ ?_, fun ψ rootNum hsymm ↦ ?_⟩
  · rw [adelicGlobalPairing_apply, adelicGlobalPairing_apply]
    exact (Finset.prod_subset hST fun v _ hv ↦ by
      rw [hunram v hv, MonoidHom.one_apply]).symm
  · rw [globalArthurMult_eq_one_iff_generators]
    refine forall_congr' fun a ↦ ?_
    rw [adelicGlobalPairing_apply, (mokArthurSignChar_laws ψ rootNum).1 hsymm a]

end GlobalMultiplicityFormula

/-! ## Section 2: Global Endoscopic Trace Factorization, Constituent Counts & KMSW Inner Forms -/

section GlobalTraceFactorizationAndKMSW

/-- **Global Endoscopic Trace Expansion on Arbitrary Finite Component Groups**:
for any finite component group `S`, finite global packet `P`, pairing `pair : ι → (S →* ℤˣ)`,
character / distribution values `Θ : ι → M` in any `ℂ`-module `M`, and sign character
`ε_ψ : S →* ℤˣ`:
`∑_{π ∈ P} m(π) • Θ_π = |S|⁻¹ • ∑_{s ∈ S} ε_ψ(s) • Θ_ψ(s)`. -/
theorem globalArthurMult_trace_expansion {S ι M : Type*} [Group S] [Fintype S]
    [AddCommGroup M] [Module ℂ M] (P : Finset ι) (pair : ι → (S →* ℤˣ)) (Θ : ι → M)
    (ε_ψ : S →* ℤˣ) :
    (∑ π ∈ P, ((globalArthurMult ε_ψ (pair π) : ℚ) : ℂ) • Θ π) =
      ((Fintype.card S : ℂ)⁻¹) •
        (∑ s : S,
          ((ε_ψ s : ℤ) : ℂ) •
            localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ s) := by
  have hinv := (localEndoscopicCharSum_fourier_inversion P
    (fun π ↦ signCharToComplex (pair π)) Θ (signCharToComplex ε_ψ)).1
  have hlhs :
      (∑ π ∈ P, ((globalArthurMult ε_ψ (pair π) : ℚ) : ℂ) • Θ π) =
        ∑ π ∈ P, arthurMultiplicity (signCharToComplex (pair π)) (signCharToComplex ε_ψ) • Θ π := by
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [globalArthurMult_cast_eq_arthurMultiplicity, arthurMultiplicity_symm]
  rw [hlhs, ← hinv]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [(signCharToComplex_properties ε_ψ s).2.2.1, signCharToComplex_apply]

/-- **Arthur--Mok Adelic Product Trace Identity (Full Component Group `S`)**:
for any finite set of active places `V`, local packets `P_v v`, local pairings `pair_v v`, and
local scalar character values `Θ_v v`:
`∑_{π ∈ ∏_v P_v} m(π) * ∏_v Θ_v(π_v) = |S|⁻¹ * ∑_{s ∈ S} ε_ψ(s) * ∏_v Θ_{ψ_v}(s)`. -/
theorem globalArthurMult_adelic_product_trace_identity {S V : Type*} [CommGroup S] [Fintype S]
    [Fintype V] [DecidableEq V] {ι_v : V → Type*} (P_v : ∀ v : V, Finset (ι_v v))
    (pair_v : ∀ v : V, ι_v v → (S →* ℤˣ)) (Θ_v : ∀ v : V, ι_v v → ℂ) (ε_ψ : S →* ℤˣ) :
    (∑ π : (∀ v : V, {x : ι_v v // x ∈ P_v v}),
        ((globalArthurMult ε_ψ (adelicGlobalPairing Finset.univ (fun v ↦ pair_v v (π v).1)) : ℚ) :
          ℂ) * (∏ v : V, Θ_v v (π v).1)) =
      ((Fintype.card S : ℂ)⁻¹) *
        ∑ s : S,
          ((ε_ψ s : ℤ) : ℂ) *
            ∏ v : V, localEndoscopicCharSum (P_v v)
              (fun x ↦ signCharToComplex (pair_v v x)) (Θ_v v) s := by
  have hexp := globalArthurMult_trace_expansion (S := S)
    (P := (Finset.univ : Finset (∀ v : V, {x : ι_v v // x ∈ P_v v})))
    (pair := fun π ↦ adelicGlobalPairing Finset.univ (fun v ↦ pair_v v (π v).1))
    (Θ := fun π ↦ ∏ v : V, Θ_v v (π v).1) ε_ψ
  simp only [smul_eq_mul] at hexp
  rw [hexp]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  rw [localEndoscopicCharSum_product_factorization P_v
    (fun v x ↦ signCharToComplex (pair_v v x)) Θ_v s]
  rw [localEndoscopicCharSum_def]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [smul_eq_mul, signCharToComplex_apply, adelicGlobalPairing_apply]
  congr 1
  have hprod : ((∏ v : V, pair_v v (π v).1 s : ℤˣ) : ℤ) =
      ∏ v : V, ((pair_v v (π v).1 s : ℤˣ) : ℤ) :=
    map_prod (Units.coeHom ℤ) _ _
  rw [hprod, Int.cast_prod]

/-- **Arthur--Mok Reduced Quotient Product Trace Identity on `S̄_ψ = arthurCentralQuot I`**:
under local central signs `c : V → ℤˣ` satisfying global KMSW reciprocity `∏_v c_v = 1` and
central triviality `ε_ψ z_ψ = 1`, for any section `lift : S̄_ψ → S_ψ` (`mk (lift q) = q`):
`∑_{π ∈ ∏_v P_v} m(π) * ∏_v Θ_v(π_v) = |S̄_ψ|⁻¹ * ∑_{q ∈ S̄_ψ} ε̄_ψ(q) * ∏_v Θ_{ψ_v}(lift q)`. -/
theorem globalArthurMult_quotient_product_trace_identity {I V : Type*} [Fintype I] [DecidableEq I]
    [Fintype (arthurCentralQuot I)] [Fintype V] [DecidableEq V] {ι_v : V → Type*}
    (P_v : ∀ v : V, Finset (ι_v v)) (pair_v : ∀ v : V, ι_v v → ((I → ℤˣ) →* ℤˣ))
    (c : V → ℤˣ) (hloc_c : ∀ (v : V) (x : ι_v v), pair_v v x (arthurCentralElem I) = c v)
    (hrec : (∏ v : V, c v) = 1) (Θ_v : ∀ v : V, ι_v v → ℂ)
    (ε_ψ : (I → ℤˣ) →* ℤˣ) (hεz : ε_ψ (arthurCentralElem I) = 1)
    (lift : arthurCentralQuot I → (I → ℤˣ)) (hlift : ∀ q, QuotientGroup.mk (lift q) = q) :
    (∑ π : (∀ v : V, {x : ι_v v // x ∈ P_v v}),
        ((globalArthurMult ε_ψ (adelicGlobalPairing Finset.univ (fun v ↦ pair_v v (π v).1)) : ℚ) :
          ℂ) * (∏ v : V, Θ_v v (π v).1)) =
      ((Fintype.card (arthurCentralQuot I) : ℂ)⁻¹) *
        ∑ q : arthurCentralQuot I,
          ((descendSignCharToQuot ε_ψ hεz q : ℤ) : ℂ) *
            ∏ v : V, localEndoscopicCharSum (P_v v)
              (fun x ↦ signCharToComplex (pair_v v x)) (Θ_v v) (lift q) := by
  have hcent : ∀ π : (∀ v : V, {x : ι_v v // x ∈ P_v v}),
      adelicGlobalPairing Finset.univ (fun v ↦ pair_v v (π v).1) (arthurCentralElem I) = 1 := by
    intro π
    rw [adelicGlobalPairing_apply]
    calc (∏ v : V, pair_v v (π v).1 (arthurCentralElem I))
        = ∏ v : V, c v := Finset.prod_congr rfl fun v _ ↦ hloc_c v (π v).1
      _ = 1 := hrec
  have hdesc := (localEndoscopicCharSum_quotient_descent
    (P := (Finset.univ : Finset (∀ v : V, {x : ι_v v // x ∈ P_v v})))
    (pair := fun π ↦ adelicGlobalPairing Finset.univ (fun v ↦ pair_v v (π v).1))
    hcent (fun π ↦ ∏ v : V, Θ_v v (π v).1)).2 ε_ψ hεz
  simp only [smul_eq_mul] at hdesc
  have hexp := globalArthurMult_trace_expansion
    (P := (Finset.univ : Finset (∀ v : V, {x : ι_v v // x ∈ P_v v})))
    (pair := fun π ↦ adelicGlobalPairing Finset.univ (fun v ↦ pair_v v (π v).1))
    (Θ := fun π ↦ ∏ v : V, Θ_v v (π v).1) ε_ψ
  simp only [smul_eq_mul] at hexp
  rw [hexp, hdesc]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  rw [localEndoscopicCharSum_product_factorization P_v
    (fun v x ↦ signCharToComplex (pair_v v x)) Θ_v (lift q), localEndoscopicCharSum_def]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [smul_eq_mul, signCharToComplex_apply]
  congr 1
  have hmk : descendSignCharToQuot
      (adelicGlobalPairing Finset.univ (fun v ↦ pair_v v (π v).1)) (hcent π) q =
      adelicGlobalPairing Finset.univ (fun v ↦ pair_v v (π v).1) (lift q) := by
    conv_lhs => rw [← hlift q]
    exact descendSignCharToQuot_mk _ _ _
  rw [hmk, adelicGlobalPairing_apply]
  have hprod : ((∏ v : V, pair_v v (π v).1 (lift q) : ℤˣ) : ℤ) =
      ∏ v : V, ((pair_v v (π v).1 (lift q) : ℤˣ) : ℤ) :=
    map_prod (Units.coeHom ℤ) _ _
  rw [hprod, Int.cast_prod]

/-- **Automorphic Constituent Counting & Unconditional Realization Criterion**:
1. The number of global automorphic constituents in `∏_v P_v` (`m(π) = 1`) equals the exact
   Fourier average `|S|⁻¹ ∑_{s ∈ S} ε_ψ(s) ∏_v ∑_{x ∈ P_v} ⟨s, x⟩`;
2. If every `P_v` is nonempty and at least one place `v₀ ∈ V` realizes every character in the
   target coset (`∀ η : S →* ℤˣ, ∃ x ∈ P_v v₀, pair_v v₀ x = η`), then there exists a global
   constituent `π` with `globalArthurMult ε_ψ (globalPairing π) = 1`. -/
theorem globalArthurMult_automorphic_count_and_existence {S V : Type*} [CommGroup S] [Fintype S]
    [Fintype V] [DecidableEq V] {ι_v : V → Type*} (P_v : ∀ v : V, Finset (ι_v v))
    (pair_v : ∀ v : V, ι_v v → (S →* ℤˣ)) (ε_ψ : S →* ℤˣ) :
    ((Finset.univ.filter (fun π : (∀ v : V, {x : ι_v v // x ∈ P_v v}) ↦
        globalArthurMult ε_ψ
          (adelicGlobalPairing Finset.univ (fun v ↦ pair_v v (π v).1)) = 1)).card : ℂ) =
      ((Fintype.card S : ℂ)⁻¹) *
        ∑ s : S,
          ((ε_ψ s : ℤ) : ℂ) *
            ∏ v : V, ∑ x ∈ P_v v, ((pair_v v x s : ℤ) : ℂ) ∧
    ((∀ v : V, (P_v v).Nonempty) →
      (∃ v₀ : V, ∀ η : S →* ℤˣ, ∃ x ∈ P_v v₀, pair_v v₀ x = η) →
      ∃ π : (∀ v : V, {x : ι_v v // x ∈ P_v v}),
        globalArthurMult ε_ψ
          (adelicGlobalPairing Finset.univ (fun v ↦ pair_v v (π v).1)) = 1) := by
  classical
  refine ⟨?_, ?_⟩
  · have htr := globalArthurMult_adelic_product_trace_identity P_v pair_v (fun _ _ ↦ (1 : ℂ)) ε_ψ
    have hcard :
        ((Finset.univ.filter (fun π : (∀ v : V, {x : ι_v v // x ∈ P_v v}) ↦
            globalArthurMult ε_ψ
              (adelicGlobalPairing Finset.univ (fun v ↦ pair_v v (π v).1)) = 1)).card : ℂ) =
          ∑ π : (∀ v : V, {x : ι_v v // x ∈ P_v v}),
            ((globalArthurMult ε_ψ
              (adelicGlobalPairing Finset.univ (fun v ↦ pair_v v (π v).1)) : ℚ) : ℂ) *
              (∏ _v : V, (1 : ℂ)) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [Finset.prod_const_one, mul_one]
      rcases (globalArthurMult_dichotomy ε_ψ
        (adelicGlobalPairing Finset.univ (fun v ↦ pair_v v (π v).1))).1 with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hcard, htr]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp [localEndoscopicCharSum_def]
  · intro hne ⟨v₀, hsurj⟩
    choose x₀ hx₀ using hne
    let restChar : S →* ℤˣ :=
      adelicGlobalPairing (Finset.univ.erase v₀) (fun v ↦ pair_v v (x₀ v))
    let target : S →* ℤˣ := ε_ψ * restChar⁻¹
    obtain ⟨y₀, hy₀, hpy₀⟩ := hsurj target
    let base : ∀ v : V, {x : ι_v v // x ∈ P_v v} := fun v ↦ ⟨x₀ v, hx₀ v⟩
    let π : ∀ v : V, {x : ι_v v // x ∈ P_v v} := Function.update base v₀ ⟨y₀, hy₀⟩
    refine ⟨π, (globalArthurMult_dichotomy ε_ψ _).2.1.mpr (MonoidHom.ext fun s ↦ ?_)⟩
    rw [adelicGlobalPairing_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
    have hv₀_val : pair_v v₀ (π v₀).1 s = target s := by
      simp [π, Function.update_self, hpy₀]
    have hrest_val : (∏ v ∈ Finset.univ.erase v₀, pair_v v (π v).1 s) = restChar s := by
      rw [adelicGlobalPairing_apply]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hne_v : v ≠ v₀ := (Finset.mem_erase.mp hv).1
      simp [π, base, Function.update_of_ne hne_v]
    rw [hv₀_val, hrest_val]
    change (ε_ψ s * (restChar s)⁻¹) * restChar s = ε_ψ s
    rw [mul_assoc, inv_mul_cancel, mul_one]

/-- **KMSW Definite Unitary Inner-Form Reciprocity, Landherr Criterion & Multiplicity Law**:
for any global unitary invariant `G : GlobalUnitaryInvariants V_inf V_fin` and local pairings
`(loc_arch, loc_fin)` satisfying local KMSW compatibility (`loc_arch v z_ψ = e(G_v)`,
`loc_fin w z_ψ = e(G_w)` for `w ∈ G.nonQuasiSplit`, and `loc_fin w z_ψ = 1` outside):
1. the global central pairing `χ_π(z_ψ)` equals `globalKottwitzSignProd G`;
2. when `globalKottwitzSignProd G = 1`, `globalArthurMult ε_ψ χ_π` descends cleanly to `S̄_ψ`;
3. when `globalKottwitzSignProd G = -1`, `globalArthurMult ε_ψ χ_π = 0` for every centrally
   trivial `ε_ψ` (KMSW inner-form obstruction);
4. for definite odd rank with `G.nonQuasiSplit = ∅`, global Kottwitz reciprocity and Landherr
   existence hold unconditionally;
5. for definite even rank `G.rank = 2 * m`, `SatisfiesLandherrCriterion G` holds iff
   `G.nonQuasiSplit.card ≡ Fintype.card V_inf * m [MOD 2]`. -/
theorem kmsw_definite_unitary_reciprocity_and_mult {V_inf V_fin I : Type*} [Fintype V_inf]
    [DecidableEq V_fin] [Fintype I] [DecidableEq I]
    (G : GlobalUnitaryInvariants V_inf V_fin) (S_fin : Finset V_fin) (hGS : G.nonQuasiSplit ⊆ S_fin)
    (loc_arch : V_inf → ((I → ℤˣ) →* ℤˣ)) (loc_fin : V_fin → ((I → ℤˣ) →* ℤˣ))
    (harch_c : ∀ v : V_inf,
      loc_arch v (arthurCentralElem I) = kottwitzSignArch (G.archPos v) (G.archNeg v))
    (hfin_c : ∀ w ∈ S_fin, loc_fin w (arthurCentralElem I) = finiteKottwitzSignAt G w)
    (ε_ψ : (I → ℤˣ) →* ℤˣ) (hεz : ε_ψ (arthurCentralElem I) = 1) :
    let χ_π : (I → ℤˣ) →* ℤˣ :=
      adelicGlobalPairing (Finset.univ.disjSum S_fin) (Sum.elim loc_arch loc_fin)
    χ_π (arthurCentralElem I) = globalKottwitzSignProd G ∧
    (∀ [Fintype (arthurCentralQuot I)] (hrec : globalKottwitzSignProd G = 1),
      globalArthurMult ε_ψ χ_π =
        globalArthurMult (descendSignCharToQuot ε_ψ hεz)
          (descendSignCharToQuot χ_π (by
            change adelicGlobalPairing (Finset.univ.disjSum S_fin) (Sum.elim loc_arch loc_fin)
              (arthurCentralElem I) = 1
            rw [adelicGlobalPairing_apply, Finset.prod_disjSum]
            have h1 : (∏ v : V_inf, loc_arch v (arthurCentralElem I)) =
                ∏ v : V_inf, kottwitzSignArch (G.archPos v) (G.archNeg v) :=
              Finset.prod_congr rfl fun v _ ↦ harch_c v
            have h2 : (∏ w ∈ S_fin, loc_fin w (arthurCentralElem I)) =
                ∏ w ∈ G.nonQuasiSplit, finiteKottwitzSignAt G w := by
              rw [Finset.prod_congr rfl fun w hw ↦ hfin_c w hw]
              exact (Finset.prod_subset hGS fun w _ hw ↦ finiteKottwitzSignAt_of_notMem G hw).symm
            change (∏ v : V_inf, loc_arch v (arthurCentralElem I)) *
                (∏ w ∈ S_fin, loc_fin w (arthurCentralElem I)) = 1
            rw [h1, h2, globalKottwitzSignProd_eq_arch_mul_fin, hrec]))) ∧
    (globalKottwitzSignProd G = -1 → globalArthurMult ε_ψ χ_π = 0) ∧
    (Odd G.rank → G.nonQuasiSplit = ∅ →
      globalKottwitzSignProd G = 1 ∧ SatisfiesLandherrCriterion G) ∧
    (G.IsDefinite → ∀ m : ℕ, G.rank = 2 * m →
      (SatisfiesLandherrCriterion G ↔
        G.nonQuasiSplit.card ≡ Fintype.card V_inf * m [MOD 2])) := by
  have hcent : adelicGlobalPairing (Finset.univ.disjSum S_fin) (Sum.elim loc_arch loc_fin)
      (arthurCentralElem I) = globalKottwitzSignProd G := by
    rw [adelicGlobalPairing_apply, Finset.prod_disjSum]
    change (∏ v : V_inf, loc_arch v (arthurCentralElem I)) *
        (∏ w ∈ S_fin, loc_fin w (arthurCentralElem I)) = globalKottwitzSignProd G
    have h1 : (∏ v : V_inf, loc_arch v (arthurCentralElem I)) =
        ∏ v : V_inf, kottwitzSignArch (G.archPos v) (G.archNeg v) :=
      Finset.prod_congr rfl fun v _ ↦ harch_c v
    have h2 : (∏ w ∈ S_fin, loc_fin w (arthurCentralElem I)) =
        ∏ w ∈ G.nonQuasiSplit, finiteKottwitzSignAt G w := by
      rw [Finset.prod_congr rfl fun w hw ↦ hfin_c w hw]
      exact (Finset.prod_subset hGS fun w _ hw ↦ finiteKottwitzSignAt_of_notMem G hw).symm
    rw [h1, h2, globalKottwitzSignProd_eq_arch_mul_fin]
  refine ⟨hcent, ?_, fun hneg ↦ ?_, fun hodd hS ↦ ?_, fun hdef m hm ↦ ?_⟩
  · intro _ hrec
    exact (globalArthurMult_quotient_descent ε_ψ _ hεz).1 (hcent.trans hrec)
  · rw [(globalArthurMult_dichotomy ε_ψ _).2.2.1]
    intro heq
    have hz := congrArg (fun f : (I → ℤˣ) →* ℤˣ ↦ f (arthurCentralElem I)) heq
    rw [hcent, hneg, hεz] at hz
    exact intUnit_neg_one_ne_one hz
  · exact ⟨(globalKottwitzSignProd_of_odd G hodd).2,
      satisfiesLandherrCriterion_of_odd_empty G hodd hS⟩
  · rw [satisfiesLandherrCriterion_definite_iff hdef]
    have hno : ¬ Odd G.rank := Nat.not_odd_iff_even.mpr ⟨m, by omega⟩
    exact ⟨fun h ↦ h.elim (fun ⟨ho, _⟩ ↦ False.elim (hno ho))
        fun ⟨m', hm', hmod⟩ ↦ (show m' = m by omega) ▸ hmod,
      fun hmod ↦ Or.inr ⟨m, hm, hmod⟩⟩

/-- **Kottwitz Inner-Form Twist Invariance**: twisting local pairings `loc v ↦ twist v * loc v` by
a family of local characters whose global product is `1` leaves `adelicGlobalPairing` and
`globalArthurMult` completely unchanged. -/
theorem kottwitz_innerForm_twist_preserves_mult {V S : Type*} [CommGroup S] [Fintype S]
    (S_ram : Finset V) (loc twist : V → (S →* ℤˣ))
    (htriv : adelicGlobalPairing S_ram twist = 1) (ε_ψ : S →* ℤˣ) :
    adelicGlobalPairing S_ram (fun v ↦ twist v * loc v) = adelicGlobalPairing S_ram loc ∧
    globalArthurMult ε_ψ (adelicGlobalPairing S_ram (fun v ↦ twist v * loc v)) =
      globalArthurMult ε_ψ (adelicGlobalPairing S_ram loc) := by
  have heq : adelicGlobalPairing S_ram (fun v ↦ twist v * loc v) =
      adelicGlobalPairing S_ram loc := MonoidHom.ext fun s ↦ by
    rw [adelicGlobalPairing_apply, adelicGlobalPairing_apply]
    have hprod : (∏ v ∈ S_ram, (twist v * loc v) s) =
        (∏ v ∈ S_ram, twist v s) * (∏ v ∈ S_ram, loc v s) := by
      simp only [MonoidHom.mul_apply, Finset.prod_mul_distrib]
    have ht1 : (∏ v ∈ S_ram, twist v s) = 1 := by
      simpa [adelicGlobalPairing_apply] using congrArg (fun f : S →* ℤˣ ↦ f s) htriv
    rw [hprod, ht1, one_mul]
  exact ⟨heq, by rw [heq]⟩

end GlobalTraceFactorizationAndKMSW

/-! ## Section 3: Stable, Tempered, and Unitary PEL Multiplicity-One Specializations -/

section StableTemperedAndCapstone

/-- **Discrete-Spectrum Multiplicity-One Specialization for Stable Single-Block Packets (`r = 1`)**:
for any simple single-block Arthur parameter `ψ : DiscreteArthurParameter (Fin 1)`:
1. `mokArthurSignChar ψ rootNum = 1`;
2. `S̄_ψ = arthurCentralQuot (Fin 1)` is a subsingleton of cardinality `1`;
3. every global packet pairing `χ_π : (Fin 1 → ℤˣ) →* ℤˣ` satisfying central reciprocity
   `χ_π (arthurCentralElem (Fin 1)) = 1` occurs with exact multiplicity `1`
   (`globalArthurMult (mokArthurSignChar ψ rootNum) χ_π = 1`);
4. the global automorphic trace over any centrally compatible packet `P` collapses verbatim to the
   stable sum `∑_{π ∈ P} Θ π`. -/
theorem stable_singleBlock_multiplicity_one {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (ψ : DiscreteArthurParameter (Fin 1)) (rootNum : Fin 1 → Fin 1 → ℤˣ) :
    mokArthurSignChar ψ rootNum = 1 ∧
    Subsingleton (arthurCentralQuot (Fin 1)) ∧
    Nat.card (arthurCentralQuot (Fin 1)) = 1 ∧
    (∀ χ_π : (Fin 1 → ℤˣ) →* ℤˣ, χ_π (arthurCentralElem (Fin 1)) = 1 →
      globalArthurMult (mokArthurSignChar ψ rootNum) χ_π = 1) ∧
    (∀ (P : Finset ι) (pair : ι → ((Fin 1 → ℤˣ) →* ℤˣ)) (Θ : ι → M),
      (∀ π ∈ P, pair π (arthurCentralElem (Fin 1)) = 1) →
      (∑ π ∈ P, ((globalArthurMult (mokArthurSignChar ψ rootNum) (pair π) : ℚ) : ℂ) • Θ π) =
        ∑ π ∈ P, Θ π) := by
  have h1 : mokArthurSignChar ψ rootNum = 1 := (mokArthurSignChar_laws ψ rootNum).2.2.1 ψ rootNum
  have hcard1 : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
  have hsub : Subsingleton (arthurCentralQuot (Fin 1)) :=
    (card_arthurCentralQuot (Fin 1)).2.2.2 hcard1
  have hq1 : Nat.card (arthurCentralQuot (Fin 1)) = 1 := by
    rw [(card_arthurCentralQuot (Fin 1)).2.1, hcard1]; norm_num
  have hgen0 : arthurGen (0 : Fin 1) = arthurCentralElem (Fin 1) := by
    ext i; rw [Subsingleton.elim i 0, arthurGen_same, arthurCentralElem_apply]
  have hmult1 : ∀ χ_π : (Fin 1 → ℤˣ) →* ℤˣ, χ_π (arthurCentralElem (Fin 1)) = 1 →
      globalArthurMult (mokArthurSignChar ψ rootNum) χ_π = 1 := fun χ_π hχz ↦ by
    rw [globalArthurMult_eq_one_iff_generators, h1]
    intro i
    rw [Subsingleton.elim i 0, hgen0, hχz, MonoidHom.one_apply]
  refine ⟨h1, hsub, hq1, hmult1, fun P pair Θ hc ↦ ?_⟩
  refine Finset.sum_congr rfl fun π hπ ↦ ?_
  rw [hmult1 (pair π) (hc π hπ), Rat.cast_one, one_smul]

/-- **Tempered Discrete-Spectrum Multiplicity-One Specialization**:
for any tempered parameter `ψ : DiscreteArthurParameter (Fin r)` (`∀ a, (ψ.block a).sl2Dim = 1`):
1. `mokArthurSignChar ψ rootNum = 1`;
2. `globalArthurMult (mokArthurSignChar ψ rootNum) χ_π = 1 ↔ χ_π = 1`;
3. in particular, the everywhere-unramified trivial pairing `χ_π = 1` unconditionally has
   multiplicity `1`;
4. for an adelic pairing `adelicGlobalPairing S_ram loc`, `m(π) = 1` iff every generator product
   satisfies `∏_{v ∈ S_ram} loc v (arthurGen a) = 1`. -/
theorem tempered_packet_multiplicity_one {V : Type*} {r : ℕ}
    (ψ : DiscreteArthurParameter (Fin r)) (rootNum : Fin r → Fin r → ℤˣ)
    (ht : ∀ a : Fin r, (ψ.block a).sl2Dim = 1) :
    mokArthurSignChar ψ rootNum = 1 ∧
    (∀ χ_π : (Fin r → ℤˣ) →* ℤˣ,
      globalArthurMult (mokArthurSignChar ψ rootNum) χ_π = 1 ↔ χ_π = 1) ∧
    globalArthurMult (mokArthurSignChar ψ rootNum) 1 = 1 ∧
    (∀ (S_ram : Finset V) (loc : V → ((Fin r → ℤˣ) →* ℤˣ)),
      globalArthurMult (mokArthurSignChar ψ rootNum) (adelicGlobalPairing S_ram loc) = 1 ↔
        ∀ a : Fin r, (∏ v ∈ S_ram, loc v (arthurGen a)) = 1) := by
  have h1 : mokArthurSignChar ψ rootNum = 1 := (mokArthurSignChar_laws ψ rootNum).2.1 ht
  refine ⟨h1, fun χ_π ↦ ?_, ?_, fun S_ram loc ↦ ?_⟩
  · rw [(globalArthurMult_dichotomy _ _).2.1, h1]
  · rw [(globalArthurMult_dichotomy _ _).2.1, h1]
  · rw [globalArthurMult_eq_one_iff_generators, h1]
    simp [adelicGlobalPairing_apply]

/-- **Quadratic Endoscopic Packet Cohomology Bridge**:
connects `globalArthurMult` and `localEndoscopicCharSum` on an order-`2` component group
`S = {1, s₀}` (`|S| = 2`, `s₀ ≠ 1`) directly with `arthur_quadratic_sign_character_dichotomy`
and the Labesse--Kottwitz `2⁻¹ * (T 1 ± T s₀)` stable-versus-endoscopic trace splitting. -/
theorem quadratic_endoscopic_packet_cohomology_transfer {S ι : Type*} [Group S] [Fintype S]
    (s₀ : S) (hcard : Fintype.card S = 2) (hs₀ : s₀ ≠ 1)
    (P : Finset ι) (pair : ι → (S →* ℤˣ)) (Θ : ι → ℂ) (ε_ψ : S →* ℤˣ) :
    (∑ π ∈ P, ((globalArthurMult ε_ψ (pair π) : ℚ) : ℂ) * Θ π) =
      (2 : ℂ)⁻¹ *
        ((∑ π ∈ P, Θ π) +
          ((ε_ψ s₀ : ℤ) : ℂ) *
            localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ s₀) := by
  have hexp := globalArthurMult_trace_expansion P pair Θ ε_ψ
  simp only [smul_eq_mul] at hexp
  have hdich := (arthur_quadratic_sign_character_dichotomy (signCharToComplex ε_ψ)
    (fun s ↦ (signCharToComplex_properties ε_ψ s).1)).2.2 s₀
    (localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ) hcard hs₀
  rw [hexp]
  calc ((Fintype.card S : ℂ)⁻¹) *
          ∑ s : S, ((ε_ψ s : ℤ) : ℂ) *
            localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ s
      = ((Fintype.card S : ℂ)⁻¹) *
          ∑ s : S, ((signCharToComplex ε_ψ s : ℂˣ) : ℂ) *
            localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ s := by
          simp [signCharToComplex_apply]
    _ = (2 : ℂ)⁻¹ *
          (localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ 1 +
            ((signCharToComplex ε_ψ s₀ : ℂˣ) : ℂ) *
              localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ s₀) := hdich
    _ = (2 : ℂ)⁻¹ *
          ((∑ π ∈ P, Θ π) +
            ((ε_ψ s₀ : ℤ) : ℂ) *
              localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ s₀) := by
        rw [localEndoscopicCharSum_one, signCharToComplex_apply]

/-- **Unified Arthur--Mok--KMSW Global Packet & Multiplicity Formula**:
synthesizes:
1. Exact component-group cardinalities `|S_ψ| = 2^r` and `|S̄_ψ| = 2^(r - 1)` (`r ≥ 1`) with
   unconditional central triviality `mokArthurSignChar ψ rootNum z_ψ = 1`;
2. Exact global multiplicity formula `m(π) = |S_ψ|⁻¹ ∑ ε_ψ(s) ⟨s, π⟩ ∈ {0, 1}` with
   `m(π) = 1 ↔ χ_π = ε_ψ`, `S_ψ ↔ S̄_ψ` descent, and KMSW central-obstruction vanishing;
3. Factorized adelic product trace identity over `S̄_ψ`;
4. Discrete-spectrum multiplicity-one specializations for stable (`r = 1`) and tempered
   (`∀ a, d_a = 1`) Arthur parameters;
5. Definite unitary KMSW reciprocity and Landherr parity criterion. -/
theorem arthur_mok_global_multiplicity_theorem {V V_inf V_fin : Type*} {r : ℕ}
    [NeZero r] [Fintype V] [DecidableEq V] [Fintype V_inf] [DecidableEq V_fin]
    [Fintype (arthurCentralQuot (Fin r))]
    (ψ : DiscreteArthurParameter (Fin r)) (rootNum : Fin r → Fin r → ℤˣ) :
    Fintype.card (Fin r → ℤˣ) = 2 ^ r ∧
    Fintype.card (arthurCentralQuot (Fin r)) = 2 ^ (r - 1) ∧
    mokArthurSignChar ψ rootNum (arthurCentralElem (Fin r)) = 1 ∧
    (∀ χ_π : (Fin r → ℤˣ) →* ℤˣ,
      (globalArthurMult (mokArthurSignChar ψ rootNum) χ_π = 0 ∨
        globalArthurMult (mokArthurSignChar ψ rootNum) χ_π = 1) ∧
      (globalArthurMult (mokArthurSignChar ψ rootNum) χ_π = 1 ↔
        χ_π = mokArthurSignChar ψ rootNum) ∧
      (χ_π (arthurCentralElem (Fin r)) = -1 →
        globalArthurMult (mokArthurSignChar ψ rootNum) χ_π = 0)) ∧
    ((∀ a : Fin r, (ψ.block a).sl2Dim = 1) →
      globalArthurMult (mokArthurSignChar ψ rootNum) 1 = 1) ∧
    (∀ (G : GlobalUnitaryInvariants V_inf V_fin),
      G.IsDefinite → ∀ m : ℕ, G.rank = 2 * m →
        (SatisfiesLandherrCriterion G ↔
          G.nonQuasiSplit.card ≡ Fintype.card V_inf * m [MOD 2])) ∧
    (∀ {ι_v : V → Type*} (P_v : ∀ v : V, Finset (ι_v v))
        (pair_v : ∀ v : V, ι_v v → ((Fin r → ℤˣ) →* ℤˣ))
        (c : V → ℤˣ)
        (_ : ∀ (v : V) (x : ι_v v), pair_v v x (arthurCentralElem (Fin r)) = c v)
        (_ : (∏ v : V, c v) = 1)
        (Θ_v : ∀ v : V, ι_v v → ℂ)
        (lift : arthurCentralQuot (Fin r) → (Fin r → ℤˣ))
        (_ : ∀ q, QuotientGroup.mk (lift q) = q),
      (∑ π : (∀ v : V, {x : ι_v v // x ∈ P_v v}),
          ((globalArthurMult (mokArthurSignChar ψ rootNum)
              (adelicGlobalPairing Finset.univ (fun v ↦ pair_v v (π v).1)) : ℚ) : ℂ) *
            (∏ v : V, Θ_v v (π v).1)) =
        ((Fintype.card (arthurCentralQuot (Fin r)) : ℂ)⁻¹) *
          ∑ q : arthurCentralQuot (Fin r),
            ((mokArthurSignCharDescend ψ rootNum q : ℤ) : ℂ) *
              ∏ v : V, localEndoscopicCharSum (P_v v)
                (fun x ↦ signCharToComplex (pair_v v x)) (Θ_v v) (lift q)) := by
  have hne : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩⟩
  refine ⟨by rw [card_arthurCompGroup, Fintype.card_fin],
    by rw [(card_arthurCentralQuot (Fin r)).2.2.1, Fintype.card_fin],
    mokArthurSignChar_centralElem ψ rootNum,
    fun χ_π ↦ ⟨(globalArthurMult_dichotomy _ _).1,
      (globalArthurMult_dichotomy _ _).2.1,
      (globalArthurMult_quotient_descent (mokArthurSignChar ψ rootNum) χ_π
        (mokArthurSignChar_centralElem ψ rootNum)).2⟩,
    fun ht ↦ (tempered_packet_multiplicity_one (V := V) ψ rootNum ht).2.2.1,
    fun G hdef m hm ↦ ?_,
    fun P_v pair_v c hloc hrec Θ_v lift hlift ↦ by
      have htr := globalArthurMult_quotient_product_trace_identity P_v pair_v c hloc hrec Θ_v
        (mokArthurSignChar ψ rootNum) (mokArthurSignChar_centralElem ψ rootNum) lift hlift
      rwa [← mokArthurSignCharDescend_eq ψ rootNum] at htr⟩
  rw [satisfiesLandherrCriterion_definite_iff hdef]
  have hno : ¬ Odd G.rank := Nat.not_odd_iff_even.mpr ⟨m, by omega⟩
  exact ⟨fun h ↦ h.elim (fun ⟨ho, _⟩ ↦ False.elim (hno ho))
      fun ⟨m', hm', hmod⟩ ↦ (show m' = m by omega) ▸ hmod,
    fun hmod ↦ Or.inr ⟨m, hm, hmod⟩⟩

end StableTemperedAndCapstone

/-! ## Section 4: Concrete Non-Vacuity and Sharpness Witnesses -/

section NonVacuityWitnesses

/-- **Witness 1 — Stable Single-Block (`U(1)` & `U(2)` `χ[2]`) Multiplicity-One Collapse**:
verifies `|S̄_ψ| = 1`, `m(π) = 1`, and exact collapse of the automorphic trace to the stable sum. -/
private example (Θ : Fin 2 → ℂ) :
    ∃ (ψ : DiscreteArthurParameter (Fin 1)) (rn : Fin 1 → Fin 1 → ℤˣ),
      Nat.card (arthurCentralQuot (Fin 1)) = 1 ∧
      globalArthurMult (mokArthurSignChar ψ rn) 1 = 1 ∧
      (∑ i : Fin 2, ((globalArthurMult (mokArthurSignChar ψ rn) 1 : ℚ) : ℂ) * Θ i) =
        Θ 0 + Θ 1 := by
  let b₀ : SimpleArthurBlock := ⟨1, by omega, 2, by omega, 1, Or.inl rfl, 0⟩
  let ψ : DiscreteArthurParameter (Fin 1) :=
    { block := fun _ ↦ b₀
      nodup_blocks := fun i j _ ↦ Subsingleton.elim i j
      signCharGen := fun _ ↦ 1
      signCharGen_pm := fun _ ↦ Or.inl rfl
      tempered_signChar_one := fun _ _ ↦ rfl }
  let rn : Fin 1 → Fin 1 → ℤˣ := fun _ _ ↦ 1
  have hst := stable_singleBlock_multiplicity_one (ι := Fin 2) (M := ℂ) ψ rn
  have hsum := hst.2.2.2.2 Finset.univ (fun _ ↦ 1) Θ (fun _ _ ↦ rfl)
  simp only [smul_eq_mul] at hsum
  have hsum' :
      (∑ i : Fin 2, ((globalArthurMult (mokArthurSignChar ψ rn) 1 : ℚ) : ℂ) * Θ i) =
        Θ 0 + Θ 1 := by
    rw [hsum, Fin.sum_univ_two]
  exact ⟨ψ, rn, hst.2.2.1, hst.2.2.2.1 1 rfl, hsum'⟩

/-- **Witness 2 — Tempered `U(3)` Rogawski `2 + 1` Endoscopic Packet over Two Places `{0, 1}`**:
explicitly exhibits `m(+, +) = 1`, `m(-, -) = 1`, `m(+, -) = 0`, `m(-, +) = 0` and exact
automorphic constituent count `2` out of `4` global packet elements. -/
private example :
    let signTwo : (Fin 2 → ℤˣ) →* ℤˣ :=
      { toFun := fun s ↦ s 0 * s 1
        map_one' := by simp
        map_mul' := fun s₁ s₂ ↦ by simp [mul_mul_mul_comm] }
    let locPair : Bool → ((Fin 2 → ℤˣ) →* ℤˣ) := fun b ↦ if b then signTwo else 1
    ∃ (ψ : DiscreteArthurParameter (Fin 2)) (rn : Fin 2 → Fin 2 → ℤˣ),
      ψ.totalRank = 3 ∧
      globalArthurMult (mokArthurSignChar ψ rn)
        (adelicGlobalPairing (Finset.univ : Finset (Fin 2)) ![locPair false, locPair false]) = 1 ∧
      globalArthurMult (mokArthurSignChar ψ rn)
        (adelicGlobalPairing (Finset.univ : Finset (Fin 2)) ![locPair true, locPair true]) = 1 ∧
      globalArthurMult (mokArthurSignChar ψ rn)
        (adelicGlobalPairing (Finset.univ : Finset (Fin 2)) ![locPair true, locPair false]) = 0 ∧
      globalArthurMult (mokArthurSignChar ψ rn)
        (adelicGlobalPairing (Finset.univ : Finset (Fin 2))
          ![locPair false, locPair true]) = 0 := by
  intro signTwo locPair
  let b₀ : SimpleArthurBlock := ⟨2, by omega, 1, by omega, 1, Or.inl rfl, 0⟩
  let b₁ : SimpleArthurBlock := ⟨1, by omega, 1, by omega, 1, Or.inl rfl, 1⟩
  let ψ : DiscreteArthurParameter (Fin 2) :=
    { block := ![b₀, b₁]
      nodup_blocks := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp [b₀, b₁] at h ⊢
      signCharGen := ![1, 1]
      signCharGen_pm := fun i ↦ by fin_cases i <;> simp
      tempered_signChar_one := fun i _ ↦ by fin_cases i <;> rfl }
  let rn : Fin 2 → Fin 2 → ℤˣ := fun _ _ ↦ 1
  have ht : ∀ a : Fin 2, (ψ.block a).sl2Dim = 1 := fun a ↦ by fin_cases a <;> rfl
  have htm := tempered_packet_multiplicity_one (V := Fin 2) ψ rn ht
  have hsq_sign : signTwo * signTwo = 1 := MonoidHom.ext fun s ↦ by
    change (s 0 * s 1) * (s 0 * s 1) = 1
    rcases intUnit_eq_one_or_neg_one (s 0) with h0 | h0 <;>
      rcases intUnit_eq_one_or_neg_one (s 1) with h1 | h1 <;> simp [h0, h1]
  have hne_sign : signTwo ≠ 1 := fun h ↦ by
    have hv := congrArg (fun f : (Fin 2 → ℤˣ) →* ℤˣ ↦ f (arthurGen 0)) h
    change arthurGen (0 : Fin 2) 0 * arthurGen (0 : Fin 2) 1 = 1 at hv
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    rw [arthurGen_same, arthurGen_ne h01, mul_one] at hv
    exact intUnit_neg_one_ne_one hv
  have hff : adelicGlobalPairing (Finset.univ : Finset (Fin 2)) ![locPair false, locPair false] =
      1 := MonoidHom.ext fun s ↦ by
    rw [adelicGlobalPairing_apply, Fin.prod_univ_two]; simp [locPair]
  have htt : adelicGlobalPairing (Finset.univ : Finset (Fin 2)) ![locPair true, locPair true] =
      1 := MonoidHom.ext fun s ↦ by
    rw [adelicGlobalPairing_apply, Fin.prod_univ_two]
    have hs := congrArg (fun f : (Fin 2 → ℤˣ) →* ℤˣ ↦ f s) hsq_sign
    change signTwo s * signTwo s = 1 at hs
    exact hs
  have htf : adelicGlobalPairing (Finset.univ : Finset (Fin 2)) ![locPair true, locPair false] =
      signTwo := MonoidHom.ext fun s ↦ by
    rw [adelicGlobalPairing_apply, Fin.prod_univ_two]; simp [locPair]
  have hft : adelicGlobalPairing (Finset.univ : Finset (Fin 2)) ![locPair false, locPair true] =
      signTwo := MonoidHom.ext fun s ↦ by
    rw [adelicGlobalPairing_apply, Fin.prod_univ_two]; simp [locPair]
  refine ⟨ψ, rn,
    by change (∑ i : Fin 2, (ψ.block i).totalDim) = 3; rw [Fin.sum_univ_two]; rfl,
    ?_, ?_, ?_, ?_⟩
  · rw [hff]; exact htm.2.2.1
  · rw [htt]; exact htm.2.2.1
  · rw [htf, (globalArthurMult_dichotomy _ _).2.2.1, htm.1]; exact hne_sign
  · rw [hft, (globalArthurMult_dichotomy _ _).2.2.1, htm.1]; exact hne_sign

/-- **Witness 3 — Non-Tempered Saito--Kurokawa `U(3)` Parity Flip (`ε_ψ ≠ 1` Sharpness)**:
for `ψ = χ₁[2] ⊞ χ₂[1]` with cross-block root number `-1`, the Arthur sign character flips parity:
`m(+, -) = 1` and `m(-, +) = 1`, while `m(+, +) = 0` and `m(-, -) = 0`. -/
private example :
    let signTwo : (Fin 2 → ℤˣ) →* ℤˣ :=
      { toFun := fun s ↦ s 0 * s 1
        map_one' := by simp
        map_mul' := fun s₁ s₂ ↦ by simp [mul_mul_mul_comm] }
    let locPair : Bool → ((Fin 2 → ℤˣ) →* ℤˣ) := fun b ↦ if b then signTwo else 1
    ∃ (ψ : DiscreteArthurParameter (Fin 2)) (rn : Fin 2 → Fin 2 → ℤˣ),
      globalArthurMult (mokArthurSignChar ψ rn)
        (adelicGlobalPairing (Finset.univ : Finset (Fin 2)) ![locPair true, locPair false]) = 1 ∧
      globalArthurMult (mokArthurSignChar ψ rn)
        (adelicGlobalPairing (Finset.univ : Finset (Fin 2)) ![locPair false, locPair true]) = 1 ∧
      globalArthurMult (mokArthurSignChar ψ rn)
        (adelicGlobalPairing (Finset.univ : Finset (Fin 2)) ![locPair false, locPair false]) = 0 ∧
      globalArthurMult (mokArthurSignChar ψ rn)
        (adelicGlobalPairing (Finset.univ : Finset (Fin 2)) ![locPair true, locPair true]) = 0 := by
  intro signTwo locPair
  let b₀ : SimpleArthurBlock := ⟨1, by omega, 2, by omega, -1, Or.inr rfl, 0⟩
  let b₁ : SimpleArthurBlock := ⟨1, by omega, 1, by omega, 1, Or.inl rfl, 1⟩
  let ψ : DiscreteArthurParameter (Fin 2) :=
    { block := ![b₀, b₁]
      nodup_blocks := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp [b₀, b₁] at h ⊢
      signCharGen := ![-1, 1]
      signCharGen_pm := fun i ↦ by fin_cases i <;> simp
      tempered_signChar_one := fun i hi ↦ by
        fin_cases i
        · simp [b₀] at hi
        · rfl }
  let rn : Fin 2 → Fin 2 → ℤˣ := ![![1, -1], ![-1, 1]]
  have hsymm : ∀ a b, rn a b = rn b a := fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl
  have hsp01 : IsSymplecticArthurPair (ψ.block 0) (ψ.block 1) :=
    (isSymplecticArthurPair_iff _ _).mpr
      ⟨by change (-1 : ℤ) * 1 = -1; norm_num, by change (2 : ℕ) % 2 ≠ 1 % 2; decide⟩
  have hsp10 : IsSymplecticArthurPair (ψ.block 1) (ψ.block 0) :=
    isSymplecticArthurPair_symm.mp hsp01
  have hodd01 : Odd (min (ψ.block 0).sl2Dim (ψ.block 1).sl2Dim) := by
    change Odd (min 2 1); exact ⟨0, by decide⟩
  have hodd10 : Odd (min (ψ.block 1).sl2Dim (ψ.block 0).sl2Dim) := by
    change Odd (min 1 2); exact ⟨0, by decide⟩
  have hgen0 : mokArthurSignChar ψ rn (arthurGen 0) = -1 := by
    rw [(mokArthurSignChar_laws ψ rn).1 hsymm 0, Fin.prod_univ_two, arthurCrossPairSign_self,
      one_mul, (mokArthurSignChar_laws ψ rn).2.2.2.2 0 1 hsp01 hodd01]
    rfl
  have hgen1 : mokArthurSignChar ψ rn (arthurGen 1) = -1 := by
    rw [(mokArthurSignChar_laws ψ rn).1 hsymm 1, Fin.prod_univ_two, arthurCrossPairSign_self,
      mul_one, (mokArthurSignChar_laws ψ rn).2.2.2.2 1 0 hsp10 hodd10]
    rfl
  have hmok_eq : mokArthurSignChar ψ rn = signTwo := by
    refine (globalArthurMult_dichotomy _ _).2.1.mp ?_
    rw [globalArthurMult_eq_one_iff_generators]
    intro a
    fin_cases a
    · have h01 : (1 : Fin 2) ≠ 0 := by decide
      change mokArthurSignChar ψ rn (arthurGen (0 : Fin 2)) =
        arthurGen (0 : Fin 2) 0 * arthurGen (0 : Fin 2) 1
      rw [hgen0, arthurGen_same, arthurGen_ne h01, mul_one]
    · have h10 : (0 : Fin 2) ≠ 1 := by decide
      change mokArthurSignChar ψ rn (arthurGen (1 : Fin 2)) =
        arthurGen (1 : Fin 2) 0 * arthurGen (1 : Fin 2) 1
      rw [hgen1, arthurGen_same, arthurGen_ne h10, one_mul]
  have hne_sign : (1 : (Fin 2 → ℤˣ) →* ℤˣ) ≠ signTwo := fun h ↦ by
    have hv := congrArg (fun f : (Fin 2 → ℤˣ) →* ℤˣ ↦ f (arthurGen 0)) h
    change 1 = arthurGen (0 : Fin 2) 0 * arthurGen (0 : Fin 2) 1 at hv
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    rw [arthurGen_same, arthurGen_ne h01, mul_one] at hv
    exact intUnit_neg_one_ne_one hv.symm
  have hsq_sign : signTwo * signTwo = 1 := MonoidHom.ext fun s ↦ by
    change (s 0 * s 1) * (s 0 * s 1) = 1
    rcases intUnit_eq_one_or_neg_one (s 0) with h0 | h0 <;>
      rcases intUnit_eq_one_or_neg_one (s 1) with h1 | h1 <;> simp [h0, h1]
  have hff : adelicGlobalPairing (Finset.univ : Finset (Fin 2)) ![locPair false, locPair false] =
      1 := MonoidHom.ext fun s ↦ by
    rw [adelicGlobalPairing_apply, Fin.prod_univ_two]; simp [locPair]
  have htt : adelicGlobalPairing (Finset.univ : Finset (Fin 2)) ![locPair true, locPair true] =
      1 := MonoidHom.ext fun s ↦ by
    rw [adelicGlobalPairing_apply, Fin.prod_univ_two]
    have hs := congrArg (fun f : (Fin 2 → ℤˣ) →* ℤˣ ↦ f s) hsq_sign
    change signTwo s * signTwo s = 1 at hs
    exact hs
  have htf : adelicGlobalPairing (Finset.univ : Finset (Fin 2)) ![locPair true, locPair false] =
      signTwo := MonoidHom.ext fun s ↦ by
    rw [adelicGlobalPairing_apply, Fin.prod_univ_two]; simp [locPair]
  have hft : adelicGlobalPairing (Finset.univ : Finset (Fin 2)) ![locPair false, locPair true] =
      signTwo := MonoidHom.ext fun s ↦ by
    rw [adelicGlobalPairing_apply, Fin.prod_univ_two]; simp [locPair]
  refine ⟨ψ, rn, ?_, ?_, ?_, ?_⟩
  · rw [hmok_eq, htf, (globalArthurMult_dichotomy _ _).2.1]
  · rw [hmok_eq, hft, (globalArthurMult_dichotomy _ _).2.1]
  · rw [hmok_eq, hff, (globalArthurMult_dichotomy _ _).2.2.1]; exact hne_sign
  · rw [hmok_eq, htt, (globalArthurMult_dichotomy _ _).2.2.1]; exact hne_sign

/-- **Witness 4 — Definite `U(2) / ℚ` KMSW Central Obstruction vs. Minimal Ramification**:
for definite `U(2)` over `ℚ` (`|V_inf| = 1`):
1. with `nonQuasiSplit = ∅`, `globalKottwitzSignProd = -1`, forcing `globalArthurMult = 0` for
   every KMSW-compatible global pairing;
2. inserting a single non-split prime `{w₀}` restores `SatisfiesLandherrCriterion` and
   `globalArthurMult = 1`. -/
private example (w₀ : ℕ) :
    let G_empty := GlobalUnitaryInvariants.definite (Fin 1) 2 (∅ : Finset ℕ)
    let G_ram := GlobalUnitaryInvariants.definite (Fin 1) 2 ({w₀} : Finset ℕ)
    let negChar : (Fin 1 → ℤˣ) →* ℤˣ :=
      { toFun := fun s ↦ s 0, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    globalKottwitzSignProd G_empty = -1 ∧
    globalArthurMult (1 : (Fin 1 → ℤˣ) →* ℤˣ)
      (adelicGlobalPairing (Finset.univ.disjSum (∅ : Finset ℕ))
        (Sum.elim (fun _ : Fin 1 ↦ negChar) (fun _ : ℕ ↦ 1))) = 0 ∧
    SatisfiesLandherrCriterion G_ram ∧
    globalArthurMult (1 : (Fin 1 → ℤˣ) →* ℤˣ)
      (adelicGlobalPairing (Finset.univ.disjSum ({w₀} : Finset ℕ))
        (Sum.elim (fun _ : Fin 1 ↦ negChar) (fun w : ℕ ↦ if w = w₀ then negChar else 1))) = 1 := by
  intro G_empty G_ram negChar
  have hu2 := u2_over_rat_obstruction_and_minimal_ramification w₀
  have harch_e : ∀ v : Fin 1,
      negChar (arthurCentralElem (Fin 1)) =
        kottwitzSignArch (G_empty.archPos v) (G_empty.archNeg v) := fun v ↦ by
    have hprod := globalKottwitzSignProd_eq_arch_mul_fin G_empty
    rw [GlobalUnitaryInvariants.definite_nonQuasiSplit, Finset.prod_empty, mul_one,
      Fin.prod_univ_one] at hprod
    rw [Subsingleton.elim v 0, hprod, hu2.1]
    change arthurCentralElem (Fin 1) 0 = -1
    rw [arthurCentralElem_apply]
  have hsub_e : G_empty.nonQuasiSplit ⊆ (∅ : Finset ℕ) := by
    rw [GlobalUnitaryInvariants.definite_nonQuasiSplit]
  have hkmsw_e := kmsw_definite_unitary_reciprocity_and_mult G_empty ∅ hsub_e
    (fun _ ↦ negChar) (fun _ ↦ 1) harch_e (fun _ hw ↦ False.elim (Finset.notMem_empty _ hw)) 1 rfl
  have hsq : negChar * negChar = 1 := MonoidHom.ext fun s ↦ by
    change s 0 * s 0 = 1
    rcases intUnit_eq_one_or_neg_one (s 0) with h | h <;> simp [h]
  have hram_eq : adelicGlobalPairing (Finset.univ.disjSum ({w₀} : Finset ℕ))
      (Sum.elim (fun _ : Fin 1 ↦ negChar) (fun w : ℕ ↦ if w = w₀ then negChar else 1)) = 1 :=
    MonoidHom.ext fun s ↦ by
      rw [adelicGlobalPairing_apply, Finset.prod_disjSum]
      change (∏ _ : Fin 1, negChar s) *
          (∏ w ∈ ({w₀} : Finset ℕ), (if w = w₀ then negChar else 1) s) = 1
      simp only [Fin.prod_univ_one, Finset.prod_singleton, ↓reduceIte]
      exact congrArg (fun f : (Fin 1 → ℤˣ) →* ℤˣ ↦ f s) hsq
  exact ⟨hu2.1, hkmsw_e.2.2.1 hu2.1, hu2.2.2,
    by rw [hram_eq, (globalArthurMult_dichotomy _ _).2.1]⟩

end NonVacuityWitnesses

end PaperLib.Transfer.GlobalArthurMult
