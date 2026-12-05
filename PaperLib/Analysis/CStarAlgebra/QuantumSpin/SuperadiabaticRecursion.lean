/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.MatrixExpDuhamel
public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.QuasiLocalDecomposition
public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.SltAlgebra
public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.SwitchingPoly
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction

import PaperLib.Analysis.CStarAlgebra.QuantumSpin.AdiabaticSwitchingCalculus
import PaperLib.Analysis.CStarAlgebra.QuantumSpin.StretchedLiebRobinson
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Superadiabatic Generator Recursion and Adiabatic Commutation

Recursive construction of the superadiabatic switching generator polynomials `S_all`, cancellation
polynomial `W_all`, exact filter equivalence between `W_all` and `W_{a,b}`, leading generator
identity, and adiabatic boundary evaluations under standard Lean axioms.

## Main definitions

* `PaperLib.QuantumSpin.cleanZeroCoeff`, `PaperLib.QuantumSpin.SwitchingTerm.HasDerivLeEta`:
  zero-coefficient pruning and `η`-bounded derivative-order invariant.
* `PaperLib.QuantumSpin.iCommPhi0Poly`, `PaperLib.QuantumSpin.baseVTerm`,
  `PaperLib.QuantumSpin.superadiabaticWH0Builder`, `PaperLib.QuantumSpin.superadiabaticWVBuilder`,
  `PaperLib.QuantumSpin.superadiabaticWIBuilder`, `PaperLib.QuantumSpin.superadiabaticWTableStep`:
  core builders for the superadiabatic generator table.
* `PaperLib.QuantumSpin.superadiabaticSTableRow`, `PaperLib.QuantumSpin.superadiabaticWTableRow`,
  `PaperLib.QuantumSpin.superadiabaticSPrefix`, `PaperLib.QuantumSpin.superadiabaticSTable`,
  `PaperLib.QuantumSpin.superadiabaticWTable`, `PaperLib.QuantumSpin.superadiabaticSAll`,
  `PaperLib.QuantumSpin.superadiabaticPhiGen`, `PaperLib.QuantumSpin.superadiabaticWAll`:
  structural table recursion for `S_all`, `W_all`, and `Φ_gen`.

## Main results

* `PaperLib.QuantumSpin.evalHamPoly_cleanZeroCoeff`,
  `PaperLib.QuantumSpin.hasDerivLeEta_cleanZeroCoeff_shiftEtaPoly_derivPoly`: cleaning and
  `HasDerivLeEta` preservation lemmas.
* `PaperLib.QuantumSpin.mem_superadiabaticSPrefix`, `PaperLib.QuantumSpin.mem_superadiabaticSAll`,
  `PaperLib.QuantumSpin.superadiabaticSPrefix_filter_lt`,
  `PaperLib.QuantumSpin.superadiabaticSPrefix_filter_eq`: table invariants and filter identities.
* `PaperLib.QuantumSpin.superadiabaticWAll_filter_eq_superadiabaticWTable`,
  `PaperLib.QuantumSpin.superadiabaticPhiGen_zero_localHamiltonian`,
  `PaperLib.QuantumSpin.evalHamPoly_superadiabaticSAll_neg_one`,
  `PaperLib.QuantumSpin.evalHamPoly_superadiabaticSAll_nonneg`: filter equivalence, first-order
  generator identity, and adiabatic boundary evaluations.

## References

* J. Henheik and T. Wessel, *Response Theory for Locally Gapped Systems*,
  J. Stat. Phys. 193 (2026), no. 10, Article 151.
* S. Teufel, *Non-equilibrium almost-stationary states and linear response for gapped quantum
  systems*, Comm. Math. Phys. 373 (2020), 621–653.
* S. Bachmann, W. De Roeck, and M. Fraas, *The Adiabatic Theorem and Linear Response Theory for
  Extended Quantum Systems*, Comm. Math. Phys. 361 (2018), 997–1027.
-/

public section

noncomputable section

open Complex Finset Matrix MeasureTheory NormedSpace SimpleGraph QuantumSpin TauCeti.QuantumSpin
open scoped Matrix Matrix.Norms.L2Operator

namespace PaperLib.QuantumSpin

/-! ### 1. Zero-Coefficient Cleaning and Derivative-Order Invariant -/

section CleanAndHasDerivLeEta

/-- Remove switching terms with zero scalar coefficient from `P`. -/
@[expose] def cleanZeroCoeff {L S : Type*} {K : ℕ} (P : SwitchingPoly L S K) :
    SwitchingPoly L S K :=
  let _ := Classical.propDecidable
  P.filter fun t => decide (t.coeff ≠ 0)

@[simp]
theorem cleanZeroCoeff_nil {L S : Type*} {K : ℕ} :
    cleanZeroCoeff ([] : SwitchingPoly L S K) = [] :=
  rfl

theorem mem_cleanZeroCoeff_iff {L S : Type*} {K : ℕ} {P : SwitchingPoly L S K}
    {t : SwitchingTerm L S K} : t ∈ cleanZeroCoeff P ↔ t ∈ P ∧ t.coeff ≠ 0 := by
  let _ := Classical.propDecidable; simp [cleanZeroCoeff]

theorem coeff_ne_zero_of_mem_cleanZeroCoeff {L S : Type*} {K : ℕ} {P : SwitchingPoly L S K}
    {t : SwitchingTerm L S K} (ht : t ∈ cleanZeroCoeff P) : t.coeff ≠ 0 :=
  (mem_cleanZeroCoeff_iff.mp ht).2

theorem cleanZeroCoeff_sublist {L S : Type*} {K : ℕ} (P : SwitchingPoly L S K) :
    (cleanZeroCoeff P).Sublist P := by
  let _ := Classical.propDecidable
  exact List.filter_sublist

theorem cleanZeroCoeff_filter {L S : Type*} {K : ℕ} (P : SwitchingPoly L S K)
    (q : SwitchingTerm L S K → Bool) :
    (cleanZeroCoeff P).filter q = cleanZeroCoeff (P.filter q) := by
  let _ := Classical.propDecidable
  simp only [cleanZeroCoeff, List.filter_filter]
  congr 1; funext t; exact Bool.and_comm _ _

theorem evalInterPoly_cleanZeroCoeff {L S : Type*} {K : ℕ} (P : SwitchingPoly L S K)
    (f : ℝ → ℝ) (ε η u : ℝ) :
    evalInterPoly (cleanZeroCoeff P) f ε η u = evalInterPoly P f ε η u := by
  let _ := Classical.propDecidable
  induction P with
  | nil => rfl
  | cons t ts ih =>
      by_cases hc : t.coeff = 0
      · have hfilt : cleanZeroCoeff (t :: ts) = cleanZeroCoeff ts := by simp [cleanZeroCoeff, hc]
        rw [hfilt, ih, evalInterPoly_cons, SwitchingTerm.evalInter_eq_zero_of_coeff_eq_zero hc]
        ext X; simp [addInteraction_apply, zeroInteraction_apply]
      · have hfilt : cleanZeroCoeff (t :: ts) = t :: cleanZeroCoeff ts := by
          simp [cleanZeroCoeff, hc]
        rw [hfilt, evalInterPoly_cons, evalInterPoly_cons, ih]

theorem evalHamPoly_cleanZeroCoeff {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (P : SwitchingPoly L S K) (f : ℝ → ℝ) (ε η u : ℝ) :
    evalHamPoly (cleanZeroCoeff P) f ε η u = evalHamPoly P f ε η u := by
  rw [← localHamiltonian_evalInterPoly, evalInterPoly_cleanZeroCoeff,
    localHamiltonian_evalInterPoly]

/-- Invariant asserting that all derivative orders strictly above `t.etaDeg` have exponent `0`. -/
@[expose] def SwitchingTerm.HasDerivLeEta {L S : Type*} {K : ℕ}
    (t : SwitchingTerm L S K) : Prop :=
  ∀ l : Fin (K + 1), t.etaDeg < (l : ℕ) → t.derivDeg l = 0

theorem SwitchingTerm.hasOrderLt_of_hasDerivLeEta {L S : Type*} {K : ℕ}
    {t : SwitchingTerm L S K} (hη : t.etaDeg < K) (h : t.HasDerivLeEta) : t.HasOrderLt :=
  h (Fin.last K) (by simpa using hη)

theorem hasDerivLeEta_scalePoly {L S : Type*} {K : ℕ} (c : ℝ) {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, t.HasDerivLeEta) : ∀ t' ∈ scalePoly c P, t'.HasDerivLeEta := fun _ ht' =>
  let ⟨t, htP, h⟩ := mem_scalePoly_iff.mp ht'; h ▸ hP t htP

theorem sum_derivDeg_le_epsDeg_scalePoly {L S : Type*} {K : ℕ} (c : ℝ) {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg) :
    ∀ t' ∈ scalePoly c P, ∑ j : Fin (K + 1), t'.derivDeg j ≤ t'.epsDeg := fun _ ht' =>
  let ⟨t, htP, h⟩ := mem_scalePoly_iff.mp ht'; h ▸ hP t htP

theorem hasDerivLeEta_shiftEtaPoly {L S : Type*} {K : ℕ} {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, t.HasDerivLeEta) : ∀ t' ∈ shiftEtaPoly P, t'.HasDerivLeEta := fun _ ht' =>
  let ⟨t, htP, h⟩ := mem_shiftEtaPoly_iff.mp ht'
  h ▸ fun l hl => hP t htP l (Nat.lt_of_succ_lt hl)

theorem sum_derivDeg_le_epsDeg_shiftEtaPoly {L S : Type*} {K : ℕ} {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg) :
    ∀ t' ∈ shiftEtaPoly P, ∑ j : Fin (K + 1), t'.derivDeg j ≤ t'.epsDeg := fun _ ht' =>
  let ⟨t, htP, h⟩ := mem_shiftEtaPoly_iff.mp ht'; h ▸ hP t htP

theorem hasDerivLeEta_invLiouvillianPoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ) {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, t.HasDerivLeEta) :
    ∀ t' ∈ invLiouvillianPoly G H₀ hH₀ w P, t'.HasDerivLeEta := fun _ ht' =>
  let ⟨t, htP, h⟩ := mem_invLiouvillianPoly_iff.mp ht'; h ▸ hP t htP

theorem sum_derivDeg_le_epsDeg_invLiouvillianPoly {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] {K : ℕ} (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ) {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg) :
    ∀ t' ∈ invLiouvillianPoly G H₀ hH₀ w P,
      ∑ j : Fin (K + 1), t'.derivDeg j ≤ t'.epsDeg := fun _ ht' =>
  let ⟨t, htP, h⟩ := mem_invLiouvillianPoly_iff.mp ht'; h ▸ hP t htP

private lemma sum_derivDeg_derivTerm_eq {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K)
    {j : Fin K} (hj : t.derivDeg j.castSucc ≠ 0) :
    ∑ l : Fin (K + 1), (t.derivTerm j).derivDeg l = ∑ l : Fin (K + 1), t.derivDeg l := by
  have hne : j.succ ≠ j.castSucc := (Fin.castSucc_lt_succ (i := j)).ne'
  have hmem : j.succ ∈ Finset.univ.erase j.castSucc := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j.castSucc),
    ← Finset.add_sum_erase (Finset.univ.erase j.castSucc) _ hmem]
  symm
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j.castSucc),
    ← Finset.add_sum_erase (Finset.univ.erase j.castSucc) _ hmem]
  have hcongr : (∑ i ∈ (Finset.univ.erase j.castSucc).erase j.succ, (t.derivTerm j).derivDeg i) =
      ∑ i ∈ (Finset.univ.erase j.castSucc).erase j.succ, t.derivDeg i :=
    Finset.sum_congr rfl fun i hi =>
      SwitchingTerm.derivTerm_derivDeg_of_ne t
        (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  rw [← hcongr, SwitchingTerm.derivTerm_derivDeg_castSucc, SwitchingTerm.derivTerm_derivDeg_succ]
  have hj1 : 1 ≤ t.derivDeg j.castSucc := Nat.pos_of_ne_zero hj; omega

theorem hasDerivLeEta_cleanZeroCoeff_shiftEtaPoly_derivPoly {L S : Type*} {K : ℕ}
    {P : SwitchingPoly L S K} (hP : ∀ t ∈ P, t.HasDerivLeEta) :
    ∀ t' ∈ cleanZeroCoeff (shiftEtaPoly (derivPoly P)), t'.HasDerivLeEta := fun _ ht' => by
  obtain ⟨ht'_mem, ht'_nz⟩ := mem_cleanZeroCoeff_iff.mp ht'
  obtain ⟨s, hs_mem, rfl⟩ := mem_shiftEtaPoly_iff.mp ht'_mem
  obtain ⟨t, ht_mem, j, rfl⟩ := mem_derivPoly_iff.mp hs_mem
  have hj_nz : t.derivDeg j.castSucc ≠ 0 := fun h0 =>
    ht'_nz (by simp [SwitchingTerm.derivTerm_coeff, h0])
  have hj_le : (j.castSucc : ℕ) ≤ t.etaDeg := by
    by_contra hlt; push Not at hlt; exact hj_nz (hP t ht_mem j.castSucc hlt)
  intro l hl; change (t.derivTerm j).derivDeg l = 0
  have hl_eta : t.etaDeg + 1 < (l : ℕ) := hl
  have hne1 : l ≠ j.castSucc := fun h => by subst h; omega
  have hne2 : l ≠ j.succ := fun h => by
    subst h; simp only [Fin.val_succ, Fin.val_castSucc] at hl_eta hj_le; omega
  rw [SwitchingTerm.derivTerm_derivDeg_of_ne t hne1 hne2]; exact hP t ht_mem l (by omega)

theorem sum_derivDeg_le_epsDeg_cleanZeroCoeff_shiftEtaPoly_derivPoly {L S : Type*} {K : ℕ}
    {P : SwitchingPoly L S K} (hP : ∀ t ∈ P, ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg) :
    ∀ t' ∈ cleanZeroCoeff (shiftEtaPoly (derivPoly P)),
      ∑ j : Fin (K + 1), t'.derivDeg j ≤ t'.epsDeg := fun _ ht' => by
  obtain ⟨ht'_mem, ht'_nz⟩ := mem_cleanZeroCoeff_iff.mp ht'
  obtain ⟨s, hs_mem, rfl⟩ := mem_shiftEtaPoly_iff.mp ht'_mem
  obtain ⟨t, ht_mem, j, rfl⟩ := mem_derivPoly_iff.mp hs_mem
  have hj_nz : t.derivDeg j.castSucc ≠ 0 := fun h0 =>
    ht'_nz (by simp [SwitchingTerm.derivTerm_coeff, h0])
  change ∑ l : Fin (K + 1), (t.derivTerm j).derivDeg l ≤ t.epsDeg
  rw [sum_derivDeg_derivTerm_eq t hj_nz]; exact hP t ht_mem

theorem hasDerivLeEta_negICommPoly {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} {P Q : SwitchingPoly L S K}
    (hP : ∀ p ∈ P, p.HasDerivLeEta) (hQ : ∀ q ∈ Q, q.HasDerivLeEta) :
    ∀ t ∈ negICommPoly P Q, t.HasDerivLeEta := fun _ ht => by
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_negICommPoly_iff.mp ht
  exact fun l hl => by
    simp only [SwitchingTerm.negIComm_derivDeg]
    rw [hP p hp l (lt_of_le_of_lt (Nat.le_add_right _ _) hl),
      hQ q hq l (lt_of_le_of_lt (Nat.le_add_left _ _) hl)]

theorem sum_derivDeg_le_epsDeg_negICommPoly {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} {P Q : SwitchingPoly L S K}
    (hP : ∀ p ∈ P, ∑ j : Fin (K + 1), p.derivDeg j ≤ p.epsDeg)
    (hQ : ∀ q ∈ Q, ∑ j : Fin (K + 1), q.derivDeg j ≤ q.epsDeg) :
    ∀ t ∈ negICommPoly P Q, ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg := fun _ ht => by
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_negICommPoly_iff.mp ht
  simp only [SwitchingTerm.negIComm_derivDeg, SwitchingTerm.negIComm_epsDeg]
  rw [Finset.sum_add_distrib]; exact Nat.add_le_add (hP p hp) (hQ q hq)

private lemma iterNegICommPoly_inv {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (R : SwitchingTerm L S K → Prop) (hR : ∀ p q, R p → R q → R (p.negIComm q)) :
    ∀ {k : ℕ} {P : Fin k → SwitchingPoly L S K} {Q : SwitchingPoly L S K},
      (∀ j, ∀ p ∈ P j, R p) → (∀ q ∈ Q, R q) → ∀ t ∈ iterNegICommPoly P Q, R t
  | 0, _, _, _, hQ, t, ht => hQ t ht
  | _ + 1, _, _, hP, hQ, t, ht => by
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_negICommPoly_iff.mp ht
      exact hR p q (hP (Fin.last _) p hp)
        (iterNegICommPoly_inv R hR (fun j => hP j.castSucc) hQ q hq)

theorem hasDerivLeEta_iterNegICommPoly {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} :
    ∀ {k : ℕ} {P : Fin k → SwitchingPoly L S K} {Q : SwitchingPoly L S K},
      (∀ j, ∀ p ∈ P j, p.HasDerivLeEta) → (∀ q ∈ Q, q.HasDerivLeEta) →
      ∀ t ∈ iterNegICommPoly P Q, t.HasDerivLeEta :=
  iterNegICommPoly_inv SwitchingTerm.HasDerivLeEta fun p q hp hq l hl => by
    simp only [SwitchingTerm.negIComm_derivDeg]
    rw [hp l (lt_of_le_of_lt (Nat.le_add_right _ _) hl),
      hq l (lt_of_le_of_lt (Nat.le_add_left _ _) hl)]

theorem sum_derivDeg_le_epsDeg_iterNegICommPoly {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} :
    ∀ {k : ℕ} {P : Fin k → SwitchingPoly L S K} {Q : SwitchingPoly L S K},
      (∀ j, ∀ p ∈ P j, ∑ l : Fin (K + 1), p.derivDeg l ≤ p.epsDeg) →
      (∀ q ∈ Q, ∑ l : Fin (K + 1), q.derivDeg l ≤ q.epsDeg) →
      ∀ t ∈ iterNegICommPoly P Q, ∑ l : Fin (K + 1), t.derivDeg l ≤ t.epsDeg :=
  iterNegICommPoly_inv (fun t => ∑ l : Fin (K + 1), t.derivDeg l ≤ t.epsDeg) fun p q hp hq => by
    simp only [SwitchingTerm.negIComm_derivDeg, SwitchingTerm.negIComm_epsDeg]
    rw [Finset.sum_add_distrib]; exact Nat.add_le_add hp hq

end CleanAndHasDerivLeEta

/-! ### 2. Core Generators and W-Builders -/

section Builders

/-- Commutator `i [Φ₀, ·]` lifted termwise to a switching polynomial. -/
@[expose] def iCommPhi0Poly {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {K : ℕ}
    (Φ₀ : Interaction ℂ L S) (P : SwitchingPoly L S K) : SwitchingPoly L S K :=
  P.map fun t => { t with interaction := iCommInteraction Φ₀ t.interaction }

@[simp]
theorem iCommPhi0Poly_nil {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {K : ℕ}
    (Φ₀ : Interaction ℂ L S) :
    iCommPhi0Poly Φ₀ ([] : SwitchingPoly L S K) = [] :=
  rfl

@[simp]
theorem iCommPhi0Poly_cons {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {K : ℕ}
    (Φ₀ : Interaction ℂ L S) (t : SwitchingTerm L S K) (ts : SwitchingPoly L S K) :
    iCommPhi0Poly Φ₀ (t :: ts) =
      { t with interaction := iCommInteraction Φ₀ t.interaction } :: iCommPhi0Poly Φ₀ ts :=
  rfl

theorem iCommPhi0Poly_filter {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {K : ℕ}
    (Φ₀ : Interaction ℂ L S) (P : SwitchingPoly L S K) (q : SwitchingTerm L S K → Bool) :
    (iCommPhi0Poly Φ₀ P).filter q =
      iCommPhi0Poly Φ₀ (P.filter fun t =>
        q { t with interaction := iCommInteraction Φ₀ t.interaction }) := by
  simp [iCommPhi0Poly, List.filter_map, Function.comp_def]

theorem mem_iCommPhi0Poly_iff {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {K : ℕ}
    {Φ₀ : Interaction ℂ L S} {P : SwitchingPoly L S K} {t' : SwitchingTerm L S K} :
    t' ∈ iCommPhi0Poly Φ₀ P ↔
      ∃ t ∈ P, t' = { t with interaction := iCommInteraction Φ₀ t.interaction } := by
  simp [iCommPhi0Poly, eq_comm]

theorem evalHamPoly_iCommPhi0Poly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (Φ₀ : Interaction ℂ L S) (P : SwitchingPoly L S K)
    (f : ℝ → ℝ) (ε η u : ℝ) :
    evalHamPoly (iCommPhi0Poly Φ₀ P) f ε η u =
      Complex.I • (Φ₀.localHamiltonian Finset.univ * evalHamPoly P f ε η u -
        evalHamPoly P f ε η u * Φ₀.localHamiltonian Finset.univ) := by
  induction P with
  | nil => simp [iCommPhi0Poly, evalHamPoly_nil]
  | cons t ts ih =>
      rw [iCommPhi0Poly, List.map_cons, evalHamPoly_cons, evalHamPoly_cons]
      change t.scalarVal f ε η u • (iCommInteraction Φ₀ t.interaction).localHamiltonian
        Finset.univ + evalHamPoly (iCommPhi0Poly Φ₀ ts) f ε η u = _
      rw [localHamiltonian_iCommInteraction, ih]
      simp only [← Complex.coe_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_sub, smul_add, smul_comm (t.scalarVal f ε η u : ℂ) Complex.I]; abel

theorem isAdmissible_iCommPhi0Poly {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (Φ₀ : Interaction ℂ L S) {P : SwitchingPoly L S K} (hP : ∀ t ∈ P, t.IsAdmissible) :
    ∀ t' ∈ iCommPhi0Poly Φ₀ P, t'.IsAdmissible := fun _ ht' =>
  let ⟨t, htP, h⟩ := mem_iCommPhi0Poly_iff.mp ht'
  h ▸ ⟨(hP t htP).posEps, (hP t htP).posDeriv, (hP t htP).strictDerivOfEtaPos,
    (hP t htP).zeroDerivAtEtaZero⟩

theorem hasDerivLeEta_iCommPhi0Poly {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (Φ₀ : Interaction ℂ L S) {P : SwitchingPoly L S K} (hP : ∀ t ∈ P, t.HasDerivLeEta) :
    ∀ t' ∈ iCommPhi0Poly Φ₀ P, t'.HasDerivLeEta := fun _ ht' =>
  let ⟨t, htP, h⟩ := mem_iCommPhi0Poly_iff.mp ht'; h ▸ hP t htP

theorem hasOrderLt_iCommPhi0Poly {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (Φ₀ : Interaction ℂ L S) {P : SwitchingPoly L S K} (hP : ∀ t ∈ P, t.HasOrderLt) :
    ∀ t' ∈ iCommPhi0Poly Φ₀ P, t'.HasOrderLt := fun _ ht' =>
  let ⟨t, htP, h⟩ := mem_iCommPhi0Poly_iff.mp ht'; h ▸ hP t htP

theorem sum_derivDeg_le_epsDeg_iCommPhi0Poly {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (Φ₀ : Interaction ℂ L S) {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg) :
    ∀ t' ∈ iCommPhi0Poly Φ₀ P, ∑ j : Fin (K + 1), t'.derivDeg j ≤ t'.epsDeg := fun _ ht' =>
  let ⟨t, htP, h⟩ := mem_iCommPhi0Poly_iff.mp ht'; h ▸ hP t htP

/-- Leading switching-perturbation term `ε f(u) Φ_V` of degree `(1, 0)`. -/
@[expose] def baseVTerm {L S : Type*} {K : ℕ} (ΦV : Interaction ℂ L S) : SwitchingTerm L S K where
  epsDeg := 1
  etaDeg := 0
  coeff := 1
  derivDeg := fun j => if j = 0 then 1 else 0
  interaction := ΦV

section BaseVTermProj
variable {L S : Type*} {K : ℕ} (ΦV : Interaction ℂ L S)

@[simp] theorem baseVTerm_epsDeg : (baseVTerm (K := K) ΦV).epsDeg = 1 := rfl

@[simp] theorem baseVTerm_etaDeg : (baseVTerm (K := K) ΦV).etaDeg = 0 := rfl

@[simp] theorem baseVTerm_coeff : (baseVTerm (K := K) ΦV).coeff = 1 := rfl

@[simp] theorem baseVTerm_interaction : (baseVTerm (K := K) ΦV).interaction = ΦV := rfl

@[simp] theorem baseVTerm_derivDeg (j : Fin (K + 1)) :
    (baseVTerm (K := K) ΦV).derivDeg j = if j = 0 then 1 else 0 := rfl

end BaseVTermProj

theorem evalHamPoly_baseVTerm {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (ΦV : Interaction ℂ L S) (f : ℝ → ℝ) (ε η u : ℝ) :
    evalHamPoly ([baseVTerm (K := K) ΦV]) f ε η u =
      ((ε * f u : ℝ) : ℂ) • ΦV.localHamiltonian Finset.univ := by
  rw [evalHamPoly_singleton]
  have hsv : (baseVTerm (K := K) ΦV).scalarVal f ε η u = ε * f u := by
    rw [SwitchingTerm.scalarVal_eq_of_higher_zero (fun j => by
      simp [baseVTerm_derivDeg, Fin.succ_ne_zero j])]
    simp [baseVTerm_coeff, baseVTerm_epsDeg, baseVTerm_etaDeg, baseVTerm_derivDeg]
  rw [hsv, baseVTerm_interaction, ← Complex.coe_smul]

theorem isAdmissible_baseVTerm {L S : Type*} {K : ℕ} (ΦV : Interaction ℂ L S) :
    (baseVTerm (K := K) ΦV).IsAdmissible where
  posEps := le_rfl
  posDeriv := by simp [baseVTerm_derivDeg]
  strictDerivOfEtaPos h := by rw [baseVTerm_etaDeg] at h; omega
  zeroDerivAtEtaZero _ j := by simp [baseVTerm_derivDeg, Fin.succ_ne_zero j]

theorem hasDerivLeEta_baseVTerm {L S : Type*} {K : ℕ} (ΦV : Interaction ℂ L S) :
    (baseVTerm (K := K) ΦV).HasDerivLeEta := fun l hl => by
  rw [baseVTerm_etaDeg] at hl
  have hl0 : l ≠ 0 := fun h => by subst h; simp at hl
  simp [baseVTerm_derivDeg, hl0]

theorem sum_derivDeg_le_epsDeg_baseVTerm {L S : Type*} {K : ℕ} (ΦV : Interaction ℂ L S) :
    ∑ j : Fin (K + 1), (baseVTerm (K := K) ΦV).derivDeg j ≤ (baseVTerm (K := K) ΦV).epsDeg := by
  simp [baseVTerm_derivDeg, baseVTerm_epsDeg]

theorem hasOrderLt_baseVTerm {L S : Type*} {K : ℕ} (hK : 1 ≤ K) (ΦV : Interaction ℂ L S) :
    (baseVTerm (K := K) ΦV).HasOrderLt :=
  hasDerivLeEta_baseVTerm ΦV (Fin.last K) (by simp only [baseVTerm_etaDeg, Fin.val_last]; omega)

/-- Polynomial builder for the `H₀`-commutator terms `∑_{k=2}^N ((-i)^k / k!) ad_S^k(H₀)`. -/
@[expose] def superadiabaticWH0Builder {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (Φ₀ : Interaction ℂ L S) (N : ℕ) (P_S : SwitchingPoly L S K) :
    SwitchingPoly L S K :=
  ((List.range (N - 1)).map fun k0 =>
    scalePoly (((k0 + 2).factorial : ℝ)⁻¹)
      (iterNegICommPoly (fun _ : Fin (k0 + 1) => P_S) (iCommPhi0Poly Φ₀ P_S))).flatten

theorem superadiabaticWH0Builder_eq {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (Φ₀ : Interaction ℂ L S) (N : ℕ) (P_S : SwitchingPoly L S K) :
    superadiabaticWH0Builder Φ₀ N P_S =
      ((List.range (N - 1)).map fun k0 =>
        scalePoly (((k0 + 2).factorial : ℝ)⁻¹)
          (iterNegICommPoly (fun _ : Fin (k0 + 1) => P_S) (iCommPhi0Poly Φ₀ P_S))).flatten :=
  rfl

/-- Polynomial builder for the perturbation terms `∑_{r=0}^{N-1} ((-i)^r / r!) ad_S^r(ε f V)`. -/
@[expose] def superadiabaticWVBuilder {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (ΦV : Interaction ℂ L S) (N : ℕ) (P_S : SwitchingPoly L S K) :
    SwitchingPoly L S K :=
  ((List.range N).map fun r =>
    scalePoly ((r.factorial : ℝ)⁻¹)
      (iterNegICommPoly (fun _ : Fin r => P_S) [baseVTerm ΦV])).flatten

theorem superadiabaticWVBuilder_eq {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (ΦV : Interaction ℂ L S) (N : ℕ) (P_S : SwitchingPoly L S K) :
    superadiabaticWVBuilder ΦV N P_S =
      ((List.range N).map fun r =>
        scalePoly ((r.factorial : ℝ)⁻¹)
          (iterNegICommPoly (fun _ : Fin r => P_S) [baseVTerm ΦV])).flatten :=
  rfl

/-- Polynomial builder for the derivative terms `∑_{r=0}^{N-1} ((-i)^r / (r+1)!) ad_S^r(η S')`.
-/
@[expose] def superadiabaticWIBuilder {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (N : ℕ) (P_S P_D : SwitchingPoly L S K) : SwitchingPoly L S K :=
  ((List.range N).map fun r =>
    scalePoly (((r + 1).factorial : ℝ)⁻¹) (iterNegICommPoly (fun _ : Fin r => P_S) P_D)).flatten

theorem superadiabaticWIBuilder_eq {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (N : ℕ) (P_S P_D : SwitchingPoly L S K) :
    superadiabaticWIBuilder N P_S P_D =
      ((List.range N).map fun r =>
        scalePoly (((r + 1).factorial : ℝ)⁻¹)
          (iterNegICommPoly (fun _ : Fin r => P_S) P_D)).flatten :=
  rfl

/-- Single recursive `(a, b)` step constructing `W_{a, b}` from lower `ε`-degree terms `S_lt_a`
and the preceding `η`-row `S_prev_row = S_{a, b-1}`. -/
@[expose] def superadiabaticWTableStep {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (Φ₀ ΦV : Interaction ℂ L S) (N a b : ℕ)
    (S_lt_a S_prev_row : SwitchingPoly L S K) : SwitchingPoly L S K :=
  let D_lt_a := cleanZeroCoeff (shiftEtaPoly (derivPoly S_lt_a))
  let D_prev := cleanZeroCoeff (shiftEtaPoly (derivPoly S_prev_row))
  let WI_ge1 := ((List.range (N - 1)).map fun r0 =>
    scalePoly (((r0 + 2).factorial : ℝ)⁻¹)
      (iterNegICommPoly (fun _ : Fin (r0 + 1) => S_lt_a) D_lt_a)).flatten
  let WI_0 := match b with
    | 0 => []
    | _ + 1 => scalePoly 1 D_prev
  let W_raw := superadiabaticWH0Builder Φ₀ N S_lt_a ++
    superadiabaticWVBuilder ΦV N S_lt_a ++ WI_0 ++ WI_ge1
  W_raw.filter fun t => decide (t.epsDeg = a ∧ t.etaDeg = b)

theorem superadiabaticWTableStep_zero {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (Φ₀ ΦV : Interaction ℂ L S) (N a : ℕ)
    (S_lt_a S_prev_row : SwitchingPoly L S K) :
    superadiabaticWTableStep Φ₀ ΦV N a 0 S_lt_a S_prev_row =
      (superadiabaticWH0Builder Φ₀ N S_lt_a ++ superadiabaticWVBuilder ΦV N S_lt_a ++
        ((List.range (N - 1)).map fun r0 =>
          scalePoly (((r0 + 2).factorial : ℝ)⁻¹)
            (iterNegICommPoly (fun _ : Fin (r0 + 1) => S_lt_a)
              (cleanZeroCoeff (shiftEtaPoly (derivPoly S_lt_a))))).flatten).filter
        fun t => decide (t.epsDeg = a ∧ t.etaDeg = 0) := by
  simp [superadiabaticWTableStep]

theorem superadiabaticWTableStep_succ {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (Φ₀ ΦV : Interaction ℂ L S) (N a b : ℕ)
    (S_lt_a S_prev_row : SwitchingPoly L S K) :
    superadiabaticWTableStep Φ₀ ΦV N a (b + 1) S_lt_a S_prev_row =
      (superadiabaticWH0Builder Φ₀ N S_lt_a ++ superadiabaticWVBuilder ΦV N S_lt_a ++
        scalePoly 1 (cleanZeroCoeff (shiftEtaPoly (derivPoly S_prev_row))) ++
        ((List.range (N - 1)).map fun r0 =>
          scalePoly (((r0 + 2).factorial : ℝ)⁻¹)
            (iterNegICommPoly (fun _ : Fin (r0 + 1) => S_lt_a)
              (cleanZeroCoeff (shiftEtaPoly (derivPoly S_lt_a))))).flatten).filter
        fun t => decide (t.epsDeg = a ∧ t.etaDeg = b + 1) :=
  rfl

end Builders

/-! ### 3. Structural Table Recursion -/

section TableRecursion

/-- Recursive row constructor for `S_{a, b}` as a function of `b : ℕ`. -/
@[expose] def superadiabaticSTableRow {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ) (Φ₀ ΦV : Interaction ℂ L S) (N a : ℕ)
    (S_lt_a : SwitchingPoly L S K) : ℕ → SwitchingPoly L S K
  | 0 => invLiouvillianPoly G H₀ hH₀ w (superadiabaticWTableStep Φ₀ ΦV N a 0 S_lt_a [])
  | b + 1 =>
      invLiouvillianPoly G H₀ hH₀ w
        (superadiabaticWTableStep Φ₀ ΦV N a (b + 1) S_lt_a
          (superadiabaticSTableRow G H₀ hH₀ w Φ₀ ΦV N a S_lt_a b))

@[simp]
theorem superadiabaticSTableRow_zero {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ) (Φ₀ ΦV : Interaction ℂ L S) (N a : ℕ)
    (S_lt_a : SwitchingPoly L S K) :
    superadiabaticSTableRow G H₀ hH₀ w Φ₀ ΦV N a S_lt_a 0 =
      invLiouvillianPoly G H₀ hH₀ w (superadiabaticWTableStep Φ₀ ΦV N a 0 S_lt_a []) :=
  rfl

@[simp]
theorem superadiabaticSTableRow_succ {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ) (Φ₀ ΦV : Interaction ℂ L S) (N a : ℕ)
    (S_lt_a : SwitchingPoly L S K) (b : ℕ) :
    superadiabaticSTableRow G H₀ hH₀ w Φ₀ ΦV N a S_lt_a (b + 1) =
      invLiouvillianPoly G H₀ hH₀ w
        (superadiabaticWTableStep Φ₀ ΦV N a (b + 1) S_lt_a
          (superadiabaticSTableRow G H₀ hH₀ w Φ₀ ΦV N a S_lt_a b)) :=
  rfl

/-- Recursive row constructor for `W_{a, b}` as a function of `b : ℕ`. -/
@[expose] def superadiabaticWTableRow {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (Φ₀ ΦV : Interaction ℂ L S) (N a : ℕ)
    (S_lt_a : SwitchingPoly L S K) (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ) : ℕ → SwitchingPoly L S K
  | 0 => superadiabaticWTableStep Φ₀ ΦV N a 0 S_lt_a []
  | b + 1 =>
      superadiabaticWTableStep Φ₀ ΦV N a (b + 1) S_lt_a
        (superadiabaticSTableRow G H₀ hH₀ w Φ₀ ΦV N a S_lt_a b)

@[simp]
theorem superadiabaticWTableRow_zero {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (Φ₀ ΦV : Interaction ℂ L S) (N a : ℕ)
    (S_lt_a : SwitchingPoly L S K) (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ) :
    superadiabaticWTableRow Φ₀ ΦV N a S_lt_a G H₀ hH₀ w 0 =
      superadiabaticWTableStep Φ₀ ΦV N a 0 S_lt_a [] :=
  rfl

@[simp]
theorem superadiabaticWTableRow_succ {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (Φ₀ ΦV : Interaction ℂ L S) (N a : ℕ)
    (S_lt_a : SwitchingPoly L S K) (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ) (b : ℕ) :
    superadiabaticWTableRow Φ₀ ΦV N a S_lt_a G H₀ hH₀ w (b + 1) =
      superadiabaticWTableStep Φ₀ ΦV N a (b + 1) S_lt_a
        (superadiabaticSTableRow G H₀ hH₀ w Φ₀ ΦV N a S_lt_a b) :=
  rfl

theorem superadiabaticSTableRow_eq_invLiouvillianPoly {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] {K : ℕ} (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ) (Φ₀ ΦV : Interaction ℂ L S) (N a : ℕ)
    (S_lt_a : SwitchingPoly L S K) (b : ℕ) :
    superadiabaticSTableRow G H₀ hH₀ w Φ₀ ΦV N a S_lt_a b =
      invLiouvillianPoly G H₀ hH₀ w (superadiabaticWTableRow Φ₀ ΦV N a S_lt_a G H₀ hH₀ w b) := by
  cases b <;> rfl

/-- Prefix generator polynomial concatenating all rows `1 ≤ a' < m` and `0 ≤ b < K`. -/
@[expose] def superadiabaticSPrefix {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) : ℕ → SwitchingPoly L S K
  | 0 => []
  | a + 1 =>
      superadiabaticSPrefix G Φ₀ ΦV w N K a ++
        if a = 0 then []
        else (List.range K).flatMap fun b =>
          superadiabaticSTableRow G (Φ₀.localHamiltonian Finset.univ)
            (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ₀ ΦV N a
            (superadiabaticSPrefix G Φ₀ ΦV w N K a) b

@[simp]
theorem superadiabaticSPrefix_zero {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) :
    superadiabaticSPrefix G Φ₀ ΦV w N K 0 = [] :=
  rfl

@[simp]
theorem superadiabaticSPrefix_succ {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K a : ℕ) :
    superadiabaticSPrefix G Φ₀ ΦV w N K (a + 1) =
      superadiabaticSPrefix G Φ₀ ΦV w N K a ++
        if a = 0 then []
        else (List.range K).flatMap fun b =>
          superadiabaticSTableRow G (Φ₀.localHamiltonian Finset.univ)
            (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ₀ ΦV N a
            (superadiabaticSPrefix G Φ₀ ΦV w N K a) b :=
  rfl

/-- `(a, b)` entry `S_{a, b}` of the superadiabatic generator table. -/
@[expose] def superadiabaticSTable {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K a b : ℕ) : SwitchingPoly L S K :=
  if a = 0 then []
  else superadiabaticSTableRow G (Φ₀.localHamiltonian Finset.univ)
    (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ₀ ΦV N a
    (superadiabaticSPrefix G Φ₀ ΦV w N K a) b

@[simp]
theorem superadiabaticSTable_zero {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K b : ℕ) :
    superadiabaticSTable G Φ₀ ΦV w N K 0 b = [] :=
  rfl

theorem superadiabaticSTable_succ {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K a b : ℕ) :
    superadiabaticSTable G Φ₀ ΦV w N K (a + 1) b =
      superadiabaticSTableRow G (Φ₀.localHamiltonian Finset.univ)
        (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ₀ ΦV N (a + 1)
        (superadiabaticSPrefix G Φ₀ ΦV w N K (a + 1)) b :=
  rfl

/-- `(a, b)` entry `W_{a, b}` of the superadiabatic remainder-cancellation table. -/
@[expose] def superadiabaticWTable {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K a b : ℕ) : SwitchingPoly L S K :=
  if a = 0 then []
  else superadiabaticWTableRow Φ₀ ΦV N a (superadiabaticSPrefix G Φ₀ ΦV w N K a) G
    (Φ₀.localHamiltonian Finset.univ) (Φ₀.isHermitian_localHamiltonian Finset.univ) w b

@[simp]
theorem superadiabaticWTable_zero {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K b : ℕ) :
    superadiabaticWTable G Φ₀ ΦV w N K 0 b = [] :=
  rfl

theorem superadiabaticWTable_succ {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K a b : ℕ) :
    superadiabaticWTable G Φ₀ ΦV w N K (a + 1) b =
      superadiabaticWTableRow Φ₀ ΦV N (a + 1) (superadiabaticSPrefix G Φ₀ ΦV w N K (a + 1)) G
        (Φ₀.localHamiltonian Finset.univ) (Φ₀.isHermitian_localHamiltonian Finset.univ) w b :=
  rfl

theorem superadiabaticSTable_eq_invLiouvillianPoly {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S)
    (w : ℝ → ℝ) (N K a b : ℕ) :
    superadiabaticSTable G Φ₀ ΦV w N K a b =
      invLiouvillianPoly G (Φ₀.localHamiltonian Finset.univ)
        (Φ₀.isHermitian_localHamiltonian Finset.univ) w
        (superadiabaticWTable G Φ₀ ΦV w N K a b) := by
  by_cases ha : a = 0
  · subst ha; rw [superadiabaticSTable_zero, superadiabaticWTable_zero, invLiouvillianPoly_nil]
  · simp [superadiabaticSTable, superadiabaticWTable, ha,
      superadiabaticSTableRow_eq_invLiouvillianPoly]

/-- Complete superadiabatic switching generator polynomial `S_all` up to `ε`-degree `N`. -/
@[expose] def superadiabaticSAll {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) : SwitchingPoly L S K :=
  superadiabaticSPrefix G Φ₀ ΦV w N K (N + 1)

theorem superadiabaticSAll_eq {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ) (N K : ℕ) :
    superadiabaticSAll G Φ₀ ΦV w N K = superadiabaticSPrefix G Φ₀ ΦV w N K (N + 1) :=
  rfl

/-- Constant `η = 0` superadiabatic generator interactions `Φ_gen μ` (`μ : Fin N`) at order
`μ + 1`. -/
@[expose] def superadiabaticPhiGen {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) (μ : Fin N) : Interaction ℂ L S :=
  evalConstEtaZero (superadiabaticSTable G Φ₀ ΦV w N K ((μ : ℕ) + 1) 0) 1

theorem superadiabaticPhiGen_eq {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) (μ : Fin N) :
    superadiabaticPhiGen G Φ₀ ΦV w N K μ =
      evalConstEtaZero (superadiabaticSTable G Φ₀ ΦV w N K ((μ : ℕ) + 1) 0) 1 :=
  rfl

end TableRecursion

/-! ### 4. Table Invariants, Filter Equivalences, and Boundary Evaluations -/

section InvariantsAndFilters

private def GoodTerm {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K) : Prop :=
  t.IsAdmissible ∧ t.HasDerivLeEta ∧ ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg

private lemma goodTerm_with_interaction {L S : Type*} {K : ℕ} {t : SwitchingTerm L S K}
    {Φ : Interaction ℂ L S} (h : GoodTerm t) : GoodTerm { t with interaction := Φ } :=
  ⟨⟨h.1.posEps, h.1.posDeriv, h.1.strictDerivOfEtaPos, h.1.zeroDerivAtEtaZero⟩, h.2⟩

private lemma goodTerm_scalePoly {L S : Type*} {K : ℕ} (c : ℝ) {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, GoodTerm t) : ∀ t ∈ scalePoly c P, GoodTerm t := fun _ ht =>
  let ⟨s, hs, h⟩ := mem_scalePoly_iff.mp ht
  h ▸ ⟨⟨(hP s hs).1.posEps, (hP s hs).1.posDeriv, (hP s hs).1.strictDerivOfEtaPos,
    (hP s hs).1.zeroDerivAtEtaZero⟩, (hP s hs).2⟩

private lemma goodTerm_iCommPhi0Poly {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (Φ₀ : Interaction ℂ L S) {P : SwitchingPoly L S K} (hP : ∀ t ∈ P, GoodTerm t) :
    ∀ t ∈ iCommPhi0Poly Φ₀ P, GoodTerm t := fun _ ht =>
  let ⟨s, hs, h⟩ := mem_iCommPhi0Poly_iff.mp ht; h ▸ goodTerm_with_interaction (hP s hs)

private lemma goodTerm_iterNegICommPoly {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K k : ℕ} {P : Fin k → SwitchingPoly L S K} {Q : SwitchingPoly L S K}
    (hP : ∀ j, ∀ p ∈ P j, GoodTerm p) (hQ : ∀ q ∈ Q, GoodTerm q) :
    ∀ t ∈ iterNegICommPoly P Q, GoodTerm t := fun t ht =>
  ⟨isAdmissible_iterNegICommPoly (fun j p hp => (hP j p hp).1) (fun q hq => (hQ q hq).1) t ht,
    hasDerivLeEta_iterNegICommPoly (fun j p hp => (hP j p hp).2.1)
      (fun q hq => (hQ q hq).2.1) t ht,
    sum_derivDeg_le_epsDeg_iterNegICommPoly (fun j p hp => (hP j p hp).2.2)
      (fun q hq => (hQ q hq).2.2) t ht⟩

private lemma goodTerm_cleanDeriv {L S : Type*} {K : ℕ} {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, GoodTerm t) :
    ∀ t ∈ cleanZeroCoeff (shiftEtaPoly (derivPoly P)), GoodTerm t := fun t ht =>
  ⟨isAdmissible_shiftEtaPoly_derivPoly (fun s hs => (hP s hs).1) t (mem_cleanZeroCoeff_iff.mp ht).1,
    hasDerivLeEta_cleanZeroCoeff_shiftEtaPoly_derivPoly (fun s hs => (hP s hs).2.1) t ht,
    sum_derivDeg_le_epsDeg_cleanZeroCoeff_shiftEtaPoly_derivPoly (fun s hs => (hP s hs).2.2) t ht⟩

private lemma goodTerm_flatten_map {L S : Type*} {K : ℕ} {α : Type*} (l : List α)
    (g : α → SwitchingPoly L S K) (hg : ∀ a ∈ l, ∀ t ∈ g a, GoodTerm t) :
    ∀ t ∈ (l.map g).flatten, GoodTerm t := fun t ht => by
  obtain ⟨_, hl, htl⟩ := List.mem_flatten.mp ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl; exact hg a ha t htl

private lemma goodTerm_WH0Builder {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (Φ₀ : Interaction ℂ L S) (N : ℕ) {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, GoodTerm t) : ∀ t ∈ superadiabaticWH0Builder Φ₀ N P, GoodTerm t :=
  goodTerm_flatten_map _ _ fun _ _ =>
    goodTerm_scalePoly _ (goodTerm_iterNegICommPoly (fun _ => hP) (goodTerm_iCommPhi0Poly Φ₀ hP))

private lemma goodTerm_WVBuilder {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (ΦV : Interaction ℂ L S) (N : ℕ) {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, GoodTerm t) : ∀ t ∈ superadiabaticWVBuilder ΦV N P, GoodTerm t :=
  goodTerm_flatten_map _ _ fun _ _ => goodTerm_scalePoly _
    (goodTerm_iterNegICommPoly (fun _ => hP) fun q hq => by
      rw [List.mem_singleton.mp hq]
      exact ⟨isAdmissible_baseVTerm ΦV, hasDerivLeEta_baseVTerm ΦV,
        sum_derivDeg_le_epsDeg_baseVTerm ΦV⟩)

private lemma mem_superadiabaticWTableStep {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (Φ₀ ΦV : Interaction ℂ L S) (N a b : ℕ)
    {S_lt_a S_prev_row : SwitchingPoly L S K}
    (hSlt : ∀ t ∈ S_lt_a, GoodTerm t) (hSp : ∀ t ∈ S_prev_row, GoodTerm t) :
    ∀ t ∈ superadiabaticWTableStep Φ₀ ΦV N a b S_lt_a S_prev_row,
      t.epsDeg = a ∧ t.etaDeg = b ∧ GoodTerm t := fun t ht => by
  dsimp only [superadiabaticWTableStep] at ht; rw [List.mem_filter] at ht
  refine ⟨(of_decide_eq_true ht.2).1, (of_decide_eq_true ht.2).2, ?_⟩
  rcases List.mem_append.mp ht.1 with h1 | h4
  · rcases List.mem_append.mp h1 with h2 | h3
    · rcases List.mem_append.mp h2 with hH0 | hV
      · exact goodTerm_WH0Builder Φ₀ N hSlt t hH0
      · exact goodTerm_WVBuilder ΦV N hSlt t hV
    · cases b with
      | zero => simp at h3
      | succ _ => exact goodTerm_scalePoly 1 (goodTerm_cleanDeriv hSp) t h3
  · exact goodTerm_flatten_map _ _ (fun _ _ =>
      goodTerm_scalePoly _ (goodTerm_iterNegICommPoly (fun _ => hSlt) (goodTerm_cleanDeriv hSlt)))
      t h4

private lemma mem_superadiabaticSTableRow {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ) (Φ₀ ΦV : Interaction ℂ L S) (N a : ℕ)
    {S_lt_a : SwitchingPoly L S K} (hSlt : ∀ t ∈ S_lt_a, GoodTerm t) :
    ∀ b : ℕ, ∀ t ∈ superadiabaticSTableRow G H₀ hH₀ w Φ₀ ΦV N a S_lt_a b,
      t.epsDeg = a ∧ t.etaDeg = b ∧ GoodTerm t
  | 0, _, ht => by
      obtain ⟨s, hs, rfl⟩ := mem_invLiouvillianPoly_iff.mp ht
      have h := mem_superadiabaticWTableStep Φ₀ ΦV N a 0 hSlt
        (fun _ h => absurd h List.not_mem_nil) s hs
      exact ⟨h.1, h.2.1, goodTerm_with_interaction h.2.2⟩
  | b + 1, _, ht => by
      obtain ⟨s, hs, rfl⟩ := mem_invLiouvillianPoly_iff.mp ht
      have h := mem_superadiabaticWTableStep Φ₀ ΦV N a (b + 1) hSlt (fun x hx =>
        (mem_superadiabaticSTableRow G H₀ hH₀ w Φ₀ ΦV N a hSlt b x hx).2.2) s hs
      exact ⟨h.1, h.2.1, goodTerm_with_interaction h.2.2⟩

theorem mem_superadiabaticSPrefix {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) :
    ∀ m : ℕ, ∀ t ∈ superadiabaticSPrefix G Φ₀ ΦV w N K m,
      1 ≤ t.epsDeg ∧ t.epsDeg < m ∧ t.etaDeg < K ∧ t.IsAdmissible ∧ t.HasDerivLeEta ∧
        t.HasOrderLt ∧ ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg
  | 0, _, ht => by simp [superadiabaticSPrefix] at ht
  | m + 1, t, ht => by
      rw [superadiabaticSPrefix, List.mem_append] at ht
      have ih := mem_superadiabaticSPrefix G Φ₀ ΦV w N K m
      rcases ht with ht_pre | ht_row
      · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih t ht_pre
        exact ⟨h1, Nat.lt_succ_of_lt h2, h3, h4, h5, h6, h7⟩
      · by_cases hm : m = 0
        · simp [hm] at ht_row
        · simp only [hm, ↓reduceIte, List.mem_flatMap, List.mem_range] at ht_row
          obtain ⟨b, hbK, htb⟩ := ht_row
          have hSlt : ∀ x ∈ superadiabaticSPrefix G Φ₀ ΦV w N K m, GoodTerm x := fun x hx =>
            ⟨(ih x hx).2.2.2.1, (ih x hx).2.2.2.2.1, (ih x hx).2.2.2.2.2.2⟩
          have hrow := mem_superadiabaticSTableRow G (Φ₀.localHamiltonian Finset.univ)
            (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ₀ ΦV N m hSlt b t htb
          exact ⟨by omega, by omega, hrow.2.1 ▸ hbK, hrow.2.2.1, hrow.2.2.2.1,
            SwitchingTerm.hasOrderLt_of_hasDerivLeEta (hrow.2.1 ▸ hbK) hrow.2.2.2.1,
            hrow.2.2.2.2⟩

theorem mem_superadiabaticSAll {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) :
    ∀ t ∈ superadiabaticSAll G Φ₀ ΦV w N K,
      1 ≤ t.epsDeg ∧ t.epsDeg ≤ N ∧ t.etaDeg < K ∧ t.IsAdmissible ∧ t.HasDerivLeEta ∧
        t.HasOrderLt ∧ ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg := fun t ht =>
  let h := mem_superadiabaticSPrefix G Φ₀ ΦV w N K (N + 1) t ht
  ⟨h.1, Nat.lt_succ_iff.mp h.2.1, h.2.2⟩

theorem mem_superadiabaticWTable {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    {N K a b : ℕ} (ha : 1 ≤ a) :
    ∀ t ∈ superadiabaticWTable G Φ₀ ΦV w N K a b,
      t.epsDeg = a ∧ t.etaDeg = b ∧ t.IsAdmissible ∧ t.HasDerivLeEta ∧
        ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg := fun t ht => by
  have ha0 : a ≠ 0 := by omega
  simp only [superadiabaticWTable, ha0, ↓reduceIte] at ht
  have hpre := mem_superadiabaticSPrefix G Φ₀ ΦV w N K a
  have hSlt : ∀ x ∈ superadiabaticSPrefix G Φ₀ ΦV w N K a, GoodTerm x := fun x hx =>
    ⟨(hpre x hx).2.2.2.1, (hpre x hx).2.2.2.2.1, (hpre x hx).2.2.2.2.2.2⟩
  cases b with
  | zero =>
      exact mem_superadiabaticWTableStep Φ₀ ΦV N a 0 hSlt
        (fun _ h => absurd h List.not_mem_nil) t ht
  | succ b' =>
      exact mem_superadiabaticWTableStep Φ₀ ΦV N a (b' + 1) hSlt (fun x hx =>
        (mem_superadiabaticSTableRow G (Φ₀.localHamiltonian Finset.univ)
          (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ₀ ΦV N a hSlt b' x hx).2.2) t ht

theorem mem_superadiabaticSTable {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    {N K a b : ℕ} (ha : 1 ≤ a) :
    ∀ t ∈ superadiabaticSTable G Φ₀ ΦV w N K a b,
      t.epsDeg = a ∧ t.etaDeg = b ∧ t.IsAdmissible ∧ t.HasDerivLeEta ∧
        ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg := fun _ ht => by
  rw [superadiabaticSTable_eq_invLiouvillianPoly] at ht
  obtain ⟨s, hs, rfl⟩ := mem_invLiouvillianPoly_iff.mp ht
  have h := mem_superadiabaticWTable G Φ₀ ΦV w ha s hs
  exact ⟨h.1, h.2.1, goodTerm_with_interaction h.2.2⟩

theorem hasOrderLt_of_mem_superadiabaticWTable {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    {N K a b : ℕ} (ha : 1 ≤ a) (hb : b < K) :
    ∀ t ∈ superadiabaticWTable G Φ₀ ΦV w N K a b, t.HasOrderLt := fun t ht =>
  let h := mem_superadiabaticWTable G Φ₀ ΦV w ha t ht
  SwitchingTerm.hasOrderLt_of_hasDerivLeEta (h.2.1 ▸ hb) h.2.2.2.1

theorem hasOrderLt_of_mem_superadiabaticSTable {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    {N K a b : ℕ} (ha : 1 ≤ a) (hb : b < K) :
    ∀ t ∈ superadiabaticSTable G Φ₀ ΦV w N K a b, t.HasOrderLt := fun t ht =>
  let h := mem_superadiabaticSTable G Φ₀ ΦV w ha t ht
  SwitchingTerm.hasOrderLt_of_hasDerivLeEta (h.2.1 ▸ hb) h.2.2.2.1

theorem mem_superadiabaticSTableRow_invariants {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] {K : ℕ} (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ) (Φ₀ ΦV : Interaction ℂ L S) (N a : ℕ)
    {S_lt_a : SwitchingPoly L S K}
    (hSlt : ∀ t ∈ S_lt_a,
      t.IsAdmissible ∧ t.HasDerivLeEta ∧ ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg)
    (b : ℕ) :
    ∀ t ∈ superadiabaticSTableRow G H₀ hH₀ w Φ₀ ΦV N a S_lt_a b,
      t.epsDeg = a ∧ t.etaDeg = b ∧ t.IsAdmissible ∧ t.HasDerivLeEta ∧
        ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg :=
  mem_superadiabaticSTableRow G H₀ hH₀ w Φ₀ ΦV N a hSlt b

private lemma superadiabaticSTableRow_prefix_deg {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K m b : ℕ) :
    ∀ t ∈ superadiabaticSTableRow G (Φ₀.localHamiltonian Finset.univ)
        (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ₀ ΦV N m
        (superadiabaticSPrefix G Φ₀ ΦV w N K m) b, t.epsDeg = m ∧ t.etaDeg = b := fun t ht => by
  have hpre := mem_superadiabaticSPrefix G Φ₀ ΦV w N K m
  have h := mem_superadiabaticSTableRow G (Φ₀.localHamiltonian Finset.univ)
    (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ₀ ΦV N m
    (fun x hx => ⟨(hpre x hx).2.2.2.1, (hpre x hx).2.2.2.2.1, (hpre x hx).2.2.2.2.2.2⟩) b t ht
  exact ⟨h.1, h.2.1⟩

private lemma list_range_flatMap_filter_eq {α : Type*} (f : ℕ → List α)
    (p : α → Bool) (b : ℕ) :
    ∀ K : ℕ, (∀ b' < K, ∀ x ∈ f b', p x = decide (b' = b)) →
      ((List.range K).flatMap f).filter p = if b < K then f b else []
  | 0, _ => by simp
  | K + 1, h => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filter_append,
        list_range_flatMap_filter_eq f p b K fun b' hb' => h b' (Nat.lt_succ_of_lt hb')]
      have hK_filt : (f K).filter p = if b = K then f K else [] := by
        by_cases hbe : b = K
        · subst hbe; simp only [↓reduceIte, List.filter_eq_self]
          exact fun x hx => by simp [h b (Nat.lt_succ_self b) x hx]
        · simp only [hbe, ↓reduceIte, List.filter_eq_nil_iff]
          exact fun x hx => by simp [h K (Nat.lt_succ_self K) x hx, Ne.symm hbe]
      rw [hK_filt]; rcases Nat.lt_trichotomy b K with hlt | heq | hgt
      · simp [hlt, Nat.lt_succ_of_lt hlt, hlt.ne]
      · subst heq; simp [Nat.lt_succ_self b]
      · simp [show ¬(b < K + 1) by omega, show ¬(b < K) by omega, hgt.ne']

theorem superadiabaticSPrefix_filter_lt {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) :
    ∀ m a : ℕ,
      (superadiabaticSPrefix G Φ₀ ΦV w N K m).filter (fun t => decide (t.epsDeg < a)) =
        superadiabaticSPrefix G Φ₀ ΦV w N K (min m a)
  | 0, _ => by simp [superadiabaticSPrefix]
  | m + 1, a => by
      rw [superadiabaticSPrefix, List.filter_append,
        superadiabaticSPrefix_filter_lt G Φ₀ ΦV w N K m a]
      have hrow_deg := superadiabaticSTableRow_prefix_deg G Φ₀ ΦV w N K m
      let row := fun b => superadiabaticSTableRow G (Φ₀.localHamiltonian Finset.univ)
        (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ₀ ΦV N m
        (superadiabaticSPrefix G Φ₀ ΦV w N K m) b
      by_cases hma : m < a
      · rw [min_eq_left (Nat.succ_le_of_lt hma), min_eq_left hma.le, superadiabaticSPrefix]; congr 1
        by_cases hm0 : m = 0
        · simp [hm0]
        · simp only [hm0, ↓reduceIte, List.filter_eq_self, List.mem_flatMap, List.mem_range]
          rintro t ⟨b, _, htb⟩; simpa [(hrow_deg b t htb).1] using hma
      · have ham : a ≤ m := not_lt.mp hma
        rw [min_eq_right (ham.trans (Nat.le_succ m)), min_eq_right ham]
        by_cases hm0 : m = 0
        · simp [hm0]
        · have hnil : ((List.range K).flatMap row).filter (fun t => decide (t.epsDeg < a)) =
              [] := List.filter_eq_nil_iff.mpr fun t ht => by
            obtain ⟨b, _, htb⟩ := List.mem_flatMap.mp ht; simp [(hrow_deg b t htb).1, ham]
          dsimp only [row] at hnil; simp [hm0, hnil]

theorem superadiabaticSPrefix_filter_eq {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) :
    ∀ m a b : ℕ,
      (superadiabaticSPrefix G Φ₀ ΦV w N K m).filter
          (fun t => decide (t.epsDeg = a ∧ t.etaDeg = b)) =
        if 1 ≤ a ∧ a < m ∧ b < K then superadiabaticSTable G Φ₀ ΦV w N K a b else []
  | 0, _, _ => by simp [superadiabaticSPrefix]
  | m + 1, a, b => by
      rw [superadiabaticSPrefix, List.filter_append,
        superadiabaticSPrefix_filter_eq G Φ₀ ΦV w N K m a b]
      have hrow_deg := superadiabaticSTableRow_prefix_deg G Φ₀ ΦV w N K m
      let row := fun b' => superadiabaticSTableRow G (Φ₀.localHamiltonian Finset.univ)
        (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ₀ ΦV N m
        (superadiabaticSPrefix G Φ₀ ΦV w N K m) b'
      by_cases hm0 : m = 0
      · subst hm0; simp [superadiabaticSTable]; omega
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0; simp only [hm0, ↓reduceIte]
        by_cases ham : a = m
        · subst ham
          simp only [show ¬(1 ≤ a ∧ a < a ∧ b < K) by omega, ↓reduceIte, List.nil_append]
          rw [list_range_flatMap_filter_eq row (fun t => decide (t.epsDeg = a ∧ t.etaDeg = b)) b K
            fun b' _ t ht => by have hd := hrow_deg b' t ht; simp [hd.1, hd.2]]
          dsimp only [row]; simp [superadiabaticSTable, hm0, hm1, Nat.lt_succ_self a]
        · have hrow_nil : ((List.range K).flatMap row).filter
              (fun t => decide (t.epsDeg = a ∧ t.etaDeg = b)) = [] :=
            List.filter_eq_nil_iff.mpr fun t ht => by
              obtain ⟨b', _, htb⟩ := List.mem_flatMap.mp ht
              simp [(hrow_deg b' t htb).1, Ne.symm ham]
          dsimp only [row] at hrow_nil
          rw [hrow_nil, List.append_nil]
          simp [show (1 ≤ a ∧ a < m ∧ b < K) ↔ (1 ≤ a ∧ a < m + 1 ∧ b < K) by omega]

private lemma epsDeg_pos_of_mem_iterNegICommPoly {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} :
    ∀ {k : ℕ} {P : Fin k → SwitchingPoly L S K} {Q : SwitchingPoly L S K},
      (∀ j, ∀ p ∈ P j, 1 ≤ p.epsDeg) → (∀ q ∈ Q, 1 ≤ q.epsDeg) →
      ∀ t ∈ iterNegICommPoly P Q, 1 ≤ t.epsDeg
  | 0, _, _, _, hQ, t, ht => hQ t ht
  | _ + 1, _, _, hP, _, t, ht => by
      obtain ⟨p, hp, _, _, rfl⟩ := mem_negICommPoly_iff.mp ht
      have hp1 := hP (Fin.last _) p hp
      simp only [SwitchingTerm.negIComm_epsDeg]; omega

private lemma map_negIComm_filter_le {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (p : SwitchingTerm L S K) (hp : 1 ≤ p.epsDeg) (Q : SwitchingPoly L S K)
    (hQ : ∀ q ∈ Q, 1 ≤ q.epsDeg) (a : ℕ) :
    (Q.map (p.negIComm ·)).filter (fun t => decide (t.epsDeg ≤ a)) =
      ((Q.filter fun q => decide (q.epsDeg < a)).map (p.negIComm ·)).filter
        fun t => decide (t.epsDeg ≤ a) := by
  induction Q with
  | nil => simp
  | cons q qs ih =>
      have hq1 := hQ q List.mem_cons_self
      have ih' := ih fun s hs => hQ s (List.mem_cons_of_mem q hs)
      rw [List.map_cons, List.filter_cons, List.filter_cons]
      by_cases hqa : q.epsDeg < a
      · simp only [hqa, decide_true, ih']
        by_cases hpqa : p.epsDeg + q.epsDeg ≤ a <;> simp [hpqa]
      · have hgt : ¬(p.epsDeg + q.epsDeg ≤ a) := by omega
        simp [hqa, hgt, ih']

private lemma negICommPoly_filter_le {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (P Q : SwitchingPoly L S K) (a : ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p.epsDeg) (hQ : ∀ q ∈ Q, 1 ≤ q.epsDeg) :
    (negICommPoly P Q).filter (fun t => decide (t.epsDeg ≤ a)) =
      (negICommPoly (P.filter fun p => decide (p.epsDeg < a))
        (Q.filter fun q => decide (q.epsDeg < a))).filter
        fun t => decide (t.epsDeg ≤ a) := by
  induction P with
  | nil => simp [negICommPoly_nil_left]
  | cons p ps ih =>
      have hp1 := hP p List.mem_cons_self
      have ih' := ih fun s hs => hP s (List.mem_cons_of_mem p hs)
      rw [negICommPoly_cons_left, List.filter_append, ih', List.filter_cons]
      by_cases hpa : p.epsDeg < a
      · simp only [hpa, decide_true, ↓reduceIte, negICommPoly_cons_left, List.filter_append,
          map_negIComm_filter_le p hp1 Q hQ a]
      · have hnil : ((Q.map (p.negIComm ·)).filter fun t => decide (t.epsDeg ≤ a)) = [] :=
          List.filter_eq_nil_iff.mpr fun t ht => by
            obtain ⟨q, hqQ, rfl⟩ := List.mem_map.mp ht; have hq1 := hQ q hqQ
            simp only [SwitchingTerm.negIComm_epsDeg]
            intro h; exact absurd (of_decide_eq_true h) (by omega)
        simp [hpa, hnil]

private lemma filter_epsDeg_lt_lt {L S : Type*} {K : ℕ} (P : SwitchingPoly L S K) {d a : ℕ}
    (hda : d ≤ a) :
    (P.filter fun t => decide (t.epsDeg < a)).filter (fun t => decide (t.epsDeg < d)) =
      P.filter fun t => decide (t.epsDeg < d) := by
  rw [List.filter_filter]; congr 1; funext t
  by_cases h1 : t.epsDeg < d
  · simp [h1, Nat.lt_of_lt_of_le h1 hda]
  · simp [h1]

theorem iterNegICommPoly_filter_le {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} :
    ∀ {k : ℕ}, 1 ≤ k →
      ∀ (P : Fin k → SwitchingPoly L S K) (Q : SwitchingPoly L S K) (a : ℕ),
        (∀ j, ∀ p ∈ P j, 1 ≤ p.epsDeg) → (∀ q ∈ Q, 1 ≤ q.epsDeg) →
        (iterNegICommPoly P Q).filter (fun t => decide (t.epsDeg ≤ a)) =
          (iterNegICommPoly (fun j => (P j).filter fun t => decide (t.epsDeg < a))
            (Q.filter fun t => decide (t.epsDeg < a))).filter
            fun t => decide (t.epsDeg ≤ a)
  | 0, hk, _, _, _, _, _ => by omega
  | 1, _, P, Q, a, hP, hQ => negICommPoly_filter_le (P (Fin.last 0)) Q a (hP (Fin.last 0)) hQ
  | m + 2, _, P, Q, a, hP, hQ => by
      let B := iterNegICommPoly (fun j : Fin (m + 1) => P j.castSucc) Q
      let P' : Fin (m + 2) → SwitchingPoly L S K :=
        fun j => (P j).filter fun t => decide (t.epsDeg < a)
      let Q' := Q.filter fun t => decide (t.epsDeg < a)
      let B' := iterNegICommPoly (fun j : Fin (m + 1) => P' j.castSucc) Q'
      have hB1 := epsDeg_pos_of_mem_iterNegICommPoly (fun j => hP j.castSucc) hQ
      have hP'1 : ∀ j, ∀ p ∈ P' j, 1 ≤ p.epsDeg :=
        fun j p hp => hP j p (List.mem_filter.mp hp).1
      have hQ'1 : ∀ q ∈ Q', 1 ≤ q.epsDeg := fun q hq => hQ q (List.mem_filter.mp hq).1
      have hB'1 := epsDeg_pos_of_mem_iterNegICommPoly (fun j => hP'1 j.castSucc) hQ'1
      have hP'_id : (P' (Fin.last (m + 1))).filter (fun t => decide (t.epsDeg < a)) =
          P' (Fin.last (m + 1)) := List.filter_eq_self.mpr fun t ht => (List.mem_filter.mp ht).2
      have hBB' : B.filter (fun t => decide (t.epsDeg < a)) =
          B'.filter (fun t => decide (t.epsDeg < a)) := by
        cases a with
        | zero => simp
        | succ d =>
            have hdec : (fun t : SwitchingTerm L S K => decide (t.epsDeg < d + 1)) =
                fun t => decide (t.epsDeg ≤ d) := funext fun _ => by simp
            have hPf : (fun j : Fin (m + 1) =>
                (P' j.castSucc).filter fun t => decide (t.epsDeg < d)) =
                fun j => (P j.castSucc).filter fun t => decide (t.epsDeg < d) :=
              funext fun j => filter_epsDeg_lt_lt (P j.castSucc) (Nat.le_succ d)
            rw [hdec]; dsimp only [B, B']
            rw [iterNegICommPoly_filter_le (Nat.le_add_left 1 m) _ Q d (fun j => hP j.castSucc) hQ,
              iterNegICommPoly_filter_le (Nat.le_add_left 1 m) _ Q' d
                (fun j => hP'1 j.castSucc) hQ'1, hPf, filter_epsDeg_lt_lt Q (Nat.le_succ d)]
      change (negICommPoly (P (Fin.last (m + 1))) B).filter _ =
        (negICommPoly (P' (Fin.last (m + 1))) B').filter _
      rw [negICommPoly_filter_le (P (Fin.last (m + 1))) B a (hP (Fin.last (m + 1))) hB1,
        negICommPoly_filter_le (P' (Fin.last (m + 1))) B' a (hP'1 (Fin.last (m + 1))) hB'1,
        hP'_id, hBB']

/-- Complete unexpanded remainder polynomial `W_all` constructed from `S_all`. -/
@[expose] def superadiabaticWAll {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) : SwitchingPoly L S K :=
  let S_all := superadiabaticSAll G Φ₀ ΦV w N K
  superadiabaticWH0Builder Φ₀ N S_all ++
    superadiabaticWVBuilder ΦV N S_all ++
    superadiabaticWIBuilder N S_all (cleanZeroCoeff (shiftEtaPoly (derivPoly S_all)))

theorem superadiabaticWAll_eq {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ) (N K : ℕ) :
    superadiabaticWAll G Φ₀ ΦV w N K =
      superadiabaticWH0Builder Φ₀ N (superadiabaticSAll G Φ₀ ΦV w N K) ++
        superadiabaticWVBuilder ΦV N (superadiabaticSAll G Φ₀ ΦV w N K) ++
        superadiabaticWIBuilder N (superadiabaticSAll G Φ₀ ΦV w N K)
          (cleanZeroCoeff (shiftEtaPoly (derivPoly (superadiabaticSAll G Φ₀ ΦV w N K)))) :=
  rfl

private lemma filter_eq_filter_le_filter_eq {L S : Type*} {K : ℕ} (P : SwitchingPoly L S K)
    (a b : ℕ) :
    P.filter (fun t => decide (t.epsDeg = a ∧ t.etaDeg = b)) =
      (P.filter (fun t => decide (t.epsDeg ≤ a))).filter
        fun t => decide (t.epsDeg = a ∧ t.etaDeg = b) := by
  rw [List.filter_filter]; congr 1; funext t
  by_cases ha : t.epsDeg = a <;> by_cases hb : t.etaDeg = b <;> simp [ha, hb]

private lemma filter_derivPoly_comm {L S : Type*} {K : ℕ} (P : SwitchingPoly L S K)
    (q : SwitchingTerm L S K → Bool)
    (hq : ∀ (t : SwitchingTerm L S K) (j : Fin K), q (t.derivTerm j) = q t) :
    (derivPoly P).filter q = derivPoly (P.filter q) := by
  induction P with
  | nil => rw [derivPoly_nil, List.filter_nil, derivPoly_nil]
  | cons t ts ih =>
      have hhd : (List.ofFn t.derivTerm).filter q = if q t then List.ofFn t.derivTerm else [] := by
        cases hqt : q t
        · exact List.filter_eq_nil_iff.mpr fun s hs => by
            obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs; simp [hq t j, hqt]
        · exact List.filter_eq_self.mpr fun s hs => by
            obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs; simp [hq t j, hqt]
      rw [derivPoly_cons, List.filter_append, hhd, ih, List.filter_cons]
      cases q t <;> simp [derivPoly_cons]

private lemma filter_idem_of_eq {L S : Type*} {K : ℕ} {P Q : SwitchingPoly L S K} (a : ℕ)
    (h : P.filter (fun t => decide (t.epsDeg < a)) = Q) :
    Q.filter (fun t => decide (t.epsDeg < a)) = Q := by
  rw [← h, List.filter_filter]; congr 1; funext t; simp

private lemma flatten_range_iterNegIComm_nil_left {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (m : ℕ) (c : ℕ → ℝ) (Q : SwitchingPoly L S K) :
    ((List.range m).map fun k =>
      scalePoly (c k)
        (iterNegICommPoly (fun _ : Fin (k + 1) => ([] : SwitchingPoly L S K)) Q)).flatten =
      [] := by
  rw [List.flatten_eq_nil_iff]; intro _ hl; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl
  rw [iterNegICommPoly_succ, negICommPoly_nil_left, scalePoly_nil]

private lemma builder_filter_eq {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (S₁ S₂ Q₁ Q₂ : SwitchingPoly L S K) (c : ℕ → ℝ) (m a b : ℕ)
    (hS₁ : ∀ t ∈ S₁, 1 ≤ t.epsDeg) (hQ₁ : ∀ q ∈ Q₁, 1 ≤ q.epsDeg)
    (hS₂ : ∀ t ∈ S₂, 1 ≤ t.epsDeg) (hQ₂ : ∀ q ∈ Q₂, 1 ≤ q.epsDeg)
    (hS_eq : S₁.filter (fun t => decide (t.epsDeg < a)) = S₂)
    (hQ_eq : Q₁.filter (fun t => decide (t.epsDeg < a)) = Q₂) :
    (((List.range m).map fun k0 =>
        scalePoly (c k0) (iterNegICommPoly (fun _ : Fin (k0 + 1) => S₁) Q₁)).flatten).filter
        (fun t => decide (t.epsDeg = a ∧ t.etaDeg = b)) =
      (((List.range m).map fun k0 =>
        scalePoly (c k0) (iterNegICommPoly (fun _ : Fin (k0 + 1) => S₂) Q₂)).flatten).filter
        (fun t => decide (t.epsDeg = a ∧ t.etaDeg = b)) := by
  simp only [List.filter_flatten, List.map_map, Function.comp_def]
  congr 1; refine List.map_congr_left fun k0 _ => ?_
  have h1 := iterNegICommPoly_filter_le (Nat.le_add_left 1 k0)
    (fun _ : Fin (k0 + 1) => S₁) Q₁ a (fun _ => hS₁) hQ₁
  have h2 := iterNegICommPoly_filter_le (Nat.le_add_left 1 k0)
    (fun _ : Fin (k0 + 1) => S₂) Q₂ a (fun _ => hS₂) hQ₂
  rw [scalePoly_filter, scalePoly_filter]
  congr 1
  conv_lhs => rw [filter_eq_filter_le_filter_eq _ a b, h1, hS_eq, hQ_eq]
  conv_rhs => rw [filter_eq_filter_le_filter_eq _ a b, h2,
    filter_idem_of_eq a hS_eq, filter_idem_of_eq a hQ_eq]

theorem superadiabaticWAll_filter_eq_superadiabaticWTable {L S : Type*} [Fintype L]
    [DecidableEq L] [Fintype S] [DecidableEq S] (G : SimpleGraph L)
    (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ) {N K a b : ℕ}
    (hN : 1 ≤ N) (ha1 : 1 ≤ a) (haN : a ≤ N) (hb : b < K) :
    (superadiabaticWAll G Φ₀ ΦV w N K).filter
        (fun t => decide (t.epsDeg = a ∧ t.etaDeg = b)) =
      superadiabaticWTable G Φ₀ ΦV w N K a b := by
  let S_all := superadiabaticSAll G Φ₀ ΦV w N K
  let S_lt_a := superadiabaticSPrefix G Φ₀ ΦV w N K a
  let D_all := cleanZeroCoeff (shiftEtaPoly (derivPoly S_all))
  let D_lt_a := cleanZeroCoeff (shiftEtaPoly (derivPoly S_lt_a))
  let p : SwitchingTerm L S K → Bool := fun t => decide (t.epsDeg = a ∧ t.etaDeg = b)
  have hSall_lt : S_all.filter (fun t => decide (t.epsDeg < a)) = S_lt_a := by
    dsimp only [S_all, superadiabaticSAll, S_lt_a]
    rw [superadiabaticSPrefix_filter_lt, min_eq_right (Nat.le_succ_of_le haN)]
  have hDall_lt : D_all.filter (fun t => decide (t.epsDeg < a)) = D_lt_a := by
    dsimp only [D_all, D_lt_a]
    rw [cleanZeroCoeff_filter, shiftEtaPoly_filter]
    have hderiv_eq : (derivPoly S_all).filter (fun t => decide (t.epsDeg < a)) =
        derivPoly S_lt_a := by
      rw [filter_derivPoly_comm S_all _ (fun _ _ => rfl), hSall_lt]
    simpa only [List.map_id] using congrArg (fun R => cleanZeroCoeff (shiftEtaPoly R)) hderiv_eq
  have hSall_pos : ∀ t ∈ S_all, 1 ≤ t.epsDeg :=
    fun t ht => (mem_superadiabaticSAll G Φ₀ ΦV w N K t ht).1
  have hSlt_pos : ∀ t ∈ S_lt_a, 1 ≤ t.epsDeg :=
    fun t ht => (mem_superadiabaticSPrefix G Φ₀ ΦV w N K a t ht).1
  have hD_pos : ∀ R : SwitchingPoly L S K, (∀ t ∈ R, 1 ≤ t.epsDeg) →
      ∀ t ∈ cleanZeroCoeff (shiftEtaPoly (derivPoly R)), 1 ≤ t.epsDeg := fun R hR t ht => by
    obtain ⟨s, hs, rfl⟩ := mem_shiftEtaPoly_iff.mp (mem_cleanZeroCoeff_iff.mp ht).1
    exact epsDeg_pos_of_mem_derivPoly hR (t' := s) hs
  have hiC_pos : ∀ R : SwitchingPoly L S K, (∀ t ∈ R, 1 ≤ t.epsDeg) →
      ∀ t ∈ iCommPhi0Poly Φ₀ R, 1 ≤ t.epsDeg := fun R hR t ht =>
    let ⟨s, hs, h⟩ := mem_iCommPhi0Poly_iff.mp ht; h ▸ hR s hs
  have hSall_iComm_lt :
      (iCommPhi0Poly Φ₀ S_all).filter (fun t => decide (t.epsDeg < a)) =
        iCommPhi0Poly Φ₀ S_lt_a := by
    rw [iCommPhi0Poly_filter]; exact congrArg (iCommPhi0Poly Φ₀) hSall_lt
  have hH0 : (superadiabaticWH0Builder Φ₀ N S_all).filter p =
      (superadiabaticWH0Builder Φ₀ N S_lt_a).filter p :=
    builder_filter_eq S_all S_lt_a (iCommPhi0Poly Φ₀ S_all) (iCommPhi0Poly Φ₀ S_lt_a)
      (fun k0 => ((k0 + 2).factorial : ℝ)⁻¹) (N - 1) a b hSall_pos (hiC_pos S_all hSall_pos)
      hSlt_pos (hiC_pos S_lt_a hSlt_pos) hSall_lt hSall_iComm_lt
  have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
  have hbase_pos : ∀ q ∈ ([baseVTerm (K := K) ΦV] : SwitchingPoly L S K), 1 ≤ q.epsDeg :=
    fun q hq => by rw [List.mem_singleton.mp hq, baseVTerm_epsDeg]
  have hV : (superadiabaticWVBuilder ΦV N S_all).filter p =
      (superadiabaticWVBuilder ΦV N S_lt_a).filter p := by
    simp only [superadiabaticWVBuilder]
    conv_lhs => rw [hN_eq, List.range_succ_eq_map]
    conv_rhs => rw [hN_eq, List.range_succ_eq_map]
    simp only [List.map_cons, List.flatten_cons, List.filter_append, List.map_map,
      Function.comp_def]; congr 1
    let Q₂ := ([baseVTerm (K := K) ΦV]).filter fun t => decide (t.epsDeg < a)
    have hQ₂_pos : ∀ q ∈ Q₂, 1 ≤ q.epsDeg := fun q hq => hbase_pos q (List.mem_filter.mp hq).1
    rw [builder_filter_eq S_all S_lt_a [baseVTerm ΦV] Q₂ (fun r0 => ((r0 + 1).factorial : ℝ)⁻¹)
      (N - 1) a b hSall_pos hbase_pos hSlt_pos hQ₂_pos hSall_lt rfl]
    by_cases ha2 : 2 ≤ a
    · have hQ : Q₂ = [baseVTerm (K := K) ΦV] := by simp [Q₂, baseVTerm_epsDeg]; omega
      rw [hQ]
    · have ha_eq : a = 1 := by omega
      have hSlt1 : S_lt_a = [] := by
        rw [← hSall_lt, List.filter_eq_nil_iff]; intro t ht; have := hSall_pos t ht
        simp only [decide_eq_true_eq]; omega
      rw [hSlt1, flatten_range_iterNegIComm_nil_left, flatten_range_iterNegIComm_nil_left]
  let WI_ge1_all := ((List.range (N - 1)).map fun r0 =>
    scalePoly (((r0 + 2).factorial : ℝ)⁻¹)
      (iterNegICommPoly (fun _ : Fin (r0 + 1) => S_all) D_all)).flatten
  let WI_ge1_lt := ((List.range (N - 1)).map fun r0 =>
    scalePoly (((r0 + 2).factorial : ℝ)⁻¹)
      (iterNegICommPoly (fun _ : Fin (r0 + 1) => S_lt_a) D_lt_a)).flatten
  have hWI_eq : superadiabaticWIBuilder N S_all D_all = scalePoly 1 D_all ++ WI_ge1_all := by
    rw [superadiabaticWIBuilder]; conv_lhs => rw [hN_eq, List.range_succ_eq_map]
    simp only [List.map_cons, List.flatten_cons, iterNegICommPoly_zero, Nat.zero_add,
      Nat.factorial_one, Nat.cast_one, inv_one, List.map_map]; rfl
  have hWI_ge1 : WI_ge1_all.filter p = WI_ge1_lt.filter p :=
    builder_filter_eq S_all S_lt_a D_all D_lt_a (fun r0 => ((r0 + 2).factorial : ℝ)⁻¹)
      (N - 1) a b hSall_pos (hD_pos S_all hSall_pos) hSlt_pos (hD_pos S_lt_a hSlt_pos)
      hSall_lt hDall_lt
  have ha0 : a ≠ 0 := by omega
  let WI_0_tbl : SwitchingPoly L S K := match b with
    | 0 => []
    | b' + 1 => scalePoly 1 (cleanZeroCoeff (shiftEtaPoly (derivPoly
        (superadiabaticSTable G Φ₀ ΦV w N K a b'))))
  have hWI_0 : (scalePoly 1 D_all).filter p = WI_0_tbl.filter p := by
    cases b with
    | zero =>
        simp only [WI_0_tbl, List.filter_nil, List.filter_eq_nil_iff]
        intro t ht; obtain ⟨s, hs, rfl⟩ := mem_scalePoly_iff.mp ht
        have h1 := etaDeg_pos_of_mem_shiftEtaPoly (mem_cleanZeroCoeff_iff.mp hs).1
        simp [p]; omega
    | succ b' =>
        have hSprev_eq : S_all.filter (fun t => decide (t.epsDeg = a ∧ t.etaDeg = b')) =
            superadiabaticSTable G Φ₀ ΦV w N K a b' := by
          dsimp only [S_all, superadiabaticSAll]; rw [superadiabaticSPrefix_filter_eq]
          simp [ha1, Nat.lt_succ_of_le haN, Nat.lt_of_succ_lt hb]
        have hST_eq : (superadiabaticSTable G Φ₀ ΦV w N K a b').filter
            (fun t => decide (t.epsDeg = a ∧ t.etaDeg = b')) =
            superadiabaticSTable G Φ₀ ΦV w N K a b' :=
          List.filter_eq_self.mpr fun s hs => by
            have h := mem_superadiabaticSTable G Φ₀ ΦV w ha1 s hs; simp [h.1, h.2.1]
        have hshift : ∀ P : SwitchingPoly L S K, (shiftEtaPoly P).filter p =
            shiftEtaPoly (P.filter fun t => decide (t.epsDeg = a ∧ t.etaDeg = b')) := fun P => by
          rw [shiftEtaPoly_filter]; rfl
        dsimp only [WI_0_tbl, D_all]
        rw [scalePoly_filter, scalePoly_filter]
        congr 1
        rw [cleanZeroCoeff_filter, hshift,
          filter_derivPoly_comm S_all _ (fun _ _ => rfl), hSprev_eq]
        conv_rhs => rw [cleanZeroCoeff_filter, hshift,
          filter_derivPoly_comm _ _ (fun _ _ => rfl), hST_eq]
  have hWTable_eq : superadiabaticWTable G Φ₀ ΦV w N K a b =
      (superadiabaticWH0Builder Φ₀ N S_lt_a ++
        superadiabaticWVBuilder ΦV N S_lt_a ++ WI_0_tbl ++ WI_ge1_lt).filter p := by
    simp only [superadiabaticWTable, ha0, ↓reduceIte]
    cases b with
    | zero => rfl
    | succ b' =>
        dsimp only [superadiabaticWTableRow, superadiabaticWTableStep]
        have hprev_eq : superadiabaticSTableRow G (Φ₀.localHamiltonian Finset.univ)
            (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ₀ ΦV N a S_lt_a b' =
            superadiabaticSTable G Φ₀ ΦV w N K a b' := by
          simp [superadiabaticSTable, ha0, S_lt_a]
        rw [hprev_eq]
  dsimp only [superadiabaticWAll]
  change (superadiabaticWH0Builder Φ₀ N S_all ++ superadiabaticWVBuilder ΦV N S_all ++
      superadiabaticWIBuilder N S_all D_all).filter p = _
  rw [hWI_eq, hWTable_eq]; simp only [List.filter_append, List.append_assoc]
  rw [hH0, hV, hWI_0, hWI_ge1]

theorem superadiabaticPhiGen_zero_localHamiltonian {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S)
    (w : ℝ → ℝ) {N K : ℕ} (hN : 1 ≤ N) :
    (superadiabaticPhiGen G Φ₀ ΦV w N K ⟨0, hN⟩).localHamiltonian Finset.univ =
      (invLiouvillianInteraction G (Φ₀.localHamiltonian Finset.univ)
        (Φ₀.isHermitian_localHamiltonian Finset.univ) w ΦV).localHamiltonian Finset.univ := by
  have hS1 : superadiabaticSPrefix G Φ₀ ΦV w N K 1 = [] := by simp [superadiabaticSPrefix]
  have hWV : (superadiabaticWVBuilder ΦV N ([] : SwitchingPoly L S K)).filter
      (fun t => decide (t.epsDeg = 1 ∧ t.etaDeg = 0)) = [baseVTerm (K := K) ΦV] := by
    have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
    rw [superadiabaticWVBuilder, hN_eq, List.range_succ_eq_map]
    have hrest := flatten_range_iterNegIComm_nil_left (N - 1)
      (fun r0 => ((r0 + 1).factorial : ℝ)⁻¹) [baseVTerm (K := K) ΦV]
    simp only [List.map_cons, List.map_map, Function.comp_def, List.flatten_cons,
      iterNegICommPoly_zero, Nat.factorial_zero, Nat.cast_one, inv_one, hrest, List.append_nil,
      scalePoly_one]
    rw [List.filter_cons, List.filter_nil]; simp [baseVTerm_epsDeg, baseVTerm_etaDeg]
  have hW10 : superadiabaticWTable G Φ₀ ΦV w N K 1 0 = [baseVTerm (K := K) ΦV] := by
    simp only [superadiabaticWTable, Nat.one_ne_zero, ↓reduceIte, superadiabaticWTableRow, hS1]
    dsimp only [superadiabaticWTableStep]
    rw [show superadiabaticWH0Builder Φ₀ N ([] : SwitchingPoly L S K) = [] from
        flatten_range_iterNegIComm_nil_left (N - 1) _ _,
      flatten_range_iterNegIComm_nil_left (N - 1) (fun r0 => ((r0 + 2).factorial : ℝ)⁻¹) _,
      List.filter_append, List.filter_append, List.filter_append, hWV]; simp
  dsimp only [superadiabaticPhiGen]; simp only [Nat.zero_add]
  rw [superadiabaticSTable_eq_invLiouvillianPoly, hW10, invLiouvillianPoly_singleton,
    evalConstEtaZero_cons, evalConstEtaZero_nil, localHamiltonian_addInteraction,
    localHamiltonian_zeroInteraction, add_zero, localHamiltonian_realSmulInteraction]
  simp [baseVTerm_coeff, baseVTerm_epsDeg, baseVTerm_interaction]

theorem evalHamPoly_superadiabaticSAll_neg_one {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S)
    (w : ℝ → ℝ) (N K : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ K f)
    (hf0 : ∀ r : ℝ, r ≤ -1 → f r = 0) (ε η : ℝ) :
    evalHamPoly (superadiabaticSAll G Φ₀ ΦV w N K) f ε η (-1) = 0 :=
  evalHamPoly_eq_zero_of_le_neg_one (superadiabaticSAll G Φ₀ ΦV w N K) hf hf0
    (fun t ht => (mem_superadiabaticSAll G Φ₀ ΦV w N K t ht).2.2.2.1.posDeriv) ε η le_rfl

private lemma evalHamPoly_superadiabaticSPrefix_etaZero {L S : Type*} [Fintype L]
    [DecidableEq L] [Fintype S] [DecidableEq S] (G : SimpleGraph L)
    (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ) (N K : ℕ) (hK : 1 ≤ K)
    (f : ℝ → ℝ) (ε η u : ℝ) :
    ∀ m : ℕ,
      evalHamPoly ((superadiabaticSPrefix G Φ₀ ΦV w N K m).filter
          fun t => decide (t.etaDeg = 0)) f ε η u =
        ∑ a ∈ Finset.Ico 1 m, evalHamPoly (superadiabaticSTable G Φ₀ ΦV w N K a 0) f ε η u
  | 0 => by simp [superadiabaticSPrefix, evalHamPoly_nil]
  | m + 1 => by
      rw [superadiabaticSPrefix, List.filter_append, evalHamPoly_append,
        evalHamPoly_superadiabaticSPrefix_etaZero G Φ₀ ΦV w N K hK f ε η u m]
      by_cases hm0 : m = 0
      · subst hm0; simp [evalHamPoly_nil]
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hrow_deg := superadiabaticSTableRow_prefix_deg G Φ₀ ΦV w N K m
        let row := fun b => superadiabaticSTableRow G (Φ₀.localHamiltonian Finset.univ)
          (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ₀ ΦV N m
          (superadiabaticSPrefix G Φ₀ ΦV w N K m) b
        have hrange : List.range K = 0 :: (List.range (K - 1)).map Nat.succ := by
          conv_lhs => rw [(Nat.sub_add_cancel hK).symm, List.range_succ_eq_map]
        have h0 : (row 0).filter (fun t => decide (t.etaDeg = 0)) =
            superadiabaticSTable G Φ₀ ΦV w N K m 0 := by
          dsimp only [row]; simp only [superadiabaticSTable, hm0, ↓reduceIte]
          rw [List.filter_eq_self]; exact fun t ht => by simp [(hrow_deg 0 t ht).2]
        have hrest : (((List.range (K - 1)).map Nat.succ).flatMap row).filter
            (fun t => decide (t.etaDeg = 0)) = [] :=
          List.filter_eq_nil_iff.mpr fun t ht => by
            obtain ⟨b', hb', htb⟩ := List.mem_flatMap.mp ht
            obtain ⟨r0, _, rfl⟩ := List.mem_map.mp hb'; simp [(hrow_deg (r0 + 1) t htb).2]
        have hrow_filt : ((List.range K).flatMap row).filter
            (fun t => decide (t.etaDeg = 0)) = superadiabaticSTable G Φ₀ ΦV w N K m 0 := by
          rw [hrange, List.flatMap_cons, List.filter_append, h0, hrest, List.append_nil]
        simp only [hm0, ↓reduceIte]; change _ + evalHamPoly (((List.range K).flatMap row).filter _)
          f ε η u = _; rw [hrow_filt, Finset.sum_Ico_succ_top hm1]

theorem evalHamPoly_superadiabaticSAll_nonneg {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S)
    (w : ℝ → ℝ) {N K : ℕ} (hK : 1 ≤ K) {f : ℝ → ℝ} (hf1 : ∀ r : ℝ, 0 ≤ r → f r = 1)
    (ε η : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    evalHamPoly (superadiabaticSAll G Φ₀ ΦV w N K) f ε η u =
      ∑ μ : Fin N, (ε ^ ((μ : ℕ) + 1) : ℂ) •
        (superadiabaticPhiGen G Φ₀ ΦV w N K μ).localHamiltonian Finset.univ := by
  let S_all := superadiabaticSAll G Φ₀ ΦV w N K
  rw [← evalHamPoly_filter_add_filter_not S_all (fun t => decide (t.etaDeg = 0)) f ε η u]
  have hpos : evalHamPoly (S_all.filter fun t => !(decide (t.etaDeg = 0))) f ε η u = 0 := by
    rw [← localHamiltonian_evalInterPoly, evalInterPoly_eq_zero_of_nonneg_of_posEta _ hf1 _ ε η hu,
      localHamiltonian_zeroInteraction]
    intro t ht; rw [List.mem_filter] at ht
    exact (mem_superadiabaticSAll G Φ₀ ΦV w N K t ht.1).2.2.2.1.strictDerivOfEtaPos
      (Nat.pos_of_ne_zero (by simpa using ht.2))
  rw [hpos, add_zero]; dsimp only [S_all, superadiabaticSAll]
  rw [evalHamPoly_superadiabaticSPrefix_etaZero G Φ₀ ΦV w N K hK f ε η u (N + 1)]
  have hterm : ∀ a ∈ Finset.Ico 1 (N + 1),
      evalHamPoly (superadiabaticSTable G Φ₀ ΦV w N K a 0) f ε η u =
        (ε ^ a : ℂ) • (evalConstEtaZero (superadiabaticSTable G Φ₀ ΦV w N K a 0) 1).localHamiltonian
          Finset.univ := fun a ha => by
    have hinv := mem_superadiabaticSTable G Φ₀ ΦV w (N := N) (K := K) (b := 0)
      (Finset.mem_Ico.mp ha).1
    rw [evalHamPoly_eq_const_of_nonneg_of_zeroEta _ hf1 (fun t ht => (hinv t ht).2.1)
        (fun t ht j => (hinv t ht).2.2.1.zeroDerivAtEtaZero (hinv t ht).2.1 j) ε η hu,
      evalConstEtaZero_localHamiltonian_eq_smul _ (fun t ht => (hinv t ht).1) ε]
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_bij (fun a ha => ⟨a - 1, by have := Finset.mem_Ico.mp ha; omega⟩)
    (fun _ _ => Finset.mem_univ _) (fun a₁ ha₁ a₂ ha₂ h => by
      have := (Finset.mem_Ico.mp ha₁).1; have := (Finset.mem_Ico.mp ha₂).1
      have hv := congrArg Fin.val h; dsimp only at hv; omega)
    (fun μ _ => ⟨(μ : ℕ) + 1, Finset.mem_Ico.mpr ⟨Nat.succ_pos _, Nat.succ_lt_succ μ.isLt⟩,
      Fin.ext (by simp)⟩)
    fun a ha => by
      dsimp only [superadiabaticPhiGen]; rw [Nat.sub_add_cancel (Finset.mem_Ico.mp ha).1]

end InvariantsAndFilters

end PaperLib.QuantumSpin

end
