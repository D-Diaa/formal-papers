module

public import PaperLib.NumberTheory.Automorphic.GlobalBessel.GlobalBesselTrace
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.KloostermanSpectralMoments

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bruhat Gram Concentration, Hilbert–Schmidt Block Bounds, and Plancherel-Scale Domination

This module develops quantitative spectral concentration for global unitary Bessel–Poincaré Gram
matrices atop `PaperLib.NumberTheory.Automorphic.GlobalBessel.GlobalBesselTrace`, separating the
identity Bruhat cell, degenerate non-identity Bruhat strata, and regular open Bruhat cells into
explicit diagonal and off-diagonal Hilbert–Schmidt defect bounds and proving Plancherel-scale
domination, Rayleigh-quotient concentration, positive-definiteness, and linear independence of
finite Bessel–Poincaré test families (Jacquet–Rallis 2011; Zhang 2014; Sauvageot 1997). All
results are proved unconditionally under standard Lean axioms.

1. **Gram block defect norms (`diagGramDefect`, `offDiagGramSumSq`, `offDiagGramHSNorm`,
   `totalGramDefect`, `offDiagPairFactor`)**: transparent (`@[expose]`) diagonal supremum defect,
   off-diagonal Hilbert–Schmidt norm with exact pair-count factor `√(N (N - 1))`, Cauchy–Schwarz
   Minkowski subadditivity `offDiagGramHSNorm_add_le`, and entrywise-to-Hilbert–Schmidt transfer
   `offDiagGramHSNorm_le_of_entry_le`.
2. **Stratum separation and Hilbert–Schmidt Gram block bounds
   (`offDiagGramHSNorm_le_deg_add_open`, `gramBlock_diag_and_offDiag_hilbertSchmidt_bound`,
   `totalGramDefect_le_stratum_sum`)**: sharp separation of diagonal and off-diagonal Gram defects
   across identity-cell orthogonality (`HasIdentityCellOrthogonality`), uniform degenerate-stratum
   control (`HasDegenerateStratumControl`), and entrywise `bArch / √tU` open-cell saving
   (`HasBruhatOpenCellKloostermanSaving`).
3. **Plancherel-scale domination, Rayleigh-quotient perturbation, and linear independence
   (`totalGramDefect_le_mul_plancherelScale`, `totalGramDefect_le_plancherelScale`,
   `gramQuadraticForm`, `norm_gramQuadraticForm_sub_plancherel_le`,
   `re_gramQuadraticForm_ge_of_totalGramDefect`, `re_gramQuadraticForm_pos_of_totalGramDefect_lt`,
   `linearIndependent_besselPoincareVector_of_bruhatGram`)**: explicit split-level concentration
   threshold `tU` ensuring `totalGramDefect D gram ≤ D.dStar`, quadratic-form concentration
   around `D.dStar ∑ ‖x_w‖²`, and unconditional linear independence of finite Bessel–Poincaré
   families via `globalBesselPoincare_bruhat_trace_decomposition`.
4. **Closed `0`-binder ground evaluations and drop-one sharpness counterexamples**: concrete
   `q = 3` Kloosterman-sum evaluation reusing `SauvageotPlancherel.zmodKloostermanSum`, exact
   non-degenerate boundary-equality sharpness achieving all three bounds simultaneously, concrete
   `ℤ/4ℤ` evaluation with nontrivial subgroup `H ≠ ⊥`, nontrivial character `ψ ≠ 1`, and strictly
   nonzero degenerate stratum (`id = 4, deg = 4 ≠ 0, open = 0, gram = 8`), end-to-end `ℤ/4ℤ`
   linear-independence realization with `H ≠ ⊥`, `ψ ≠ 1`, and nonzero degenerate stratum, and five
   non-degenerate drop-one counterexamples proving that every stratum predicate and the
   split-level threshold are strictly necessary.

## Main definitions

* `PaperLib.NumberTheory.Automorphic.GlobalBessel.diagGramDefect`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.offDiagGramSumSq`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.offDiagGramHSNorm`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.totalGramDefect`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.offDiagPairFactor`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.gramQuadraticForm`

## Main results

* `PaperLib.NumberTheory.Automorphic.GlobalBessel.offDiagGramHSNorm_add_le`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.offDiagGramHSNorm_le_of_entry_le`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.gramBlock_diag_and_offDiag_hilbertSchmidt_bound`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.totalGramDefect_le_stratum_sum`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.totalGramDefect_le_mul_plancherelScale`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.totalGramDefect_le_plancherelScale`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.norm_gramQuadraticForm_sub_plancherel_le`
* `PaperLib.NumberTheory.Automorphic.GlobalBessel.re_gramQuadraticForm_pos_of_totalGramDefect_lt`
* `GlobalBessel.linearIndependent_besselPoincareVector_of_bruhatGram`
* `GlobalBessel.exists_bruhatGram_kloosterman_q3_evaluation`
* `GlobalBessel.exists_exact_equality_gramBlock_bound`
* `GlobalBessel.exists_zmod4_nonzero_degenerate_bruhat_stratum_evaluation`
* `GlobalBessel.exists_group_besselPoincare_linearIndependent_evaluation`
* `GlobalBessel.exists_counterexample_drop_identity_offDiag`
* `GlobalBessel.exists_counterexample_drop_identity_diag`
* `GlobalBessel.exists_counterexample_drop_degenerate_control`
* `GlobalBessel.exists_counterexample_drop_openCell_saving`
* `GlobalBessel.exists_counterexample_drop_splitLevel_threshold`

## References

* H. Jacquet and S. Rallis, *On the Gross–Prasad conjecture for unitary groups*, in *On Certain
  L-Functions*, Clay Mathematics Proceedings **13**, American Mathematical Society (2011),
  205–264, ISBN 978-0-8218-5204-0, MR2767518.
* W. Zhang, *Fourier transform and the global Gan–Gross–Prasad conjecture for unitary groups*,
  Annals of Mathematics (2) **180** (2014), no. 3, 971–1049, doi:10.4007/annals.2014.180.3.4,
  MR3245011.
* F. Sauvageot, *Principe de densité pour les groupes réductifs*, Compositio Mathematica **108**
  (1997), no. 2, 151–184, doi:10.1023/A:1000216412619, MR1468833.

## Tags

Bruhat decomposition, Gram matrix concentration, Hilbert-Schmidt norm, Kloosterman sum,
Plancherel scale, Bessel-Poincare series
-/

public section

namespace PaperLib.NumberTheory.Automorphic.GlobalBessel

open PaperLib.NumberTheory.Automorphic.SauvageotPlancherel
open scoped BigOperators NNReal

/-! ### 1. Gram Block Defect Norms and Hilbert–Schmidt Calculus -/

section GramDefectNorms

/-- Diagonal Gram defect `sup_{w ∈ D.wIdx} ‖gram w w - D.dStar‖` (`0` when `D.wIdx = ∅`). -/
@[expose] noncomputable def diagGramDefect {ι : Type*} (D : BruhatGramDatum ι)
    (gram : ι → ι → ℂ) : ℝ :=
  ((D.wIdx.sup fun w ↦ ‖gram w w - (D.dStar : ℂ)‖₊ : ℝ≥0) : ℝ)

/-- Unfolding formula for `diagGramDefect`. -/
theorem diagGramDefect_eq {ι : Type*} (D : BruhatGramDatum ι) (gram : ι → ι → ℂ) :
    diagGramDefect D gram =
      ((D.wIdx.sup fun w ↦ ‖gram w w - (D.dStar : ℂ)‖₊ : ℝ≥0) : ℝ) := rfl

/-- Nonnegativity of `diagGramDefect`. -/
theorem diagGramDefect_nonneg {ι : Type*} (D : BruhatGramDatum ι) (gram : ι → ι → ℂ) :
    0 ≤ diagGramDefect D gram := NNReal.coe_nonneg _

/-- Pointwise diagonal deviation is bounded by `diagGramDefect`. -/
theorem norm_diag_sub_le_diagGramDefect {ι : Type*} (D : BruhatGramDatum ι)
    (gram : ι → ι → ℂ) {w : ι} (hw : w ∈ D.wIdx) :
    ‖gram w w - (D.dStar : ℂ)‖ ≤ diagGramDefect D gram := by
  exact_mod_cast Finset.le_sup (f := fun u ↦ ‖gram u u - (D.dStar : ℂ)‖₊) hw

/-- Upper-bound characterization `diagGramDefect D gram ≤ B` for `0 ≤ B`. -/
theorem diagGramDefect_le_iff {ι : Type*} (D : BruhatGramDatum ι) (gram : ι → ι → ℂ)
    {B : ℝ} (hB : 0 ≤ B) :
    diagGramDefect D gram ≤ B ↔ ∀ w ∈ D.wIdx, ‖gram w w - (D.dStar : ℂ)‖ ≤ B := by
  constructor
  · exact fun h w hw ↦ (norm_diag_sub_le_diagGramDefect D gram hw).trans h
  · intro h; rw [diagGramDefect_eq]
    have hnn : D.wIdx.sup (fun w ↦ ‖gram w w - (D.dStar : ℂ)‖₊) ≤ Real.toNNReal B := by
      rw [Finset.sup_le_iff]; intro w hw
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal B hB, coe_nnNorm]; exact h w hw
    simpa only [Real.coe_toNNReal B hB] using NNReal.coe_le_coe.mpr hnn

/-- Off-diagonal squared Hilbert–Schmidt mass `∑_{w ∈ wIdx} ∑_{w' ∈ wIdx \ {w}} ‖gram w w'‖²`. -/
@[expose] noncomputable def offDiagGramSumSq {ι : Type*} [DecidableEq ι] (D : BruhatGramDatum ι)
    (gram : ι → ι → ℂ) : ℝ :=
  ∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, ‖gram w w'‖ ^ 2

/-- Unfolding formula for `offDiagGramSumSq`. -/
theorem offDiagGramSumSq_eq {ι : Type*} [DecidableEq ι] (D : BruhatGramDatum ι)
    (gram : ι → ι → ℂ) :
    offDiagGramSumSq D gram = ∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, ‖gram w w'‖ ^ 2 := rfl

/-- Nonnegativity of `offDiagGramSumSq`. -/
theorem offDiagGramSumSq_nonneg {ι : Type*} [DecidableEq ι] (D : BruhatGramDatum ι)
    (gram : ι → ι → ℂ) :
    0 ≤ offDiagGramSumSq D gram :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_card_erase_eq {ι : Type*} [DecidableEq ι] (W : Finset ι) :
    (∑ w ∈ W, (W.erase w).card) = W.card * (W.card - 1) := by
  rw [Finset.sum_congr rfl fun w hw ↦ Finset.card_erase_of_mem hw, Finset.sum_const, smul_eq_mul]

/-- Off-diagonal Hilbert–Schmidt norm `√(∑_{w ≠ w'} ‖gram w w'‖²)` on `D.wIdx × D.wIdx`. -/
@[expose] noncomputable def offDiagGramHSNorm {ι : Type*} [DecidableEq ι] (D : BruhatGramDatum ι)
    (gram : ι → ι → ℂ) : ℝ :=
  Real.sqrt (offDiagGramSumSq D gram)

/-- Unfolding formula for `offDiagGramHSNorm`. -/
theorem offDiagGramHSNorm_eq {ι : Type*} [DecidableEq ι] (D : BruhatGramDatum ι)
    (gram : ι → ι → ℂ) :
    offDiagGramHSNorm D gram = Real.sqrt (offDiagGramSumSq D gram) := rfl

/-- Nonnegativity of `offDiagGramHSNorm`. -/
theorem offDiagGramHSNorm_nonneg {ι : Type*} [DecidableEq ι] (D : BruhatGramDatum ι)
    (gram : ι → ι → ℂ) :
    0 ≤ offDiagGramHSNorm D gram := Real.sqrt_nonneg _

/-- Square identity `(offDiagGramHSNorm D gram) ^ 2 = offDiagGramSumSq D gram`. -/
@[simp] theorem sq_offDiagGramHSNorm {ι : Type*} [DecidableEq ι] (D : BruhatGramDatum ι)
    (gram : ι → ι → ℂ) :
    offDiagGramHSNorm D gram ^ 2 = offDiagGramSumSq D gram :=
  Real.sq_sqrt (offDiagGramSumSq_nonneg D gram)

/-- Exact off-diagonal pair factor `√(|W| (|W| - 1))` attached to a finite index set `W`. -/
@[expose] noncomputable def offDiagPairFactor {ι : Type*} (W : Finset ι) : ℝ :=
  Real.sqrt ((W.card * (W.card - 1) : ℕ) : ℝ)

/-- Unfolding formula for `offDiagPairFactor`. -/
theorem offDiagPairFactor_eq {ι : Type*} (W : Finset ι) :
    offDiagPairFactor W = Real.sqrt ((W.card * (W.card - 1) : ℕ) : ℝ) := rfl

/-- Nonnegativity of `offDiagPairFactor`. -/
theorem offDiagPairFactor_nonneg {ι : Type*} (W : Finset ι) :
    0 ≤ offDiagPairFactor W := Real.sqrt_nonneg _

/-- Cardinality bound `offDiagPairFactor W ≤ W.card`. -/
theorem offDiagPairFactor_le_card {ι : Type*} (W : Finset ι) :
    offDiagPairFactor W ≤ (W.card : ℝ) := by
  rw [offDiagPairFactor_eq]; refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
  have hcast : ((W.card * (W.card - 1) : ℕ) : ℝ) ≤ ((W.card * W.card : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left W.card (Nat.sub_le W.card 1)
  simpa only [Nat.cast_mul, sq] using hcast

/-- Vanishing of `offDiagPairFactor` on empty index sets. -/
@[simp] theorem offDiagPairFactor_empty {ι : Type*} :
    offDiagPairFactor (∅ : Finset ι) = 0 := by simp [offDiagPairFactor_eq]

/-- Vanishing of `offDiagPairFactor` on singleton index sets. -/
@[simp] theorem offDiagPairFactor_singleton {ι : Type*} (w : ι) :
    offDiagPairFactor ({w} : Finset ι) = 0 := by simp [offDiagPairFactor_eq]

private lemma sum_double_mul_le_sqrt_mul_sqrt {ι : Type*} [DecidableEq ι] (W : Finset ι)
    (a b : ι → ι → ℝ) :
    (∑ w ∈ W, ∑ w' ∈ W.erase w, a w w' * b w w') ≤
      Real.sqrt (∑ w ∈ W, ∑ w' ∈ W.erase w, a w w' ^ 2) *
        Real.sqrt (∑ w ∈ W, ∑ w' ∈ W.erase w, b w w' ^ 2) := by
  let S : Finset (ι × ι) := W.offDiag
  have hmem : ∀ p : ι × ι, p ∈ S ↔ p.1 ∈ W ∧ p.2 ∈ W.erase p.1 := fun p ↦ by
    simp only [S, Finset.mem_offDiag, Finset.mem_erase, ne_eq]; tauto
  have hrew : ∀ f : ι → ι → ℝ,
      (∑ w ∈ W, ∑ w' ∈ W.erase w, f w w') = ∑ p ∈ S, f p.1 p.2 := fun f ↦ by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ (x.1, x.2))
      (fun x hx ↦ (hmem _).mpr (Finset.mem_sigma.mp hx))
      (fun _ _ _ _ hxy ↦ Sigma.ext (Prod.mk.inj hxy).1 (heq_of_eq (Prod.mk.inj hxy).2))
      (fun p hp ↦ ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ((hmem p).mp hp), rfl⟩) (fun _ _ ↦ rfl)
  rw [hrew (fun w w' ↦ a w w' * b w w'), hrew (fun w w' ↦ a w w' ^ 2), hrew (fun w w' ↦ b w w' ^ 2)]
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le
    (Finset.sum_mul_sq_le_sq_mul_sq S (fun p ↦ a p.1 p.2) (fun p ↦ b p.1 p.2))

/-- **Hilbert–Schmidt Minkowski Triangle Inequality** on the off-diagonal Gram block:
`offDiagGramHSNorm D (A + B) ≤ offDiagGramHSNorm D A + offDiagGramHSNorm D B`. -/
theorem offDiagGramHSNorm_add_le {ι : Type*} [DecidableEq ι] (D : BruhatGramDatum ι)
    (A B : ι → ι → ℂ) :
    offDiagGramHSNorm D (fun w w' ↦ A w w' + B w w') ≤
      offDiagGramHSNorm D A + offDiagGramHSNorm D B := by
  rw [offDiagGramHSNorm_eq, offDiagGramHSNorm_eq, offDiagGramHSNorm_eq]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [offDiagGramSumSq_eq, offDiagGramSumSq_eq, offDiagGramSumSq_eq]
  have htri : (∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, ‖A w w' + B w w'‖ ^ 2) ≤
      ∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, (‖A w w'‖ + ‖B w w'‖) ^ 2 :=
    Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have hexpand : (∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, (‖A w w'‖ + ‖B w w'‖) ^ 2) =
      (∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, ‖A w w'‖ ^ 2) +
        2 * (∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, ‖A w w'‖ * ‖B w w'‖) +
        (∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, ‖B w w'‖ ^ 2) := by
    have hpt : ∀ w w', (‖A w w'‖ + ‖B w w'‖) ^ 2 =
        ‖A w w'‖ ^ 2 + 2 * (‖A w w'‖ * ‖B w w'‖) + ‖B w w'‖ ^ 2 := fun _ _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs := sum_double_mul_le_sqrt_mul_sqrt D.wIdx (fun w w' ↦ ‖A w w'‖) (fun w w' ↦ ‖B w w'‖)
  have hA : 0 ≤ ∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, ‖A w w'‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ ∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, ‖B w w'‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc (∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, ‖A w w' + B w w'‖ ^ 2)
      ≤ _ := htri.trans_eq hexpand
    _ ≤ (∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, ‖A w w'‖ ^ 2) +
          2 * (Real.sqrt (∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, ‖A w w'‖ ^ 2) *
            Real.sqrt (∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, ‖B w w'‖ ^ 2)) +
          (∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, ‖B w w'‖ ^ 2) := by linarith
    _ = (Real.sqrt (∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, ‖A w w'‖ ^ 2) +
          Real.sqrt (∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, ‖B w w'‖ ^ 2)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring

/-- Congruence of `offDiagGramHSNorm` for kernels agreeing on all off-diagonal pairs in
`D.wIdx × D.wIdx`. -/
theorem offDiagGramHSNorm_congr {ι : Type*} [DecidableEq ι] (D : BruhatGramDatum ι)
    {A B : ι → ι → ℂ} (h : ∀ w ∈ D.wIdx, ∀ w' ∈ D.wIdx, w ≠ w' → A w w' = B w w') :
    offDiagGramHSNorm D A = offDiagGramHSNorm D B := by
  rw [offDiagGramHSNorm_eq, offDiagGramHSNorm_eq, offDiagGramSumSq_eq, offDiagGramSumSq_eq]
  congr 1; refine Finset.sum_congr rfl fun w hw ↦ Finset.sum_congr rfl fun w' hw' ↦ ?_
  rcases Finset.mem_erase.mp hw' with ⟨hne, hw'_mem⟩; rw [h w hw w' hw'_mem hne.symm]

/-- **Sharp Entrywise-to-Hilbert–Schmidt Bound**: if every off-diagonal entry satisfies
`‖A w w'‖ ≤ M` (`0 ≤ M`), then `offDiagGramHSNorm D A ≤ offDiagPairFactor D.wIdx * M`. -/
theorem offDiagGramHSNorm_le_of_entry_le {ι : Type*} [DecidableEq ι] (D : BruhatGramDatum ι)
    (A : ι → ι → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ w ∈ D.wIdx, ∀ w' ∈ D.wIdx, w ≠ w' → ‖A w w'‖ ≤ M) :
    offDiagGramHSNorm D A ≤ offDiagPairFactor D.wIdx * M := by
  rw [offDiagGramHSNorm_eq, offDiagPairFactor_eq]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) hM, ?_⟩
  rw [offDiagGramSumSq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hle : (∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, ‖A w w'‖ ^ 2) ≤
      ∑ w ∈ D.wIdx, ∑ _w' ∈ D.wIdx.erase w, M ^ 2 :=
    Finset.sum_le_sum fun w hw ↦ Finset.sum_le_sum fun w' hw' ↦
      pow_le_pow_left₀ (norm_nonneg _) (hA w hw w' (Finset.mem_erase.mp hw').2
        (Finset.mem_erase.mp hw').1.symm) 2
  exact hle.trans_eq (by
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum, sum_card_erase_eq])

/-- **Total Gram Defect**: sum of the diagonal supremum defect and the off-diagonal
Hilbert–Schmidt norm, controlling the operator-norm and Rayleigh-quotient deviation of `gram`
from `D.dStar • I`. -/
@[expose] noncomputable def totalGramDefect {ι : Type*} [DecidableEq ι] (D : BruhatGramDatum ι)
    (gram : ι → ι → ℂ) : ℝ :=
  diagGramDefect D gram + offDiagGramHSNorm D gram

/-- Unfolding formula for `totalGramDefect`. -/
theorem totalGramDefect_eq {ι : Type*} [DecidableEq ι] (D : BruhatGramDatum ι)
    (gram : ι → ι → ℂ) :
    totalGramDefect D gram = diagGramDefect D gram + offDiagGramHSNorm D gram := rfl

/-- Nonnegativity of `totalGramDefect`. -/
theorem totalGramDefect_nonneg {ι : Type*} [DecidableEq ι] (D : BruhatGramDatum ι)
    (gram : ι → ι → ℂ) :
    0 ≤ totalGramDefect D gram :=
  add_nonneg (diagGramDefect_nonneg D gram) (offDiagGramHSNorm_nonneg D gram)

end GramDefectNorms

/-! ### 2. Stratum Separation and Hilbert–Schmidt Gram Block Bounds -/

section StratumSeparationAndBlockBounds

/-- **Off-Diagonal Stratum Separation**: under `HasBruhatGramDecomposition` and
`HasIdentityCellOrthogonality`, the identity cell contributes `0` off the diagonal, so
`offDiagGramHSNorm D gram` splits subadditively into degenerate strata plus open regular cells. -/
theorem offDiagGramHSNorm_le_deg_add_open {ι : Type*} [DecidableEq ι] (D : BruhatGramDatum ι)
    (gram idCell degCell openCell : ι → ι → ℂ)
    (hdecomp : HasBruhatGramDecomposition D gram idCell degCell openCell)
    (hid : HasIdentityCellOrthogonality D idCell) :
    offDiagGramHSNorm D gram ≤ offDiagGramHSNorm D degCell + offDiagGramHSNorm D openCell := by
  have hcongr : offDiagGramHSNorm D gram =
      offDiagGramHSNorm D (fun w w' ↦ degCell w w' + openCell w w') := by
    refine offDiagGramHSNorm_congr D fun w hw w' hw' hne ↦ ?_
    rw [hasBruhatGramDecomposition_iff.mp hdecomp w hw w' hw',
      hid.offDiag_eq_zero hw hw' hne, zero_add]
  rw [hcongr]
  exact offDiagGramHSNorm_add_le D degCell openCell

/-- **Diagonal and Off-Diagonal Hilbert–Schmidt Gram Block Bound**: separating the identity cell
(`HasIdentityCellOrthogonality`), degenerate Bruhat strata (`HasDegenerateStratumControl`), and
open-cell `bArch / √tU` saving (`HasBruhatOpenCellKloostermanSaving`), the Gram block satisfies
simultaneously:
1. pointwise diagonal defect `‖gram w w - dStar‖ ≤ etaDiag + etaDeg + bArch / √tU`,
2. supremum diagonal defect `diagGramDefect D gram ≤ etaDiag + etaDeg + bArch / √tU`,
3. off-diagonal Hilbert–Schmidt bound
   `offDiagGramHSNorm D gram ≤ offDiagPairFactor D.wIdx * (etaDeg + bArch / √tU)`. -/
theorem gramBlock_diag_and_offDiag_hilbertSchmidt_bound {ι : Type*} [DecidableEq ι]
    (D : BruhatGramDatum ι) (gram idCell degCell openCell : ι → ι → ℂ)
    (hdecomp : HasBruhatGramDecomposition D gram idCell degCell openCell)
    (hid : HasIdentityCellOrthogonality D idCell)
    (hdeg : HasDegenerateStratumControl D degCell)
    (hopen : HasBruhatOpenCellKloostermanSaving D openCell) :
    (∀ w ∈ D.wIdx,
        ‖gram w w - (D.dStar : ℂ)‖ ≤ D.etaDiag + D.etaDeg + D.bArch / Real.sqrt D.tU) ∧
      diagGramDefect D gram ≤ D.etaDiag + D.etaDeg + D.bArch / Real.sqrt D.tU ∧
      offDiagGramHSNorm D gram ≤
        offDiagPairFactor D.wIdx * (D.etaDeg + D.bArch / Real.sqrt D.tU) := by
  have hopen_nonneg : 0 ≤ D.bArch / Real.sqrt D.tU :=
    div_nonneg hopen.B_arch_nonneg (Real.sqrt_nonneg _)
  have hdiag_pt : ∀ w ∈ D.wIdx,
      ‖gram w w - (D.dStar : ℂ)‖ ≤ D.etaDiag + D.etaDeg + D.bArch / Real.sqrt D.tU := by
    intro w hw
    have hsplit : gram w w - (D.dStar : ℂ) =
        (idCell w w - (D.dStar : ℂ)) + degCell w w + openCell w w := by
      rw [hasBruhatGramDecomposition_iff.mp hdecomp w hw w hw]; ring
    rw [hsplit]
    calc
      ‖(idCell w w - (D.dStar : ℂ)) + degCell w w + openCell w w‖
        ≤ ‖(idCell w w - (D.dStar : ℂ)) + degCell w w‖ + ‖openCell w w‖ := norm_add_le _ _
      _ ≤ ‖idCell w w - (D.dStar : ℂ)‖ + ‖degCell w w‖ + ‖openCell w w‖ := by
          linarith [norm_add_le (idCell w w - (D.dStar : ℂ)) (degCell w w)]
      _ ≤ D.etaDiag + D.etaDeg + D.bArch / Real.sqrt D.tU :=
          add_le_add (add_le_add (hid.diag_sub_norm_le hw) (hdeg.norm_le hw hw))
            (hopen.norm_le hw hw)
  have hdiag_sup : diagGramDefect D gram ≤ D.etaDiag + D.etaDeg + D.bArch / Real.sqrt D.tU :=
    (diagGramDefect_le_iff D gram (add_nonneg (add_nonneg hid.eta_diag_nonneg hdeg.eta_deg_nonneg)
      hopen_nonneg)).mpr hdiag_pt
  have hoff_deg : offDiagGramHSNorm D degCell ≤ offDiagPairFactor D.wIdx * D.etaDeg :=
    offDiagGramHSNorm_le_of_entry_le D degCell hdeg.eta_deg_nonneg
      (fun w hw w' hw' _ ↦ hdeg.norm_le hw hw')
  have hoff_open : offDiagGramHSNorm D openCell ≤
      offDiagPairFactor D.wIdx * (D.bArch / Real.sqrt D.tU) :=
    offDiagGramHSNorm_le_of_entry_le D openCell hopen_nonneg
      (fun w hw w' hw' _ ↦ hopen.norm_le hw hw')
  have hoff : offDiagGramHSNorm D gram ≤
      offDiagPairFactor D.wIdx * (D.etaDeg + D.bArch / Real.sqrt D.tU) := by
    calc
      offDiagGramHSNorm D gram
        ≤ offDiagGramHSNorm D degCell + offDiagGramHSNorm D openCell :=
          offDiagGramHSNorm_le_deg_add_open D gram idCell degCell openCell hdecomp hid
      _ ≤ offDiagPairFactor D.wIdx * D.etaDeg +
            offDiagPairFactor D.wIdx * (D.bArch / Real.sqrt D.tU) :=
          add_le_add hoff_deg hoff_open
      _ = offDiagPairFactor D.wIdx * (D.etaDeg + D.bArch / Real.sqrt D.tU) := by ring
  exact ⟨hdiag_pt, hdiag_sup, hoff⟩

/-- Combined stratum-sum upper bound for `totalGramDefect D gram`. -/
theorem totalGramDefect_le_stratum_sum {ι : Type*} [DecidableEq ι] (D : BruhatGramDatum ι)
    (gram idCell degCell openCell : ι → ι → ℂ)
    (hdecomp : HasBruhatGramDecomposition D gram idCell degCell openCell)
    (hid : HasIdentityCellOrthogonality D idCell)
    (hdeg : HasDegenerateStratumControl D degCell)
    (hopen : HasBruhatOpenCellKloostermanSaving D openCell) :
    totalGramDefect D gram ≤
      D.etaDiag +
        (1 + offDiagPairFactor D.wIdx) * (D.etaDeg + D.bArch / Real.sqrt D.tU) := by
  obtain ⟨_, hdiag, hoff⟩ :=
    gramBlock_diag_and_offDiag_hilbertSchmidt_bound D gram idCell degCell openCell
      hdecomp hid hdeg hopen
  rw [totalGramDefect_eq]
  linarith

end StratumSeparationAndBlockBounds

/-! ### 3. Plancherel-Scale Domination, Rayleigh Concentration, and Linear Independence -/

section PlancherelConcentrationAndInvertibility

/-- **Parametric Plancherel-Scale Domination**: whenever the identity and degenerate Bruhat strata
lie within budget `θ * D.dStar` and the split level `D.tU` exceeds the squared open-cell
concentration threshold against the remaining headroom, `totalGramDefect D gram ≤ θ * D.dStar`. -/
theorem totalGramDefect_le_mul_plancherelScale {ι : Type*} [DecidableEq ι]
    (D : BruhatGramDatum ι) (gram idCell degCell openCell : ι → ι → ℂ) (θ : ℝ)
    (hdecomp : HasBruhatGramDecomposition D gram idCell degCell openCell)
    (hid : HasIdentityCellOrthogonality D idCell)
    (hdeg : HasDegenerateStratumControl D degCell)
    (hopen : HasBruhatOpenCellKloostermanSaving D openCell)
    (hheadroom :
      D.etaDiag + (1 + offDiagPairFactor D.wIdx) * D.etaDeg ≤ θ * D.dStar)
    (hlevel :
      ((1 + offDiagPairFactor D.wIdx) * D.bArch) ^ 2 ≤
        D.tU * (θ * D.dStar - (D.etaDiag + (1 + offDiagPairFactor D.wIdx) * D.etaDeg)) ^ 2) :
    totalGramDefect D gram ≤ θ * D.dStar := by
  set α : ℝ := 1 + offDiagPairFactor D.wIdx
  set m : ℝ := θ * D.dStar - (D.etaDiag + α * D.etaDeg)
  have hα_nonneg : 0 ≤ α := add_nonneg zero_le_one (offDiagPairFactor_nonneg D.wIdx)
  have hm_nonneg : 0 ≤ m := sub_nonneg.mpr hheadroom
  have hsqrtT_pos : 0 < Real.sqrt D.tU := Real.sqrt_pos.mpr hopen.T_u_pos
  have hsq_rhs : D.tU * m ^ 2 = (Real.sqrt D.tU * m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hopen.T_u_pos.le]
  have hlin : α * D.bArch ≤ Real.sqrt D.tU * m := by
    have hsq : (α * D.bArch) ^ 2 ≤ (Real.sqrt D.tU * m) ^ 2 := hlevel.trans_eq hsq_rhs
    have hsqrt_le := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (mul_nonneg hα_nonneg hopen.B_arch_nonneg),
      Real.sqrt_sq (mul_nonneg hsqrtT_pos.le hm_nonneg)] at hsqrt_le
  have hdiv : α * (D.bArch / Real.sqrt D.tU) ≤ m := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hsqrtT_pos).mpr (by linarith)
  have hstratum := totalGramDefect_le_stratum_sum D gram idCell degCell openCell
    hdecomp hid hdeg hopen
  have hcomb : D.etaDiag + α * (D.etaDeg + D.bArch / Real.sqrt D.tU) ≤ θ * D.dStar := by
    have hmul : α * (D.etaDeg + D.bArch / Real.sqrt D.tU) =
        α * D.etaDeg + α * (D.bArch / Real.sqrt D.tU) := by ring
    rw [hmul]
    linarith
  exact hstratum.trans hcomb

/-- **Plancherel-Scale Gram Concentration (`totalGramDefect_le_plancherelScale`)**: separating the
identity Bruhat cell, degenerate Bruhat strata, and open regular cells, once the
identity-plus-degenerate budget lies within `D.dStar` and the split level `D.tU` exceeds the
open-cell concentration threshold, the total Gram defect satisfies
`totalGramDefect D gram ≤ D.dStar`. -/
theorem totalGramDefect_le_plancherelScale {ι : Type*} [DecidableEq ι]
    (D : BruhatGramDatum ι) (gram idCell degCell openCell : ι → ι → ℂ)
    (hdecomp : HasBruhatGramDecomposition D gram idCell degCell openCell)
    (hid : HasIdentityCellOrthogonality D idCell)
    (hdeg : HasDegenerateStratumControl D degCell)
    (hopen : HasBruhatOpenCellKloostermanSaving D openCell)
    (hheadroom :
      D.etaDiag + (1 + offDiagPairFactor D.wIdx) * D.etaDeg ≤ D.dStar)
    (hlevel :
      ((1 + offDiagPairFactor D.wIdx) * D.bArch) ^ 2 ≤
        D.tU * (D.dStar - (D.etaDiag + (1 + offDiagPairFactor D.wIdx) * D.etaDeg)) ^ 2) :
    totalGramDefect D gram ≤ D.dStar := by
  simpa only [one_mul] using
    totalGramDefect_le_mul_plancherelScale D gram idCell degCell openCell 1
      hdecomp hid hdeg hopen (by simpa only [one_mul] using hheadroom)
      (by simpa only [one_mul] using hlevel)

/-- Sesquilinear Gram quadratic form `∑_{w, w' ∈ W} bar(x_w) gram(w, w') x_{w'}` on a finite index
set `W : Finset ι`. -/
@[expose] def gramQuadraticForm {ι : Type*} (W : Finset ι) (gram : ι → ι → ℂ) (x : ι → ℂ) : ℂ :=
  ∑ w ∈ W, ∑ w' ∈ W, star (x w) * gram w w' * x w'

/-- Unfolding formula for `gramQuadraticForm`. -/
theorem gramQuadraticForm_eq {ι : Type*} (W : Finset ι) (gram : ι → ι → ℂ) (x : ι → ℂ) :
    gramQuadraticForm W gram x = ∑ w ∈ W, ∑ w' ∈ W, star (x w) * gram w w' * x w' := rfl

/-- **Rayleigh-Quotient Concentration**: for every coefficient vector `x : ι → ℂ`, the Gram
quadratic form concentrates around `D.dStar * ∑ ‖x_w‖²` with relative error at most
`totalGramDefect D gram`. -/
theorem norm_gramQuadraticForm_sub_plancherel_le {ι : Type*} [DecidableEq ι]
    (D : BruhatGramDatum ι) (gram : ι → ι → ℂ) (x : ι → ℂ) :
    ‖gramQuadraticForm D.wIdx gram x -
        (D.dStar : ℂ) * ∑ w ∈ D.wIdx, ((‖x w‖ ^ 2 : ℝ) : ℂ)‖ ≤
      totalGramDefect D gram * ∑ w ∈ D.wIdx, ‖x w‖ ^ 2 := by
  have hsplit : gramQuadraticForm D.wIdx gram x -
      (D.dStar : ℂ) * ∑ w ∈ D.wIdx, ((‖x w‖ ^ 2 : ℝ) : ℂ) =
      (∑ w ∈ D.wIdx, (gram w w - (D.dStar : ℂ)) * ((‖x w‖ ^ 2 : ℝ) : ℂ)) +
      (∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, star (x w) * gram w w' * x w') := by
    rw [gramQuadraticForm_eq, Finset.mul_sum]
    have hdiag_split : ∀ w ∈ D.wIdx,
        (∑ w' ∈ D.wIdx, star (x w) * gram w w' * x w') =
          gram w w * ((‖x w‖ ^ 2 : ℝ) : ℂ) +
            ∑ w' ∈ D.wIdx.erase w, star (x w) * gram w w' * x w' := fun w hw ↦ by
      rw [← Finset.add_sum_erase D.wIdx (fun w' ↦ star (x w) * gram w w' * x w') hw]
      congr 1
      have hnsq : star (x w) * x w = ((‖x w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc star (x w) * gram w w * x w = gram w w * (star (x w) * x w) := by ring
        _ = gram w w * ((‖x w‖ ^ 2 : ℝ) : ℂ) := by rw [hnsq]
    rw [Finset.sum_congr rfl hdiag_split, Finset.sum_add_distrib, add_sub_right_comm,
      ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiag_bd :
      ‖∑ w ∈ D.wIdx, (gram w w - (D.dStar : ℂ)) * ((‖x w‖ ^ 2 : ℝ) : ℂ)‖ ≤
        diagGramDefect D gram * ∑ w ∈ D.wIdx, ‖x w‖ ^ 2 :=
    calc ‖∑ w ∈ D.wIdx, (gram w w - (D.dStar : ℂ)) * ((‖x w‖ ^ 2 : ℝ) : ℂ)‖
        ≤ ∑ w ∈ D.wIdx, ‖(gram w w - (D.dStar : ℂ)) * ((‖x w‖ ^ 2 : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ = ∑ w ∈ D.wIdx, ‖gram w w - (D.dStar : ℂ)‖ * ‖x w‖ ^ 2 := Finset.sum_congr rfl fun _ _ ↦
          by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ ∑ w ∈ D.wIdx, diagGramDefect D gram * ‖x w‖ ^ 2 := Finset.sum_le_sum fun _ hw ↦
          mul_le_mul_of_nonneg_right (norm_diag_sub_le_diagGramDefect D gram hw) (sq_nonneg _)
      _ = diagGramDefect D gram * ∑ w ∈ D.wIdx, ‖x w‖ ^ 2 := (Finset.mul_sum _ _ _).symm
  have hoff_bd :
      ‖∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, star (x w) * gram w w' * x w'‖ ≤
        offDiagGramHSNorm D gram * ∑ w ∈ D.wIdx, ‖x w‖ ^ 2 := by
    have hnorm :
        ‖∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, star (x w) * gram w w' * x w'‖ ≤
          ∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, ‖gram w w'‖ * (‖x w‖ * ‖x w'‖) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
          rw [norm_mul, norm_mul, norm_star]; exact le_of_eq (by ring)))
    have hcs := sum_double_mul_le_sqrt_mul_sqrt D.wIdx (fun w w' ↦ ‖gram w w'‖)
      (fun w w' ↦ ‖x w‖ * ‖x w'‖)
    have hx_le : (∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, (‖x w‖ * ‖x w'‖) ^ 2) ≤
        (∑ w ∈ D.wIdx, ‖x w‖ ^ 2) ^ 2 := by
      have hsub : (∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, (‖x w‖ * ‖x w'‖) ^ 2) ≤
          ∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx, ‖x w‖ ^ 2 * ‖x w'‖ ^ 2 :=
        Finset.sum_le_sum fun w _ ↦ by
          simp_rw [mul_pow]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset w D.wIdx)
            (fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      exact hsub.trans_eq (by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq])
    have hsqrt_x : Real.sqrt (∑ w ∈ D.wIdx, ∑ w' ∈ D.wIdx.erase w, (‖x w‖ * ‖x w'‖) ^ 2) ≤
        ∑ w ∈ D.wIdx, ‖x w‖ ^ 2 :=
      (Real.sqrt_le_sqrt hx_le).trans_eq (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [offDiagGramHSNorm_eq, offDiagGramSumSq_eq]
    exact hnorm.trans (hcs.trans (mul_le_mul_of_nonneg_left hsqrt_x (Real.sqrt_nonneg _)))
  rw [hsplit, totalGramDefect_eq, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hdiag_bd hoff_bd)

/-- Lower Rayleigh-quotient coercivity bound from `totalGramDefect`. -/
theorem re_gramQuadraticForm_ge_of_totalGramDefect {ι : Type*} [DecidableEq ι]
    (D : BruhatGramDatum ι) (gram : ι → ι → ℂ) (x : ι → ℂ) :
    (D.dStar - totalGramDefect D gram) * ∑ w ∈ D.wIdx, ‖x w‖ ^ 2 ≤
      (gramQuadraticForm D.wIdx gram x).re := by
  have habs := (Complex.abs_re_le_norm _).trans (norm_gramQuadraticForm_sub_plancherel_le D gram x)
  have hcast_re : ((D.dStar : ℂ) * ∑ w ∈ D.wIdx, ((‖x w‖ ^ 2 : ℝ) : ℂ)).re =
      D.dStar * ∑ w ∈ D.wIdx, ‖x w‖ ^ 2 := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Complex.sub_re, hcast_re] at habs; linarith [(abs_le.mp habs).1]

/-- Strict positive-definiteness of `gramQuadraticForm` whenever `totalGramDefect D gram < D.dStar`
and `x` is nonzero on `D.wIdx`. -/
theorem re_gramQuadraticForm_pos_of_totalGramDefect_lt {ι : Type*} [DecidableEq ι]
    (D : BruhatGramDatum ι) (gram : ι → ι → ℂ) (x : ι → ℂ)
    (hlt : totalGramDefect D gram < D.dStar)
    (hx : ∃ w ∈ D.wIdx, x w ≠ 0) :
    0 < (gramQuadraticForm D.wIdx gram x).re := by
  obtain ⟨w₀, hw₀, hx₀⟩ := hx
  have hsum_pos : 0 < ∑ w ∈ D.wIdx, ‖x w‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨w₀, hw₀, sq_pos_of_pos (norm_pos_iff.mpr hx₀)⟩
  have hprod_pos : 0 < (D.dStar - totalGramDefect D gram) * ∑ w ∈ D.wIdx, ‖x w‖ ^ 2 :=
    mul_pos (sub_pos.mpr hlt) hsum_pos
  exact hprod_pos.trans_le (re_gramQuadraticForm_ge_of_totalGramDefect D gram x)

/-- **End-to-End Bessel–Poincaré Linear Independence via Bruhat Gram Concentration**: for any
unitary representation `π` of a finite group `G`, subgroup `H ≤ G`, unitary character
`ψ : H →* Circle`, vector `v ∈ V`, and test family `f : ι → G → ℂ`, if the canonical Bruhat
strata from `globalBesselPoincare_bruhat_trace_decomposition` satisfy identity-cell orthogonality,
degenerate-stratum control, and open-cell `bArch / √tU` saving with strict Plancherel margin
`θ < 1` (`0 < D.dStar`), then `{besselPoincareVector π ψ v (f w)}_{w ∈ D.wIdx}` is linearly
independent over `ℂ`. -/
theorem linearIndependent_besselPoincareVector_of_bruhatGram {ι G V : Type*}
    [Group G] [Fintype G] {H : Subgroup G} [Fintype H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Fintype (BruhatQuotient H)] [DecidableEq (BruhatQuotient H)]
    [∀ c : BruhatQuotient H, Fintype (bruhatStabilizer H H c.out)]
    [DecidablePred (fun c : BruhatQuotient H ↦ IsRegularCell H H c.out)]
    (D : BruhatGramDatum ι) (π : UnitaryGroupRep G V) (ψ : H →* Circle)
    [DecidablePred (fun c : BruhatQuotient H ↦ IsRelevantCell ψ ψ c.out)]
    (v : V) (f : ι → G → ℂ) (θ : ℝ) (hD_pos : 0 < D.dStar) (hθ : θ < 1)
    (hid : HasIdentityCellOrthogonality D (fun w w' ↦ besselPoincareIdCell π ψ v (f w) (f w')))
    (hdeg : HasDegenerateStratumControl D (fun w w' ↦ besselPoincareDegCell π ψ v (f w) (f w')))
    (hopen : HasBruhatOpenCellKloostermanSaving D
      (fun w w' ↦ besselPoincareOpenCell π ψ v (f w) (f w')))
    (hheadroom : D.etaDiag + (1 + offDiagPairFactor D.wIdx) * D.etaDeg ≤ θ * D.dStar)
    (hlevel :
      ((1 + offDiagPairFactor D.wIdx) * D.bArch) ^ 2 ≤
        D.tU * (θ * D.dStar - (D.etaDiag + (1 + offDiagPairFactor D.wIdx) * D.etaDeg)) ^ 2)
    (x : ι → ℂ) (hzero : ∑ w ∈ D.wIdx, x w • besselPoincareVector π ψ v (f w) = 0) :
    ∀ w ∈ D.wIdx, x w = 0 := by
  classical
  let gram : ι → ι → ℂ := fun w w' ↦ besselPoincareGram π ψ v (f w) (f w')
  have hdecomp := hasBruhatGramDecomposition_besselPoincare D π ψ v f
  have hdef_le := totalGramDefect_le_mul_plancherelScale D gram _ _ _ θ
    hdecomp hid hdeg hopen hheadroom hlevel
  have hdef_lt : totalGramDefect D gram < D.dStar :=
    hdef_le.trans_lt (by nlinarith)
  have hq_zero : gramQuadraticForm D.wIdx gram x = 0 := by
    have hinner : inner ℂ (∑ w ∈ D.wIdx, x w • besselPoincareVector π ψ v (f w))
        (∑ w' ∈ D.wIdx, x w' • besselPoincareVector π ψ v (f w')) = 0 := by
      rw [hzero, inner_zero_left]
    rw [sum_inner] at hinner
    have hexp : (∑ w ∈ D.wIdx,
        inner ℂ (x w • besselPoincareVector π ψ v (f w))
          (∑ w' ∈ D.wIdx, x w' • besselPoincareVector π ψ v (f w'))) =
        gramQuadraticForm D.wIdx gram x := by
      rw [gramQuadraticForm_eq]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, ← Complex.star_def]
      dsimp only [gram]
      rw [besselPoincareGram_eq]
      ring
    rwa [hexp] at hinner
  intro w hw
  by_contra hne
  have hpos := re_gramQuadraticForm_pos_of_totalGramDefect_lt D gram x hdef_lt ⟨w, hw, hne⟩
  rw [hq_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end PlancherelConcentrationAndInvertibility

/-! ### 4. Closed `0`-Binder Ground Evaluations (Kloosterman `q = 3`, Equality, Group Bridge) -/

section GroundEvaluations

/-- **Closed `0`-Binder Kloosterman `q = 3` Bruhat Gram Evaluation**: building the open regular
Bruhat cell from `SauvageotPlancherel.zmodKloostermanSum 3 1 1 = -1` scaled by `1/2`, with
`wIdx = Fin 2`, `dStar = 4`, `etaDiag = 1/4`, `etaDeg = 1/4`, `bArch = 2`, `tU = 16`, all
three stratum predicates and the split-level threshold hold, giving `totalGramDefect D gram ≤ 4`
with strict Plancherel margin and positive-definiteness. -/
theorem exists_bruhatGram_kloosterman_q3_evaluation :
    ∃ (D : BruhatGramDatum (Fin 2)) (gram idCell degCell openCell : Fin 2 → Fin 2 → ℂ),
      D.wIdx = Finset.univ ∧
      D.dStar = 4 ∧
      (∀ w w' : Fin 2, openCell w w' = (2 : ℂ)⁻¹ * zmodKloostermanSum 3 1 1) ∧
      HasBruhatGramDecomposition D gram idCell degCell openCell ∧
      HasIdentityCellOrthogonality D idCell ∧
      HasDegenerateStratumControl D degCell ∧
      HasBruhatOpenCellKloostermanSaving D openCell ∧
      totalGramDefect D gram < D.dStar ∧
      (∀ x : Fin 2 → ℂ, (∃ w : Fin 2, x w ≠ 0) → 0 < (gramQuadraticForm D.wIdx gram x).re) := by
  let D : BruhatGramDatum (Fin 2) :=
    { wIdx := Finset.univ, etaDiag := 1 / 4, etaDeg := 1 / 4, bArch := 2, tU := 16,
      dStar := 4 }
  let idCell : Fin 2 → Fin 2 → ℂ := fun w w' ↦ if w = w' then (4 : ℂ) else 0
  let degCell : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ (4 : ℂ)⁻¹
  let openCell : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ (2 : ℂ)⁻¹ * zmodKloostermanSum 3 1 1
  let gram : Fin 2 → Fin 2 → ℂ := fun w w' ↦ idCell w w' + degCell w w' + openCell w w'
  have hdecomp : HasBruhatGramDecomposition D gram idCell degCell openCell :=
    hasBruhatGramDecomposition_iff.mpr fun _ _ _ _ ↦ rfl
  have hid : HasIdentityCellOrthogonality D idCell :=
    hasIdentityCellOrthogonality_diagScale D (by norm_num [D])
  have hdeg : HasDegenerateStratumControl D degCell :=
    hasDegenerateStratumControl_iff.mpr ⟨by norm_num [D], fun _ _ _ _ ↦ by
      simp only [degCell, D, norm_inv, Complex.norm_ofNat]; norm_num⟩
  have hsqrt16 : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hopen : HasBruhatOpenCellKloostermanSaving D openCell :=
    hasBruhatOpenCellKloostermanSaving_iff.mpr ⟨by norm_num [D], by norm_num [D], fun _ _ _ _ ↦ by
      simp only [openCell, D, zmodKloostermanSum_three_one_one, mul_neg_one, norm_neg, norm_inv,
        Complex.norm_ofNat, hsqrt16]; norm_num⟩
  have hlt : totalGramDefect D gram < D.dStar := by
    have hpair : offDiagPairFactor D.wIdx = Real.sqrt 2 := by rw [offDiagPairFactor_eq]; simp [D]
    have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hbd := totalGramDefect_le_stratum_sum D gram idCell degCell openCell hdecomp hid hdeg hopen
    rw [hpair] at hbd; dsimp only [D] at hbd ⊢; rw [hsqrt16] at hbd; linarith
  exact ⟨D, gram, idCell, degCell, openCell, rfl, rfl, fun _ _ ↦ rfl, hdecomp, hid, hdeg, hopen,
    hlt, fun x ⟨w, hw⟩ ↦ re_gramQuadraticForm_pos_of_totalGramDefect_lt D gram x hlt
      ⟨w, Finset.mem_univ w, hw⟩⟩

/-- **Exact Boundary-Equality Sharpness (`0`-Binder)**: there exists a non-degenerate `2 × 2`
Bruhat–Gram configuration (`wIdx = Finset.univ`, strictly positive parameters `dStar`,
`etaDiag`, `etaDeg`, `bArch`, `tU`) attaining **exact equality** in `diagGramDefect`,
`offDiagGramHSNorm`, and `totalGramDefect = D.dStar` simultaneously. -/
theorem exists_exact_equality_gramBlock_bound :
    ∃ (D : BruhatGramDatum (Fin 2)) (gram idCell degCell openCell : Fin 2 → Fin 2 → ℂ),
      D.wIdx = Finset.univ ∧
      0 < D.dStar ∧ 0 < D.etaDiag ∧ 0 < D.etaDeg ∧ 0 < D.bArch ∧ 0 < D.tU ∧
      HasBruhatGramDecomposition D gram idCell degCell openCell ∧
      HasIdentityCellOrthogonality D idCell ∧
      HasDegenerateStratumControl D degCell ∧
      HasBruhatOpenCellKloostermanSaving D openCell ∧
      diagGramDefect D gram = D.etaDiag + D.etaDeg + D.bArch / Real.sqrt D.tU ∧
      offDiagGramHSNorm D gram =
        offDiagPairFactor D.wIdx * (D.etaDeg + D.bArch / Real.sqrt D.tU) ∧
      totalGramDefect D gram = D.dStar := by
  let D : BruhatGramDatum (Fin 2) :=
    { wIdx := Finset.univ, etaDiag := 1, etaDeg := 1, bArch := 1, tU := 1,
      dStar := 3 + 2 * Real.sqrt 2 }
  let idCell : Fin 2 → Fin 2 → ℂ := fun w w' ↦ if w = w' then ((D.dStar + 1 : ℝ) : ℂ) else 0
  let degCell : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 1
  let openCell : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 1
  let gram : Fin 2 → Fin 2 → ℂ := fun w w' ↦ idCell w w' + degCell w w' + openCell w w'
  have hdecomp : HasBruhatGramDecomposition D gram idCell degCell openCell :=
    hasBruhatGramDecomposition_iff.mpr fun _ _ _ _ ↦ rfl
  have hid : HasIdentityCellOrthogonality D idCell :=
    hasIdentityCellOrthogonality_iff.mpr ⟨by norm_num [D], fun w _ ↦ by
      simp only [idCell, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_left,
        norm_one, D, le_rfl],
      fun w _ w' _ hne ↦ by simp [idCell, hne]⟩
  have hdeg : HasDegenerateStratumControl D degCell :=
    hasDegenerateStratumControl_iff.mpr ⟨by norm_num [D], fun _ _ _ _ ↦ by simp [degCell, D]⟩
  have hopen : HasBruhatOpenCellKloostermanSaving D openCell :=
    hasBruhatOpenCellKloostermanSaving_iff.mpr
      ⟨by norm_num [D], by norm_num [D], fun _ _ _ _ ↦ by simp [openCell, D]⟩
  have hdiag_eq : diagGramDefect D gram = D.etaDiag + D.etaDeg + D.bArch / Real.sqrt D.tU := by
    apply le_antisymm
    · exact (gramBlock_diag_and_offDiag_hilbertSchmidt_bound D gram idCell degCell openCell
        hdecomp hid hdeg hopen).2.1
    · have h0 := norm_diag_sub_le_diagGramDefect D gram (Finset.mem_univ (0 : Fin 2))
      have hval : ‖gram 0 0 - (D.dStar : ℂ)‖ = 3 := by
        have hsub : gram 0 0 - (D.dStar : ℂ) = 3 := by
          simp only [gram, idCell, degCell, openCell, ↓reduceIte, Complex.ofReal_add,
            Complex.ofReal_one]; ring
        rw [hsub]; norm_num
      have hrhs : D.etaDiag + D.etaDeg + D.bArch / Real.sqrt D.tU = 3 := by
        simp only [D, Real.sqrt_one, div_one]; norm_num
      linarith
  have hoff_eq : offDiagGramHSNorm D gram =
      offDiagPairFactor D.wIdx * (D.etaDeg + D.bArch / Real.sqrt D.tU) := by
    have hsum : offDiagGramSumSq D gram = 8 := by
      rw [offDiagGramSumSq_eq, Fin.sum_univ_two]
      have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      simp only [D, h0, h1, Finset.sum_singleton, gram, idCell, degCell, openCell,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, zero_add]
      norm_num
    rw [offDiagGramHSNorm_eq, hsum, offDiagPairFactor_eq]
    have hcard : ((D.wIdx.card * (D.wIdx.card - 1) : ℕ) : ℝ) = 2 := by simp [D]
    rw [hcard]; simp only [D, Real.sqrt_one, div_one]
    have h8 : Real.sqrt (8 : ℝ) = Real.sqrt 2 * 2 := by
      rw [show (8 : ℝ) = 2 * 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h8]; ring
  have htot_eq : totalGramDefect D gram = D.dStar := by
    rw [totalGramDefect_eq, hdiag_eq, hoff_eq, offDiagPairFactor_eq]
    have hcard : ((D.wIdx.card * (D.wIdx.card - 1) : ℕ) : ℝ) = 2 := by simp [D]
    rw [hcard]; simp only [D, Real.sqrt_one, div_one]; ring
  have hD_pos : 0 < D.dStar := by
    dsimp only [D]; linarith [Real.sqrt_nonneg (2 : ℝ)]
  exact ⟨D, gram, idCell, degCell, openCell, rfl, hD_pos, by norm_num [D], by norm_num [D],
    by norm_num [D], by norm_num [D], hdecomp, hid, hdeg, hopen, hdiag_eq, hoff_eq, htot_eq⟩

private abbrev z4g1 : Multiplicative (ZMod 4) := Multiplicative.ofAdd (1 : ZMod 4)

private abbrev z4g2 : Multiplicative (ZMod 4) := Multiplicative.ofAdd (2 : ZMod 4)

private abbrev z4g3 : Multiplicative (ZMod 4) := Multiplicative.ofAdd (3 : ZMod 4)

private lemma z4_circle_mul_star (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

private lemma z4_univ_eq :
    (Finset.univ : Finset (Multiplicative (ZMod 4))) = {1, z4g1, z4g2, z4g3} := by decide

private lemma z4_sum_eq (φ : Multiplicative (ZMod 4) → ℂ) :
    (∑ x : Multiplicative (ZMod 4), φ x) = φ 1 + φ z4g1 + φ z4g2 + φ z4g3 := by
  rw [z4_univ_eq]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show (1 : Multiplicative (ZMod 4)) ≠ z4g1 by decide,
    show (1 : Multiplicative (ZMod 4)) ≠ z4g2 by decide,
    show (1 : Multiplicative (ZMod 4)) ≠ z4g3 by decide,
    show z4g1 ≠ z4g2 by decide, show z4g1 ≠ z4g3 by decide, show z4g2 ≠ z4g3 by decide,
    or_self, not_false_eq_true]; ring

private def z4HalfSubgroup : Subgroup (Multiplicative (ZMod 4)) where
  carrier := {g | g = 1 ∨ g = z4g2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [show z4g2 * z4g2 = 1 by decide]
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp [show z4g2⁻¹ = z4g2 by decide]

private noncomputable def z4HalfChar : z4HalfSubgroup →* Circle where
  toFun h := if h.1 = 1 then 1 else -1
  map_one' := by simp
  map_mul' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hne : z4g2 ≠ 1 := by decide
    have hsq : z4g2 * z4g2 = 1 := by decide
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp
    · simp [hne]
    · simp [hne]
    · change (if z4g2 * z4g2 = 1 then (1 : Circle) else -1) = _; simp [hsq, hne]

private def z4HalfEquivBool : Bool ≃ z4HalfSubgroup where
  toFun b := if b then ⟨z4g2, Or.inr rfl⟩ else ⟨1, Or.inl rfl⟩
  invFun h := decide (h.1 ≠ 1)
  left_inv b := by cases b <;> decide
  right_inv := by rintro ⟨a, ha⟩; rcases ha with rfl | rfl <;> exact Subtype.ext (by decide)

private lemma z4Half_ne_bot : z4HalfSubgroup ≠ ⊥ := fun hbot ↦
  (by decide : z4g2 ≠ 1) (Subgroup.mem_bot.mp (hbot ▸ (Or.inr rfl : z4g2 ∈ z4HalfSubgroup)))

private lemma z4HalfChar_one : (z4HalfChar ⟨1, Or.inl rfl⟩ : ℂ) = 1 := by
  change ((if (1 : Multiplicative (ZMod 4)) = 1 then (1 : Circle) else -1 : Circle) : ℂ) = 1; simp

private lemma z4HalfChar_g2 : (z4HalfChar ⟨z4g2, Or.inr rfl⟩ : ℂ) = -1 := by
  change ((if z4g2 = 1 then (1 : Circle) else -1 : Circle) : ℂ) = -1
  simp [show z4g2 ≠ 1 by decide]

private lemma z4HalfChar_ne_one : z4HalfChar ≠ 1 := fun h1 ↦ by
  have hv : (z4HalfChar ⟨z4g2, Or.inr rfl⟩ : ℂ) = 1 := by rw [h1]; rfl
  rw [z4HalfChar_g2] at hv; norm_num at hv

private lemma z4_doubleCoset_dichotomy (g : Multiplicative (ZMod 4)) :
    DoubleCoset.mk z4HalfSubgroup z4HalfSubgroup g =
      DoubleCoset.mk z4HalfSubgroup z4HalfSubgroup 1 ∨
    DoubleCoset.mk z4HalfSubgroup z4HalfSubgroup g =
      DoubleCoset.mk z4HalfSubgroup z4HalfSubgroup z4g1 := by
  have hcases : g = 1 ∨ g = z4g2 ∨ g = z4g1 ∨ g = z4g2 * z4g1 := by decide +revert
  let h2 : z4HalfSubgroup := ⟨z4g2, Or.inr rfl⟩
  rcases hcases with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inl (by
      simpa only [mul_one] using DoubleCoset.mk_mem_mul (K := z4HalfSubgroup) h2 (1 : _))
  · exact Or.inr rfl
  · exact Or.inr (DoubleCoset.mk_mem_mul (K := z4HalfSubgroup) h2 z4g1)

private lemma z4_coset_g1_ne_one :
    DoubleCoset.mk z4HalfSubgroup z4HalfSubgroup z4g1 ≠
      DoubleCoset.mk z4HalfSubgroup z4HalfSubgroup 1 := fun heq ↦ by
  obtain ⟨a, ha, b, hb, hrel⟩ := DoubleCoset.eq.mp heq.symm
  rcases (by rw [hrel, mul_one]; exact z4HalfSubgroup.mul_mem ha hb : z4g1 ∈ z4HalfSubgroup) with
    h | h
  · exact (by decide : z4g1 ≠ 1) h
  · exact (by decide : z4g1 ≠ z4g2) h

private lemma z4_not_regular (c : BruhatQuotient z4HalfSubgroup) :
    ¬ IsRegularCell z4HalfSubgroup z4HalfSubgroup c.out := fun hreg ↦ by
  have h1 := (isRegularCell_iff.mp hreg) ⟨z4g2, Or.inr rfl⟩ ⟨z4g2, Or.inr rfl⟩ (mul_comm _ _)
  exact (by decide : z4g2 ≠ 1) (congrArg Subtype.val h1.1)

private lemma z4_relevant (c : BruhatQuotient z4HalfSubgroup) :
    IsRelevantCell z4HalfChar z4HalfChar c.out :=
  isRelevantCell_iff.mpr fun _ h₂ hcomm ↦ by
    rw [Subtype.ext (mul_right_cancel (hcomm.trans (mul_comm c.out (h₂ : _))))]

private lemma z4_sum_half (ψf : z4HalfSubgroup → ℂ) :
    let : Fintype z4HalfSubgroup := Fintype.ofFinite _
    (∑ h : z4HalfSubgroup, ψf h) = ψf ⟨1, Or.inl rfl⟩ + ψf ⟨z4g2, Or.inr rfl⟩ := by
  dsimp only; let : Fintype z4HalfSubgroup := Fintype.ofFinite _
  rw [← Equiv.sum_comp z4HalfEquivBool, Fintype.sum_bool, add_comm]; rfl

private lemma z4_orbital_one (φ : Multiplicative (ZMod 4) → ℂ) :
    let : Fintype z4HalfSubgroup := Fintype.ofFinite _
    besselOrbitalIntegral z4HalfChar z4HalfChar 1 φ = 2 * φ 1 - 2 * φ z4g2 := by
  dsimp only; let : Fintype z4HalfSubgroup := Fintype.ofFinite _
  rw [besselOrbitalIntegral_eq, z4_sum_half, z4_sum_half, z4_sum_half]
  simp only [z4HalfChar_one, z4HalfChar_g2, star_one, star_neg, mul_one, one_mul, inv_one,
    show z4g2⁻¹ = z4g2 by decide, show z4g2 * z4g2 = 1 by decide]; ring

private lemma z4_orbital_g1 (φ : Multiplicative (ZMod 4) → ℂ) :
    let : Fintype z4HalfSubgroup := Fintype.ofFinite _
    besselOrbitalIntegral z4HalfChar z4HalfChar z4g1 φ = 2 * φ z4g1 - 2 * φ z4g3 := by
  dsimp only; let : Fintype z4HalfSubgroup := Fintype.ofFinite _
  rw [besselOrbitalIntegral_eq, z4_sum_half, z4_sum_half, z4_sum_half]
  simp only [z4HalfChar_one, z4HalfChar_g2, star_one, star_neg, mul_one, one_mul, inv_one,
    show z4g2⁻¹ = z4g2 by decide, show z4g1 * z4g2 = z4g3 by decide,
    show z4g2 * z4g1 = z4g3 by decide, show z4g3 * z4g2 = z4g1 by decide]; ring

private lemma z4_vec_normSq_and_W (a : ℝ) :
    let G := Multiplicative (ZMod 4)
    let : Fintype z4HalfSubgroup := Fintype.ofFinite _
    let v : EuclideanSpace ℂ G :=
      WithLp.toLp 2 (Pi.single (1 : G) (a : ℂ) + Pi.single z4g1 Complex.I)
    ((‖besselIsotypicVector (leftRegularUnitaryRep G) z4HalfChar v‖ ^ 2 : ℝ) : ℂ) =
        2 * (a : ℂ) ^ 2 + 2 ∧
      besselIsotypicMatrixCoeff (leftRegularUnitaryRep G) z4HalfChar v z4g1 =
        (4 * (a : ℂ)) * Complex.I := by
  let G := Multiplicative (ZMod 4)
  let : Fintype z4HalfSubgroup := Fintype.ofFinite _
  let π := leftRegularUnitaryRep G
  let v : EuclideanSpace ℂ G := WithLp.toLp 2 (Pi.single (1 : G) (a : ℂ) + Pi.single z4g1 Complex.I)
  let u : EuclideanSpace ℂ G := besselIsotypicVector π z4HalfChar v
  have hsumH : ∀ φ : z4HalfSubgroup → ℂ,
      (∑ h : z4HalfSubgroup, φ h) = φ ⟨1, Or.inl rfl⟩ + φ ⟨z4g2, Or.inr rfl⟩ :=
    fun φ ↦ by rw [← Equiv.sum_comp z4HalfEquivBool, Fintype.sum_bool, add_comm]; rfl
  have hu_at : ∀ x : G, u.ofLp x =
      (if x = 1 then (a : ℂ) else 0) + (if x = z4g1 then Complex.I else 0) -
      (if z4g2 * x = 1 then (a : ℂ) else 0) - (if z4g2 * x = z4g1 then Complex.I else 0) :=
    fun x ↦ by
      change (besselIsotypicVector π z4HalfChar v).ofLp x = _
      rw [besselIsotypicVector_eq, WithLp.ofLp_sum, Finset.sum_apply, hsumH]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, π, leftRegularUnitaryRep_apply,
        v, Pi.add_apply, Pi.single_apply, inv_one, one_mul, show z4g2⁻¹ = z4g2 by decide]
      rw [z4HalfChar_one, z4HalfChar_g2]; ring
  have hu1 : u.ofLp 1 = a := by rw [hu_at]; simp [show (1 : G) ≠ z4g1 by decide,
    show z4g2 ≠ (1 : G) by decide, show z4g2 ≠ z4g1 by decide]
  have hug1 : u.ofLp z4g1 = Complex.I := by rw [hu_at]; simp [show z4g1 ≠ (1 : G) by decide,
    show z4g2 * z4g1 ≠ (1 : G) by decide, show z4g2 * z4g1 ≠ z4g1 by decide]
  have hug2 : u.ofLp z4g2 = -a := by rw [hu_at]; simp [show z4g2 ≠ (1 : G) by decide,
    show z4g2 ≠ z4g1 by decide, show z4g2 * z4g2 = 1 by decide, show (1 : G) ≠ z4g1 by decide]
  have hug3 : u.ofLp z4g3 = -Complex.I := by rw [hu_at]; simp [show z4g3 ≠ (1 : G) by decide,
    show z4g3 ≠ z4g1 by decide, show z4g2 * z4g3 = z4g1 by decide, show z4g1 ≠ (1 : G) by decide]
  constructor
  · have hinner : inner ℂ u u = 2 * (a : ℂ) ^ 2 + 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      change (∑ x : G, u.ofLp x * star (u.ofLp x)) = 2 * (a : ℂ) ^ 2 + 2
      rw [z4_sum_eq, hu1, hug1, hug2, hug3]; simp [Complex.conj_ofReal]; ring
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hinner; rw [Complex.ofReal_pow]; exact hinner
  · rw [besselIsotypicMatrixCoeff_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    change (∑ x : G, u.ofLp x * star ((π z4g1 u).ofLp x)) = (4 * (a : ℂ)) * Complex.I
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [leftRegularUnitaryRep_apply]]
    rw [z4_sum_eq, show z4g1⁻¹ * (1 : G) = z4g3 by decide, show z4g1⁻¹ * z4g1 = 1 by decide,
      show z4g1⁻¹ * z4g2 = z4g1 by decide, show z4g1⁻¹ * z4g3 = z4g2 by decide,
      hu1, hug1, hug2, hug3]; simp [Complex.conj_ofReal]; ring

private lemma z4_degCell_eval
    (v : EuclideanSpace ℂ (Multiplicative (ZMod 4))) (f₁ f₂ : Multiplicative (ZMod 4) → ℂ) :
    let H := z4HalfSubgroup
    let : Fintype H := Fintype.ofFinite H
    let : Fintype (BruhatQuotient H) := @Fintype.ofFinite _ (Quotient.finite _)
    let : DecidableEq (BruhatQuotient H) := Classical.decEq _
    let : ∀ c : BruhatQuotient H, Fintype (bruhatStabilizer H H c.out) :=
      fun _ ↦ Fintype.ofFinite _
    let : DecidablePred (fun c : BruhatQuotient H ↦ IsRegularCell H H c.out) := Classical.decPred _
    let : DecidablePred (fun c : BruhatQuotient H ↦ IsRelevantCell z4HalfChar z4HalfChar c.out) :=
      Classical.decPred _
    besselPoincareDegCell (leftRegularUnitaryRep _) z4HalfChar v f₁ f₂ =
      (2 : ℂ)⁻¹ * star (besselIsotypicMatrixCoeff (leftRegularUnitaryRep _) z4HalfChar v z4g1) *
        besselOrbitalIntegral z4HalfChar z4HalfChar z4g1 (groupConvCross f₁ f₂) := by
  let H := z4HalfSubgroup; let ψ := z4HalfChar
  let : Fintype H := Fintype.ofFinite H
  let : Fintype (BruhatQuotient H) := @Fintype.ofFinite _ (Quotient.finite _)
  let : DecidableEq (BruhatQuotient H) := Classical.decEq _
  let : ∀ c : BruhatQuotient H, Fintype (bruhatStabilizer H H c.out) := fun _ ↦ Fintype.ofFinite _
  let : DecidablePred (fun c : BruhatQuotient H ↦ IsRegularCell H H c.out) := Classical.decPred _
  let : DecidablePred (fun c : BruhatQuotient H ↦ IsRelevantCell ψ ψ c.out) := Classical.decPred _
  let cg : BruhatQuotient H := DoubleCoset.mk H H z4g1
  have hcardH : Fintype.card H = 2 := by
    rw [← Fintype.card_congr z4HalfEquivBool, Fintype.card_bool]
  have hmem : cg ∈ Finset.univ.filter (fun c : BruhatQuotient H ↦
      c ≠ DoubleCoset.mk H H 1 ∧ ¬ IsRegularCell H H c.out ∧ IsRelevantCell ψ ψ c.out) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ cg, z4_coset_g1_ne_one, z4_not_regular cg,
      z4_relevant cg⟩
  change besselPoincareDegCell (leftRegularUnitaryRep _) ψ v f₁ f₂ = _
  rw [besselPoincareDegCell_eq, Finset.sum_eq_single cg]
  · have hcardS : Fintype.card (bruhatStabilizer H H cg.out) = 2 :=
      (Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1, (mem_bruhatStabilizer_iff.mp x.2).1⟩
          invFun := fun x ↦ ⟨x.1, mem_bruhatStabilizer_iff.mpr
            ⟨x.2, x.1, x.2, by rw [mul_comm cg.out x.1, mul_inv_cancel_right]⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }).trans hcardH
    obtain ⟨a, ha, b, hb, hrel⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' cg).symm
    rw [hcardS, hrel, besselIsotypicMatrixCoeff_biEquivariant _ ψ v ⟨a, ha⟩ z4g1 ⟨b, hb⟩,
      besselOrbitalIntegral_biEquivariant ψ ψ (groupConvCross f₁ f₂) ⟨a, ha⟩ z4g1 ⟨b, hb⟩,
      star_mul', star_mul']
    set W := star (besselIsotypicMatrixCoeff (leftRegularUnitaryRep _) ψ v z4g1)
    set J := besselOrbitalIntegral ψ ψ z4g1 (groupConvCross f₁ f₂)
    calc ((2 : ℕ) : ℂ)⁻¹ * (star (ψ ⟨a, ha⟩ : ℂ) * W * star (ψ ⟨b, hb⟩ : ℂ)) *
            ((ψ ⟨a, ha⟩ : ℂ) * J * (ψ ⟨b, hb⟩ : ℂ))
        = (2 : ℂ)⁻¹ * W * J * ((ψ ⟨a, ha⟩ : ℂ) * star (ψ ⟨a, ha⟩ : ℂ)) *
            ((ψ ⟨b, hb⟩ : ℂ) * star (ψ ⟨b, hb⟩ : ℂ)) := by push_cast; ring
      _ = (2 : ℂ)⁻¹ * W * J := by rw [z4_circle_mul_star, z4_circle_mul_star, mul_one, mul_one]
  · intro c hc hne
    have hc_cases := z4_doubleCoset_dichotomy c.out; rw [DoubleCoset.out_eq' c] at hc_cases
    rcases hc_cases with rfl | rfl
    · exact False.elim ((Finset.mem_filter.mp hc).2.1 rfl)
    · exact False.elim (hne rfl)
  · intro habs; exact False.elim (habs hmem)

/-- **Concrete `0`-Binder Nonzero Degenerate Bruhat-Stratum Evaluation on `ℤ/4ℤ`**: on
`Multiplicative (ZMod 4)` there exist `H ≠ ⊥`, `ψ ≠ 1`, `v`, and `(f₁, f₂)` whose Bruhat strata
evaluate to identity `4`, **strictly nonzero degenerate stratum `4`**, open `0`, and Gram `8`. -/
theorem exists_zmod4_nonzero_degenerate_bruhat_stratum_evaluation :
    ∃ (H : Subgroup (Multiplicative (ZMod 4)))
      (ψ : H →* Circle)
      (v : EuclideanSpace ℂ (Multiplicative (ZMod 4)))
      (f₁ f₂ : Multiplicative (ZMod 4) → ℂ),
      let : Fintype H := Fintype.ofFinite H
      let : Finite (BruhatQuotient H) := Quotient.finite _
      let : Fintype (BruhatQuotient H) := Fintype.ofFinite _
      let : DecidableEq (BruhatQuotient H) := Classical.decEq _
      let : ∀ c : BruhatQuotient H, Fintype (bruhatStabilizer H H c.out) :=
        fun _ ↦ Fintype.ofFinite _
      let : DecidablePred (fun c : BruhatQuotient H ↦ IsRegularCell H H c.out) :=
        Classical.decPred _
      let : DecidablePred (fun c : BruhatQuotient H ↦ IsRelevantCell ψ ψ c.out) :=
        Classical.decPred _
      H ≠ ⊥ ∧ ψ ≠ 1 ∧
      besselPoincareIdCell (leftRegularUnitaryRep _) ψ v f₁ f₂ = 4 ∧
      besselPoincareDegCell (leftRegularUnitaryRep _) ψ v f₁ f₂ = 4 ∧
      besselPoincareOpenCell (leftRegularUnitaryRep _) ψ v f₁ f₂ = 0 ∧
      besselPoincareGram (leftRegularUnitaryRep _) ψ v f₁ f₂ = 8 := by
  let G := Multiplicative (ZMod 4)
  let H := z4HalfSubgroup; let ψ := z4HalfChar; let π := leftRegularUnitaryRep G
  let v : EuclideanSpace ℂ G :=
    WithLp.toLp 2 (Pi.single (1 : G) ((1 : ℝ) : ℂ) + Pi.single z4g1 Complex.I)
  let f₁ : G → ℂ := Pi.single (1 : G) (1 : ℂ)
  let f₂ : G → ℂ := Pi.single (1 : G) (1 : ℂ) + Pi.single z4g1 Complex.I
  refine ⟨H, ψ, v, f₁, f₂, ?_⟩
  let : Fintype H := Fintype.ofFinite H
  let : Finite (BruhatQuotient H) := Quotient.finite _
  let : Fintype (BruhatQuotient H) := Fintype.ofFinite _
  let : DecidableEq (BruhatQuotient H) := Classical.decEq _
  let : ∀ c : BruhatQuotient H, Fintype (bruhatStabilizer H H c.out) := fun _ ↦ Fintype.ofFinite _
  let : DecidablePred (fun c : BruhatQuotient H ↦ IsRegularCell H H c.out) := Classical.decPred _
  let : DecidablePred (fun c : BruhatQuotient H ↦ IsRelevantCell ψ ψ c.out) := Classical.decPred _
  have hcardH : Fintype.card H = 2 := by
    rw [← Fintype.card_congr z4HalfEquivBool, Fintype.card_bool]
  obtain ⟨hu_normSq, hW_g1⟩ := z4_vec_normSq_and_W 1
  have hconv : ∀ g : G, groupConvCross f₁ f₂ g =
      (if g = 1 then (1 : ℂ) else 0) + (if g = z4g1 then Complex.I else 0) := fun g ↦ by
    rw [groupConvCross_single_one_left]; simp only [f₂, Pi.add_apply, Pi.single_apply]
  have hJ1 : besselOrbitalIntegral ψ ψ 1 (groupConvCross f₁ f₂) = 2 := by
    rw [z4_orbital_one, hconv, hconv]
    simp [show (1 : G) ≠ z4g1 by decide, show z4g2 ≠ (1 : G) by decide,
      show z4g2 ≠ z4g1 by decide]
  have hJg1 : besselOrbitalIntegral ψ ψ z4g1 (groupConvCross f₁ f₂) = 2 * Complex.I := by
    rw [z4_orbital_g1, hconv, hconv]
    simp [show z4g1 ≠ (1 : G) by decide, show z4g3 ≠ (1 : G) by decide,
      show z4g3 ≠ z4g1 by decide]
  have hid_val : besselPoincareIdCell π ψ v f₁ f₂ = 4 := by
    rw [besselPoincareIdCell_eq, hcardH, hu_normSq, hJ1]; norm_num
  have hdeg_val : besselPoincareDegCell π ψ v f₁ f₂ = 4 := by
    rw [z4_degCell_eval, hW_g1, hJg1, star_mul', show star (4 * ((1 : ℝ) : ℂ)) = 4 by simp,
      show star Complex.I = -Complex.I by rw [Complex.star_def, Complex.conj_I]]
    calc (2 : ℂ)⁻¹ * (4 * -Complex.I) * (2 * Complex.I) = -4 * Complex.I ^ 2 := by ring
      _ = 4 := by rw [Complex.I_sq]; norm_num
  have hopen_val : besselPoincareOpenCell π ψ v f₁ f₂ = 0 := by
    rw [besselPoincareOpenCell_eq]
    exact Finset.sum_eq_zero fun c hc ↦ False.elim (z4_not_regular c (Finset.mem_filter.mp hc).2.2)
  have hgram_val : besselPoincareGram π ψ v f₁ f₂ = 8 := by
    rw [globalBesselPoincare_bruhat_trace_decomposition, hid_val, hdeg_val, hopen_val]; norm_num
  exact ⟨z4Half_ne_bot, z4HalfChar_ne_one, hid_val, hdeg_val, hopen_val, hgram_val⟩

/-- **Closed `0`-Binder Nontrivial-Subgroup Linear-Independence Evaluation on `ℤ/4ℤ`**: on
`G = Multiplicative (ZMod 4)` with nontrivial subgroup `H ≠ ⊥` (`|H| = 2`), nontrivial character
`ψ ≠ 1`, and left-regular unitary representation, there exist `D`, `v`, and `f : Fin 2 → G → ℂ`
with **strictly nonzero degenerate Bruhat stratum** (`besselPoincareDegCell π ψ v (f 0) (f 1) ≠ 0`)
satisfying all three Bruhat stratum predicates and yielding linear independence of
`{besselPoincareVector π ψ v (f w)}_{w ∈ D.wIdx}` directly via
`linearIndependent_besselPoincareVector_of_bruhatGram`. -/
theorem exists_group_besselPoincare_linearIndependent_evaluation :
    ∃ (D : BruhatGramDatum (Fin 2))
      (H : Subgroup (Multiplicative (ZMod 4)))
      (ψ : H →* Circle)
      (f : Fin 2 → Multiplicative (ZMod 4) → ℂ)
      (v : EuclideanSpace ℂ (Multiplicative (ZMod 4))),
      let π := leftRegularUnitaryRep (Multiplicative (ZMod 4))
      let : Fintype H := Fintype.ofFinite H
      let : Finite (BruhatQuotient H) := Quotient.finite _
      let : Fintype (BruhatQuotient H) := Fintype.ofFinite _
      let : DecidableEq (BruhatQuotient H) := Classical.decEq _
      let : ∀ c : BruhatQuotient H, Fintype (bruhatStabilizer H H c.out) :=
        fun _ ↦ Fintype.ofFinite _
      let : DecidablePred (fun c : BruhatQuotient H ↦ IsRegularCell H H c.out) :=
        Classical.decPred _
      let : DecidablePred (fun c : BruhatQuotient H ↦ IsRelevantCell ψ ψ c.out) :=
        Classical.decPred _
      H ≠ ⊥ ∧ ψ ≠ 1 ∧
      D.wIdx = Finset.univ ∧ 0 < D.dStar ∧
      besselPoincareDegCell π ψ v (f 0) (f 1) ≠ 0 ∧
      HasIdentityCellOrthogonality D (fun w w' ↦ besselPoincareIdCell π ψ v (f w) (f w')) ∧
      HasDegenerateStratumControl D (fun w w' ↦ besselPoincareDegCell π ψ v (f w) (f w')) ∧
      HasBruhatOpenCellKloostermanSaving D
        (fun w w' ↦ besselPoincareOpenCell π ψ v (f w) (f w')) ∧
      (∀ x : Fin 2 → ℂ,
        (∑ w ∈ D.wIdx, x w • besselPoincareVector π ψ v (f w)) = 0 →
        ∀ w ∈ D.wIdx, x w = 0) := by
  let G := Multiplicative (ZMod 4)
  let H := z4HalfSubgroup; let ψ := z4HalfChar; let π := leftRegularUnitaryRep G
  let v : EuclideanSpace ℂ G :=
    WithLp.toLp 2 (Pi.single (1 : G) ((8 : ℝ) : ℂ) + Pi.single z4g1 Complex.I)
  let f : Fin 2 → G → ℂ := fun i ↦ Pi.single (if i = 0 then (1 : G) else z4g1) (1 : ℂ)
  let D : BruhatGramDatum (Fin 2) :=
    { wIdx := Finset.univ, etaDiag := 0, etaDeg := 32, bArch := 0, tU := 1, dStar := 130 }
  refine ⟨D, H, ψ, f, v, ?_⟩
  let : Fintype H := Fintype.ofFinite H
  let : Finite (BruhatQuotient H) := Quotient.finite _
  let : Fintype (BruhatQuotient H) := Fintype.ofFinite _
  let : DecidableEq (BruhatQuotient H) := Classical.decEq _
  let : ∀ c : BruhatQuotient H, Fintype (bruhatStabilizer H H c.out) := fun _ ↦ Fintype.ofFinite _
  let : DecidablePred (fun c : BruhatQuotient H ↦ IsRegularCell H H c.out) := Classical.decPred _
  let : DecidablePred (fun c : BruhatQuotient H ↦ IsRelevantCell ψ ψ c.out) := Classical.decPred _
  have hcardH : Fintype.card H = 2 := by
    rw [← Fintype.card_congr z4HalfEquivBool, Fintype.card_bool]
  obtain ⟨hu_normSq, hW_g1⟩ := z4_vec_normSq_and_W 8
  have hconv_pt : ∀ (a b g : G),
      groupConvCross (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ)) g =
        if a * g = b then 1 else 0 := fun a b g ↦ by
    rw [groupConvCross_apply, Finset.sum_eq_single a]
    · simp [Pi.single_apply]
    · intro x _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hJ1 : ∀ w w' : Fin 2,
      besselOrbitalIntegral ψ ψ 1 (groupConvCross (f w) (f w')) =
        if w = w' then (2 : ℂ) else 0 := fun w w' ↦ by
    rw [z4_orbital_one, hconv_pt, hconv_pt]
    fin_cases w <;> fin_cases w'
    · simp [show z4g2 ≠ (1 : G) by decide]
    · simp [show (1 : G) ≠ z4g1 by decide, show z4g2 ≠ z4g1 by decide]
    · simp [show z4g1 ≠ (1 : G) by decide, show z4g1 * z4g2 ≠ 1 by decide]
    · simp [show z4g1 * z4g2 ≠ z4g1 by decide]
  have hJg1 : ∀ w w' : Fin 2,
      besselOrbitalIntegral ψ ψ z4g1 (groupConvCross (f w) (f w')) =
        if w = w' then 0 else if w = 0 then 2 else -2 := fun w w' ↦ by
    rw [z4_orbital_g1, hconv_pt, hconv_pt]
    fin_cases w <;> fin_cases w'
    · simp [show z4g1 ≠ (1 : G) by decide, show z4g3 ≠ (1 : G) by decide]
    · simp [show z4g3 ≠ z4g1 by decide]
    · simp [show z4g1 * z4g1 ≠ 1 by decide, show z4g1 * z4g3 = 1 by decide]
    · simp [show z4g1 * z4g1 ≠ z4g1 by decide, show z4g1 * z4g3 ≠ z4g1 by decide]
  have hid : HasIdentityCellOrthogonality D
      (fun w w' ↦ besselPoincareIdCell π ψ v (f w) (f w')) := by
    refine hasIdentityCellOrthogonality_besselPoincare D π ψ v f le_rfl ?_ ?_
    · intro w _; rw [besselPoincareIdCell_eq, hcardH, hu_normSq, hJ1 w w]; simp [D]; norm_num
    · intro w _ w' _ hne; simp [hJ1 w w', hne]
  have hdeg_val : ∀ w w' : Fin 2,
      besselPoincareDegCell π ψ v (f w) (f w') =
        if w = w' then 0 else if w = 0 then -32 * Complex.I else 32 * Complex.I := fun w w' ↦ by
    rw [z4_degCell_eval, hW_g1, hJg1 w w', star_mul', show star (4 * ((8 : ℝ) : ℂ)) = 32 by
      norm_num, show star Complex.I = -Complex.I by rw [Complex.star_def, Complex.conj_I]]
    split_ifs <;> ring
  have hdeg_ne : besselPoincareDegCell π ψ v (f 0) (f 1) ≠ 0 := by
    rw [hdeg_val 0 1]; simp [show (0 : Fin 2) ≠ 1 by decide, Complex.I_ne_zero]
  have hdeg : HasDegenerateStratumControl D
      (fun w w' ↦ besselPoincareDegCell π ψ v (f w) (f w')) := by
    refine hasDegenerateStratumControl_iff.mpr ⟨by norm_num [D], fun w _ w' _ ↦ ?_⟩
    rw [hdeg_val w w']; split_ifs <;> simp [D]
  have hopen : HasBruhatOpenCellKloostermanSaving D
      (fun w w' ↦ besselPoincareOpenCell π ψ v (f w) (f w')) := by
    refine hasBruhatOpenCellKloostermanSaving_iff.mpr ⟨by norm_num [D], le_rfl, fun w _ w' _ ↦ ?_⟩
    rw [besselPoincareOpenCell_eq, Finset.sum_eq_zero fun c hc ↦
      False.elim (z4_not_regular c (Finset.mem_filter.mp hc).2.2), norm_zero]; simp [D]
  have hheadroom : D.etaDiag + (1 + offDiagPairFactor D.wIdx) * D.etaDeg ≤
      (3 / 4 : ℝ) * D.dStar := by
    have hpair : offDiagPairFactor D.wIdx = Real.sqrt 2 := by rw [offDiagPairFactor_eq]; simp [D]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    rw [hpair]; dsimp only [D]; linarith
  exact ⟨z4Half_ne_bot, z4HalfChar_ne_one, rfl, by norm_num [D], hdeg_ne, hid, hdeg, hopen,
    linearIndependent_besselPoincareVector_of_bruhatGram D π ψ v f (3 / 4) (by norm_num [D])
      (by norm_num) hid hdeg hopen hheadroom
      (by simp only [D, mul_zero, zero_pow two_ne_zero, one_mul]; exact sq_nonneg _)⟩

end GroundEvaluations

/-! ### 5. Drop-One Sharpness Counterexamples (Necessity of Every Main Hypothesis) -/

section DropOneSharpnessCounterexamples

private lemma totalGramDefect_gt_of_diag_gt {D : BruhatGramDatum (Fin 2)}
    {gram : Fin 2 → Fin 2 → ℂ} (h0 : (0 : Fin 2) ∈ D.wIdx)
    (hgt : D.dStar < ‖gram 0 0 - (D.dStar : ℂ)‖) : D.dStar < totalGramDefect D gram := by
  have hd := norm_diag_sub_le_diagGramDefect D gram h0
  have ho := offDiagGramHSNorm_nonneg D gram; rw [totalGramDefect_eq]; linarith

/-- **Drop-One Counterexample 1 (Drop Off-Diagonal Identity Orthogonality)**: on
`wIdx = Finset.univ` with `0 < D.dStar`, keeping diagonal identity match (`0 ≤ D.etaDiag`),
degenerate and open-cell bounds, and all level thresholds, off-diagonal identity leakage forces
`D.dStar < totalGramDefect D gram`. -/
theorem exists_counterexample_drop_identity_offDiag :
    ∃ (D : BruhatGramDatum (Fin 2)) (gram idCell degCell openCell : Fin 2 → Fin 2 → ℂ),
      D.wIdx = Finset.univ ∧ 0 < D.dStar ∧
      HasBruhatGramDecomposition D gram idCell degCell openCell ∧
      (0 ≤ D.etaDiag ∧ ∀ w ∈ D.wIdx, ‖idCell w w - (D.dStar : ℂ)‖ ≤ D.etaDiag) ∧
      HasDegenerateStratumControl D degCell ∧
      HasBruhatOpenCellKloostermanSaving D openCell ∧
      D.etaDiag + (1 + offDiagPairFactor D.wIdx) * D.etaDeg ≤ D.dStar ∧
      ((1 + offDiagPairFactor D.wIdx) * D.bArch) ^ 2 ≤
        D.tU * (D.dStar - (D.etaDiag + (1 + offDiagPairFactor D.wIdx) * D.etaDeg)) ^ 2 ∧
      ¬ HasIdentityCellOrthogonality D idCell ∧
      D.dStar < totalGramDefect D gram := by
  let D : BruhatGramDatum (Fin 2) :=
    { wIdx := Finset.univ, etaDiag := 0, etaDeg := 0, bArch := 0, tU := 1, dStar := 1 }
  let idCell : Fin 2 → Fin 2 → ℂ := fun w w' ↦ if w = w' then 1 else 2
  let degCell : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 0
  let openCell : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 0
  let gram : Fin 2 → Fin 2 → ℂ := fun w w' ↦ idCell w w' + degCell w w' + openCell w w'
  refine ⟨D, gram, idCell, degCell, openCell, rfl, by norm_num [D],
    hasBruhatGramDecomposition_iff.mpr fun _ _ _ _ ↦ rfl, ⟨le_rfl, fun _ _ ↦ by simp [D, idCell]⟩,
    hasDegenerateStratumControl_zero D le_rfl,
    hasBruhatOpenCellKloostermanSaving_iff.mpr
      ⟨by norm_num [D], le_rfl, fun _ _ _ _ ↦ by simp [D, openCell]⟩,
    by simp [D], by simp [D], fun hid ↦ by
      have h := hid.offDiag_eq_zero (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ (1 : Fin 2))
        (by decide); simp [idCell] at h, ?_⟩
  have hsum : offDiagGramSumSq D gram = 8 := by
    rw [offDiagGramSumSq_eq, Fin.sum_univ_two]
    simp only [D, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
      show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, Finset.sum_singleton, gram,
      idCell, degCell, openCell, add_zero, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num
  have hgt : (1 : ℝ) < Real.sqrt 8 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [totalGramDefect_eq, offDiagGramHSNorm_eq, hsum]
  have hdiag0 := diagGramDefect_nonneg D gram; dsimp only [D] at hgt ⊢; linarith

/-- **Drop-One Counterexample 2 (Drop Diagonal Identity Tolerance)**: on `wIdx = Finset.univ`
with `0 < D.dStar` and `0 ≤ D.etaDiag`, keeping exact off-diagonal orthogonality, degenerate and
open-cell bounds, and all level thresholds, violating the diagonal tolerance forces
`D.dStar < totalGramDefect D gram`. -/
theorem exists_counterexample_drop_identity_diag :
    ∃ (D : BruhatGramDatum (Fin 2)) (gram idCell degCell openCell : Fin 2 → Fin 2 → ℂ),
      D.wIdx = Finset.univ ∧ 0 < D.dStar ∧ 0 ≤ D.etaDiag ∧
      HasBruhatGramDecomposition D gram idCell degCell openCell ∧
      (∀ w ∈ D.wIdx, ∀ w' ∈ D.wIdx, w ≠ w' → idCell w w' = 0) ∧
      HasDegenerateStratumControl D degCell ∧
      HasBruhatOpenCellKloostermanSaving D openCell ∧
      D.etaDiag + (1 + offDiagPairFactor D.wIdx) * D.etaDeg ≤ D.dStar ∧
      ((1 + offDiagPairFactor D.wIdx) * D.bArch) ^ 2 ≤
        D.tU * (D.dStar - (D.etaDiag + (1 + offDiagPairFactor D.wIdx) * D.etaDeg)) ^ 2 ∧
      ¬ HasIdentityCellOrthogonality D idCell ∧
      D.dStar < totalGramDefect D gram := by
  let D : BruhatGramDatum (Fin 2) :=
    { wIdx := Finset.univ, etaDiag := 0, etaDeg := 0, bArch := 0, tU := 1, dStar := 1 }
  let idCell : Fin 2 → Fin 2 → ℂ := fun w w' ↦ if w = w' then 3 else 0
  let degCell : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 0
  let openCell : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 0
  let gram : Fin 2 → Fin 2 → ℂ := fun w w' ↦ idCell w w' + degCell w w' + openCell w w'
  refine ⟨D, gram, idCell, degCell, openCell, rfl, by norm_num [D], le_rfl,
    hasBruhatGramDecomposition_iff.mpr fun _ _ _ _ ↦ rfl, fun _ _ _ _ hne ↦ by simp [idCell, hne],
    hasDegenerateStratumControl_zero D le_rfl,
    hasBruhatOpenCellKloostermanSaving_iff.mpr
      ⟨by norm_num [D], le_rfl, fun _ _ _ _ ↦ by simp [D, openCell]⟩,
    by simp [D], by simp [D], fun hid ↦ by
      have h0 := hid.diag_sub_norm_le (Finset.mem_univ (0 : Fin 2))
      rw [show idCell 0 0 - (D.dStar : ℂ) = 2 by simp [idCell, D]; norm_num] at h0
      norm_num [D] at h0,
    totalGramDefect_gt_of_diag_gt (Finset.mem_univ (0 : Fin 2)) (by
      rw [show gram 0 0 - (D.dStar : ℂ) = 2 by simp [gram, idCell, degCell, openCell, D]; norm_num]
      norm_num [D])⟩

/-- **Drop-One Counterexample 3 (Drop Degenerate Bruhat-Stratum Control)**: on `wIdx = Finset.univ`
with `0 < D.dStar` and `0 ≤ D.etaDeg`, keeping identity orthogonality, open-cell control, and
all level thresholds, an uncontrolled degenerate stratum forces `D.dStar < totalGramDefect`. -/
theorem exists_counterexample_drop_degenerate_control :
    ∃ (D : BruhatGramDatum (Fin 2)) (gram idCell degCell openCell : Fin 2 → Fin 2 → ℂ),
      D.wIdx = Finset.univ ∧ 0 < D.dStar ∧ 0 ≤ D.etaDeg ∧
      HasBruhatGramDecomposition D gram idCell degCell openCell ∧
      HasIdentityCellOrthogonality D idCell ∧
      HasBruhatOpenCellKloostermanSaving D openCell ∧
      D.etaDiag + (1 + offDiagPairFactor D.wIdx) * D.etaDeg ≤ D.dStar ∧
      ((1 + offDiagPairFactor D.wIdx) * D.bArch) ^ 2 ≤
        D.tU * (D.dStar - (D.etaDiag + (1 + offDiagPairFactor D.wIdx) * D.etaDeg)) ^ 2 ∧
      ¬ HasDegenerateStratumControl D degCell ∧
      D.dStar < totalGramDefect D gram := by
  let D : BruhatGramDatum (Fin 2) :=
    { wIdx := Finset.univ, etaDiag := 0, etaDeg := 0, bArch := 0, tU := 1, dStar := 1 }
  let idCell : Fin 2 → Fin 2 → ℂ := fun w w' ↦ if w = w' then 1 else 0
  let degCell : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 2
  let openCell : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 0
  let gram : Fin 2 → Fin 2 → ℂ := fun w w' ↦ idCell w w' + degCell w w' + openCell w w'
  refine ⟨D, gram, idCell, degCell, openCell, rfl, by norm_num [D], le_rfl,
    hasBruhatGramDecomposition_iff.mpr fun _ _ _ _ ↦ rfl,
    hasIdentityCellOrthogonality_diagScale D le_rfl,
    hasBruhatOpenCellKloostermanSaving_iff.mpr
      ⟨by norm_num [D], le_rfl, fun _ _ _ _ ↦ by simp [D, openCell]⟩,
    by simp [D], by simp [D], fun hdeg ↦ by
      have h0 := hdeg.norm_le (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ (0 : Fin 2))
      simp only [degCell, D, Complex.norm_ofNat] at h0; norm_num at h0,
    totalGramDefect_gt_of_diag_gt (Finset.mem_univ (0 : Fin 2)) (by
      rw [show gram 0 0 - (D.dStar : ℂ) = 2 by simp [gram, idCell, degCell, openCell, D]]
      norm_num [D])⟩

/-- **Drop-One Counterexample 4 (Drop Open-Cell Saving Bound)**: on `wIdx = Finset.univ` with
`0 < D.dStar`, `0 < D.tU`, and `0 ≤ D.bArch`, keeping identity orthogonality, degenerate-stratum
control, and the split-level threshold, violating the entrywise `bArch / √tU` bound forces
`D.dStar < totalGramDefect D gram`. -/
theorem exists_counterexample_drop_openCell_saving :
    ∃ (D : BruhatGramDatum (Fin 2)) (gram idCell degCell openCell : Fin 2 → Fin 2 → ℂ),
      D.wIdx = Finset.univ ∧ 0 < D.dStar ∧ 0 < D.tU ∧ 0 ≤ D.bArch ∧
      HasBruhatGramDecomposition D gram idCell degCell openCell ∧
      HasIdentityCellOrthogonality D idCell ∧
      HasDegenerateStratumControl D degCell ∧
      D.etaDiag + (1 + offDiagPairFactor D.wIdx) * D.etaDeg ≤ D.dStar ∧
      ((1 + offDiagPairFactor D.wIdx) * D.bArch) ^ 2 ≤
        D.tU * (D.dStar - (D.etaDiag + (1 + offDiagPairFactor D.wIdx) * D.etaDeg)) ^ 2 ∧
      ¬ HasBruhatOpenCellKloostermanSaving D openCell ∧
      D.dStar < totalGramDefect D gram := by
  let D : BruhatGramDatum (Fin 2) :=
    { wIdx := Finset.univ, etaDiag := 0, etaDeg := 0, bArch := 1, tU := 16, dStar := 1 }
  let idCell : Fin 2 → Fin 2 → ℂ := fun w w' ↦ if w = w' then 1 else 0
  let degCell : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 0
  let openCell : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 2
  let gram : Fin 2 → Fin 2 → ℂ := fun w w' ↦ idCell w w' + degCell w w' + openCell w w'
  have hlevel : ((1 + offDiagPairFactor D.wIdx) * D.bArch) ^ 2 ≤
      D.tU * (D.dStar - (D.etaDiag + (1 + offDiagPairFactor D.wIdx) * D.etaDeg)) ^ 2 := by
    have hpair : offDiagPairFactor D.wIdx = Real.sqrt 2 := by rw [offDiagPairFactor_eq]; simp [D]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    rw [hpair]; dsimp only [D]; nlinarith [Real.sqrt_nonneg 2]
  refine ⟨D, gram, idCell, degCell, openCell, rfl, by norm_num [D], by norm_num [D],
    by norm_num [D], hasBruhatGramDecomposition_iff.mpr fun _ _ _ _ ↦ rfl,
    hasIdentityCellOrthogonality_diagScale D le_rfl,
    hasDegenerateStratumControl_zero D le_rfl, by simp [D], hlevel, fun hopen ↦ by
      have h0 := hopen.norm_le (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ (0 : Fin 2))
      have hsqrt16 : Real.sqrt (16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp only [openCell, D, hsqrt16, Complex.norm_ofNat] at h0; norm_num at h0,
    totalGramDefect_gt_of_diag_gt (Finset.mem_univ (0 : Fin 2)) (by
      rw [show gram 0 0 - (D.dStar : ℂ) = 2 by simp [gram, idCell, degCell, openCell, D]]
      norm_num [D])⟩

/-- **Drop-One Counterexample 5 (Drop Split-Level Threshold `hlevel`)**: on `wIdx = Finset.univ`
with `0 < D.dStar`, ALL three stratum predicates and `hheadroom` hold simultaneously, yet with
`tU` below threshold, `D.dStar < totalGramDefect D gram` and there is a nonzero vector `x` with
`(gramQuadraticForm D.wIdx gram x).re < 0`. -/
theorem exists_counterexample_drop_splitLevel_threshold :
    ∃ (D : BruhatGramDatum (Fin 2)) (gram idCell degCell openCell : Fin 2 → Fin 2 → ℂ)
      (x : Fin 2 → ℂ),
      D.wIdx = Finset.univ ∧ 0 < D.dStar ∧ (∃ w ∈ D.wIdx, x w ≠ 0) ∧
      HasBruhatGramDecomposition D gram idCell degCell openCell ∧
      HasIdentityCellOrthogonality D idCell ∧
      HasDegenerateStratumControl D degCell ∧
      HasBruhatOpenCellKloostermanSaving D openCell ∧
      D.etaDiag + (1 + offDiagPairFactor D.wIdx) * D.etaDeg ≤ D.dStar ∧
      D.dStar < totalGramDefect D gram ∧
      (gramQuadraticForm D.wIdx gram x).re < 0 := by
  let D : BruhatGramDatum (Fin 2) :=
    { wIdx := Finset.univ, etaDiag := 0, etaDeg := 0, bArch := 2, tU := 1, dStar := 1 }
  let idCell : Fin 2 → Fin 2 → ℂ := fun w w' ↦ if w = w' then 1 else 0
  let degCell : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 0
  let openCell : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ -2
  let gram : Fin 2 → Fin 2 → ℂ := fun w w' ↦ idCell w w' + degCell w w' + openCell w w'
  let x : Fin 2 → ℂ := fun _ ↦ 1
  refine ⟨D, gram, idCell, degCell, openCell, x, rfl, by norm_num [D],
    ⟨0, Finset.mem_univ _, one_ne_zero⟩,
    hasBruhatGramDecomposition_iff.mpr fun _ _ _ _ ↦ rfl,
    hasIdentityCellOrthogonality_diagScale D le_rfl,
    hasDegenerateStratumControl_zero D le_rfl,
    hasBruhatOpenCellKloostermanSaving_iff.mpr ⟨by norm_num [D], by norm_num [D], fun _ _ _ _ ↦ by
      simp [openCell, D]⟩, by simp [D],
    totalGramDefect_gt_of_diag_gt (Finset.mem_univ (0 : Fin 2)) (by
      rw [show gram 0 0 - (D.dStar : ℂ) = -2 by simp [gram, idCell, degCell, openCell, D],
        norm_neg]; norm_num [D]), ?_⟩
  have hq : gramQuadraticForm D.wIdx gram x = -6 := by
    rw [gramQuadraticForm_eq, Fin.sum_univ_two]
    simp only [D, Fin.sum_univ_two, x, star_one, one_mul, mul_one, gram, idCell, degCell, openCell,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num
  rw [hq]; norm_num

end DropOneSharpnessCounterexamples

end PaperLib.NumberTheory.Automorphic.GlobalBessel
end
