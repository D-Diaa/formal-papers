module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Renyi.SkewedBhattacharyya
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Chernoff Divergence, Exponential Tilting, and Analytic Derivative Calculus

Finite-alphabet Chernoff coefficients $C_s(p \Vert q) = \sum_{x \in S} p(x)^{1-s} q(x)^s$ and
Chernoff divergences $d_{\mathrm{C}}(p \Vert q, s) = -\log C_s(p \Vert q)$ over the common support
$S = \mathrm{supp}(p) \cap \mathrm{supp}(q)$, their extended `WithTop ℝ` counterpart,
the exponential tilted family $\pi_s(x) \propto p(x)^{1-s} q(x)^s$ on $S$, first and second
derivative identities (log-likelihood expectation and negative variance under $\pi_s$), concavity
and strict-concavity dichotomy, tensorization across product laws `PMF.pi`, and Kullback–Leibler
identities $D_{\mathrm{KL}}(\pi_s \Vert p)$ and $D_{\mathrm{KL}}(\pi_s \Vert q)$.

## Main declarations

* `InformationTheory.commonSupport`: finset of elements with positive mass under both `p` and `q`.
* `InformationTheory.chernoffCoeff`, `InformationTheory.chernoffDiv`,
  `InformationTheory.echernoffDiv`: common-support Chernoff coefficient, real Chernoff divergence,
  and extended `WithTop ℝ` Chernoff divergence.
* `InformationTheory.tiltedPMF`: exponential tilted distribution on `commonSupport p q`.
* `InformationTheory.chernoffDivDeriv`, `InformationTheory.chernoffDivSecondDeriv`,
  `InformationTheory.hasDerivAt_chernoffDiv`, `InformationTheory.hasDerivAt_chernoffDivDeriv`:
  first and second derivatives of $s \mapsto d_{\mathrm{C}}(p \Vert q, s)$ and variance formula.
* `InformationTheory.concaveOn_chernoffDiv`,
  `InformationTheory.strictConcaveOn_chernoffDiv_of_exists_llr_ne`,
  `InformationTheory.chernoffDiv_affine_of_llr_const`: concavity / affine dichotomy.
* `InformationTheory.chernoffCoeff_pi`, `InformationTheory.chernoffDiv_pi`,
  `InformationTheory.echernoffDiv_pi`, `InformationTheory.chernoffDivDeriv_pi`:
  product-law tensorization.
* `InformationTheory.discreteKLDiv_tiltedPMF_left`,
  `InformationTheory.discreteKLDiv_tiltedPMF_right`: tilted KL identities.
* `InformationTheory.abs_chernoffDivDeriv_le`,
  `InformationTheory.neg_chernoffDivSecondDeriv_le`: likelihood-ratio bounds.
* `InformationTheory.exists_bool_chernoffDiv_strictConcave`: non-vacuity witness on `Bool`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Finset

namespace InformationTheory

section CoreDefinitions

variable {X : Type*} [Fintype X]

/-- Common support `{x : X | p x ≠ 0 ∧ q x ≠ 0}` of two probability mass functions on a finite
alphabet `X`. -/
def commonSupport (p q : PMF X) : Finset X := by
  classical
  exact Finset.univ.filter fun x ↦ p x ≠ 0 ∧ q x ≠ 0

/-- Definitional unfolding of `commonSupport`. -/
lemma commonSupport_def (p q : PMF X) :
    commonSupport p q = by classical exact Finset.univ.filter fun x ↦ p x ≠ 0 ∧ q x ≠ 0 := by
  rfl

/-- Membership characterization of `commonSupport p q`. -/
@[simp]
theorem mem_commonSupport_iff {p q : PMF X} {x : X} :
    x ∈ commonSupport p q ↔ p x ≠ 0 ∧ q x ≠ 0 := by
  classical
  simp [commonSupport_def]

/-- Symmetry of `commonSupport`. -/
theorem commonSupport_comm (p q : PMF X) :
    commonSupport p q = commonSupport q p := by
  ext x
  simp only [mem_commonSupport_iff, and_comm]

/-- Self common support equals `{x | p x ≠ 0}`. -/
theorem commonSupport_self (p : PMF X) :
    commonSupport p p = by classical exact Finset.univ.filter fun x ↦ p x ≠ 0 := by
  ext x
  classical
  simp [mem_commonSupport_iff]

/-- Every probability mass function has nonempty self common support. -/
theorem commonSupport_self_nonempty (p : PMF X) : (commonSupport p p).Nonempty := by
  obtain ⟨x, hx⟩ := p.support_nonempty
  exact ⟨x, mem_commonSupport_iff.mpr ⟨(p.mem_support_iff x).1 hx, (p.mem_support_iff x).1 hx⟩⟩

/-- The real-valued **common-support Chernoff coefficient**
$C_s(p \Vert q) = \sum_{x \in \mathrm{supp}(p) \cap \mathrm{supp}(q)} p(x)^{1-s} q(x)^s$
for `s : ℝ`. Restricting the sum to the common support makes `s ↦ chernoffCoeff p q s` smooth on
all of `ℝ` (including `s = 0` and `s = 1`). -/
def chernoffCoeff (p q : PMF X) (s : ℝ) : ℝ :=
  ∑ x ∈ commonSupport p q, (p x).toReal ^ (1 - s) * (q x).toReal ^ s

/-- Definitional unfolding of `chernoffCoeff`. -/
lemma chernoffCoeff_def (p q : PMF X) (s : ℝ) :
    chernoffCoeff p q s =
      ∑ x ∈ commonSupport p q, (p x).toReal ^ (1 - s) * (q x).toReal ^ s := by
  rfl

/-- Nonnegativity of `chernoffCoeff`. -/
theorem chernoffCoeff_nonneg (p q : PMF X) (s : ℝ) : 0 ≤ chernoffCoeff p q s := by
  rw [chernoffCoeff_def]
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)

/-- Positivity characterization of `chernoffCoeff`: positive iff `p` and `q` share support. -/
theorem chernoffCoeff_pos_iff (p q : PMF X) (s : ℝ) :
    0 < chernoffCoeff p q s ↔ (commonSupport p q).Nonempty := by
  constructor
  · intro hpos
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [chernoffCoeff_def, hemp] at hpos
  · rintro ⟨x₀, hx₀⟩
    rw [chernoffCoeff_def]
    refine Finset.sum_pos' (fun x _ ↦
      mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)) ⟨x₀, hx₀, ?_⟩
    obtain ⟨hp₀, hq₀⟩ := mem_commonSupport_iff.mp hx₀
    exact mul_pos (Real.rpow_pos_of_pos (ENNReal.toReal_pos hp₀ (p.apply_ne_top x₀)) _)
      (Real.rpow_pos_of_pos (ENNReal.toReal_pos hq₀ (q.apply_ne_top x₀)) _)

/-- Order-reflection symmetry of `chernoffCoeff`:
`chernoffCoeff p q (1 - s) = chernoffCoeff q p s`. -/
theorem chernoffCoeff_one_sub (p q : PMF X) (s : ℝ) :
    chernoffCoeff p q (1 - s) = chernoffCoeff q p s := by
  simp only [chernoffCoeff_def, sub_sub_cancel, commonSupport_comm]
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

/-- Diagonal evaluation `chernoffCoeff p p s = 1` for all `s : ℝ`. -/
@[simp]
theorem chernoffCoeff_self (p : PMF X) (s : ℝ) :
    chernoffCoeff p p s = 1 := by
  classical
  rw [chernoffCoeff_def]
  have hterm : ∀ x ∈ commonSupport p p,
      (p x).toReal ^ (1 - s) * (p x).toReal ^ s = (p x).toReal := fun x hx ↦ by
    have hp : 0 < (p x).toReal :=
      ENNReal.toReal_pos (mem_commonSupport_iff.mp hx).1 (p.apply_ne_top x)
    rw [← Real.rpow_add hp]
    ring_nf
    exact Real.rpow_one _
  rw [Finset.sum_congr rfl hterm, ← p.sum_toReal_eq_one]
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
  simp only [mem_commonSupport_iff, not_and_or, not_not] at hx
  rcases hx with hpx | hpx <;> simp [hpx]

/-- Bridge from `chernoffCoeff` to `pmfSkewedBhattacharyyaCoeff` on `(0, 1)`. -/
theorem chernoffCoeff_eq_skewedBhattacharyya (p q : PMF X) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    chernoffCoeff p q s = pmfSkewedBhattacharyyaCoeff (1 - s) p q := by
  classical
  rw [chernoffCoeff_def, pmfSkewedBhattacharyyaCoeff_def]
  simp_rw [sub_sub_cancel]
  refine Finset.sum_subset (Finset.subset_univ (commonSupport p q)) fun x _ hx ↦ ?_
  simp only [mem_commonSupport_iff, not_and_or, not_not] at hx
  rcases hx with hp0 | hq0
  · simp [hp0, Real.zero_rpow (sub_ne_zero.mpr hs₁.ne')]
  · simp [hq0, Real.zero_rpow hs₀.ne']

/-- For `s ∈ [0, 1]`, `chernoffCoeff p q s ≤ 1`. -/
theorem chernoffCoeff_le_one (p q : PMF X) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    chernoffCoeff p q s ≤ 1 := by
  rcases eq_or_lt_of_le hs₀ with rfl | hs₀'
  · rw [chernoffCoeff_def]
    have hterm : ∀ x ∈ commonSupport p q,
        (p x).toReal ^ (1 - (0 : ℝ)) * (q x).toReal ^ (0 : ℝ) = (p x).toReal := fun x _ ↦ by
      simp
    rw [Finset.sum_congr rfl hterm, ← p.sum_toReal_eq_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
  · rw [chernoffCoeff_def]
    have hterm : ∀ x ∈ commonSupport p q,
        (p x).toReal ^ (1 - (1 : ℝ)) * (q x).toReal ^ (1 : ℝ) = (q x).toReal := fun x _ ↦ by
      simp
    rw [Finset.sum_congr rfl hterm, ← q.sum_toReal_eq_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ ENNReal.toReal_nonneg
  rw [chernoffCoeff_eq_skewedBhattacharyya p q hs₀' hs₁']
  exact pmfSkewedBhattacharyyaCoeff_le_one (sub_pos.mpr hs₁') (sub_lt_self 1 hs₀') p q

/-- The real-valued **common-support Chernoff divergence**
$d_{\mathrm{C}}(p \Vert q, s) = -\log C_s(p \Vert q)$ for `s : ℝ`. When `commonSupport p q` is
nonempty, this agrees with `pmfSkewedBhattacharyyaDiv (1 - s) p q` on `(0, 1)` and extends
smoothly to all of `ℝ` (in particular matching the limiting values at `s = 0` and `s = 1`). -/
def chernoffDiv (p q : PMF X) (s : ℝ) : ℝ :=
  -Real.log (chernoffCoeff p q s)

/-- Definitional unfolding of `chernoffDiv`. -/
lemma chernoffDiv_def (p q : PMF X) (s : ℝ) :
    chernoffDiv p q s = -Real.log (chernoffCoeff p q s) := by
  rfl

/-- Order-reflection symmetry `chernoffDiv p q (1 - s) = chernoffDiv q p s`. -/
theorem chernoffDiv_one_sub (p q : PMF X) (s : ℝ) :
    chernoffDiv p q (1 - s) = chernoffDiv q p s := by
  simp only [chernoffDiv_def, chernoffCoeff_one_sub]

/-- Diagonal vanishing `chernoffDiv p p s = 0` for all `s : ℝ`. -/
@[simp]
theorem chernoffDiv_self (p : PMF X) (s : ℝ) :
    chernoffDiv p p s = 0 := by
  simp [chernoffDiv_def]

/-- Bridge from `chernoffDiv` to `pmfSkewedBhattacharyyaDiv` on `(0, 1)`. -/
theorem chernoffDiv_eq_skewedBhattacharyyaDiv (p q : PMF X) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    chernoffDiv p q s = pmfSkewedBhattacharyyaDiv (1 - s) p q := by
  rw [chernoffDiv_def, pmfSkewedBhattacharyyaDiv_def,
    chernoffCoeff_eq_skewedBhattacharyya p q hs₀ hs₁]

/-- Nonnegativity of `chernoffDiv` for `s ∈ [0, 1]` when `p` and `q` share support. -/
theorem chernoffDiv_nonneg {p q : PMF X} (hsupp : (commonSupport p q).Nonempty)
    {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    0 ≤ chernoffDiv p q s := by
  rw [chernoffDiv_def, neg_nonneg]
  exact Real.log_nonpos ((chernoffCoeff_pos_iff p q s).mpr hsupp).le
    (chernoffCoeff_le_one p q hs₀ hs₁)

/-- Extended **Chernoff divergence** in `WithTop ℝ`, returning `⊤` when `p` and `q` have disjoint
supports and `(chernoffDiv p q s : WithTop ℝ)` otherwise. -/
def echernoffDiv (p q : PMF X) (s : ℝ) : WithTop ℝ := by
  classical
  exact if (commonSupport p q).Nonempty then (chernoffDiv p q s : WithTop ℝ) else ⊤

/-- Definitional unfolding of `echernoffDiv`. -/
lemma echernoffDiv_def (p q : PMF X) (s : ℝ) :
    echernoffDiv p q s =
      by classical exact if (commonSupport p q).Nonempty
        then (chernoffDiv p q s : WithTop ℝ) else ⊤ := by
  rfl

/-- Evaluation of `echernoffDiv` when `commonSupport p q` is nonempty. -/
@[simp]
theorem echernoffDiv_of_nonempty {p q : PMF X} (hsupp : (commonSupport p q).Nonempty) (s : ℝ) :
    echernoffDiv p q s = (chernoffDiv p q s : WithTop ℝ) := by
  classical
  rw [echernoffDiv_def, ite_eq_left hsupp]

/-- Evaluation of `echernoffDiv` when `commonSupport p q` is empty. -/
@[simp]
theorem echernoffDiv_of_empty {p q : PMF X} (hemp : commonSupport p q = ∅) (s : ℝ) :
    echernoffDiv p q s = ⊤ := by
  classical
  rw [echernoffDiv_def, ite_eq_right]
  rwa [Finset.not_nonempty_iff_eq_empty]

/-- Order-reflection symmetry `echernoffDiv p q (1 - s) = echernoffDiv q p s`. -/
theorem echernoffDiv_one_sub (p q : PMF X) (s : ℝ) :
    echernoffDiv p q (1 - s) = echernoffDiv q p s := by
  classical
  simp only [echernoffDiv_def, commonSupport_comm, chernoffDiv_one_sub]

/-- Diagonal vanishing `echernoffDiv p p s = 0`. -/
@[simp]
theorem echernoffDiv_self (p : PMF X) (s : ℝ) :
    echernoffDiv p p s = 0 := by
  rw [echernoffDiv_of_nonempty (commonSupport_self_nonempty p), chernoffDiv_self]
  rfl

/-- Unconditional nonnegativity of `echernoffDiv` for `s ∈ [0, 1]`. -/
theorem echernoffDiv_nonneg (p q : PMF X) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    0 ≤ echernoffDiv p q s := by
  classical
  by_cases hsupp : (commonSupport p q).Nonempty
  · rw [echernoffDiv_of_nonempty hsupp]
    exact WithTop.coe_nonneg.mpr (chernoffDiv_nonneg hsupp hs₀ hs₁)
  · rw [echernoffDiv_def, ite_eq_right hsupp]
    exact le_top

end CoreDefinitions

section TiltedDistribution

variable {X : Type*} [Fintype X]

private lemma tiltedPMF_hasSum (p q : PMF X) (hsupp : (commonSupport p q).Nonempty) (s : ℝ) :
    HasSum
      (fun x : X ↦ @ite ℝ≥0∞ (x ∈ commonSupport p q) (Classical.propDecidable _)
        (ENNReal.ofReal ((p x).toReal ^ (1 - s) * (q x).toReal ^ s / chernoffCoeff p q s))
        0)
      (1 : ℝ≥0∞) := by
  have hpos : 0 < chernoffCoeff p q s := (chernoffCoeff_pos_iff p q s).mpr hsupp
  have hite : (∑ x : X, @ite ℝ≥0∞ (x ∈ commonSupport p q) (Classical.propDecidable _)
      (ENNReal.ofReal ((p x).toReal ^ (1 - s) * (q x).toReal ^ s / chernoffCoeff p q s)) 0) =
      ∑ x ∈ commonSupport p q,
        ENNReal.ofReal ((p x).toReal ^ (1 - s) * (q x).toReal ^ s / chernoffCoeff p q s) := by
    calc
      ∑ x : X, @ite ℝ≥0∞ (x ∈ commonSupport p q) (Classical.propDecidable _)
          (ENNReal.ofReal ((p x).toReal ^ (1 - s) * (q x).toReal ^ s / chernoffCoeff p q s)) 0
        = ∑ x ∈ commonSupport p q,
            @ite ℝ≥0∞ (x ∈ commonSupport p q) (Classical.propDecidable _)
              (ENNReal.ofReal ((p x).toReal ^ (1 - s) * (q x).toReal ^ s / chernoffCoeff p q s))
              0 :=
          (Finset.sum_subset (Finset.subset_univ (commonSupport p q)) fun x _ hx ↦
            ite_eq_right hx).symm
      _ = ∑ x ∈ commonSupport p q,
            ENNReal.ofReal ((p x).toReal ^ (1 - s) * (q x).toReal ^ s / chernoffCoeff p q s) :=
          Finset.sum_congr rfl fun x hx ↦ ite_eq_left hx
  have hreal_sum : ∑ x ∈ commonSupport p q,
      (p x).toReal ^ (1 - s) * (q x).toReal ^ s / chernoffCoeff p q s = 1 := by
    rw [← Finset.sum_div, ← chernoffCoeff_def, div_self hpos.ne']
  have hsum : (∑ x : X, @ite ℝ≥0∞ (x ∈ commonSupport p q) (Classical.propDecidable _)
      (ENNReal.ofReal ((p x).toReal ^ (1 - s) * (q x).toReal ^ s / chernoffCoeff p q s)) 0) =
      (1 : ℝ≥0∞) := by
    rw [hite, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      div_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)) hpos.le, hreal_sum, ENNReal.ofReal_one]
  exact hsum ▸ hasSum_fintype _

/-- The **exponentially tilted probability mass function** $\pi_s(x) \propto p(x)^{1-s} q(x)^s$
supported on `commonSupport p q`, defined for every `s : ℝ` when
`(commonSupport p q).Nonempty`. -/
def tiltedPMF (p q : PMF X) (hsupp : (commonSupport p q).Nonempty) (s : ℝ) : PMF X :=
  ⟨fun x ↦ @ite ℝ≥0∞ (x ∈ commonSupport p q) (Classical.propDecidable _)
    (ENNReal.ofReal ((p x).toReal ^ (1 - s) * (q x).toReal ^ s / chernoffCoeff p q s)) 0,
   tiltedPMF_hasSum p q hsupp s⟩

/-- Definitional unfolding of `tiltedPMF`. -/
lemma tiltedPMF_def (p q : PMF X) (hsupp : (commonSupport p q).Nonempty) (s : ℝ) :
    (tiltedPMF p q hsupp s : X → ℝ≥0∞) =
      fun x ↦ @ite ℝ≥0∞ (x ∈ commonSupport p q) (Classical.propDecidable _)
        (ENNReal.ofReal ((p x).toReal ^ (1 - s) * (q x).toReal ^ s / chernoffCoeff p q s)) 0 := by
  rfl

/-- Pointwise evaluation of `tiltedPMF`. -/
theorem tiltedPMF_apply (p q : PMF X) (hsupp : (commonSupport p q).Nonempty) (s : ℝ) (x : X) :
    tiltedPMF p q hsupp s x =
      @ite ℝ≥0∞ (x ∈ commonSupport p q) (Classical.propDecidable _)
        (ENNReal.ofReal ((p x).toReal ^ (1 - s) * (q x).toReal ^ s / chernoffCoeff p q s))
        0 := by
  rfl

/-- Pointwise evaluation of `tiltedPMF` on `commonSupport p q`. -/
theorem tiltedPMF_apply_of_mem (p q : PMF X) (hsupp : (commonSupport p q).Nonempty) (s : ℝ)
    {x : X} (hx : x ∈ commonSupport p q) :
    tiltedPMF p q hsupp s x =
      ENNReal.ofReal ((p x).toReal ^ (1 - s) * (q x).toReal ^ s / chernoffCoeff p q s) := by
  rw [tiltedPMF_apply, ite_eq_left hx]

/-- Pointwise vanishing of `tiltedPMF` outside `commonSupport p q`. -/
theorem tiltedPMF_apply_of_notMem (p q : PMF X) (hsupp : (commonSupport p q).Nonempty) (s : ℝ)
    {x : X} (hx : x ∉ commonSupport p q) :
    tiltedPMF p q hsupp s x = 0 := by
  rw [tiltedPMF_apply, ite_eq_right hx]

/-- Real-valued pointwise mass of `tiltedPMF p q hsupp s` at `x`. -/
theorem toReal_tiltedPMF_apply (p q : PMF X) (hsupp : (commonSupport p q).Nonempty) (s : ℝ)
    (x : X) :
    (tiltedPMF p q hsupp s x).toReal =
      @ite ℝ (x ∈ commonSupport p q) (Classical.propDecidable _)
        ((p x).toReal ^ (1 - s) * (q x).toReal ^ s / chernoffCoeff p q s) 0 := by
  by_cases hx : x ∈ commonSupport p q
  · rw [tiltedPMF_apply_of_mem p q hsupp s hx, ite_eq_left hx]
    have hpos : 0 < chernoffCoeff p q s := (chernoffCoeff_pos_iff p q s).mpr hsupp
    exact ENNReal.toReal_ofReal (div_nonneg
      (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)) hpos.le)
  · rw [tiltedPMF_apply_of_notMem p q hsupp s hx, ENNReal.toReal_zero, ite_eq_right hx]

/-- Real-valued pointwise mass of `tiltedPMF` on `commonSupport p q`. -/
theorem toReal_tiltedPMF_apply_of_mem (p q : PMF X) (hsupp : (commonSupport p q).Nonempty) (s : ℝ)
    {x : X} (hx : x ∈ commonSupport p q) :
    (tiltedPMF p q hsupp s x).toReal =
      (p x).toReal ^ (1 - s) * (q x).toReal ^ s / chernoffCoeff p q s := by
  rw [toReal_tiltedPMF_apply, ite_eq_left hx]

/-- Real-valued pointwise vanishing of `tiltedPMF` outside `commonSupport p q`. -/
theorem toReal_tiltedPMF_apply_of_notMem (p q : PMF X) (hsupp : (commonSupport p q).Nonempty)
    (s : ℝ) {x : X} (hx : x ∉ commonSupport p q) :
    (tiltedPMF p q hsupp s x).toReal = 0 := by
  rw [toReal_tiltedPMF_apply, ite_eq_right hx]

/-- `tiltedPMF p q hsupp s x` is strictly positive iff `x ∈ commonSupport p q`. -/
theorem tiltedPMF_apply_pos_iff (p q : PMF X) (hsupp : (commonSupport p q).Nonempty) (s : ℝ)
    (x : X) :
    0 < (tiltedPMF p q hsupp s x).toReal ↔ x ∈ commonSupport p q := by
  by_cases hx : x ∈ commonSupport p q
  · rw [toReal_tiltedPMF_apply_of_mem p q hsupp s hx]
    refine ⟨fun _ ↦ hx, fun _ ↦ ?_⟩
    obtain ⟨hp, hq⟩ := mem_commonSupport_iff.mp hx
    have hpos := (chernoffCoeff_pos_iff p q s).mpr hsupp
    exact div_pos
      (mul_pos (Real.rpow_pos_of_pos (ENNReal.toReal_pos hp (p.apply_ne_top x)) _)
        (Real.rpow_pos_of_pos (ENNReal.toReal_pos hq (q.apply_ne_top x)) _))
      hpos
  · rw [toReal_tiltedPMF_apply_of_notMem p q hsupp s hx]
    simp [hx]

/-- The support of `tiltedPMF p q hsupp s` is `commonSupport p q`, independent of `s : ℝ`. -/
@[simp]
theorem support_tiltedPMF (p q : PMF X) (hsupp : (commonSupport p q).Nonempty) (s : ℝ) :
    (tiltedPMF p q hsupp s).support = (commonSupport p q : Set X) := by
  ext x
  rw [PMF.mem_support_iff, Finset.mem_coe, ← tiltedPMF_apply_pos_iff p q hsupp s x]
  constructor
  · intro hne
    exact ENNReal.toReal_pos hne ((tiltedPMF p q hsupp s).apply_ne_top x)
  · intro hpos h0
    simp [h0] at hpos

/-- Symmetry of the tilted distribution under `s ↦ 1 - s`. -/
theorem tiltedPMF_one_sub (p q : PMF X) (hsupp : (commonSupport p q).Nonempty) (s : ℝ) :
    tiltedPMF p q hsupp (1 - s) =
      tiltedPMF q p (commonSupport_comm p q ▸ hsupp) s := by
  ext x
  by_cases hx : x ∈ commonSupport p q
  · have hx' : x ∈ commonSupport q p := commonSupport_comm p q ▸ hx
    rw [tiltedPMF_apply_of_mem p q hsupp (1 - s) hx,
      tiltedPMF_apply_of_mem q p _ s hx', sub_sub_cancel, chernoffCoeff_one_sub, mul_comm]
  · have hx' : x ∉ commonSupport q p := commonSupport_comm p q ▸ hx
    rw [tiltedPMF_apply_of_notMem p q hsupp (1 - s) hx,
      tiltedPMF_apply_of_notMem q p _ s hx']

/-- On identical distributions, `tiltedPMF p p _ s = p`. -/
@[simp]
theorem tiltedPMF_self (p : PMF X) (hsupp : (commonSupport p p).Nonempty) (s : ℝ) :
    tiltedPMF p p hsupp s = p := by
  ext x
  by_cases hx : x ∈ commonSupport p p
  · have hp : 0 < (p x).toReal :=
      ENNReal.toReal_pos (mem_commonSupport_iff.mp hx).1 (p.apply_ne_top x)
    rw [tiltedPMF_apply_of_mem p p hsupp s hx, chernoffCoeff_self, div_one, ← Real.rpow_add hp]
    ring_nf
    rw [Real.rpow_one, ENNReal.ofReal_toReal (p.apply_ne_top x)]
  · rw [tiltedPMF_apply_of_notMem p p hsupp s hx]
    simp only [mem_commonSupport_iff, not_and_or, not_not] at hx
    rcases hx with hpx | hpx <;> exact hpx.symm

end TiltedDistribution

section DerivativesAndConcavity

variable {X : Type*} [Fintype X]

private lemma term_eq_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    a ^ (1 - s) * b ^ s = Real.exp ((1 - s) * Real.log a + s * Real.log b) := by
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_add]
  congr 1; ring

private lemma hasDerivAt_term {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a ^ (1 - t) * b ^ t)
      (-(a ^ (1 - s) * b ^ s * Real.log (a / b))) s := by
  have hfn : (fun t : ℝ ↦ a ^ (1 - t) * b ^ t) =
      fun t : ℝ ↦ Real.exp ((1 - t) * Real.log a + t * Real.log b) :=
    funext fun t ↦ term_eq_exp ha hb t
  rw [hfn]
  have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log a + t * Real.log b)
      (-Real.log (a / b)) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log a) (-Real.log a) s := by
      simpa using ((hasDerivAt_const s 1).sub (hasDerivAt_id s)).mul_const (Real.log a)
    have h2 : HasDerivAt (fun t : ℝ ↦ t * Real.log b) (Real.log b) s := by
      simpa using (hasDerivAt_id s).mul_const (Real.log b)
    convert h1.add h2 using 1
    rw [Real.log_div ha.ne' hb.ne']
    ring
  convert hlin.exp using 1
  rw [← term_eq_exp ha hb s]
  ring

private lemma hasDerivAt_term_mul {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a ^ (1 - t) * b ^ t * c)
      (-(a ^ (1 - s) * b ^ s * Real.log (a / b)) * c) s :=
  (hasDerivAt_term ha hb s).mul_const c

/-- First derivative of $s \mapsto d_{\mathrm{C}}(p \Vert q, s)$:
$d_{\mathrm{C}}'(p \Vert q, s) =
C_s(p \Vert q)^{-1} \sum_{x \in \mathrm{supp}(p) \cap \mathrm{supp}(q)}
p(x)^{1-s} q(x)^s \log\frac{p(x)}{q(x)}$. -/
def chernoffDivDeriv (p q : PMF X) (s : ℝ) : ℝ :=
  (chernoffCoeff p q s)⁻¹ *
    ∑ x ∈ commonSupport p q,
      (p x).toReal ^ (1 - s) * (q x).toReal ^ s * Real.log ((p x).toReal / (q x).toReal)

/-- Definitional unfolding of `chernoffDivDeriv`. -/
lemma chernoffDivDeriv_def (p q : PMF X) (s : ℝ) :
    chernoffDivDeriv p q s = (chernoffCoeff p q s)⁻¹ *
      ∑ x ∈ commonSupport p q,
        (p x).toReal ^ (1 - s) * (q x).toReal ^ s * Real.log ((p x).toReal / (q x).toReal) := by
  rfl

/-- Expectation formula for `chernoffDivDeriv`:
$d_{\mathrm{C}}'(p \Vert q, s) = \mathbb{E}_{x \sim \pi_s}[\log(p(x) / q(x))]$. -/
theorem chernoffDivDeriv_eq_sum_tiltedPMF (p q : PMF X) (hsupp : (commonSupport p q).Nonempty)
    (s : ℝ) :
    chernoffDivDeriv p q s =
      ∑ x ∈ commonSupport p q,
        (tiltedPMF p q hsupp s x).toReal * Real.log ((p x).toReal / (q x).toReal) := by
  rw [chernoffDivDeriv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [toReal_tiltedPMF_apply_of_mem p q hsupp s hx, div_eq_inv_mul]
  ring

/-- Skew-derivative symmetry `chernoffDivDeriv q p s = -chernoffDivDeriv p q (1 - s)`. -/
theorem chernoffDivDeriv_one_sub (p q : PMF X) (s : ℝ) :
    chernoffDivDeriv q p s = -chernoffDivDeriv p q (1 - s) := by
  rw [chernoffDivDeriv_def, chernoffDivDeriv_def, commonSupport_comm, chernoffCoeff_one_sub,
    ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sub_sub_cancel, mul_comm ((p x).toReal ^ s)]
  by_cases hp : (p x).toReal = 0
  · simp [hp]
  · by_cases hq : (q x).toReal = 0
    · simp [hq]
    · rw [← inv_div ((p x).toReal), Real.log_inv]
      ring

/-- Second derivative of $s \mapsto d_{\mathrm{C}}(p \Vert q, s)$:
$d_{\mathrm{C}}''(p \Vert q, s) = -\sum_{x \in S} \pi_s(x)
(\log(p(x)/q(x)) - d_{\mathrm{C}}'(p \Vert q, s))^2$ when `S = commonSupport p q` is nonempty,
and `0` otherwise. -/
def chernoffDivSecondDeriv (p q : PMF X) (s : ℝ) : ℝ :=
  if hsupp : (commonSupport p q).Nonempty then
    -∑ x ∈ commonSupport p q,
      (tiltedPMF p q hsupp s x).toReal *
        (Real.log ((p x).toReal / (q x).toReal) - chernoffDivDeriv p q s) ^ 2
  else 0

/-- Definitional unfolding of `chernoffDivSecondDeriv`. -/
lemma chernoffDivSecondDeriv_def (p q : PMF X) (s : ℝ) :
    chernoffDivSecondDeriv p q s =
      if hsupp : (commonSupport p q).Nonempty then
        -∑ x ∈ commonSupport p q,
          (tiltedPMF p q hsupp s x).toReal *
            (Real.log ((p x).toReal / (q x).toReal) - chernoffDivDeriv p q s) ^ 2
      else 0 := by
  rfl

/-- Exact derivative of `s ↦ chernoffCoeff p q s` on all of `ℝ`. -/
theorem hasDerivAt_chernoffCoeff (p q : PMF X) (s : ℝ) :
    HasDerivAt (chernoffCoeff p q)
      (-∑ x ∈ commonSupport p q,
        (p x).toReal ^ (1 - s) * (q x).toReal ^ s * Real.log ((p x).toReal / (q x).toReal))
      s := by
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ x ∈ commonSupport p q, (p x).toReal ^ (1 - t) * (q x).toReal ^ t)
      (∑ x ∈ commonSupport p q,
        -((p x).toReal ^ (1 - s) * (q x).toReal ^ s * Real.log ((p x).toReal / (q x).toReal)))
      s := by
    refine HasDerivAt.fun_sum fun x hx ↦ ?_
    obtain ⟨hp, hq⟩ := mem_commonSupport_iff.mp hx
    exact hasDerivAt_term (ENNReal.toReal_pos hp (p.apply_ne_top x))
      (ENNReal.toReal_pos hq (q.apply_ne_top x)) s
  have hfun : chernoffCoeff p q = fun t : ℝ ↦
      ∑ x ∈ commonSupport p q, (p x).toReal ^ (1 - t) * (q x).toReal ^ t :=
    funext (chernoffCoeff_def p q)
  rw [hfun]
  simpa [Finset.sum_neg_distrib] using hsum

/-- Exact derivative `HasDerivAt (chernoffDiv p q) (chernoffDivDeriv p q s) s` on all of `ℝ`
whenever `(commonSupport p q).Nonempty`. -/
theorem hasDerivAt_chernoffDiv {p q : PMF X} (hsupp : (commonSupport p q).Nonempty) (s : ℝ) :
    HasDerivAt (chernoffDiv p q) (chernoffDivDeriv p q s) s := by
  have hpos : chernoffCoeff p q s ≠ 0 := ((chernoffCoeff_pos_iff p q s).mpr hsupp).ne'
  have hlog : HasDerivAt (fun t ↦ Real.log (chernoffCoeff p q t))
      ((-∑ x ∈ commonSupport p q,
        (p x).toReal ^ (1 - s) * (q x).toReal ^ s * Real.log ((p x).toReal / (q x).toReal)) /
        chernoffCoeff p q s) s :=
    (hasDerivAt_chernoffCoeff p q s).log hpos
  have hfun : chernoffDiv p q = fun t : ℝ ↦ -Real.log (chernoffCoeff p q t) :=
    funext (chernoffDiv_def p q)
  rw [hfun]
  convert hlog.fun_neg using 1
  rw [chernoffDivDeriv_def, div_eq_inv_mul]
  ring

/-- `deriv (chernoffDiv p q) s = chernoffDivDeriv p q s` everywhere when supports overlap. -/
theorem deriv_chernoffDiv {p q : PMF X} (hsupp : (commonSupport p q).Nonempty) (s : ℝ) :
    deriv (chernoffDiv p q) s = chernoffDivDeriv p q s :=
  (hasDerivAt_chernoffDiv hsupp s).deriv

/-- Continuity of `chernoffCoeff p q` on `ℝ`. -/
theorem continuous_chernoffCoeff (p q : PMF X) : Continuous (chernoffCoeff p q) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_chernoffCoeff p q s).continuousAt

/-- Continuity of `chernoffDiv p q` on `ℝ` when `(commonSupport p q).Nonempty`. -/
theorem continuous_chernoffDiv {p q : PMF X} (hsupp : (commonSupport p q).Nonempty) :
    Continuous (chernoffDiv p q) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_chernoffDiv hsupp s).continuousAt

/-- Exact second derivative `HasDerivAt (chernoffDivDeriv p q) (chernoffDivSecondDeriv p q s) s`
on all of `ℝ` whenever `(commonSupport p q).Nonempty`. -/
theorem hasDerivAt_chernoffDivDeriv {p q : PMF X} (hsupp : (commonSupport p q).Nonempty) (s : ℝ) :
    HasDerivAt (chernoffDivDeriv p q) (chernoffDivSecondDeriv p q s) s := by
  let S := commonSupport p q
  let L : X → ℝ := fun x ↦ Real.log ((p x).toReal / (q x).toReal)
  let N : ℝ → ℝ := fun t ↦ ∑ x ∈ S, (p x).toReal ^ (1 - t) * (q x).toReal ^ t * L x
  let C : ℝ → ℝ := chernoffCoeff p q
  have hC : HasDerivAt C (-N s) s := hasDerivAt_chernoffCoeff p q s
  have hN : HasDerivAt N
      (-∑ x ∈ S, (p x).toReal ^ (1 - s) * (q x).toReal ^ s * (L x) ^ 2) s := by
    have hsum : HasDerivAt N
        (∑ x ∈ S, -((p x).toReal ^ (1 - s) * (q x).toReal ^ s * L x) * L x) s := by
      refine HasDerivAt.fun_sum fun x hx ↦ ?_
      obtain ⟨hp, hq⟩ := mem_commonSupport_iff.mp hx
      exact hasDerivAt_term_mul (ENNReal.toReal_pos hp (p.apply_ne_top x))
        (ENNReal.toReal_pos hq (q.apply_ne_top x)) s
    convert hsum using 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hC_ne : C s ≠ 0 := ((chernoffCoeff_pos_iff p q s).mpr hsupp).ne'
  have hdiv : HasDerivAt (fun t ↦ N t / C t)
      (((-∑ x ∈ S, (p x).toReal ^ (1 - s) * (q x).toReal ^ s * (L x) ^ 2) * C s -
        N s * (-N s)) / (C s) ^ 2) s :=
    hN.fun_div hC hC_ne
  have hfun : (fun t ↦ N t / C t) = chernoffDivDeriv p q :=
    funext fun t ↦ by rw [chernoffDivDeriv_def, div_eq_inv_mul, mul_comm]
  rw [hfun] at hdiv
  convert hdiv using 1
  rw [chernoffDivSecondDeriv_def, dite_eq_left hsupp]
  have hsum_pi : ∑ x ∈ S, (tiltedPMF p q hsupp s x).toReal = 1 := by
    have h1 := (tiltedPMF p q hsupp s).sum_toReal_eq_one
    rw [← h1]
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ ?_
    exact toReal_tiltedPMF_apply_of_notMem p q hsupp s hx
  have hmean : chernoffDivDeriv p q s = N s / C s := by
    rw [chernoffDivDeriv_def, div_eq_inv_mul, mul_comm]
  have hvar_exp : ∑ x ∈ S, (tiltedPMF p q hsupp s x).toReal * (L x - N s / C s) ^ 2 =
      (∑ x ∈ S, (p x).toReal ^ (1 - s) * (q x).toReal ^ s * (L x) ^ 2) / C s -
        (N s / C s) ^ 2 := by
    have hsq : ∀ x ∈ S,
        (tiltedPMF p q hsupp s x).toReal * (L x - N s / C s) ^ 2 =
          (tiltedPMF p q hsupp s x).toReal * (L x) ^ 2 -
          2 * (N s / C s) * ((tiltedPMF p q hsupp s x).toReal * L x) +
          (N s / C s) ^ 2 * (tiltedPMF p q hsupp s x).toReal := fun x _ ↦ by ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum_pi, mul_one]
    have h1 : ∑ x ∈ S, (tiltedPMF p q hsupp s x).toReal * L x = N s / C s := by
      rw [← hmean, chernoffDivDeriv_eq_sum_tiltedPMF p q hsupp s]
    have h2 : ∑ x ∈ S, (tiltedPMF p q hsupp s x).toReal * (L x) ^ 2 =
        (∑ x ∈ S, (p x).toReal ^ (1 - s) * (q x).toReal ^ s * (L x) ^ 2) / C s := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [toReal_tiltedPMF_apply_of_mem p q hsupp s hx]
      ring
    rw [h1, h2]
    ring
  rw [hmean, hvar_exp]
  field_simp [hC_ne]
  ring

/-- `deriv (chernoffDivDeriv p q) s = chernoffDivSecondDeriv p q s` everywhere when supports
overlap. -/
theorem deriv_chernoffDivDeriv {p q : PMF X} (hsupp : (commonSupport p q).Nonempty) (s : ℝ) :
    deriv (chernoffDivDeriv p q) s = chernoffDivSecondDeriv p q s :=
  (hasDerivAt_chernoffDivDeriv hsupp s).deriv

private lemma pmf_integral_eq_sum [MeasurableSpace X]
    [MeasurableSingletonClass X] (π : PMF X) (f : X → ℝ) :
    (∫ x, f x ∂π.toMeasure) = ∑ x : X, (π x).toReal * f x := by
  rw [MeasureTheory.integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, π.toMeasure_apply_singleton x (measurableSet_singleton x), smul_eq_mul]

/-- Identification of `chernoffDivSecondDeriv p q s` with the negative variance of the
log-likelihood ratio under the tilted distribution `tiltedPMF p q hsupp s`. -/
theorem chernoffDivSecondDeriv_eq_neg_variance [MeasurableSpace X] [MeasurableSingletonClass X]
    {p q : PMF X} (hsupp : (commonSupport p q).Nonempty) (s : ℝ) :
    chernoffDivSecondDeriv p q s =
      -ProbabilityTheory.variance (fun x ↦ Real.log ((p x).toReal / (q x).toReal))
        (tiltedPMF p q hsupp s).toMeasure := by
  let π := tiltedPMF p q hsupp s
  let f : X → ℝ := fun x ↦ Real.log ((p x).toReal / (q x).toReal)
  have hExp : (∫ x, f x ∂π.toMeasure) = chernoffDivDeriv p q s := by
    rw [pmf_integral_eq_sum, chernoffDivDeriv_eq_sum_tiltedPMF p q hsupp s]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    rw [toReal_tiltedPMF_apply_of_notMem p q hsupp s hx, zero_mul]
  rw [chernoffDivSecondDeriv_def, dite_eq_left hsupp,
    ProbabilityTheory.variance_eq_integral (AEMeasurable.of_discrete),
    hExp, pmf_integral_eq_sum]
  congr 1
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
  rw [toReal_tiltedPMF_apply_of_notMem p q hsupp s hx, zero_mul]

/-- Nonpositivity of `chernoffDivSecondDeriv p q s` for all `s : ℝ`. -/
theorem chernoffDivSecondDeriv_nonpos (p q : PMF X) (s : ℝ) :
    chernoffDivSecondDeriv p q s ≤ 0 := by
  rw [chernoffDivSecondDeriv_def]
  split_ifs with hsupp
  · rw [neg_nonpos]
    refine Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  · exact le_rfl

/-- `chernoffDivDeriv p q` is antitone on `ℝ` whenever `(commonSupport p q).Nonempty`. -/
theorem antitone_chernoffDivDeriv {p q : PMF X} (hsupp : (commonSupport p q).Nonempty) :
    Antitone (chernoffDivDeriv p q) := by
  refine antitone_of_deriv_nonpos (fun s ↦ (hasDerivAt_chernoffDivDeriv hsupp s).differentiableAt)
    fun s ↦ ?_
  rw [deriv_chernoffDivDeriv hsupp s]
  exact chernoffDivSecondDeriv_nonpos p q s

/-- Concavity of `s ↦ chernoffDiv p q s` on all of `ℝ` when `(commonSupport p q).Nonempty`. -/
theorem concaveOn_chernoffDiv {p q : PMF X} (hsupp : (commonSupport p q).Nonempty) :
    ConcaveOn ℝ Set.univ (chernoffDiv p q) := by
  refine concaveOn_of_deriv2_nonpos convex_univ (continuous_chernoffDiv hsupp).continuousOn
    (fun s _ ↦ (hasDerivAt_chernoffDiv hsupp s).differentiableAt.differentiableWithinAt)
    (fun s _ ↦ by
      have hf' : deriv (chernoffDiv p q) = chernoffDivDeriv p q := funext (deriv_chernoffDiv hsupp)
      rw [hf']
      exact (hasDerivAt_chernoffDivDeriv hsupp s).differentiableAt.differentiableWithinAt)
    fun s _ ↦ ?_
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  have hf' : deriv (chernoffDiv p q) = chernoffDivDeriv p q := funext (deriv_chernoffDiv hsupp)
  rw [hf', deriv_chernoffDivDeriv hsupp s]
  exact chernoffDivSecondDeriv_nonpos p q s

/-- Strict concavity of `s ↦ chernoffDiv p q s` on `ℝ` whenever the log-likelihood ratio
`x ↦ Real.log ((p x).toReal / (q x).toReal)` takes two distinct values on `commonSupport p q`. -/
theorem strictConcaveOn_chernoffDiv_of_exists_llr_ne {p q : PMF X}
    (hsupp : (commonSupport p q).Nonempty)
    (hne : ∃ x ∈ commonSupport p q, ∃ y ∈ commonSupport p q,
      Real.log ((p x).toReal / (q x).toReal) ≠ Real.log ((p y).toReal / (q y).toReal)) :
    StrictConcaveOn ℝ Set.univ (chernoffDiv p q) := by
  refine strictConcaveOn_of_deriv2_neg convex_univ (continuous_chernoffDiv hsupp).continuousOn
    fun s _ ↦ ?_
  have hd : deriv^[2] (chernoffDiv p q) s = chernoffDivSecondDeriv p q s := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    have hfun : deriv (chernoffDiv p q) = chernoffDivDeriv p q :=
      funext (deriv_chernoffDiv hsupp)
    rw [hfun, deriv_chernoffDivDeriv hsupp s]
  rw [hd, chernoffDivSecondDeriv_def, dite_eq_left hsupp, neg_lt_zero]
  obtain ⟨x, hx, y, hy, hxy⟩ := hne
  let μ := chernoffDivDeriv p q s
  have hpos_term : ∀ z ∈ commonSupport p q,
      0 ≤ (tiltedPMF p q hsupp s z).toReal *
        (Real.log ((p z).toReal / (q z).toReal) - μ) ^ 2 := fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  by_cases hμx : Real.log ((p x).toReal / (q x).toReal) = μ
  · have hμy : Real.log ((p y).toReal / (q y).toReal) - μ ≠ 0 := by
      rw [← hμx]; exact sub_ne_zero.mpr hxy.symm
    refine Finset.sum_pos' hpos_term ⟨y, hy, mul_pos ?_ (sq_pos_of_ne_zero hμy)⟩
    exact (tiltedPMF_apply_pos_iff p q hsupp s y).mpr hy
  · refine Finset.sum_pos' hpos_term ⟨x, hx, mul_pos ?_ (sq_pos_of_ne_zero (sub_ne_zero.mpr hμx))⟩
    exact (tiltedPMF_apply_pos_iff p q hsupp s x).mpr hx

/-- When the log-likelihood ratio `Real.log ((p x).toReal / (q x).toReal)` is constant on
`commonSupport p q`, `chernoffDiv p q` is affine on `ℝ`:
`chernoffDiv p q s = chernoffDiv p q 0 + s * (chernoffDiv p q 1 - chernoffDiv p q 0)`. -/
theorem chernoffDiv_affine_of_llr_const {p q : PMF X} (hsupp : (commonSupport p q).Nonempty)
    (hconst : ∀ x ∈ commonSupport p q, ∀ y ∈ commonSupport p q,
      Real.log ((p x).toReal / (q x).toReal) = Real.log ((p y).toReal / (q y).toReal)) :
    ∀ s : ℝ, chernoffDiv p q s =
      chernoffDiv p q 0 + s * (chernoffDiv p q 1 - chernoffDiv p q 0) := by
  obtain ⟨x₀, hx₀⟩ := hsupp
  set c : ℝ := Real.log ((p x₀).toReal / (q x₀).toReal)
  have hderiv_const : ∀ t : ℝ, chernoffDivDeriv p q t = c := fun t ↦ by
    rw [chernoffDivDeriv_eq_sum_tiltedPMF p q ⟨x₀, hx₀⟩ t]
    have hterm : ∀ x ∈ commonSupport p q,
        (tiltedPMF p q ⟨x₀, hx₀⟩ t x).toReal * Real.log ((p x).toReal / (q x).toReal) =
          (tiltedPMF p q ⟨x₀, hx₀⟩ t x).toReal * c := fun x hx ↦ by
      rw [hconst x hx x₀ hx₀]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsum1 : ∑ x ∈ commonSupport p q, (tiltedPMF p q ⟨x₀, hx₀⟩ t x).toReal = 1 := by
      rw [← (tiltedPMF p q ⟨x₀, hx₀⟩ t).sum_toReal_eq_one]
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      exact toReal_tiltedPMF_apply_of_notMem p q ⟨x₀, hx₀⟩ t hx
    rw [hsum1, one_mul]
  have hlin : ∀ s : ℝ, chernoffDiv p q s = chernoffDiv p q 0 + s * c := fun s ↦ by
    have hconst_fn := is_const_of_deriv_eq_zero
      (fun t ↦ (hasDerivAt_chernoffDiv ⟨x₀, hx₀⟩ t).differentiableAt.fun_sub
        ((hasDerivAt_id' t).mul_const c).differentiableAt)
      (fun t ↦ by
        have hd1 := hasDerivAt_chernoffDiv ⟨x₀, hx₀⟩ t
        have hd2 := (hasDerivAt_id' t).mul_const c
        simpa [hderiv_const t] using (hd1.fun_sub hd2).deriv)
      s 0
    simp only [zero_mul, sub_zero] at hconst_fn
    linarith
  intro s
  have h1 := hlin 1
  have hs := hlin s
  have hc : c = chernoffDiv p q 1 - chernoffDiv p q 0 := by linarith
  rw [hs, hc]

/-- Uniform likelihood-ratio bound on `|chernoffDivDeriv p q s|` for all `s : ℝ`. -/
theorem abs_chernoffDivDeriv_le {p q : PMF X} (hsupp : (commonSupport p q).Nonempty)
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ x ∈ commonSupport p q, c ≤ (p x).toReal ∧ c ≤ (q x).toReal) (s : ℝ) :
    |chernoffDivDeriv p q s| ≤ Real.log (1 / c) := by
  have hc1 : c ≤ 1 := by
    obtain ⟨x₀, hx₀⟩ := hsupp
    exact (hc x₀ hx₀).1.trans (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x₀))
  have hlog_nn : 0 ≤ Real.log (1 / c) := Real.log_nonneg ((one_le_div hc0).mpr hc1)
  have hsum1 : ∑ x ∈ commonSupport p q, (tiltedPMF p q hsupp s x).toReal = 1 := by
    rw [← (tiltedPMF p q hsupp s).sum_toReal_eq_one]
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    exact toReal_tiltedPMF_apply_of_notMem p q hsupp s hx
  have hterm : ∀ x ∈ commonSupport p q,
      |Real.log ((p x).toReal / (q x).toReal)| ≤ Real.log (1 / c) := fun x hx ↦ by
    obtain ⟨hpx, hqx⟩ := hc x hx
    have hp1 : (p x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
    have hq1 : (q x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one x)
    rw [abs_le]
    constructor
    · rw [neg_le, ← Real.log_inv, inv_div]
      exact Real.log_le_log (div_pos (hc0.trans_le hqx) (hc0.trans_le hpx))
        (div_le_div₀ zero_le_one hq1 hc0 hpx)
    · exact Real.log_le_log (div_pos (hc0.trans_le hpx) (hc0.trans_le hqx))
        (div_le_div₀ zero_le_one hp1 hc0 hqx)
  rw [chernoffDivDeriv_eq_sum_tiltedPMF p q hsupp s]
  calc
    |∑ x ∈ commonSupport p q,
        (tiltedPMF p q hsupp s x).toReal * Real.log ((p x).toReal / (q x).toReal)|
      ≤ ∑ x ∈ commonSupport p q,
          |(tiltedPMF p q hsupp s x).toReal * Real.log ((p x).toReal / (q x).toReal)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ commonSupport p q,
          (tiltedPMF p q hsupp s x).toReal * |Real.log ((p x).toReal / (q x).toReal)| := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ x ∈ commonSupport p q, (tiltedPMF p q hsupp s x).toReal * Real.log (1 / c) := by
        refine Finset.sum_le_sum fun x hx ↦
          mul_le_mul_of_nonneg_left (hterm x hx) ENNReal.toReal_nonneg
    _ = Real.log (1 / c) := by rw [← Finset.sum_mul, hsum1, one_mul]

/-- Likelihood-ratio variance upper bound on `-chernoffDivSecondDeriv p q s` for all `s : ℝ`. -/
theorem neg_chernoffDivSecondDeriv_le {p q : PMF X} (hsupp : (commonSupport p q).Nonempty)
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ x ∈ commonSupport p q, c ≤ (p x).toReal ∧ c ≤ (q x).toReal) (s : ℝ) :
    -chernoffDivSecondDeriv p q s ≤ (Real.log (1 / c)) ^ 2 := by
  let S := commonSupport p q
  let π := tiltedPMF p q hsupp s
  let L : X → ℝ := fun x ↦ Real.log ((p x).toReal / (q x).toReal)
  let μ : ℝ := chernoffDivDeriv p q s
  have hsum1 : ∑ x ∈ S, (π x).toReal = 1 := by
    rw [← π.sum_toReal_eq_one]
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    exact toReal_tiltedPMF_apply_of_notMem p q hsupp s hx
  have hmean : ∑ x ∈ S, (π x).toReal * L x = μ :=
    (chernoffDivDeriv_eq_sum_tiltedPMF p q hsupp s).symm
  have hexpand : ∑ x ∈ S, (π x).toReal * (L x - μ) ^ 2 =
      ∑ x ∈ S, (π x).toReal * (L x) ^ 2 - μ ^ 2 := by
    have hterm : ∀ x ∈ S,
        (π x).toReal * (L x - μ) ^ 2 =
          (π x).toReal * (L x) ^ 2 - 2 * μ * ((π x).toReal * L x) +
            μ ^ 2 * (π x).toReal := fun x _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hmean, hsum1]
    ring
  have hL_sq : ∀ x ∈ S, (L x) ^ 2 ≤ (Real.log (1 / c)) ^ 2 := fun x hx ↦ by
    obtain ⟨hpx, hqx⟩ := hc x hx
    have hp1 : (p x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
    have hq1 : (q x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one x)
    have habs : |L x| ≤ Real.log (1 / c) := by
      rw [abs_le]
      constructor
      · rw [neg_le, ← Real.log_inv, inv_div]
        exact Real.log_le_log (div_pos (hc0.trans_le hqx) (hc0.trans_le hpx))
          (div_le_div₀ zero_le_one hq1 hc0 hpx)
      · exact Real.log_le_log (div_pos (hc0.trans_le hpx) (hc0.trans_le hqx))
          (div_le_div₀ zero_le_one hp1 hc0 hqx)
    calc
      (L x) ^ 2 = |L x| ^ 2 := (sq_abs (L x)).symm
      _ ≤ (Real.log (1 / c)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [chernoffDivSecondDeriv_def, dite_eq_left hsupp, neg_neg, hexpand]
  calc
    ∑ x ∈ S, (π x).toReal * (L x) ^ 2 - μ ^ 2
      ≤ ∑ x ∈ S, (π x).toReal * (L x) ^ 2 := sub_le_self _ (sq_nonneg _)
    _ ≤ ∑ x ∈ S, (π x).toReal * (Real.log (1 / c)) ^ 2 :=
        Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hL_sq x hx) ENNReal.toReal_nonneg
    _ = (Real.log (1 / c)) ^ 2 := by rw [← Finset.sum_mul, hsum1, one_mul]

end DerivativesAndConcavity

section ProductTensorization

/-- Common support of two product PMFs factors as `Fintype.piFinset` of coordinate common
supports. -/
theorem commonSupport_pi {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p q : ∀ i, PMF (α i)) :
    commonSupport (PMF.pi p) (PMF.pi q) = Fintype.piFinset fun i ↦ commonSupport (p i) (q i) := by
  ext f
  simp only [mem_commonSupport_iff, Fintype.mem_piFinset, PMF.pi_apply, ne_eq,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, not_exists, forall_and]

/-- Multiplicativity of `chernoffCoeff` across finite product distributions `PMF.pi`. -/
theorem chernoffCoeff_pi {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p q : ∀ i, PMF (α i)) (s : ℝ) :
    chernoffCoeff (PMF.pi p) (PMF.pi q) s = ∏ i : ι, chernoffCoeff (p i) (q i) s := by
  classical
  rw [chernoffCoeff_def, commonSupport_pi]
  have hterm : ∀ f : ∀ i, α i,
      (PMF.pi p f).toReal ^ (1 - s) * (PMF.pi q f).toReal ^ s =
        ∏ i : ι, ((p i (f i)).toReal ^ (1 - s) * (q i (f i)).toReal ^ s) := fun f ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      ← Real.finsetProd_rpow _ _ (fun _ _ ↦ ENNReal.toReal_nonneg),
      ← Real.finsetProd_rpow _ _ (fun _ _ ↦ ENNReal.toReal_nonneg),
      Finset.prod_mul_distrib]
  have hprod_sum : (∏ i : ι, chernoffCoeff (p i) (q i) s) =
      ∑ f : ∀ i, α i, ∏ i : ι,
        if f i ∈ commonSupport (p i) (q i) then
          (p i (f i)).toReal ^ (1 - s) * (q i (f i)).toReal ^ s
        else 0 := by
    have hcoord : ∀ i : ι, chernoffCoeff (p i) (q i) s =
        ∑ x : α i, if x ∈ commonSupport (p i) (q i) then
          (p i x).toReal ^ (1 - s) * (q i x).toReal ^ s
        else 0 := fun i ↦ by
      rw [chernoffCoeff_def, Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [hcoord, Fintype.prod_sum]
  rw [hprod_sum]
  have hfilter :
      (∑ f ∈ Fintype.piFinset fun i ↦ commonSupport (p i) (q i),
        (PMF.pi p f).toReal ^ (1 - s) * (PMF.pi q f).toReal ^ s) =
      ∑ f : ∀ i, α i,
        if f ∈ Fintype.piFinset fun i ↦ commonSupport (p i) (q i) then
          ∏ i : ι, ((p i (f i)).toReal ^ (1 - s) * (q i (f i)).toReal ^ s)
        else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun f _ ↦ hterm f
  rw [hfilter]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hf : f ∈ Fintype.piFinset fun i ↦ commonSupport (p i) (q i)
  · rw [ite_eq_left hf]
    rw [Fintype.mem_piFinset] at hf
    exact Finset.prod_congr rfl fun i _ ↦ (ite_eq_left (hf i)).symm
  · rw [ite_eq_right hf]
    rw [Fintype.mem_piFinset, not_forall] at hf
    obtain ⟨i₀, hi₀⟩ := hf
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

/-- Additivity (tensorization) of `chernoffDiv` across finite product distributions `PMF.pi`
when all coordinate common supports are nonempty. -/
theorem chernoffDiv_pi {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p q : ∀ i, PMF (α i))
    (hsupp : ∀ i, (commonSupport (p i) (q i)).Nonempty) (s : ℝ) :
    chernoffDiv (PMF.pi p) (PMF.pi q) s = ∑ i : ι, chernoffDiv (p i) (q i) s := by
  rw [chernoffDiv_def, chernoffCoeff_pi,
    Real.log_prod fun i _ ↦ ((chernoffCoeff_pos_iff (p i) (q i) s).mpr (hsupp i)).ne',
    ← Finset.sum_neg_distrib]
  rfl

/-- Unconditional additivity of extended `echernoffDiv` across finite product distributions
`PMF.pi`. -/
theorem echernoffDiv_pi {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p q : ∀ i, PMF (α i)) (s : ℝ) :
    echernoffDiv (PMF.pi p) (PMF.pi q) s = ∑ i : ι, echernoffDiv (p i) (q i) s := by
  classical
  by_cases h : ∀ i, (commonSupport (p i) (q i)).Nonempty
  · have hpi : (commonSupport (PMF.pi p) (PMF.pi q)).Nonempty := by
      rw [commonSupport_pi]
      exact ⟨fun i ↦ (h i).choose, Fintype.mem_piFinset.mpr fun i ↦ (h i).choose_spec⟩
    rw [echernoffDiv_of_nonempty hpi, chernoffDiv_pi p q h s]
    simp_rw [echernoffDiv_of_nonempty (h _)]
    push_cast
    rfl
  · push Not at h
    obtain ⟨i₀, hi₀_empty⟩ := h
    have hpi_empty : commonSupport (PMF.pi p) (PMF.pi q) = ∅ := by
      rw [commonSupport_pi, Finset.eq_empty_iff_forall_notMem]
      intro f hf
      rw [Fintype.mem_piFinset] at hf
      have hmem := hf i₀
      rw [hi₀_empty] at hmem
      exact Finset.notMem_empty _ hmem
    rw [echernoffDiv_of_empty hpi_empty]
    symm
    exact WithTop.sum_eq_top.mpr ⟨i₀, Finset.mem_univ i₀, echernoffDiv_of_empty hi₀_empty s⟩

/-- Additivity of `chernoffDivDeriv` across finite product distributions `PMF.pi`. -/
theorem chernoffDivDeriv_pi {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p q : ∀ i, PMF (α i))
    (hsupp : ∀ i, (commonSupport (p i) (q i)).Nonempty) (s : ℝ) :
    chernoffDivDeriv (PMF.pi p) (PMF.pi q) s = ∑ i : ι, chernoffDivDeriv (p i) (q i) s := by
  have hpi : (commonSupport (PMF.pi p) (PMF.pi q)).Nonempty := by
    rw [commonSupport_pi]
    exact ⟨fun i ↦ (hsupp i).choose, Fintype.mem_piFinset.mpr fun i ↦ (hsupp i).choose_spec⟩
  rw [← deriv_chernoffDiv hpi s]
  have hfn : chernoffDiv (PMF.pi p) (PMF.pi q) = fun t ↦ ∑ i : ι, chernoffDiv (p i) (q i) t :=
    funext fun t ↦ chernoffDiv_pi p q hsupp t
  rw [hfn]
  have hsum : HasDerivAt (fun t ↦ ∑ i : ι, chernoffDiv (p i) (q i) t)
      (∑ i : ι, chernoffDivDeriv (p i) (q i) s) s :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_chernoffDiv (hsupp i) s
  exact hsum.deriv

/-- Additivity of `chernoffDivSecondDeriv` across finite product distributions `PMF.pi`. -/
theorem chernoffDivSecondDeriv_pi {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p q : ∀ i, PMF (α i))
    (hsupp : ∀ i, (commonSupport (p i) (q i)).Nonempty) (s : ℝ) :
    chernoffDivSecondDeriv (PMF.pi p) (PMF.pi q) s =
      ∑ i : ι, chernoffDivSecondDeriv (p i) (q i) s := by
  have hpi : (commonSupport (PMF.pi p) (PMF.pi q)).Nonempty := by
    rw [commonSupport_pi]
    exact ⟨fun i ↦ (hsupp i).choose, Fintype.mem_piFinset.mpr fun i ↦ (hsupp i).choose_spec⟩
  rw [← deriv_chernoffDivDeriv hpi s]
  have hfn : chernoffDivDeriv (PMF.pi p) (PMF.pi q) =
      fun t ↦ ∑ i : ι, chernoffDivDeriv (p i) (q i) t :=
    funext fun t ↦ chernoffDivDeriv_pi p q hsupp t
  rw [hfn]
  have hsum : HasDerivAt (fun t ↦ ∑ i : ι, chernoffDivDeriv (p i) (q i) t)
      (∑ i : ι, chernoffDivSecondDeriv (p i) (q i) s) s :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_chernoffDivDeriv (hsupp i) s
  exact hsum.deriv

end ProductTensorization

section KLIdentitiesAndWitness

variable {X : Type*} [Fintype X]

/-- Left Kullback–Leibler divergence identity for the tilted distribution:
$D_{\mathrm{KL}}(\pi_s \Vert p) = d_{\mathrm{C}}(p \Vert q, s) - s\, d_{\mathrm{C}}'(p \Vert q, s)$
for all `s : ℝ`. -/
theorem discreteKLDiv_tiltedPMF_left (p q : PMF X) (hsupp : (commonSupport p q).Nonempty)
    (s : ℝ) :
    discreteKLDiv (fun x ↦ (tiltedPMF p q hsupp s x).toReal) (fun x ↦ (p x).toReal) =
      chernoffDiv p q s - s * chernoffDivDeriv p q s := by
  let S := commonSupport p q
  let π := tiltedPMF p q hsupp s
  have hCpos : 0 < chernoffCoeff p q s := (chernoffCoeff_pos_iff p q s).mpr hsupp
  have hsum1 : ∑ x ∈ S, (π x).toReal = 1 := by
    rw [← π.sum_toReal_eq_one]
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    exact toReal_tiltedPMF_apply_of_notMem p q hsupp s hx
  rw [discreteKLDiv_eq_sum]
  have hsub : ∑ x : X, (π x).toReal * Real.log ((π x).toReal / (p x).toReal) =
      ∑ x ∈ S, (π x).toReal * Real.log ((π x).toReal / (p x).toReal) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    rw [toReal_tiltedPMF_apply_of_notMem p q hsupp s hx, zero_mul]
  rw [hsub]
  have hterm : ∀ x ∈ S,
      (π x).toReal * Real.log ((π x).toReal / (p x).toReal) =
        (π x).toReal * chernoffDiv p q s -
          s * ((π x).toReal * Real.log ((p x).toReal / (q x).toReal)) := fun x hx ↦ by
    obtain ⟨hp0, hq0⟩ := mem_commonSupport_iff.mp hx
    have hp : 0 < (p x).toReal := ENNReal.toReal_pos hp0 (p.apply_ne_top x)
    have hq : 0 < (q x).toReal := ENNReal.toReal_pos hq0 (q.apply_ne_top x)
    rw [toReal_tiltedPMF_apply_of_mem p q hsupp s hx]
    have hratio : ((p x).toReal ^ (1 - s) * (q x).toReal ^ s / chernoffCoeff p q s) /
        (p x).toReal =
        ((p x).toReal / (q x).toReal) ^ (-s) / chernoffCoeff p q s := by
      rw [Real.div_rpow hp.le hq.le, Real.rpow_sub hp, Real.rpow_one, Real.rpow_neg hp.le,
        Real.rpow_neg hq.le]
      field_simp [hp.ne', hq.ne', (Real.rpow_pos_of_pos hp s).ne',
        (Real.rpow_pos_of_pos hq s).ne']
    rw [hratio, Real.log_div (Real.rpow_pos_of_pos (div_pos hp hq) (-s)).ne' hCpos.ne',
      Real.log_rpow (div_pos hp hq), chernoffDiv_def]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul,
    ← Finset.mul_sum, ← chernoffDivDeriv_eq_sum_tiltedPMF p q hsupp s]

/-- Right Kullback–Leibler divergence identity for the tilted distribution:
$D_{\mathrm{KL}}(\pi_s \Vert q) =
d_{\mathrm{C}}(p \Vert q, s) + (1 - s)\, d_{\mathrm{C}}'(p \Vert q, s)$
for all `s : ℝ`. -/
theorem discreteKLDiv_tiltedPMF_right (p q : PMF X) (hsupp : (commonSupport p q).Nonempty)
    (s : ℝ) :
    discreteKLDiv (fun x ↦ (tiltedPMF p q hsupp s x).toReal) (fun x ↦ (q x).toReal) =
      chernoffDiv p q s + (1 - s) * chernoffDivDeriv p q s := by
  have hcomm : (commonSupport q p).Nonempty := commonSupport_comm p q ▸ hsupp
  have h1 := discreteKLDiv_tiltedPMF_left q p hcomm (1 - s)
  have htilted : tiltedPMF q p hcomm (1 - s) = tiltedPMF p q hsupp s := by
    ext x
    by_cases hx : x ∈ commonSupport q p
    · have hx' : x ∈ commonSupport p q := commonSupport_comm q p ▸ hx
      rw [tiltedPMF_apply_of_mem q p hcomm (1 - s) hx,
        tiltedPMF_apply_of_mem p q hsupp s hx', sub_sub_cancel, chernoffCoeff_one_sub, mul_comm]
    · have hx' : x ∉ commonSupport p q := commonSupport_comm q p ▸ hx
      rw [tiltedPMF_apply_of_notMem q p hcomm (1 - s) hx,
        tiltedPMF_apply_of_notMem p q hsupp s hx']
  rw [htilted, chernoffDiv_one_sub, chernoffDivDeriv_one_sub, sub_sub_cancel] at h1
  rw [h1]
  ring

/-- Difference identity $d_{\mathrm{C}}'(p \Vert q, s) =
D_{\mathrm{KL}}(\pi_s \Vert q) - D_{\mathrm{KL}}(\pi_s \Vert p)$ for all `s : ℝ`. -/
theorem chernoffDivDeriv_eq_kl_sub (p q : PMF X) (hsupp : (commonSupport p q).Nonempty)
    (s : ℝ) :
    chernoffDivDeriv p q s =
      discreteKLDiv (fun x ↦ (tiltedPMF p q hsupp s x).toReal) (fun x ↦ (q x).toReal) -
        discreteKLDiv (fun x ↦ (tiltedPMF p q hsupp s x).toReal) (fun x ↦ (p x).toReal) := by
  rw [discreteKLDiv_tiltedPMF_left p q hsupp s, discreteKLDiv_tiltedPMF_right p q hsupp s]
  ring

private def boolBias (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : PMF Bool :=
  ⟨fun b : Bool ↦ ENNReal.ofReal (if b then a else 1 - a), by
    convert hasSum_fintype _
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add ha0 (sub_nonneg.mpr ha1)]
    norm_num⟩

private lemma boolBias_apply (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (b : Bool) :
    boolBias a ha0 ha1 b = ENNReal.ofReal (if b then a else 1 - a) := by
  rfl

private lemma toReal_boolBias_apply (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (b : Bool) :
    (boolBias a ha0 ha1 b).toReal = if b then a else 1 - a := by
  rw [boolBias_apply, ENNReal.toReal_ofReal]
  split_ifs <;> linarith

/-- Non-vacuity witness on `Bool`: there exist asymmetric binary distributions `p, q : PMF Bool`
whose Chernoff divergence is strictly concave on `ℝ` and strictly positive at `s = 1 / 2`. -/
theorem exists_bool_chernoffDiv_strictConcave :
    ∃ (p q : PMF Bool),
      (commonSupport p q).Nonempty ∧
      StrictConcaveOn ℝ Set.univ (chernoffDiv p q) ∧
      0 < chernoffDiv p q (1 / 2) := by
  let p := boolBias (1 / 4) (by norm_num) (by norm_num)
  let q := boolBias (3 / 4) (by norm_num) (by norm_num)
  have hpt : (p true).toReal = 1 / 4 := by simp [p, toReal_boolBias_apply]
  have hpf : (p false).toReal = 3 / 4 := by simp [p, toReal_boolBias_apply]; norm_num
  have hqt : (q true).toReal = 3 / 4 := by simp [q, toReal_boolBias_apply]
  have hqf : (q false).toReal = 1 / 4 := by simp [q, toReal_boolBias_apply]; norm_num
  have hsupp : (commonSupport p q).Nonempty := ⟨true, mem_commonSupport_iff.mpr <| by
    constructor <;> simp [p, q, boolBias_apply]⟩
  have hft : true ∈ commonSupport p q := mem_commonSupport_iff.mpr <| by
    constructor <;> simp [p, q, boolBias_apply]
  have hff : false ∈ commonSupport p q := mem_commonSupport_iff.mpr <| by
    constructor <;> simp [p, q, boolBias_apply] <;> norm_num
  have hne : Real.log ((p true).toReal / (q true).toReal) ≠
      Real.log ((p false).toReal / (q false).toReal) := by
    rw [hpt, hqt, hpf, hqf]
    intro heq
    have hinj := Real.log_injOn_pos (by norm_num : 0 < (1 / 4 : ℝ) / (3 / 4))
      (by norm_num : 0 < (3 / 4 : ℝ) / (1 / 4)) heq
    norm_num at hinj
  refine ⟨p, q, hsupp,
    strictConcaveOn_chernoffDiv_of_exists_llr_ne hsupp ⟨true, hft, false, hff, hne⟩, ?_⟩
  rw [chernoffDiv_def, neg_pos]
  refine Real.log_neg ((chernoffCoeff_pos_iff p q (1 / 2)).mpr hsupp) ?_
  rw [chernoffCoeff_def]
  have hsub : commonSupport p q = Finset.univ := by
    ext b; cases b <;> simp [hff, hft]
  rw [hsub, Fintype.sum_bool, hpf, hqf, hpt, hqt]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [h12]
  simp_rw [← Real.sqrt_eq_rpow]
  rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
  have h316 : (3 / 4 : ℝ) * (1 / 4) = 3 / 16 := by norm_num
  have h136 : (1 / 4 : ℝ) * (3 / 4) = 3 / 16 := by norm_num
  rw [h316, h136, Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsqrt : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end KLIdentitiesAndWitness

end InformationTheory

