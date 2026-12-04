module

public import PaperLib.Analysis.HomogeneousHardy.Atom
public import PaperLib.Analysis.MetricMeasure.MaximalFunction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Homogeneous Hardy Spaces $H^p(\mathbb{H}^n)$ and Grand Maximal Function

This module defines the grand maximal function `CRHeisenberg.grandMaximalFn`, the homogeneous
Hardy space predicate `CRHeisenberg.MemHardySpace`, and the quasi-norm `CRHeisenberg.hardyQuasiNorm`
for $0 < p \le 1$ on `CRHeisenberg n`, establishes lower semicontinuity, measurability,
$p$-subadditivity, left-translation invariance (`CRHeisenberg.distLeftTranslate`), and Carnot
dilation reduction (`CRHeisenberg.lintegral_rpow_grandMaximalFn_atom_eq_unitBall`) to unit-ball
atoms.

All results in this module are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `CRHeisenberg.hardySchwartzOrder`, `CRHeisenberg.grandMaximalFn`,
  `CRHeisenberg.measurable_grandMaximalFn`, `CRHeisenberg.grandMaximalFn_tsum_le`:
  the canonical Schwartz order, grand maximal function, lower semicontinuity, measurability, and
  countable subadditivity on `TemperedDist n`.
- `CRHeisenberg.MemHardySpace`, `CRHeisenberg.hardyQuasiNorm`,
  `CRHeisenberg.hardyQuasiNorm_smul`, `CRHeisenberg.hardyQuasiNorm_add_rpow_le`:
  Hardy space membership, quasi-norm, homogeneity, and $p$-triangle inequality.
- `CRHeisenberg.distLeftTranslate`, `CRHeisenberg.distConv_distLeftTranslate`,
  `CRHeisenberg.grandMaximalFn_distLeftTranslate`,
  `CRHeisenberg.memHardySpace_distLeftTranslate_iff`,
  `CRHeisenberg.hardyQuasiNorm_distLeftTranslate`:
  distributional left translation and exact invariance of $H^p(\mathbb{H}^n)$.
- `CRHeisenberg.distConv_toTemperedDistOfIntegrable_dilation`,
  `CRHeisenberg.lintegral_rpow_grandMaximalFn_atom_eq_unitBall`:
  Carnot scaling law reducing any $(p, q, s)$-atom to its unit-ball pullback.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise SchwartzMap

namespace CRHeisenberg

/-! ### 1. Grand Maximal Function, Hardy Spaces $H^p(\mathbb{H}^n)$, and $p$-Subadditivity -/

section HardyDefs

/-- Canonical Schwartz order `N = 2 * ⌊Q (1/p - 1)⌋₊ + 2 * Q + 4` used in the grand maximal
function defining `CRHeisenberg.MemHardySpace n p`. -/
def hardySchwartzOrder (n : ℕ) (p : ℝ) : ℕ :=
  2 * Int.toNat ⌊(homogDim n : ℝ) * (1 / p - 1)⌋ + 2 * homogDim n + 4

/-- Definitional unfolding of `CRHeisenberg.hardySchwartzOrder`. -/
theorem hardySchwartzOrder_def (n : ℕ) (p : ℝ) :
    hardySchwartzOrder n p =
      2 * Int.toNat ⌊(homogDim n : ℝ) * (1 / p - 1)⌋ + 2 * homogDim n + 4 := by
  unfold hardySchwartzOrder; rfl

/-- The grand maximal function
$\mathcal{M}_N f(x) = \sup \{ |(f * \varphi_r)(x)| : \|\varphi\|_{\mathcal{S}, N} \le 1,\, r > 0 \}$
of a tempered distribution `f : TemperedDist n` on `CRHeisenberg n`. -/
def grandMaximalFn (n N : ℕ) (f : TemperedDist n) (x : CRHeisenberg n) : ℝ≥0∞ :=
  ⨆ (φ : {φ : SchwartzSpace n // heisenbergSchwartzNorm n N φ ≤ 1}) (r : {r : ℝ // 0 < r}),
    ‖distConv f φ.1 r.2 x‖ₑ

/-- Definitional unfolding of `CRHeisenberg.grandMaximalFn`. -/
theorem grandMaximalFn_def (n N : ℕ) (f : TemperedDist n) (x : CRHeisenberg n) :
    grandMaximalFn n N f x =
      ⨆ (φ : {φ : SchwartzSpace n // heisenbergSchwartzNorm n N φ ≤ 1}) (r : {r : ℝ // 0 < r}),
        ‖distConv f φ.1 r.2 x‖ₑ := by
  unfold grandMaximalFn; rfl

/-- Evaluation upper bound `‖distConv f φ hr x‖ₑ ≤ grandMaximalFn n N f x` for normalized
test functions `heisenbergSchwartzNorm n N φ ≤ 1`. -/
theorem enorm_distConv_le_grandMaximalFn {n N : ℕ} (f : TemperedDist n) {φ : SchwartzSpace n}
    (hφ : heisenbergSchwartzNorm n N φ ≤ 1) {r : ℝ} (hr : 0 < r) (x : CRHeisenberg n) :
    ‖distConv f φ hr x‖ₑ ≤ grandMaximalFn n N f x :=
  le_iSup₂ (f := fun (ψ : {ψ : SchwartzSpace n // heisenbergSchwartzNorm n N ψ ≤ 1})
    (s : {s : ℝ // 0 < s}) ↦ ‖distConv f ψ.1 s.2 x‖ₑ) ⟨φ, hφ⟩ ⟨r, hr⟩

/-- Lower semicontinuity of `CRHeisenberg.grandMaximalFn n N f`. -/
theorem lowerSemicontinuous_grandMaximalFn (n N : ℕ) (f : TemperedDist n) :
    LowerSemicontinuous (grandMaximalFn n N f) := by
  refine lowerSemicontinuous_iSup fun φ ↦ lowerSemicontinuous_iSup fun r ↦ ?_
  exact (continuous_eNorm.comp (continuous_distConv f φ.1 r.2)).lowerSemicontinuous

/-- Borel measurability of `CRHeisenberg.grandMaximalFn n N f`. -/
theorem measurable_grandMaximalFn (n N : ℕ) (f : TemperedDist n) :
    Measurable (grandMaximalFn n N f) :=
  (lowerSemicontinuous_grandMaximalFn n N f).measurable

/-- Zero-distribution identity for `CRHeisenberg.grandMaximalFn`. -/
@[simp]
theorem grandMaximalFn_zero (n N : ℕ) (x : CRHeisenberg n) :
    grandMaximalFn n N (0 : TemperedDist n) x = 0 := by
  simp [grandMaximalFn_def]

/-- Scalar homogeneity of `CRHeisenberg.grandMaximalFn`. -/
theorem grandMaximalFn_smul (n N : ℕ) (c : ℂ) (f : TemperedDist n) (x : CRHeisenberg n) :
    grandMaximalFn n N (c • f) x = ‖c‖ₑ * grandMaximalFn n N f x := by
  simp only [grandMaximalFn_def, distConv_smul, eNorm_mul, ENNReal.mul_iSup]

/-- Subadditivity of `CRHeisenberg.grandMaximalFn`. -/
theorem grandMaximalFn_add_le (n N : ℕ) (f₁ f₂ : TemperedDist n) (x : CRHeisenberg n) :
    grandMaximalFn n N (f₁ + f₂) x ≤ grandMaximalFn n N f₁ x + grandMaximalFn n N f₂ x := by
  refine iSup₂_le fun φ r ↦ ?_
  rw [distConv_add]
  exact (eNorm_add_le _ _).trans (add_le_add
    (enorm_distConv_le_grandMaximalFn f₁ φ.2 r.2 x)
    (enorm_distConv_le_grandMaximalFn f₂ φ.2 r.2 x))

private lemma enorm_le_tsum_of_hasSum {u : ℕ → ℂ} {s : ℂ} (hu : HasSum u s) :
    ‖s‖ₑ ≤ ∑' k : ℕ, ‖u k‖ₑ := by
  have hfin : ∀ F : Finset ℕ, ‖∑ k ∈ F, u k‖ₑ ≤ ∑' k : ℕ, ‖u k‖ₑ := fun F ↦
    (eNorm_sum_le F u).trans (sum_le_tsum F)
  have htend : Tendsto (fun F : Finset ℕ ↦ ‖∑ k ∈ F, u k‖ₑ) atTop (𝓝 ‖s‖ₑ) :=
    continuous_eNorm.continuousAt.tendsto.comp hu
  exact le_of_tendsto htend (Eventually.of_forall hfin)

/-- Countable subadditivity of `CRHeisenberg.grandMaximalFn` for any series `HasSum g f` in
`TemperedDist n`. -/
theorem grandMaximalFn_tsum_le {n N : ℕ} {g : ℕ → TemperedDist n} {f : TemperedDist n}
    (hg : HasSum g f) (x : CRHeisenberg n) :
    grandMaximalFn n N f x ≤ ∑' k : ℕ, grandMaximalFn n N (g k) x := by
  refine iSup₂_le fun φ r ↦ ?_
  have heval : HasSum (fun k ↦ distConv (g k) φ.1 r.2 x) (distConv f φ.1 r.2 x) := by
    have hcont := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ
      (schwartzConvKernel φ.1 r.2 x)).continuous.tendsto f
    have hcomp := hcont.comp hg
    refine hcomp.congr fun t ↦ ?_
    change (∑ k ∈ t, g k) (schwartzConvKernel φ.1 r.2 x) = _
    simp [distConv_def]
  exact (enorm_le_tsum_of_hasSum heval).trans
    (tsum_le_tsum fun k ↦ enorm_distConv_le_grandMaximalFn (g k) φ.2 r.2 x)

private lemma ennreal_finset_sum_rpow_le {ι : Type*} (S : Finset ι) (f : ι → ℝ≥0∞)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ k ∈ S, f k) ^ p ≤ ∑ k ∈ S, f k ^ p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp0]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (ENNReal.rpow_add_le_add_rpow (f a) (∑ k ∈ s, f k) hp0.le hp1).trans
        (add_le_add_right ih (f a ^ p))

/-- Countable $p$-subadditivity `(∑' k, f k) ^ p ≤ ∑' k, f k ^ p` in `ℝ≥0∞` for `0 < p ≤ 1`. -/
theorem ennreal_tsum_rpow_le {ι : Type*} (f : ι → ℝ≥0∞)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑' k : ι, f k) ^ p ≤ ∑' k : ι, f k ^ p := by
  have hsum : HasSum f (∑' k : ι, f k) := CompleteLattice.summable.hasSum
  have htend : Tendsto (fun S : Finset ι ↦ (∑ k ∈ S, f k) ^ p) atTop (𝓝 ((∑' k, f k) ^ p)) :=
    (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp hsum
  exact le_of_tendsto htend (Eventually.of_forall fun S ↦
    (ennreal_finset_sum_rpow_le S f hp0 hp1).trans (sum_le_tsum S))

/-- Homogeneous Hardy space membership predicate $f \in H^p(\mathbb{H}^n)$ ($0 < p \le 1$):
$\int_{\mathbb{H}^n} \mathcal{M}_{N(n,p)} f(x)^p\, dV(x) < \infty$. -/
def MemHardySpace (n : ℕ) (p : ℝ) (f : TemperedDist n) : Prop :=
  0 < p ∧ p ≤ 1 ∧
    ∫⁻ x : CRHeisenberg n, grandMaximalFn n (hardySchwartzOrder n p) f x ^ p
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) ≠ ∞

/-- Definitional unfolding of `CRHeisenberg.MemHardySpace`. -/
theorem memHardySpace_def (n : ℕ) (p : ℝ) (f : TemperedDist n) :
    MemHardySpace n p f = (0 < p ∧ p ≤ 1 ∧
      ∫⁻ x : CRHeisenberg n, grandMaximalFn n (hardySchwartzOrder n p) f x ^ p
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) ≠ ∞) := by
  unfold MemHardySpace; rfl

@[simp, grind =]
theorem memHardySpace_iff (n : ℕ) (p : ℝ) (f : TemperedDist n) :
    MemHardySpace n p f ↔ 0 < p ∧ p ≤ 1 ∧
      ∫⁻ x : CRHeisenberg n, grandMaximalFn n (hardySchwartzOrder n p) f x ^ p
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) ≠ ∞ :=
  Iff.rfl

theorem MemHardySpace.p_pos {n : ℕ} {p : ℝ} {f : TemperedDist n}
    (hf : MemHardySpace n p f) : 0 < p := hf.1

theorem MemHardySpace.p_le_one {n : ℕ} {p : ℝ} {f : TemperedDist n}
    (hf : MemHardySpace n p f) : p ≤ 1 := hf.2.1

theorem MemHardySpace.lintegral_ne_top {n : ℕ} {p : ℝ} {f : TemperedDist n}
    (hf : MemHardySpace n p f) :
    ∫⁻ x : CRHeisenberg n, grandMaximalFn n (hardySchwartzOrder n p) f x ^ p
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) ≠ ∞ :=
  hf.2.2

theorem MemHardySpace.lintegral_lt_top {n : ℕ} {p : ℝ} {f : TemperedDist n}
    (hf : MemHardySpace n p f) :
    ∫⁻ x : CRHeisenberg n, grandMaximalFn n (hardySchwartzOrder n p) f x ^ p
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) < ⊤ :=
  lt_top_iff_ne_top.mpr hf.lintegral_ne_top

/-- Homogeneous Hardy space quasi-norm
$\|f\|_{H^p(\mathbb{H}^n)} = \big(\int_{\mathbb{H}^n} \mathcal{M}_{N(n,p)} f(x)^p\,
dV(x)\big)^{1/p}$. -/
def hardyQuasiNorm (n : ℕ) (p : ℝ) (f : TemperedDist n) : ℝ :=
  (∫⁻ x : CRHeisenberg n, grandMaximalFn n (hardySchwartzOrder n p) f x ^ p
    ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)).toReal ^ (1 / p)

/-- Definitional unfolding of `CRHeisenberg.hardyQuasiNorm`. -/
theorem hardyQuasiNorm_def (n : ℕ) (p : ℝ) (f : TemperedDist n) :
    hardyQuasiNorm n p f =
      (∫⁻ x : CRHeisenberg n, grandMaximalFn n (hardySchwartzOrder n p) f x ^ p
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)).toReal ^ (1 / p) := by
  unfold hardyQuasiNorm; rfl

theorem hardyQuasiNorm_nonneg (n : ℕ) (p : ℝ) (f : TemperedDist n) :
    0 ≤ hardyQuasiNorm n p f :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

/-- Zero distribution belongs to `MemHardySpace n p` whenever `0 < p ≤ 1`. -/
theorem memHardySpace_zero (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    MemHardySpace n p (0 : TemperedDist n) := by
  refine ⟨hp0, hp1, ?_⟩
  simp [ENNReal.zero_rpow_of_pos hp0]

/-- Zero-distribution identity `hardyQuasiNorm n p 0 = 0` for `0 < p`. -/
@[simp]
theorem hardyQuasiNorm_zero (n : ℕ) {p : ℝ} (hp0 : 0 < p) :
    hardyQuasiNorm n p (0 : TemperedDist n) = 0 := by
  rw [hardyQuasiNorm_def]
  simp only [grandMaximalFn_zero, ENNReal.zero_rpow_of_pos hp0, lintegral_zero,
    ENNReal.toReal_zero, Real.zero_rpow (one_div_ne_zero hp0.ne')]

/-- Scalar homogeneity of `MemHardySpace`. -/
theorem memHardySpace_smul {n : ℕ} {p : ℝ} (c : ℂ) {f : TemperedDist n}
    (hf : MemHardySpace n p f) : MemHardySpace n p (c • f) := by
  refine ⟨hf.p_pos, hf.p_le_one, ?_⟩
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let N := hardySchwartzOrder n p
  have hfn : (fun x ↦ grandMaximalFn n N (c • f) x ^ p) =
      fun x ↦ ‖c‖ₑ ^ p * grandMaximalFn n N f x ^ p := funext fun x ↦ by
    rw [grandMaximalFn_smul, ENNReal.mul_rpow_of_nonneg _ _ hf.p_pos.le]
  have hint : ∫⁻ x : CRHeisenberg n, grandMaximalFn n N (c • f) x ^ p ∂μ =
      ∫⁻ x : CRHeisenberg n, ‖c‖ₑ ^ p * grandMaximalFn n N f x ^ p ∂μ := by
    simp_rw [congrFun hfn]
  rw [show ∫⁻ x : CRHeisenberg n, grandMaximalFn n (hardySchwartzOrder n p) (c • f) x ^ p ∂μ =
      ∫⁻ x : CRHeisenberg n, ‖c‖ₑ ^ p * grandMaximalFn n N f x ^ p ∂μ from hint,
    lintegral_const_mul _ ((measurable_grandMaximalFn n N f).pow_const p)]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hf.p_pos.le eNorm_ne_top)
    hf.lintegral_ne_top

/-- Scalar homogeneity of `CRHeisenberg.hardyQuasiNorm` for `0 < p`. -/
theorem hardyQuasiNorm_smul (n : ℕ) {p : ℝ} (hp0 : 0 < p) (c : ℂ) (f : TemperedDist n) :
    hardyQuasiNorm n p (c • f) = ‖c‖ * hardyQuasiNorm n p f := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let N := hardySchwartzOrder n p
  have hfn : (fun x ↦ grandMaximalFn n N (c • f) x ^ p) =
      fun x ↦ ‖c‖ₑ ^ p * grandMaximalFn n N f x ^ p := funext fun x ↦ by
    rw [grandMaximalFn_smul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  have hint : ∫⁻ x : CRHeisenberg n, grandMaximalFn n N (c • f) x ^ p ∂μ =
      ∫⁻ x : CRHeisenberg n, ‖c‖ₑ ^ p * grandMaximalFn n N f x ^ p ∂μ := by
    simp_rw [congrFun hfn]
  rw [hardyQuasiNorm_def, hardyQuasiNorm_def,
    show ∫⁻ x : CRHeisenberg n, grandMaximalFn n (hardySchwartzOrder n p) (c • f) x ^ p ∂μ =
      ∫⁻ x : CRHeisenberg n, ‖c‖ₑ ^ p * grandMaximalFn n N f x ^ p ∂μ from hint,
    lintegral_const_mul _ ((measurable_grandMaximalFn n N f).pow_const p),
    ENNReal.toReal_mul, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg c) hp0.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg c) p),
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p) ENNReal.toReal_nonneg,
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Exact $p$-th power formula `hardyQuasiNorm n p f ^ p = ∫⁻ x, grandMaximalFn ... ^ p ∂μ`
when `MemHardySpace n p f`. -/
theorem hardyQuasiNorm_rpow_p {n : ℕ} {p : ℝ} {f : TemperedDist n}
    (hf : MemHardySpace n p f) :
    ENNReal.ofReal (hardyQuasiNorm n p f ^ p) =
      ∫⁻ x : CRHeisenberg n, grandMaximalFn n (hardySchwartzOrder n p) f x ^ p
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  rw [hardyQuasiNorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg,
    one_div_mul_cancel hf.p_pos.ne', Real.rpow_one, ENNReal.ofReal_toReal hf.lintegral_ne_top]

/-- Closure of `MemHardySpace n p` under finite sums (`0 < p ≤ 1`). -/
theorem memHardySpace_add {n : ℕ} {p : ℝ} {f₁ f₂ : TemperedDist n}
    (hf₁ : MemHardySpace n p f₁) (hf₂ : MemHardySpace n p f₂) :
    MemHardySpace n p (f₁ + f₂) := by
  refine ⟨hf₁.p_pos, hf₁.p_le_one, ?_⟩
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let N := hardySchwartzOrder n p
  have hle : ∫⁻ x, grandMaximalFn n N (f₁ + f₂) x ^ p ∂μ ≤
      (∫⁻ x, grandMaximalFn n N f₁ x ^ p ∂μ) + ∫⁻ x, grandMaximalFn n N f₂ x ^ p ∂μ := by
    rw [← lintegral_add_left ((measurable_grandMaximalFn n N f₁).pow_const p)]
    refine lintegral_mono fun x ↦ ?_
    exact (ENNReal.rpow_le_rpow (grandMaximalFn_add_le n N f₁ f₂ x) hf₁.p_pos.le).trans
      (ENNReal.rpow_add_le_add_rpow _ _ hf₁.p_pos.le hf₁.p_le_one)
  exact (hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hf₁.lintegral_lt_top, hf₂.lintegral_lt_top⟩)).ne

/-- Triangle inequality for the $p$-th power of `CRHeisenberg.hardyQuasiNorm` ($0 < p \le 1$). -/
theorem hardyQuasiNorm_add_rpow_le {n : ℕ} {p : ℝ} {f₁ f₂ : TemperedDist n}
    (hf₁ : MemHardySpace n p f₁) (hf₂ : MemHardySpace n p f₂) :
    hardyQuasiNorm n p (f₁ + f₂) ^ p ≤ hardyQuasiNorm n p f₁ ^ p + hardyQuasiNorm n p f₂ ^ p := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let N := hardySchwartzOrder n p
  have hsum := memHardySpace_add hf₁ hf₂
  have hle : ∫⁻ x, grandMaximalFn n N (f₁ + f₂) x ^ p ∂μ ≤
      (∫⁻ x, grandMaximalFn n N f₁ x ^ p ∂μ) + ∫⁻ x, grandMaximalFn n N f₂ x ^ p ∂μ := by
    rw [← lintegral_add_left ((measurable_grandMaximalFn n N f₁).pow_const p)]
    exact lintegral_mono fun x ↦
      (ENNReal.rpow_le_rpow (grandMaximalFn_add_le n N f₁ f₂ x) hf₁.p_pos.le).trans
        (ENNReal.rpow_add_le_add_rpow _ _ hf₁.p_pos.le hf₁.p_le_one)
  have hnn₁ : 0 ≤ hardyQuasiNorm n p f₁ ^ p := Real.rpow_nonneg (hardyQuasiNorm_nonneg n p f₁) p
  have hnn₂ : 0 ≤ hardyQuasiNorm n p f₂ ^ p := Real.rpow_nonneg (hardyQuasiNorm_nonneg n p f₂) p
  rw [← hardyQuasiNorm_rpow_p hsum, ← hardyQuasiNorm_rpow_p hf₁, ← hardyQuasiNorm_rpow_p hf₂,
    ← ENNReal.ofReal_add hnn₁ hnn₂] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hnn₁ hnn₂)).mp hle

end HardyDefs

/-! ### 2. Left-Translation and Anisotropic Dilation Invariance -/

section TranslationAndScaling

/-- Left translation of a tempered distribution `f : TemperedDist n` by `g : CRHeisenberg n`,
defined by duality $\langle L_g f, \varphi \rangle = \langle f, \varphi(g \cdot) \rangle$. -/
def distLeftTranslate {n : ℕ} (g : CRHeisenberg n) (f : TemperedDist n) : TemperedDist n :=
  PointwiseConvergenceCLM.precomp (𝕜₃ := ℂ) ℂ (schwartzLeftTranslate g) f

/-- Definitional evaluation of `CRHeisenberg.distLeftTranslate`. -/
@[simp]
theorem distLeftTranslate_apply {n : ℕ} (g : CRHeisenberg n) (f : TemperedDist n)
    (φ : SchwartzSpace n) :
    distLeftTranslate g f φ = f (schwartzLeftTranslate g φ) := by
  unfold distLeftTranslate
  rfl

/-- Compatibility of `CRHeisenberg.distLeftTranslate` with `toTemperedDistOfIntegrable`. -/
theorem distLeftTranslate_toTemperedDistOfIntegrable {n : ℕ} (g : CRHeisenberg n)
    (a : CRHeisenberg n → ℂ)
    (ha : Integrable a (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    distLeftTranslate g (toTemperedDistOfIntegrable a ha) =
      toTemperedDistOfIntegrable (fun x ↦ a (g⁻¹ * x)) (ha.comp_mul_left g⁻¹) := by
  ext φ
  rw [distLeftTranslate_apply, toTemperedDistOfIntegrable_apply,
    toTemperedDistOfIntegrable_apply]
  rw [← integral_mul_left_eq_self (μ := HomogeneousGroup.haarMeasure (CRHeisenberg n))
    (E := ℂ) (fun x : CRHeisenberg n ↦ a (g⁻¹ * x) * schwartzEval φ x) g]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [inv_mul_cancel_left]

/-- Left-translation equivariance of distributional convolution `distConv`. -/
@[simp]
theorem distConv_distLeftTranslate {n : ℕ} (g : CRHeisenberg n) (f : TemperedDist n)
    (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r) (x : CRHeisenberg n) :
    distConv (distLeftTranslate g f) φ hr x = distConv f φ hr (g⁻¹ * x) := by
  rw [distConv_def, distLeftTranslate_apply, distConv_def]
  congr 1
  have h := schwartzLeftTranslate_schwartzConvKernel φ hr g (g⁻¹ * x)
  rwa [mul_inv_cancel_left] at h

/-- Left-translation equivariance of `CRHeisenberg.grandMaximalFn`. -/
theorem grandMaximalFn_distLeftTranslate {n N : ℕ} (g : CRHeisenberg n) (f : TemperedDist n)
    (x : CRHeisenberg n) :
    grandMaximalFn n N (distLeftTranslate g f) x = grandMaximalFn n N f (g⁻¹ * x) := by
  simp only [grandMaximalFn_def, distConv_distLeftTranslate]

/-- Left-translation invariance of `CRHeisenberg.MemHardySpace`. -/
theorem memHardySpace_distLeftTranslate_iff {n : ℕ} (p : ℝ) (g : CRHeisenberg n)
    (f : TemperedDist n) :
    MemHardySpace n p (distLeftTranslate g f) ↔ MemHardySpace n p f := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let N := hardySchwartzOrder n p
  have heq : ∫⁻ x : CRHeisenberg n, grandMaximalFn n N (distLeftTranslate g f) x ^ p ∂μ =
      ∫⁻ x : CRHeisenberg n, grandMaximalFn n N f x ^ p ∂μ := by
    simp_rw [grandMaximalFn_distLeftTranslate]
    exact lintegral_mul_left_eq_self (fun x ↦ grandMaximalFn n N f x ^ p) g⁻¹
  rw [memHardySpace_iff, memHardySpace_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
    change (∫⁻ x : CRHeisenberg n, grandMaximalFn n N (distLeftTranslate g f) x ^ p ∂μ ≠ ∞) ↔ _
    rw [heq]

/-- Left-translation invariance of `CRHeisenberg.hardyQuasiNorm`. -/
theorem hardyQuasiNorm_distLeftTranslate {n : ℕ} (p : ℝ) (g : CRHeisenberg n)
    (f : TemperedDist n) :
    hardyQuasiNorm n p (distLeftTranslate g f) = hardyQuasiNorm n p f := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let N := hardySchwartzOrder n p
  rw [hardyQuasiNorm_def, hardyQuasiNorm_def]
  have heq : ∫⁻ x : CRHeisenberg n, grandMaximalFn n N (distLeftTranslate g f) x ^ p ∂μ =
      ∫⁻ x : CRHeisenberg n, grandMaximalFn n N f x ^ p ∂μ := by
    simp_rw [grandMaximalFn_distLeftTranslate]
    exact lintegral_mul_left_eq_self (fun x ↦ grandMaximalFn n N f x ^ p) g⁻¹
  change (∫⁻ x : CRHeisenberg n, grandMaximalFn n N (distLeftTranslate g f) x ^ p ∂μ).toReal ^
    (1 / p) = _
  rw [heq]

/-- Haar integrability is preserved by positive Carnot dilation on `CRHeisenberg n`. -/
theorem integrable_comp_dilation {n : ℕ} {r : ℝ} (hr : 0 < r) {b : CRHeisenberg n → ℂ}
    (hb : Integrable b (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    Integrable (fun y ↦ b (dilation r y)) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let e : CRHeisenberg n ≃ᵐ CRHeisenberg n :=
    (HomogeneousGroup.dilationHomeomorph r hr).toMeasurableEquiv
  have he_eq : ∀ y : CRHeisenberg n, e y = dilation r y :=
    fun y ↦ homogeneousGroup_dilation_eq hr.le y
  have hmap : Measure.map e μ = ENNReal.ofReal (r ^ (-(homogDim n : ℝ))) • μ := by
    have hfun : (e : CRHeisenberg n → CRHeisenberg n) = HomogeneousGroup.dilation r := rfl
    rw [hfun, HomogeneousGroup.map_dilation_haarMeasure (G := CRHeisenberg n) hr, homDim_eq]
  have hqmp : QuasiMeasurePreserving e μ μ :=
    ⟨e.measurable.aemeasurable, hmap ▸ Measure.smul_absolutelyContinuous⟩
  have hmeas : AEStronglyMeasurable (fun y ↦ b (dilation r y)) μ := by
    have hcomp : (fun y ↦ b (dilation r y)) = b ∘ e := funext fun y ↦ by simp [he_eq]
    exact hcomp ▸ hb.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hdil := HomogeneousGroup.lintegral_comp_dilation (G := CRHeisenberg n) hr (fun y ↦ ‖b y‖ₑ)
  simp_rw [homogeneousGroup_dilation_eq hr.le, homDim_eq] at hdil
  rw [hdil]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb.2

/-- Carnot dilation and left-translation scaling identity for `distConv` on integrable
functions. -/
theorem distConv_toTemperedDistOfIntegrable_dilation {n : ℕ} {p R : ℝ} (hR : 0 < R)
    (x₀ : CRHeisenberg n) {b : CRHeisenberg n → ℂ}
    (hb : Integrable b (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r) (x : CRHeisenberg n) :
    distConv (toTemperedDistOfIntegrable
        (fun y ↦ R ^ (-(homogDim n : ℝ) / p) • b (dilation R⁻¹ (x₀⁻¹ * y)))
        (((integrable_comp_dilation (inv_pos.mpr hR) hb).comp_mul_left x₀⁻¹).smul
          (R ^ (-(homogDim n : ℝ) / p)))) φ hr x =
      ((R ^ (-(homogDim n : ℝ) / p) : ℝ) : ℂ) *
        distConv (toTemperedDistOfIntegrable b hb) φ (div_pos hr hR)
          (dilation R⁻¹ (x₀⁻¹ * x)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  rw [distConv_toTemperedDistOfIntegrable, distConv_toTemperedDistOfIntegrable]
  have hcomp := HomogeneousGroup.integral_comp_dilation (G := CRHeisenberg n) hR
    (fun u : CRHeisenberg n ↦
      (R ^ (-(homogDim n : ℝ) / p) • b (dilation R⁻¹ u)) *
        (((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
          schwartzEval φ (dilation r⁻¹ (u⁻¹ * (x₀⁻¹ * x)))))
  rw [← integral_mul_left_eq_self (μ := μ) (E := ℂ)
    (fun y ↦ (R ^ (-(homogDim n : ℝ) / p) • b (dilation R⁻¹ (x₀⁻¹ * y))) *
      (((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
        schwartzEval φ (dilation r⁻¹ (y⁻¹ * x)))) x₀]
  have hleft : ∫ u : CRHeisenberg n,
      (R ^ (-(homogDim n : ℝ) / p) • b (dilation R⁻¹ (x₀⁻¹ * (x₀ * u)))) *
        (((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
          schwartzEval φ (dilation r⁻¹ ((x₀ * u)⁻¹ * x))) ∂μ =
      ∫ u : CRHeisenberg n,
        (R ^ (-(homogDim n : ℝ) / p) • b (dilation R⁻¹ u)) *
          (((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
            schwartzEval φ (dilation r⁻¹ (u⁻¹ * (x₀⁻¹ * x)))) ∂μ := by
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [inv_mul_cancel_left, mul_inv_rev, mul_assoc]
  rw [hleft]
  have hcomp' : ∫ u : CRHeisenberg n,
      (R ^ (-(homogDim n : ℝ) / p) • b (dilation R⁻¹ u)) *
        (((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
          schwartzEval φ (dilation r⁻¹ (u⁻¹ * (x₀⁻¹ * x)))) ∂μ =
      R ^ (homogDim n : ℝ) • ∫ u : CRHeisenberg n,
        (R ^ (-(homogDim n : ℝ) / p) • b (dilation R⁻¹ (HomogeneousGroup.dilation R u))) *
          (((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
            schwartzEval φ (dilation r⁻¹
              ((HomogeneousGroup.dilation R u)⁻¹ * (x₀⁻¹ * x)))) ∂μ := by
    rw [hcomp, homDim_eq, smul_smul, Real.rpow_neg hR.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hR _).ne', one_smul]
  rw [hcomp']
  have hrhs : ∀ u : CRHeisenberg n,
      (R ^ (-(homogDim n : ℝ) / p) • b (dilation R⁻¹ (HomogeneousGroup.dilation R u))) *
        (((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
          schwartzEval φ (dilation r⁻¹ ((HomogeneousGroup.dilation R u)⁻¹ * (x₀⁻¹ * x)))) =
      (R ^ (-(homogDim n : ℝ)) : ℝ) •
        (((R ^ (-(homogDim n : ℝ) / p) : ℝ) : ℂ) *
          (b u * ((((r / R) ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
            schwartzEval φ (dilation (r / R)⁻¹ (u⁻¹ * dilation R⁻¹ (x₀⁻¹ * x)))))) := fun u ↦ by
    rw [homogeneousGroup_dilation_eq hR.le u, dilation_dilation, inv_mul_cancel₀ hR.ne',
      dilation_one, MonoidHom.id_apply]
    have hdil : dilation r⁻¹ ((dilation R u)⁻¹ * (x₀⁻¹ * x)) =
        dilation (r / R)⁻¹ (u⁻¹ * dilation R⁻¹ (x₀⁻¹ * x)) := by
      have harg : (dilation R u)⁻¹ * (x₀⁻¹ * x) =
          dilation R (u⁻¹ * dilation R⁻¹ (x₀⁻¹ * x)) := by
        rw [map_mul, map_inv, dilation_dilation, mul_inv_cancel₀ hR.ne', dilation_one,
          MonoidHom.id_apply]
      rw [harg, dilation_dilation, div_eq_mul_inv, mul_inv, inv_inv]
    have hpow : r ^ (-(homogDim n : ℝ)) =
        R ^ (-(homogDim n : ℝ)) * (r / R) ^ (-(homogDim n : ℝ)) := by
      rw [← Real.mul_rpow hR.le (div_pos hr hR).le, mul_div_cancel₀ r hR.ne']
    rw [hdil, hpow, Complex.ofReal_mul, Complex.real_smul, Complex.real_smul]
    ring
  simp_rw [hrhs]
  rw [integral_smul, smul_smul, Real.rpow_neg hR.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hR _).ne', one_smul, integral_const_mul]

/-- Exact Carnot scaling equality between the $H^p$-integral of a $(p, q, s)$-atom `a` on
`B(x₀, R)` and its unit-ball normalization `a.toUnitBall`. -/
theorem lintegral_rpow_grandMaximalFn_atom_eq_unitBall {n N : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    {x₀ : CRHeisenberg n} {R : ℝ} {a : CRHeisenberg n → ℂ} (ha : IsAtom n p q s x₀ R a) :
    ∫⁻ x : CRHeisenberg n,
        grandMaximalFn n N (toTemperedDistOfIntegrable a ha.integrable) x ^ p
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ∫⁻ u : CRHeisenberg n,
        grandMaximalFn n N
          (toTemperedDistOfIntegrable
            (fun y ↦ R ^ ((homogDim n : ℝ) / p) • a (x₀ * dilation R y))
            ha.toUnitBall.integrable) u ^ p
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let b : CRHeisenberg n → ℂ := fun y ↦ R ^ ((homogDim n : ℝ) / p) • a (x₀ * dilation R y)
  have hb : IsAtom n p q s (1 : CRHeisenberg n) 1 b := ha.toUnitBall
  have hp0 : 0 < p := ha.admissible.p_pos
  have hR : 0 < R := ha.radius_pos
  let b_scaled : CRHeisenberg n → ℂ :=
    fun y ↦ R ^ (-(homogDim n : ℝ) / p) • b (dilation R⁻¹ (x₀⁻¹ * y))
  have ha_eq : a = b_scaled := funext fun y ↦ by
    dsimp [b_scaled, b]
    rw [dilation_dilation, mul_inv_cancel₀ hR.ne', dilation_one, MonoidHom.id_apply,
      mul_inv_cancel_left, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hR, neg_div,
      neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hb_scaled_int : Integrable b_scaled μ :=
    ((integrable_comp_dilation (inv_pos.mpr hR) hb.integrable).comp_mul_left x₀⁻¹).smul
      (R ^ (-(homogDim n : ℝ) / p))
  have hTa_eq : toTemperedDistOfIntegrable a ha.integrable =
      toTemperedDistOfIntegrable b_scaled hb_scaled_int := by
    ext φ
    rw [toTemperedDistOfIntegrable_apply, toTemperedDistOfIntegrable_apply]
    simp_rw [ha_eq]
  have hgm_eq : ∀ x : CRHeisenberg n,
      grandMaximalFn n N (toTemperedDistOfIntegrable a ha.integrable) x =
        ENNReal.ofReal (R ^ (-(homogDim n : ℝ) / p)) *
          grandMaximalFn n N (toTemperedDistOfIntegrable b hb.integrable)
            (dilation R⁻¹ (x₀⁻¹ * x)) := fun x ↦ by
    rw [hTa_eq, grandMaximalFn_def, grandMaximalFn_def]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun φ r ↦ ?_
      rw [distConv_toTemperedDistOfIntegrable_dilation hR x₀ hb.integrable φ.1 r.2 x,
        eNorm_mul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hR.le _)]
      exact mul_le_mul_right (le_iSup₂ (f := fun (ψ : {ψ : SchwartzSpace n //
        heisenbergSchwartzNorm n N ψ ≤ 1}) (s : {s : ℝ // 0 < s}) ↦
          ‖distConv (toTemperedDistOfIntegrable b hb.integrable) ψ.1 s.2
            (dilation R⁻¹ (x₀⁻¹ * x))‖ₑ) φ ⟨r.1 / R, div_pos r.2 hR⟩) _
    · rw [ENNReal.mul_iSup]
      refine iSup_le fun φ ↦ ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun s ↦ ?_
      have hsub := distConv_toTemperedDistOfIntegrable_dilation (p := p) hR x₀ hb.integrable φ.1
        (mul_pos s.2 hR) x
      have hs_eq : (s.1 * R) / R = s.1 := mul_div_cancel_right₀ s.1 hR.ne'
      have hconv_eq : distConv (toTemperedDistOfIntegrable b hb.integrable) φ.1
          (div_pos (mul_pos s.2 hR) hR) (dilation R⁻¹ (x₀⁻¹ * x)) =
          distConv (toTemperedDistOfIntegrable b hb.integrable) φ.1 s.2
            (dilation R⁻¹ (x₀⁻¹ * x)) := by
        simp_rw [distConv_toTemperedDistOfIntegrable, hs_eq]
      rw [← hconv_eq, ← Real.norm_of_nonneg (Real.rpow_nonneg hR.le (-(homogDim n : ℝ) / p)),
        ← Complex.norm_real, ofReal_norm, ← eNorm_mul, ← hsub]
      exact le_iSup₂ (f := fun (ψ : {ψ : SchwartzSpace n // heisenbergSchwartzNorm n N ψ ≤ 1})
        (r : {r : ℝ // 0 < r}) ↦ ‖distConv (toTemperedDistOfIntegrable b_scaled _) ψ.1 r.2 x‖ₑ)
        φ ⟨s.1 * R, mul_pos s.2 hR⟩
  have hpow_c : ENNReal.ofReal (R ^ (-(homogDim n : ℝ) / p)) ^ p =
      ENNReal.ofReal (R ^ (-(homogDim n : ℝ))) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR _),
      ← Real.rpow_mul hR.le, div_mul_cancel₀ _ hp0.ne']
  have hrhs_fn : ∀ x : CRHeisenberg n,
      grandMaximalFn n N (toTemperedDistOfIntegrable a ha.integrable) x ^ p =
        ENNReal.ofReal (R ^ (-(homogDim n : ℝ))) *
          grandMaximalFn n N (toTemperedDistOfIntegrable b hb.integrable)
            (dilation R⁻¹ (x₀⁻¹ * x)) ^ p := fun x ↦ by
    rw [hgm_eq x, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hpow_c]
  simp_rw [hrhs_fn]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have htr : (∫⁻ x, grandMaximalFn n N (toTemperedDistOfIntegrable b hb.integrable)
      (dilation R⁻¹ (x₀⁻¹ * x)) ^ p ∂μ) =
      ∫⁻ y, grandMaximalFn n N (toTemperedDistOfIntegrable b hb.integrable)
        (dilation R⁻¹ y) ^ p ∂μ :=
    lintegral_mul_left_eq_self (fun y ↦ grandMaximalFn n N
      (toTemperedDistOfIntegrable b hb.integrable) (dilation R⁻¹ y) ^ p) x₀⁻¹
  have hdil := HomogeneousGroup.lintegral_comp_dilation (G := CRHeisenberg n) (inv_pos.mpr hR)
    (fun u ↦ grandMaximalFn n N (toTemperedDistOfIntegrable b hb.integrable) u ^ p)
  simp_rw [homogeneousGroup_dilation_eq (inv_pos.mpr hR).le, homDim_eq] at hdil
  rw [htr, hdil, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
    Real.rpow_neg hR.le, Real.rpow_neg (inv_pos.mpr hR).le, Real.inv_rpow hR.le, inv_inv,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hR _).ne', ENNReal.ofReal_one, one_mul]

end TranslationAndScaling

end CRHeisenberg
