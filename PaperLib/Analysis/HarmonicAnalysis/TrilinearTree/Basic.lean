module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dyadic Lattices, Sparse Interval Families, Admissible Trilinear Kernels, and Rooted Subtrees

Foundational harmonic analysis infrastructure for trilinear singular integral forms on
$b$-adic interval trees: interval $L^q$ averages (`intervalLpAvg`) and the $L^q$ maximal operator
(`maximalLp`), sparse interval families (`IsSparseIntervalFamily`) and four-linear sparse forms
(`quadSparseForm`, `quadSparseFormFinset`), $b$-adic lattices (`DyadicLattice`) and the
three-lattice covering lemma (`shiftedDyadicLatticeScaled`), admissible trilinear kernels
(`IsAdmissibleTrilinearKernel`) with the elementary single-interval bound
(`enorm_admissibleTrilinearForm_le`), and finite rooted subtrees (`IsFiniteRootedSubtree`) with
the `N`-generation optimal local constant (`localTreeConst`).

## Main declarations

* `MeasureTheory.intervalLpAvg`, `MeasureTheory.intervalLpAvg_zero`,
  `MeasureTheory.intervalLpAvg_const_smul`, `MeasureTheory.intervalLpAvg_mono_exponent`,
  `MeasureTheory.intervalLpAvg_le_essSup`, `MeasureTheory.intervalLpAvg_Ico_eq_Ioo`,
  `MeasureTheory.intervalLpAvg_Icc_eq_Ioo`, `MeasureTheory.maximalLp`,
  `MeasureTheory.intervalLpAvg_le_maximalLp`.
* `MeasureTheory.IsSparseIntervalFamily`, `MeasureTheory.quadSparseForm`,
  `MeasureTheory.quadSparseFormFinset`, `MeasureTheory.quadSparseForm_coe_finset`.
* `MeasureTheory.DyadicLattice`, `MeasureTheory.standardDyadicLattice`,
  `MeasureTheory.shiftedDyadicLattice`, `MeasureTheory.shiftedDyadicLatticeScaled`,
  `MeasureTheory.DyadicLattice.intervals_trichotomy`,
  `MeasureTheory.exists_shiftedDyadicLatticeScaled_mem_margin_third`,
  `MeasureTheory.exists_shiftedDyadicLatticeScaled_cover_Icc`.
* `MeasureTheory.partialX`, `MeasureTheory.partialT`, `MeasureTheory.partialDeriv`,
  `MeasureTheory.IsAdmissibleTrilinearKernel`, `MeasureTheory.admissibleTrilinearForm`,
  `MeasureTheory.enorm_admissibleTrilinearForm_le`.
* `MeasureTheory.IsFiniteRootedSubtree`, `MeasureTheory.HasScaleSpread`,
  `MeasureTheory.HasGlobalMaximalBound`, `MeasureTheory.HasNormalizedLocalTrilinearBound`,
  `MeasureTheory.localTreeConst`, `MeasureTheory.sum_admissibleTrilinearForm_le_localTreeConst`,
  `MeasureTheory.localTreeConst_le`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Interval $L^q$ Averages and the $L^q$ Maximal Operator -/

section IntervalLpAvg

/-- The $L^q$ average of `f : ℝ → ℝ` over `I ⊆ ℝ`:
`⟨f⟩_{q, I} = (⨍⁻ x in I, ‖f x‖ₑ ^ q ∂volume) ^ (1 / q)`. -/
noncomputable def intervalLpAvg (q : ℝ) (f : ℝ → ℝ) (I : Set ℝ) : ℝ≥0∞ :=
  (⨍⁻ x in I, ‖f x‖ₑ ^ q ∂volume) ^ (1 / q)

theorem intervalLpAvg_def (q : ℝ) (f : ℝ → ℝ) (I : Set ℝ) :
    intervalLpAvg q f I = (⨍⁻ x in I, ‖f x‖ₑ ^ q ∂volume) ^ (1 / q) := rfl

@[simp] theorem intervalLpAvg_zero {q : ℝ} (hq : 0 < q) (I : Set ℝ) : intervalLpAvg q 0 I = 0 := by
  simp [intervalLpAvg, ENNReal.zero_rpow_of_pos hq, ENNReal.zero_rpow_of_pos (inv_pos.mpr hq)]

/-- Raising `intervalLpAvg q f I` to the `q`-th power recovers the `L^q` average `⨍⁻_I ‖f‖ₑ ^ q`. -/
theorem intervalLpAvg_rpow {q : ℝ} (hq : 0 < q) (f : ℝ → ℝ) (I : Set ℝ) :
    intervalLpAvg q f I ^ q = ⨍⁻ x in I, ‖f x‖ₑ ^ q ∂volume := by
  rw [intervalLpAvg, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- Multiplying `intervalLpAvg q f I ^ q` by `volume I` recovers `∫⁻_I ‖f‖ₑ ^ q` for
`0 < volume I < ∞`. -/
theorem volume_mul_intervalLpAvg_rpow {q : ℝ} (hq : 0 < q) (f : ℝ → ℝ) {I : Set ℝ}
    (hI₀ : volume I ≠ 0) (hI : volume I ≠ ⊤) :
    volume I * intervalLpAvg q f I ^ q = ∫⁻ x in I, ‖f x‖ₑ ^ q ∂volume := by
  rw [intervalLpAvg_rpow hq, setLAverage_eq, ENNReal.mul_div_cancel hI₀ hI]

/-- Positive homogeneity of `intervalLpAvg` under scalar multiplication. -/
theorem intervalLpAvg_const_smul {q : ℝ} (hq : 0 < q) (c : ℝ) (f : ℝ → ℝ) (I : Set ℝ) :
    intervalLpAvg q (c • f) I = ‖c‖ₑ * intervalLpAvg q f I := by
  have hfn : (fun x ↦ ‖(c • f) x‖ₑ ^ q) = fun x ↦ ‖c‖ₑ ^ q * ‖f x‖ₑ ^ q := by
    ext x; simp [Pi.smul_apply, smul_eq_mul, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  have hmd : ∀ a b d : ℝ≥0∞, (a * b) / d = a * (b / d) := fun _ _ _ ↦ by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  rw [intervalLpAvg, intervalLpAvg, hfn, setLAverage_eq, setLAverage_eq,
    lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le eNorm_ne_top), hmd,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq).le,
    ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- Endpoint invariance: `intervalLpAvg` agrees on `[a, b)` and `(a, b)`. -/
theorem intervalLpAvg_Ico_eq_Ioo (q : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    intervalLpAvg q f (Ico a b) = intervalLpAvg q f (Ioo a b) := by
  simp only [intervalLpAvg, setLAverage_congr Ioo_ae_eq_Ico.symm]

/-- Endpoint invariance: `intervalLpAvg` agrees on `[a, b]` and `(a, b)`. -/
theorem intervalLpAvg_Icc_eq_Ioo (q : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    intervalLpAvg q f (Icc a b) = intervalLpAvg q f (Ioo a b) := by
  simp only [intervalLpAvg, setLAverage_congr Ioo_ae_eq_Icc.symm]

private theorem intervalLpAvg_zero_of_vol {q : ℝ} (hq : 0 < q) (f : ℝ → ℝ) {I : Set ℝ}
    (hI : volume I = 0 ∨ volume I = ⊤) : intervalLpAvg q f I = 0 := by
  rcases hI with h0 | ht
  · simp [intervalLpAvg, setLAverage_eq, setLIntegral_measure_zero I _ h0,
      ENNReal.zero_rpow_of_pos (inv_pos.mpr hq)]
  · simp [intervalLpAvg, setLAverage_eq, ht, ENNReal.zero_rpow_of_pos (inv_pos.mpr hq)]

/-- Essential supremum domination: `intervalLpAvg q f I ≤ essSup (‖f ·‖ₑ) (volume.restrict I)`. -/
theorem intervalLpAvg_le_essSup {q : ℝ} (hq : 0 < q) (f : ℝ → ℝ) (I : Set ℝ) :
    intervalLpAvg q f I ≤ essSup (fun x ↦ ‖f x‖ₑ) (volume.restrict I) := by
  by_cases hI₀ : volume I = 0; · rw [intervalLpAvg_zero_of_vol hq f (Or.inl hI₀)]; exact zero_le
  by_cases hI : volume I = ⊤; · rw [intervalLpAvg_zero_of_vol hq f (Or.inr hI)]; exact zero_le
  have hmono : ⨍⁻ x in I, ‖f x‖ₑ ^ q ∂volume ≤
      ⨍⁻ _x in I, essSup (fun y ↦ ‖f y‖ₑ) (volume.restrict I) ^ q ∂volume :=
    laverage_mono_ae <| (ae_le_essSup (μ := volume.restrict I)
      (f := fun y ↦ ‖f y‖ₑ)).mono fun _ hx ↦ ENNReal.rpow_le_rpow hx hq.le
  rw [setLAverage_const hI₀ hI] at hmono
  refine (ENNReal.rpow_le_rpow hmono (one_div_pos.mpr hq).le).trans_eq ?_
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- Monotonicity of interval $L^q$ averages in the exponent: `0 < q₁ ≤ q₂` implies
`⟨f⟩_{q₁, I} ≤ ⟨f⟩_{q₂, I}`. -/
theorem intervalLpAvg_mono_exponent {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    {f : ℝ → ℝ} {I : Set ℝ} (hf : AEMeasurable f (volume.restrict I)) :
    intervalLpAvg q₁ f I ≤ intervalLpAvg q₂ f I := by
  by_cases heq : q₁ = q₂; · subst heq; exact le_rfl
  have hlt : q₁ < q₂ := lt_of_le_of_ne hq heq; have hq₂ : 0 < q₂ := hq₁.trans hlt
  by_cases hI₀ : volume I = 0; · rw [intervalLpAvg_zero_of_vol hq₁ f (Or.inl hI₀)]; exact zero_le
  by_cases hI : volume I = ⊤; · rw [intervalLpAvg_zero_of_vol hq₁ f (Or.inr hI)]; exact zero_le
  let μI : Measure ℝ := (volume I)⁻¹ • volume.restrict I
  have hμI : μI univ = 1 := by simp [μI, smul_eq_mul, ENNReal.inv_mul_cancel hI₀ hI]
  let p : ℝ := q₂ / q₁; have hp : 1 < p := (one_lt_div hq₁).mpr hlt
  have hpr : p.HolderConjugate p.conjExponent := Real.holderConjugate_iff.mpr ⟨hp, by
    dsimp [Real.conjExponent]; have : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
    have : p ≠ 0 := (zero_lt_one.trans hp).ne'; field_simp; ring⟩
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μI hpr
    ((hf.smul_measure _).eNorm.pow_const q₁) (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, hμI] at hholder
  have hμavg : ∀ r : ℝ, ∫⁻ x, ‖f x‖ₑ ^ r ∂μI = ⨍⁻ x in I, ‖f x‖ₑ ^ r ∂volume := fun r ↦ by
    rw [setLAverage_eq, div_eq_mul_inv, mul_comm]; simp [μI, lintegral_smul_measure]
  have hpow : (fun x ↦ (‖f x‖ₑ ^ q₁) ^ p) = fun x ↦ ‖f x‖ₑ ^ q₂ := by
    ext x; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq₁.ne']
  rw [hpow, hμavg q₁, hμavg q₂] at hholder
  refine (ENNReal.rpow_le_rpow hholder (one_div_pos.mpr hq₁).le).trans_eq ?_
  rw [intervalLpAvg, ← ENNReal.rpow_mul]; congr 1; dsimp [p]; field_simp [hq₁.ne', hq₂.ne']

theorem intervalLpAvg_eq_zero_iff {q : ℝ} (hq : 0 < q) {f : ℝ → ℝ} {I : Set ℝ}
    (hI : volume I ≠ ⊤) (hf : AEMeasurable f (volume.restrict I)) :
    intervalLpAvg q f I = 0 ↔ f =ᵐ[volume.restrict I] 0 := by
  have hq' : 0 < 1 / q := one_div_pos.mpr hq; rw [intervalLpAvg, ENNReal.rpow_eq_zero_iff]
  simp only [not_lt.mpr hq'.le, and_false, or_false, hq', and_true, setLAverage_eq,
    ENNReal.div_eq_zero_iff, hI, or_false, lintegral_eq_zero_iff' (hf.eNorm.pow_const q)]
  refine ⟨fun h ↦ h.mono fun x hx ↦ ?_, fun h ↦ h.mono fun x hx ↦ ?_⟩
  · rcases ENNReal.rpow_eq_zero_iff.mp hx with ⟨h0, _⟩ | ⟨_, hneg⟩
    · exact eNorm_eq_zero.mp h0
    · linarith
  · simp at hx; simp [hx, ENNReal.zero_rpow_of_pos hq]

/-- The uncentered $L^q$ Hardy–Littlewood maximal function on `ℝ`, defined via
`TauCeti.uncenteredMaximalFunction`. -/
noncomputable def maximalLp (q : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  (TauCeti.uncenteredMaximalFunction volume (fun y ↦ ‖f y‖ₑ ^ q) x) ^ (1 / q)

theorem maximalLp_def (q : ℝ) (f : ℝ → ℝ) (x : ℝ) : maximalLp q f x =
    (TauCeti.uncenteredMaximalFunction volume (fun y ↦ ‖f y‖ₑ ^ q) x) ^ (1 / q) := rfl

/-- Borel measurability of the uncentered $L^q$ maximal function `maximalLp q f`. -/
@[fun_prop] theorem measurable_maximalLp (q : ℝ) (f : ℝ → ℝ) : Measurable (maximalLp q f) :=
  (TauCeti.measurable_uncenteredMaximalFunction volume (fun y ↦ ‖f y‖ₑ ^ q)).pow_const (1 / q)

/-- Pointwise maximal domination on any non-degenerate half-open interval `Ico a b`. -/
theorem intervalLpAvg_le_maximalLp {q : ℝ} (hq : 0 < q) (f : ℝ → ℝ) {a b x : ℝ}
    (hab : a < b) (hx : x ∈ Ico a b) : intervalLpAvg q f (Ico a b) ≤ maximalLp q f x := by
  rw [intervalLpAvg, maximalLp]; refine ENNReal.rpow_le_rpow ?_ (one_div_pos.mpr hq).le
  set g : ℝ → ℝ≥0∞ := fun y ↦ ‖f y‖ₑ ^ q
  have hvol : volume (Ico a b) = ENNReal.ofReal (b - a) := Real.volume_Ico
  have hstep : ∀ ε > 0, ∫⁻ z in Ico a b, g z ∂volume ≤
      ENNReal.ofReal (b - a + 2 * ε) * TauCeti.uncenteredMaximalFunction volume g x := fun ε hε ↦ by
    have hb : ball ((a + b) / 2) ((b - a) / 2 + ε) = Ioo (a - ε) (b + ε) := by
      rw [Real.ball_eq_Ioo]; congr 1 <;> ring
    have hbv : volume (ball ((a + b) / 2) ((b - a) / 2 + ε)) = ENNReal.ofReal (b - a + 2 * ε) := by
      rw [hb, Real.volume_Ioo]; congr 1; ring
    have hxb : x ∈ ball ((a + b) / 2) ((b - a) / 2 + ε) :=
      hb ▸ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc ∫⁻ z in Ico a b, g z ∂volume
        ≤ ∫⁻ z in ball ((a + b) / 2) ((b - a) / 2 + ε), g z ∂volume :=
          lintegral_mono_set fun z hz ↦ hb ▸ ⟨by linarith [hz.1], by linarith [hz.2]⟩
      _ = volume (ball ((a + b) / 2) ((b - a) / 2 + ε)) *
            ⨍⁻ z in ball ((a + b) / 2) ((b - a) / 2 + ε), g z ∂volume := by
          rw [setLAverage_eq, ENNReal.mul_div_cancel
            (by rw [hbv, ne_eq, ENNReal.ofReal_eq_zero]; linarith)
            (by rw [hbv]; exact ENNReal.ofReal_ne_top)]
      _ ≤ ENNReal.ofReal (b - a + 2 * ε) * TauCeti.uncenteredMaximalFunction volume g x := by
          rw [hbv]
          exact mul_le_mul_right (TauCeti.setLAverage_le_uncenteredMaximalFunction volume g hxb) _
  rw [setLAverage_eq]; refine ENNReal.div_le_of_le_mul' ?_
  by_cases hM : TauCeti.uncenteredMaximalFunction volume g x = ⊤
  · rw [hM, hvol, ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith)]; exact le_top
  have hlin : Tendsto (fun ε : ℝ ↦ b - a + 2 * ε) (𝓝[>] 0) (𝓝 (b - a)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ b - a + 2 * ε) (𝓝 0) (𝓝 (b - a + 2 * 0)) :=
      Continuous.tendsto (by fun_prop) 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  rw [hvol]; exact ge_of_tendsto (ENNReal.Tendsto.mul_const
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlin) (Or.inr hM))
    (eventually_nhdsWithin_of_forall hstep)

end IntervalLpAvg

/-! ### 2. Sparse Interval Families and Four-Linear Sparse Forms -/

section SparseFamilies

/-- A family `S` of subsets of `ℝ` is `η`-sparse if each `I ∈ S` contains a measurable subset
`E I ⊆ I` of measure at least `η * |I|` such that the sets `E I` are pairwise disjoint. -/
def IsSparseIntervalFamily (η : ℝ) (S : Set (Set ℝ)) : Prop :=
  ∃ E : S → Set ℝ,
    (∀ I : S, E I ⊆ I.1 ∧ MeasurableSet (E I) ∧ ENNReal.ofReal η * volume I.1 ≤ volume (E I)) ∧
    Pairwise (Disjoint on E)

theorem isSparseIntervalFamily_def (η : ℝ) (S : Set (Set ℝ)) :
    IsSparseIntervalFamily η S = (∃ E : S → Set ℝ,
      (∀ I : S, E I ⊆ I.1 ∧ MeasurableSet (E I) ∧ ENNReal.ofReal η * volume I.1 ≤ volume (E I)) ∧
      Pairwise (Disjoint on E)) := rfl

@[simp, grind =] theorem isSparseIntervalFamily_iff {η : ℝ} {S : Set (Set ℝ)} :
    IsSparseIntervalFamily η S ↔ ∃ E : S → Set ℝ,
      (∀ I : S, E I ⊆ I.1 ∧ MeasurableSet (E I) ∧ ENNReal.ofReal η * volume I.1 ≤ volume (E I)) ∧
      Pairwise (Disjoint on E) := Iff.rfl

/-- The empty family of sets is vacuously `η`-sparse for any `η : ℝ`. -/
theorem isSparseIntervalFamily_empty (η : ℝ) : IsSparseIntervalFamily η (∅ : Set (Set ℝ)) :=
  ⟨fun I ↦ I.2.elim, fun I ↦ I.2.elim, fun I ↦ I.2.elim⟩

/-- Downward monotonicity of `η`-sparsity with respect to family inclusion. -/
theorem IsSparseIntervalFamily.mono_subset {η : ℝ} {S S' : Set (Set ℝ)} (hsub : S' ⊆ S)
    (hS : IsSparseIntervalFamily η S) : IsSparseIntervalFamily η S' := by
  obtain ⟨E, hE, hdisj⟩ := hS
  exact ⟨fun I ↦ E ⟨I.1, hsub I.2⟩, fun I ↦ hE ⟨I.1, hsub I.2⟩,
    fun _ _ hne ↦ hdisj (fun h ↦ hne (Subtype.ext (Subtype.mk.inj h)))⟩

/-- Four-linear $L^q$ sparse form `Λ_{q, S}(f₁, f₂, f₃, f₄) = ∑_{I ∈ S} |I| ∏ ⟨f_j⟩_{q, I}`. -/
noncomputable def quadSparseForm (q : ℝ) (S : Set (Set ℝ)) (f₁ f₂ f₃ f₄ : ℝ → ℝ) : ℝ≥0∞ :=
  ∑' I : S, volume I.1 * intervalLpAvg q f₁ I.1 * intervalLpAvg q f₂ I.1 *
    intervalLpAvg q f₃ I.1 * intervalLpAvg q f₄ I.1

theorem quadSparseForm_def (q : ℝ) (S : Set (Set ℝ)) (f₁ f₂ f₃ f₄ : ℝ → ℝ) :
    quadSparseForm q S f₁ f₂ f₃ f₄ =
      ∑' I : S, volume I.1 * intervalLpAvg q f₁ I.1 * intervalLpAvg q f₂ I.1 *
        intervalLpAvg q f₃ I.1 * intervalLpAvg q f₄ I.1 := rfl

/-- Finite-sum version of the four-linear $L^q$ sparse form on a `Finset (Set ℝ)`. -/
noncomputable def quadSparseFormFinset (q : ℝ) (S : Finset (Set ℝ)) (f₁ f₂ f₃ f₄ : ℝ → ℝ) :
    ℝ≥0∞ :=
  ∑ I ∈ S, volume I * intervalLpAvg q f₁ I * intervalLpAvg q f₂ I *
    intervalLpAvg q f₃ I * intervalLpAvg q f₄ I

theorem quadSparseFormFinset_def (q : ℝ) (S : Finset (Set ℝ)) (f₁ f₂ f₃ f₄ : ℝ → ℝ) :
    quadSparseFormFinset q S f₁ f₂ f₃ f₄ =
      ∑ I ∈ S, volume I * intervalLpAvg q f₁ I * intervalLpAvg q f₂ I *
        intervalLpAvg q f₃ I * intervalLpAvg q f₄ I := rfl

@[simp] theorem quadSparseForm_coe_finset (q : ℝ) (S : Finset (Set ℝ)) (f₁ f₂ f₃ f₄ : ℝ → ℝ) :
    quadSparseForm q (S : Set (Set ℝ)) f₁ f₂ f₃ f₄ = quadSparseFormFinset q S f₁ f₂ f₃ f₄ := by
  rw [quadSparseForm, quadSparseFormFinset, tsum_fintype]
  exact Finset.sum_coe_sort S (fun I ↦ volume I * intervalLpAvg q f₁ I *
    intervalLpAvg q f₂ I * intervalLpAvg q f₃ I * intervalLpAvg q f₄ I)

end SparseFamilies

/-! ### 3. $b$-Adic Lattices and the Three-Lattice Covering Theorem -/

section DyadicLattices

/-- A $b$-adic lattice on `ℝ` (`2 ≤ b`) with base scale `scale > 0` and generation offsets
`offset : ℤ → ℝ` satisfying exact $b$-adic nesting. -/
@[ext]
structure DyadicLattice (b : ℕ) where
  /-- Subdivision factor is at least `2`. -/
  two_le : 2 ≤ b
  /-- Base interval length at generation `0`. -/
  scale : ℝ
  /-- Positivity of the base length scale. -/
  scale_pos : 0 < scale
  /-- Normalized left-endpoint shift at each generation `n : ℤ`. -/
  offset : ℤ → ℝ
  /-- Exact $b$-adic nesting law: generation `n + 1` grid points lie on the generation `n` grid. -/
  nest : ∀ n : ℤ, ∃ m : ℤ, (b : ℝ) * offset (n + 1) = offset n + m

namespace DyadicLattice

variable {b : ℕ}
/-- Positivity of the real base `(b : ℝ)` of a $b$-adic lattice. -/
theorem base_pos (𝒟 : DyadicLattice b) : (0 : ℝ) < (b : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) 𝒟.two_le

/-- Strict lower bound `1 < (b : ℝ)` on the subdivision factor of a $b$-adic lattice. -/
theorem one_lt_base (𝒟 : DyadicLattice b) : (1 : ℝ) < (b : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) 𝒟.two_le

/-- Length `scale * b ^ n` of every generation-`n` interval in `𝒟`. -/
noncomputable def len (𝒟 : DyadicLattice b) (n : ℤ) : ℝ := 𝒟.scale * (b : ℝ) ^ n

theorem len_def (𝒟 : DyadicLattice b) (n : ℤ) : 𝒟.len n = 𝒟.scale * (b : ℝ) ^ n := rfl

/-- Strict positivity of every generation length `𝒟.len n`. -/
theorem len_pos (𝒟 : DyadicLattice b) (n : ℤ) : 0 < 𝒟.len n :=
  mul_pos 𝒟.scale_pos (zpow_pos 𝒟.base_pos n)

/-- One-generation scaling law `𝒟.len (n + 1) = b * 𝒟.len n`. -/
theorem len_add_one (𝒟 : DyadicLattice b) (n : ℤ) : 𝒟.len (n + 1) = (b : ℝ) * 𝒟.len n := by
  rw [len, len, zpow_add_one₀ 𝒟.base_pos.ne']; ring

/-- Multi-generation scaling law `𝒟.len (n + d) = b ^ d * 𝒟.len n`. -/
theorem len_add (𝒟 : DyadicLattice b) (n : ℤ) (d : ℕ) :
    𝒟.len (n + d) = (b : ℝ) ^ d * 𝒟.len n := by
  induction d with
  | zero => simp [len]
  | succ d ih => rw [Nat.cast_succ, ← add_assoc, len_add_one, ih, pow_succ']; ring

/-- Strict monotonicity of the generation length `n ↦ 𝒟.len n`. -/
theorem len_strictMono (𝒟 : DyadicLattice b) : StrictMono 𝒟.len := fun _ _ hmn ↦
  mul_lt_mul_of_pos_left (zpow_lt_zpow_right₀ 𝒟.one_lt_base hmn) 𝒟.scale_pos

/-- Left endpoint of the `(n, k)`-interval of `𝒟`. -/
noncomputable def left (𝒟 : DyadicLattice b) (n k : ℤ) : ℝ := 𝒟.len n * (k + 𝒟.offset n)

theorem left_def (𝒟 : DyadicLattice b) (n k : ℤ) :
    𝒟.left n k = 𝒟.len n * (k + 𝒟.offset n) := rfl

/-- Right endpoint of the `(n, k)`-interval of `𝒟`. -/
noncomputable def right (𝒟 : DyadicLattice b) (n k : ℤ) : ℝ := 𝒟.len n * (k + 1 + 𝒟.offset n)

theorem right_def (𝒟 : DyadicLattice b) (n k : ℤ) :
    𝒟.right n k = 𝒟.len n * (k + 1 + 𝒟.offset n) := rfl

/-- Relation `𝒟.right n k = 𝒟.left n k + 𝒟.len n` between interval endpoints and length. -/
theorem right_eq_left_add_len (𝒟 : DyadicLattice b) (n k : ℤ) :
    𝒟.right n k = 𝒟.left n k + 𝒟.len n := by simp only [left, right]; ring

/-- Every lattice interval is non-degenerate: `𝒟.left n k < 𝒟.right n k`. -/
theorem left_lt_right (𝒟 : DyadicLattice b) (n k : ℤ) : 𝒟.left n k < 𝒟.right n k := by
  rw [right_eq_left_add_len]; linarith [𝒟.len_pos n]

/-- The `(n, k)` half-open interval `Ico (left n k) (right n k)` of `𝒟`. -/
noncomputable def interval (𝒟 : DyadicLattice b) (n k : ℤ) : Set ℝ :=
  Ico (𝒟.left n k) (𝒟.right n k)

theorem interval_def (𝒟 : DyadicLattice b) (n k : ℤ) :
    𝒟.interval n k = Ico (𝒟.left n k) (𝒟.right n k) := rfl

/-- The collection of all generation-`n` intervals of `𝒟`. -/
noncomputable def level (𝒟 : DyadicLattice b) (n : ℤ) : Set (Set ℝ) := Set.range (𝒟.interval n)

theorem level_def (𝒟 : DyadicLattice b) (n : ℤ) : 𝒟.level n = Set.range (𝒟.interval n) := rfl

/-- The collection of all intervals of `𝒟` across all generations `n : ℤ`. -/
noncomputable def intervals (𝒟 : DyadicLattice b) : Set (Set ℝ) := ⋃ n : ℤ, 𝒟.level n

theorem intervals_def (𝒟 : DyadicLattice b) : 𝒟.intervals = ⋃ n : ℤ, 𝒟.level n := rfl

/-- Every indexed interval `𝒟.interval n k` belongs to `𝒟.intervals`. -/
theorem interval_mem_intervals (𝒟 : DyadicLattice b) (n k : ℤ) : 𝒟.interval n k ∈ 𝒟.intervals :=
  mem_iUnion.mpr ⟨n, k, rfl⟩

theorem mem_intervals_iff (𝒟 : DyadicLattice b) {I : Set ℝ} :
    I ∈ 𝒟.intervals ↔ ∃ n k : ℤ, 𝒟.interval n k = I := by simp [intervals, level]

/-- Every interval in `𝒟.intervals` is Borel measurable. -/
theorem measurableSet_of_mem_intervals (𝒟 : DyadicLattice b) {I : Set ℝ} (hI : I ∈ 𝒟.intervals) :
    MeasurableSet I := by obtain ⟨n, k, rfl⟩ := 𝒟.mem_intervals_iff.mp hI; exact measurableSet_Ico

/-- Lebesgue measure of the `(n, k)`-interval equals `ENNReal.ofReal (𝒟.len n)`. -/
theorem volume_interval (𝒟 : DyadicLattice b) (n k : ℤ) :
    volume (𝒟.interval n k) = ENNReal.ofReal (𝒟.len n) := by
  rw [interval, Real.volume_Ico, right_eq_left_add_len, add_sub_cancel_left]

/-- Every interval in `𝒟.intervals` has strictly positive Lebesgue measure. -/
theorem volume_ne_zero_of_mem_intervals (𝒟 : DyadicLattice b) {I : Set ℝ} (hI : I ∈ 𝒟.intervals) :
    volume I ≠ 0 := by
  obtain ⟨n, k, rfl⟩ := 𝒟.mem_intervals_iff.mp hI
  rw [𝒟.volume_interval, ne_eq, ENNReal.ofReal_eq_zero]; exact not_le.mpr (𝒟.len_pos n)

/-- Every interval in `𝒟.intervals` has finite Lebesgue measure. -/
theorem volume_ne_top_of_mem_intervals (𝒟 : DyadicLattice b) {I : Set ℝ} (hI : I ∈ 𝒟.intervals) :
    volume I ≠ ⊤ := by
  obtain ⟨n, k, rfl⟩ := 𝒟.mem_intervals_iff.mp hI
  rw [𝒟.volume_interval]; exact ENNReal.ofReal_ne_top

/-- Every interval in `𝒟.intervals` is a non-degenerate half-open interval `Ico a c` (`a < c`). -/
theorem exists_Ico_of_mem_intervals (𝒟 : DyadicLattice b) {I : Set ℝ} (hI : I ∈ 𝒟.intervals) :
    ∃ a c : ℝ, a < c ∧ I = Ico a c := by
  obtain ⟨n, k, rfl⟩ := 𝒟.mem_intervals_iff.mp hI
  exact ⟨𝒟.left n k, 𝒟.right n k, 𝒟.left_lt_right n k, rfl⟩

theorem mem_interval_iff (𝒟 : DyadicLattice b) (n k : ℤ) (x : ℝ) :
    x ∈ 𝒟.interval n k ↔ k = ⌊x / 𝒟.len n - 𝒟.offset n⌋ := by
  have hL := 𝒟.len_pos n; rw [interval, mem_Ico, left, right]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · have := (le_div_iff₀' hL).mpr h1; have := (div_lt_iff₀' hL).mpr h2
    exact (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm
  · subst h; have := Int.floor_le (x / 𝒟.len n - 𝒟.offset n)
    have := Int.lt_floor_add_one (x / 𝒟.len n - 𝒟.offset n)
    exact ⟨(le_div_iff₀' hL).mp (by linarith), (div_lt_iff₀' hL).mp (by linarith)⟩

/-- Generation-`n` intervals of `𝒟` cover all of `ℝ`. -/
theorem iUnion_interval (𝒟 : DyadicLattice b) (n : ℤ) : ⋃ k : ℤ, 𝒟.interval n k = univ := by
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨⌊x / 𝒟.len n - 𝒟.offset n⌋, (𝒟.mem_interval_iff n _ x).mpr rfl⟩

/-- Distinct intervals in the same generation `n` of `𝒟` are pairwise disjoint. -/
theorem pairwise_disjoint_interval (𝒟 : DyadicLattice b) (n : ℤ) :
    Pairwise (Disjoint on 𝒟.interval n) := fun _ _ hne ↦ Set.disjoint_left.mpr fun x h1 h2 ↦
  hne (((𝒟.mem_interval_iff n _ x).mp h1).trans ((𝒟.mem_interval_iff n _ x).mp h2).symm)

/-- Injectivity of the lattice indexing `(n, k) ↦ 𝒟.interval n k`. -/
theorem interval_injective (𝒟 : DyadicLattice b) :
    Function.Injective (fun p : ℤ × ℤ ↦ 𝒟.interval p.1 p.2) := by
  rintro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ h; dsimp only at h; have hv := congrArg volume h
  rw [𝒟.volume_interval, 𝒟.volume_interval,
    ENNReal.ofReal_eq_ofReal_iff (𝒟.len_pos n₁).le (𝒟.len_pos n₂).le] at hv
  obtain rfl : n₁ = n₂ := 𝒟.len_strictMono.injective hv
  have hm2 : 𝒟.left n₁ k₁ ∈ 𝒟.interval n₁ k₁ := left_mem_Ico.mpr (𝒟.left_lt_right n₁ k₁)
  have hm1 : 𝒟.left n₁ k₁ ∈ 𝒟.interval n₁ k₂ := h ▸ hm2
  rw [𝒟.mem_interval_iff] at hm1 hm2; exact Prod.ext rfl (hm2.trans hm1.symm)

/-- One-step nesting: every generation-`n + 1` interval is the disjoint union of `b`
consecutive generation-`n` intervals. -/
theorem exists_children (𝒟 : DyadicLattice b) (n k : ℤ) :
    ∃ m : ℤ, 𝒟.interval (n + 1) k = ⋃ r : Fin b, 𝒟.interval n (b * k + m + r) := by
  obtain ⟨m, hm⟩ := 𝒟.nest n; refine ⟨m, ?_⟩
  have hleft : 𝒟.left (n + 1) k = 𝒟.left n (b * k + m) := by
    simp only [left, 𝒟.len_add_one]; push_cast
    calc _ = 𝒟.len n * ((b : ℝ) * ↑k + (b : ℝ) * 𝒟.offset (n + 1)) := by ring
      _ = 𝒟.len n * ((b : ℝ) * ↑k + ↑m + 𝒟.offset n) := by rw [hm]; ring
  have hright : 𝒟.right (n + 1) k = 𝒟.left n (b * k + m + b) := by
    rw [right_eq_left_add_len, hleft, 𝒟.len_add_one, left, left]; push_cast; ring
  ext x; simp only [mem_iUnion, interval, mem_Ico]; rw [hleft, hright]; have hL := 𝒟.len_pos n
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨r, h1, h2⟩ ↦ ?_⟩
  · set j : ℤ := ⌊x / 𝒟.len n - 𝒟.offset n⌋
    have hj : x ∈ 𝒟.interval n j := (𝒟.mem_interval_iff n j x).mpr rfl
    have hge : (b : ℤ) * k + m ≤ j :=
      Int.le_floor.mpr <| by have := (le_div_iff₀' hL).mpr h1; linarith
    have hlt : j < (b : ℤ) * k + m + b :=
      Int.floor_lt.mpr <| by have := (div_lt_iff₀' hL).mpr h2; linarith
    refine ⟨⟨(j - ((b : ℤ) * k + m)).toNat, by omega⟩, ?_⟩
    rwa [show (b : ℤ) * k + m + ↑(j - ((b : ℤ) * k + m)).toNat = j by omega]
  · have : (0 : ℝ) ≤ (r.val : ℝ) := Nat.cast_nonneg r.val
    have : ((r.val : ℝ) + 1) ≤ (b : ℝ) := by exact_mod_cast r.isLt
    exact ⟨le_trans (by simp only [left]; push_cast; nlinarith) h1,
      lt_of_lt_of_le h2 (by simp only [right, left]; push_cast; nlinarith)⟩

/-- Every generation-`n` interval is contained in a unique generation-`m` ancestor for `n ≤ m`. -/
theorem exists_unique_ancestor (𝒟 : DyadicLattice b) {n m : ℤ} (hnm : n ≤ m) (k : ℤ) :
    ∃! j : ℤ, 𝒟.interval n k ⊆ 𝒟.interval m j := by
  obtain ⟨d, rfl⟩ := Int.exists_add_of_le hnm
  induction d with
  | zero =>
    refine ⟨k, by simp, fun j hj ↦ ?_⟩; simp only [Nat.cast_zero, add_zero] at hj
    have h2 : 𝒟.left n k ∈ 𝒟.interval n k := left_mem_Ico.mpr (𝒟.left_lt_right n k)
    have h1 := hj h2; rw [𝒟.mem_interval_iff] at h1 h2; exact h1.trans h2.symm
  | succ d ih =>
    obtain ⟨j₀, hj₀, _⟩ := ih (by omega)
    obtain ⟨j₁, hj₁⟩ := mem_iUnion.mp (𝒟.iUnion_interval (n + d + 1) ▸ mem_univ (𝒟.left (n + d) j₀))
    obtain ⟨m₀, hm₀⟩ := 𝒟.exists_children (n + d) j₁
    have hsub₁ : 𝒟.interval (n + d) j₀ ⊆ 𝒟.interval (n + d + 1) j₁ := by
      rw [hm₀] at hj₁ ⊢; obtain ⟨r, hr⟩ := mem_iUnion.mp hj₁
      have h0 : 𝒟.left (n + d) j₀ ∈ 𝒟.interval (n + d) j₀ := left_mem_Ico.mpr (𝒟.left_lt_right _ _)
      rw [𝒟.mem_interval_iff] at hr h0; rw [h0.trans hr.symm]
      exact subset_iUnion (fun s : Fin b ↦ 𝒟.interval (n + d) (b * j₁ + m₀ + s)) r
    rw [show n + ↑(d + 1) = n + ↑d + 1 by push_cast; ring]
    refine ⟨j₁, hj₀.trans hsub₁, fun j₂ hj₂ ↦ ?_⟩
    have h0 : 𝒟.left n k ∈ 𝒟.interval n k := left_mem_Ico.mpr (𝒟.left_lt_right n k)
    have h1 := (hj₀.trans hsub₁) h0; have h2 := hj₂ h0
    rw [𝒟.mem_interval_iff] at h1 h2; exact h2.trans h1.symm

/-- Full dyadic trichotomy: any two intervals in `𝒟` are either nested or disjoint. -/
theorem intervals_trichotomy (𝒟 : DyadicLattice b) {I J : Set ℝ}
    (hI : I ∈ 𝒟.intervals) (hJ : J ∈ 𝒟.intervals) : I ⊆ J ∨ J ⊆ I ∨ Disjoint I J := by
  have hstep : ∀ {n₁ n₂ : ℤ}, n₁ ≤ n₂ → ∀ k₁ k₂,
      𝒟.interval n₁ k₁ ⊆ 𝒟.interval n₂ k₂ ∨ Disjoint (𝒟.interval n₁ k₁) (𝒟.interval n₂ k₂) :=
    fun h k₁ k₂ ↦ by
      obtain ⟨j, hj, _⟩ := 𝒟.exists_unique_ancestor h k₁
      by_cases heq : j = k₂; · subst heq; exact Or.inl hj
      · exact Or.inr ((𝒟.pairwise_disjoint_interval _ heq).mono_left hj)
  obtain ⟨n₁, k₁, rfl⟩ := 𝒟.mem_intervals_iff.mp hI
  obtain ⟨n₂, k₂, rfl⟩ := 𝒟.mem_intervals_iff.mp hJ
  rcases le_total n₁ n₂ with hle | hle
  · exact (hstep hle k₁ k₂).elim Or.inl (fun hd ↦ Or.inr (Or.inr hd))
  · exact (hstep hle k₂ k₁).elim (fun hs ↦ Or.inr (Or.inl hs)) (fun hd ↦ Or.inr (Or.inr hd.symm))

/-- The generation `n : ℤ` of an interval `I ∈ 𝒟.intervals`. -/
noncomputable def genOf (𝒟 : DyadicLattice b) (I : Set ℝ) : ℤ := by
  classical exact if h : I ∈ 𝒟.intervals then (𝒟.mem_intervals_iff.mp h).choose else 0

theorem genOf_def (𝒟 : DyadicLattice b) (I : Set ℝ) :
    𝒟.genOf I = @dite _ (I ∈ 𝒟.intervals) (Classical.propDecidable _)
      (fun h ↦ (𝒟.mem_intervals_iff.mp h).choose) (fun _ ↦ 0) := rfl

/-- The spatial index `k : ℤ` of an interval `I ∈ 𝒟.intervals`. -/
noncomputable def idxOf (𝒟 : DyadicLattice b) (I : Set ℝ) : ℤ := by
  classical exact if h : I ∈ 𝒟.intervals then (𝒟.mem_intervals_iff.mp h).choose_spec.choose else 0

theorem idxOf_def (𝒟 : DyadicLattice b) (I : Set ℝ) :
    𝒟.idxOf I = @dite _ (I ∈ 𝒟.intervals) (Classical.propDecidable _)
      (fun h ↦ (𝒟.mem_intervals_iff.mp h).choose_spec.choose) (fun _ ↦ 0) := rfl

/-- Recovery identity `𝒟.interval (𝒟.genOf I) (𝒟.idxOf I) = I` for `I ∈ 𝒟.intervals`. -/
theorem interval_genOf_idxOf (𝒟 : DyadicLattice b) {I : Set ℝ} (hI : I ∈ 𝒟.intervals) :
    𝒟.interval (𝒟.genOf I) (𝒟.idxOf I) = I := by
  classical
  rw [show 𝒟.genOf I = (𝒟.mem_intervals_iff.mp hI).choose by simp [genOf, hI],
    show 𝒟.idxOf I = (𝒟.mem_intervals_iff.mp hI).choose_spec.choose by simp [idxOf, hI]]
  exact (𝒟.mem_intervals_iff.mp hI).choose_spec.choose_spec

/-- Generation recovery `𝒟.genOf (𝒟.interval n k) = n`. -/
theorem genOf_interval (𝒟 : DyadicLattice b) (n k : ℤ) : 𝒟.genOf (𝒟.interval n k) = n :=
  congrArg Prod.fst <|
    𝒟.interval_injective (a₁ := (𝒟.genOf (𝒟.interval n k), 𝒟.idxOf (𝒟.interval n k)))
      (a₂ := (n, k)) (𝒟.interval_genOf_idxOf (𝒟.interval_mem_intervals n k))

/-- Lebesgue measure of `I ∈ 𝒟.intervals` expressed via its generation `𝒟.genOf I`. -/
theorem volume_eq_ofReal_len_genOf (𝒟 : DyadicLattice b) {I : Set ℝ} (hI : I ∈ 𝒟.intervals) :
    volume I = ENNReal.ofReal (𝒟.len (𝒟.genOf I)) := by
  conv_lhs => rw [← 𝒟.interval_genOf_idxOf hI]
  exact 𝒟.volume_interval _ _

/-- Inclusion of intervals in `𝒟` implies `𝒟.genOf I ≤ 𝒟.genOf J`. -/
theorem genOf_le_of_subset (𝒟 : DyadicLattice b) {I J : Set ℝ}
    (hI : I ∈ 𝒟.intervals) (hJ : J ∈ 𝒟.intervals) (hsub : I ⊆ J) : 𝒟.genOf I ≤ 𝒟.genOf J := by
  have hvol : volume I ≤ volume J := measure_mono hsub
  rw [𝒟.volume_eq_ofReal_len_genOf hI, 𝒟.volume_eq_ofReal_len_genOf hJ,
    ENNReal.ofReal_le_ofReal_iff (𝒟.len_pos _).le] at hvol
  exact 𝒟.len_strictMono.le_iff_le.mp hvol

/-- Nested intervals in `𝒟` of equal generation are equal. -/
theorem eq_of_subset_of_genOf_eq (𝒟 : DyadicLattice b) {I J : Set ℝ} (hI : I ∈ 𝒟.intervals)
    (hJ : J ∈ 𝒟.intervals) (hsub : I ⊆ J) (hgen : 𝒟.genOf I = 𝒟.genOf J) : I = J := by
  rw [← 𝒟.interval_genOf_idxOf hI, ← 𝒟.interval_genOf_idxOf hJ, hgen] at hsub ⊢
  have h2 : 𝒟.left (𝒟.genOf J) (𝒟.idxOf I) ∈ 𝒟.interval (𝒟.genOf J) (𝒟.idxOf I) :=
    left_mem_Ico.mpr (𝒟.left_lt_right _ _)
  have h1 := hsub h2; rw [𝒟.mem_interval_iff] at h1 h2; rw [h2.trans h1.symm]

theorem volume_le_b_pow_mul_iff (𝒟 : DyadicLattice b) {I J : Set ℝ}
    (hI : I ∈ 𝒟.intervals) (hJ : J ∈ 𝒟.intervals) (N : ℕ) :
    volume J ≤ (b : ℝ≥0∞) ^ N * volume I ↔ 𝒟.genOf J ≤ 𝒟.genOf I + N := by
  rw [𝒟.volume_eq_ofReal_len_genOf hI, 𝒟.volume_eq_ofReal_len_genOf hJ,
    show (b : ℝ≥0∞) ^ N = ENNReal.ofReal ((b : ℝ) ^ N) by
      rw [ENNReal.ofReal_pow 𝒟.base_pos.le, ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul (pow_nonneg 𝒟.base_pos.le N), ← 𝒟.len_add,
    ENNReal.ofReal_le_ofReal_iff (𝒟.len_pos _).le]
  exact 𝒟.len_strictMono.le_iff_le

end DyadicLattice

/-- The standard $b$-adic lattice (`scale = 1`, `offset = 0`). -/
def standardDyadicLattice (b : ℕ) (hb : 2 ≤ b) : DyadicLattice b where
  two_le := hb; scale := 1; scale_pos := one_pos; offset := fun _ ↦ 0; nest := fun _ ↦ ⟨0, by simp⟩

theorem standardDyadicLattice_def (b : ℕ) (hb : 2 ≤ b) :
    standardDyadicLattice b hb =
      ⟨hb, 1, one_pos, fun _ ↦ 0, fun _ ↦ ⟨0, by simp⟩⟩ := rfl

@[simp, grind =] theorem standardDyadicLattice_scale (b : ℕ) (hb : 2 ≤ b) :
    (standardDyadicLattice b hb).scale = 1 := rfl

@[simp, grind =] theorem standardDyadicLattice_offset (b : ℕ) (hb : 2 ≤ b) (n : ℤ) :
    (standardDyadicLattice b hb).offset n = 0 := rfl

/-- Alternating shift sequence for the three shifted $b$-adic lattices. -/
noncomputable def latticeShift (b : ℕ) (θ : Fin 3) (n : ℤ) : ℝ :=
  if b % 3 = 1 then (θ.val : ℝ) / 3
  else if b % 3 = 2 then ((-1 : ℝ) ^ n) * (θ.val : ℝ) / 3
  else
    let r : ℕ := match θ.val with | 0 => 0 | 1 => b / 3 | _ => 2 * (b / 3) + 1
    ((-1 : ℝ) ^ n) * (r : ℝ) / (b + 1 : ℝ)

theorem latticeShift_def (b : ℕ) (θ : Fin 3) (n : ℤ) :
    latticeShift b θ n =
      if b % 3 = 1 then (θ.val : ℝ) / 3
      else if b % 3 = 2 then ((-1 : ℝ) ^ n) * (θ.val : ℝ) / 3
      else
        let r : ℕ := match θ.val with | 0 => 0 | 1 => b / 3 | _ => 2 * (b / 3) + 1
        ((-1 : ℝ) ^ n) * (r : ℝ) / (b + 1 : ℝ) := rfl

/-- Exact $b$-adic nesting law for `latticeShift`. -/
theorem latticeShift_nest (b : ℕ) (hb : 2 ≤ b) (θ : Fin 3) (n : ℤ) :
    ∃ m : ℤ, (b : ℝ) * latticeShift b θ (n + 1) = latticeShift b θ n + m := by
  unfold latticeShift; let s : ℤ := if Even n then 1 else -1
  have hsign : ((-1 : ℝ) ^ n) = (s : ℝ) := by
    dsimp [s]; split_ifs with he
    · rw [he.neg_one_zpow]; norm_num
    · rw [(Int.not_even_iff_odd.mp he).neg_one_zpow]; norm_num
  have hsign1 : ((-1 : ℝ) ^ (n + 1)) = -(s : ℝ) := by
    rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), hsign]; ring
  split_ifs with h1 h2
  · let q : ℕ := b / 3; refine ⟨(q : ℤ) * (θ.val : ℤ), ?_⟩
    have hb_eq : (b : ℝ) = 3 * (q : ℝ) + 1 := by exact_mod_cast (by omega : b = 3 * q + 1)
    push_cast; rw [hb_eq]; ring
  · let q : ℕ := (b + 1) / 3; refine ⟨-(s * (q : ℤ) * (θ.val : ℤ)), ?_⟩
    have hb_eq : (b : ℝ) + 1 = 3 * (q : ℝ) := by exact_mod_cast (by omega : b + 1 = 3 * q)
    rw [hsign, hsign1]; push_cast; rw [show (b : ℝ) = 3 * (q : ℝ) - 1 by linarith]; ring
  · let r : ℕ := match θ.val with | 0 => 0 | 1 => b / 3 | _ => 2 * (b / 3) + 1
    refine ⟨-(s * (r : ℤ)), ?_⟩; have hbp : (b : ℝ) + 1 ≠ 0 := by positivity
    rw [hsign, hsign1]; push_cast; field_simp [hbp]; ring

/-- The three shifted $b$-adic lattices with base scale `scale > 0`. -/
noncomputable def shiftedDyadicLatticeScaled (b : ℕ) (hb : 2 ≤ b) (scale : ℝ) (hscale : 0 < scale)
    (θ : Fin 3) : DyadicLattice b where
  two_le := hb; scale := scale; scale_pos := hscale
  offset := latticeShift b θ; nest := latticeShift_nest b hb θ

theorem shiftedDyadicLatticeScaled_def (b : ℕ) (hb : 2 ≤ b) (scale : ℝ) (hscale : 0 < scale)
    (θ : Fin 3) :
    shiftedDyadicLatticeScaled b hb scale hscale θ =
      ⟨hb, scale, hscale, latticeShift b θ, latticeShift_nest b hb θ⟩ := rfl

@[simp, grind =] theorem shiftedDyadicLatticeScaled_scale (b : ℕ) (hb : 2 ≤ b) (scale : ℝ)
    (hscale : 0 < scale) (θ : Fin 3) :
    (shiftedDyadicLatticeScaled b hb scale hscale θ).scale = scale := rfl

@[simp, grind =] theorem shiftedDyadicLatticeScaled_offset (b : ℕ) (hb : 2 ≤ b) (scale : ℝ)
    (hscale : 0 < scale) (θ : Fin 3) (n : ℤ) :
    (shiftedDyadicLatticeScaled b hb scale hscale θ).offset n = latticeShift b θ n := rfl

/-- The three shifted unit-scale $b$-adic lattices (`scale = 1`). -/
noncomputable def shiftedDyadicLattice (b : ℕ) (hb : 2 ≤ b) (θ : Fin 3) : DyadicLattice b :=
  shiftedDyadicLatticeScaled b hb 1 one_pos θ

theorem shiftedDyadicLattice_def (b : ℕ) (hb : 2 ≤ b) (θ : Fin 3) :
    shiftedDyadicLattice b hb θ = shiftedDyadicLatticeScaled b hb 1 one_pos θ := rfl

@[simp, grind =] theorem shiftedDyadicLattice_scale (b : ℕ) (hb : 2 ≤ b) (θ : Fin 3) :
    (shiftedDyadicLattice b hb θ).scale = 1 := rfl

@[simp, grind =] theorem shiftedDyadicLattice_offset (b : ℕ) (hb : 2 ≤ b) (θ : Fin 3) (n : ℤ) :
    (shiftedDyadicLattice b hb θ).offset n = latticeShift b θ n := rfl

private theorem exists_shifted_margin_of_match {b : ℕ} (hb : 2 ≤ b) {scale : ℝ}
    (hscale : 0 < scale) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 3) (n : ℤ) (x : ℝ)
    (hmatch : ∀ s ∈ ({(0 : ℝ), a, 1 - a} : Set ℝ),
      ∃ (θ : Fin 3) (z : ℤ), latticeShift b θ n = s + z) :
    ∃ (θ : Fin 3) (k : ℤ),
      let 𝒟 := shiftedDyadicLatticeScaled b hb scale hscale θ
      x ∈ 𝒟.interval n k ∧ 𝒟.left n k + a * 𝒟.len n ≤ x ∧ x ≤ 𝒟.right n k - a * 𝒟.len n := by
  have hL : 0 < scale * (b : ℝ) ^ n :=
    mul_pos hscale (zpow_pos (by exact_mod_cast (by omega : 0 < b)) n)
  let y : ℝ := x / (scale * (b : ℝ) ^ n)
  have hf0 := Int.fract_nonneg y; have hf1 := Int.fract_lt_one y
  have hy : y = ⌊y⌋ + Int.fract y := (Int.floor_add_fract y).symm
  have hs3 : ∃ s ∈ ({(0 : ℝ), a, 1 - a} : Set ℝ),
      (⌊y - s⌋ : ℝ) + s + a ≤ y ∧ y ≤ (⌊y - s⌋ : ℝ) + 1 + s - a := by
    by_cases h1 : Int.fract y < a
    · refine ⟨1 - a, by simp, ?_⟩
      have hfl : ⌊y - (1 - a)⌋ = ⌊y⌋ - 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hfl]; push_cast; exact ⟨by linarith, by linarith⟩
    · by_cases h2 : Int.fract y ≤ 1 - a
      · exact ⟨0, by simp, by simp only [sub_zero]; exact ⟨by linarith, by linarith⟩⟩
      · refine ⟨a, by simp, ?_⟩
        have hfl : ⌊y - a⌋ = ⌊y⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        rw [hfl]; exact ⟨by linarith, by linarith⟩
  obtain ⟨s, hs, h1, h2⟩ := hs3; obtain ⟨θ, z, hz⟩ := hmatch s hs
  let k : ℤ := ⌊y - s⌋ - z
  have hsum : (k : ℝ) + latticeShift b θ n = ↑⌊y - s⌋ + s := by dsimp [k]; rw [hz]; push_cast; ring
  have h1' := (le_div_iff₀ hL).mp h1; have h2' := (div_le_iff₀ hL).mp h2
  refine ⟨θ, k, ?_, ?_, ?_⟩
  · change scale * (b : ℝ) ^ n * ((k : ℝ) + latticeShift b θ n) ≤ x ∧
      x < scale * (b : ℝ) ^ n * ((k : ℝ) + 1 + latticeShift b θ n)
    rw [hsum]; exact ⟨by nlinarith, by nlinarith⟩
  · change scale * (b : ℝ) ^ n * ((k : ℝ) + latticeShift b θ n) + a * (scale * (b : ℝ) ^ n) ≤ x
    rw [hsum]; nlinarith
  · change x ≤ scale * (b : ℝ) ^ n * ((k : ℝ) + 1 + latticeShift b θ n) - a * (scale * (b : ℝ) ^ n)
    rw [show (k : ℝ) + 1 + latticeShift b θ n = ↑⌊y - s⌋ + 1 + s by linarith]; nlinarith

/-- Exact three-lattice point-centering lemma when `3 ∤ b` (margin at least `|I| / 3`). -/
theorem exists_shiftedDyadicLatticeScaled_mem_margin_third {b : ℕ} (hb : 2 ≤ b) (hb3 : b % 3 ≠ 0)
    {scale : ℝ} (hscale : 0 < scale) (n : ℤ) (x : ℝ) :
    ∃ (θ : Fin 3) (k : ℤ),
      let 𝒟 := shiftedDyadicLatticeScaled b hb scale hscale θ
      x ∈ 𝒟.interval n k ∧ 𝒟.left n k + 𝒟.len n / 3 ≤ x ∧ x ≤ 𝒟.right n k - 𝒟.len n / 3 := by
  obtain ⟨θ, k, hx, h1, h2⟩ := exists_shifted_margin_of_match hb hscale (a := 1 / 3)
    (by norm_num) le_rfl n x fun s hs ↦ by
      rcases (by omega : b % 3 = 1 ∨ b % 3 = 2) with h1' | h2'
      · rcases hs with rfl | rfl | rfl
        · exact ⟨0, 0, by simp [latticeShift, h1']⟩
        · exact ⟨1, 0, by simp [latticeShift, h1']⟩
        · exact ⟨2, 0, by simp [latticeShift, h1']; ring⟩
      · rcases Int.even_or_odd n with he | ho <;> rcases hs with rfl | rfl | rfl
        · exact ⟨0, 0, by simp [latticeShift, h2', he.neg_one_zpow]⟩
        · exact ⟨1, 0, by simp [latticeShift, h2', he.neg_one_zpow]⟩
        · exact ⟨2, 0, by simp [latticeShift, h2', he.neg_one_zpow]; ring⟩
        · exact ⟨0, 0, by simp [latticeShift, h2', ho.neg_one_zpow]⟩
        · exact ⟨2, -1, by simp [latticeShift, h2', ho.neg_one_zpow]; ring⟩
        · exact ⟨1, -1, by simp [latticeShift, h2', ho.neg_one_zpow]; ring⟩
  exact ⟨θ, k, hx, by linarith, by linarith⟩

/-- Universal three-lattice point-centering lemma for every `b ≥ 2` (margin `|I| / 4`). -/
theorem exists_shiftedDyadicLatticeScaled_mem_margin_quarter {b : ℕ} (hb : 2 ≤ b)
    {scale : ℝ} (hscale : 0 < scale) (n : ℤ) (x : ℝ) :
    ∃ (θ : Fin 3) (k : ℤ),
      let 𝒟 := shiftedDyadicLatticeScaled b hb scale hscale θ
      x ∈ 𝒟.interval n k ∧ 𝒟.left n k + 𝒟.len n / 4 ≤ x ∧ x ≤ 𝒟.right n k - 𝒟.len n / 4 := by
  by_cases hb3 : b % 3 ≠ 0
  · obtain ⟨θ, k, hx, h1, h2⟩ :=
      exists_shiftedDyadicLatticeScaled_mem_margin_third hb hb3 hscale n x
    have hL := (shiftedDyadicLatticeScaled b hb scale hscale θ).len_pos n
    exact ⟨θ, k, hx, by linarith, by linarith⟩
  · push Not at hb3
    have hb_eq : (b : ℝ) = 3 * ((b / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : b = 3 * (b / 3))
    let a : ℝ := ((b / 3 : ℕ) : ℝ) / ((b : ℝ) + 1)
    have ha_pos : 0 < a := div_pos (by exact_mod_cast (by omega : 0 < b / 3)) (by positivity)
    have ha_ge : (1 : ℝ) / 4 ≤ a := by
      dsimp [a]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : (1 : ℝ) ≤ ((b / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b / 3)
      linarith
    have ha_le : a ≤ 1 / 3 := by
      dsimp [a]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h1ne : b % 3 ≠ 1 := by omega
    have h2ne : b % 3 ≠ 2 := by omega
    have hbp : (b : ℝ) + 1 ≠ 0 := by positivity
    obtain ⟨θ, k, hx, h1, h2⟩ := exists_shifted_margin_of_match hb hscale ha_pos ha_le n x
      fun s hs ↦ by
        rcases Int.even_or_odd n with he | ho <;> rcases hs with rfl | rfl | rfl
        · exact ⟨0, 0, by simp [latticeShift, h1ne, h2ne, he.neg_one_zpow]⟩
        · exact ⟨1, 0, by simp [latticeShift, h1ne, h2ne, he.neg_one_zpow, a]⟩
        · refine ⟨2, 0, ?_⟩
          simp only [latticeShift, h1ne, h2ne, ite_false, he.neg_one_zpow, Fin.val_two, one_mul,
            Int.cast_zero, add_zero, a]; push_cast; field_simp [hbp]; linarith
        · exact ⟨0, 0, by simp [latticeShift, h1ne, h2ne, ho.neg_one_zpow]⟩
        · refine ⟨2, -1, ?_⟩
          simp only [latticeShift, h1ne, h2ne, ite_false, ho.neg_one_zpow, Fin.val_two,
            Int.cast_neg, Int.cast_one, a]; push_cast; field_simp [hbp]; linarith
        · refine ⟨1, -1, ?_⟩
          simp only [latticeShift, h1ne, h2ne, ite_false, ho.neg_one_zpow, Fin.val_one,
            Int.cast_neg, Int.cast_one, a]; field_simp [hbp]; linarith
    have hL := (shiftedDyadicLatticeScaled b hb scale hscale θ).len_pos n
    exact ⟨θ, k, hx, by nlinarith, by nlinarith⟩

/-- Three-lattice covering theorem for bounded intervals `[u, v]` (`u < v`). -/
theorem exists_shiftedDyadicLatticeScaled_cover_Icc {b : ℕ} (hb : 2 ≤ b)
    {scale : ℝ} (hscale : 0 < scale) {u v : ℝ} (huv : u < v) :
    ∃ (θ : Fin 3) (n k : ℤ),
      let 𝒟 := shiftedDyadicLatticeScaled b hb scale hscale θ
      4 * (v - u) ≤ 𝒟.len n ∧ 𝒟.len n < 4 * (b : ℝ) * (v - u) ∧
      Icc u v ⊆ 𝒟.interval n k ∧ 𝒟.left n k + 𝒟.len n / 8 ≤ u ∧
      v ≤ 𝒟.right n k - 𝒟.len n / 8 := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb1
  have hratio : 0 < 4 * (v - u) / scale := div_pos (by linarith) hscale
  let n : ℤ := ⌈Real.logb (b : ℝ) (4 * (v - u) / scale)⌉
  have hn_ge : 4 * (v - u) ≤ scale * (b : ℝ) ^ n := (div_le_iff₀' hscale).mp <| by
    rw [← Real.rpow_intCast, ← Real.rpow_logb hb0 hb1.ne' hratio]
    exact Real.rpow_le_rpow_of_exponent_le hb1.le (Int.le_ceil _)
  have hn_lt : scale * (b : ℝ) ^ n < 4 * (b : ℝ) * (v - u) := by
    have hpow := Real.rpow_lt_rpow_of_exponent_lt hb1
      (Int.ceil_lt_add_one (Real.logb (b : ℝ) (4 * (v - u) / scale)))
    rw [Real.rpow_intCast, Real.rpow_add hb0, Real.rpow_one, Real.rpow_logb hb0 hb1.ne' hratio]
      at hpow
    have := mul_lt_mul_of_pos_left hpow hscale
    have : scale * (4 * (v - u) / scale * (b : ℝ)) = 4 * (b : ℝ) * (v - u) := by
      field_simp [hscale.ne']
    linarith
  obtain ⟨θ, k, _, h1, h2⟩ :=
    exists_shiftedDyadicLatticeScaled_mem_margin_quarter hb hscale n ((u + v) / 2)
  have hlen : (shiftedDyadicLatticeScaled b hb scale hscale θ).len n = scale * (b : ℝ) ^ n := rfl
  refine ⟨θ, n, k, by rwa [hlen], by rwa [hlen], ?_, by linarith, by linarith⟩
  intro y hy; have := (shiftedDyadicLatticeScaled b hb scale hscale θ).len_pos n
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

end DyadicLattices

/-! ### 4. Admissible Trilinear Kernels, Four-Linear Forms, and Elementary Bounds -/

section AdmissibleKernels

/-- First-coordinate partial derivative `∂_x K(x, t)`. -/
noncomputable def partialX (K : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p ↦ deriv (fun x ↦ K (x, p.2)) p.1

theorem partialX_def (K : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX K p = deriv (fun x ↦ K (x, p.2)) p.1 := rfl

/-- Second-coordinate partial derivative `∂_t K(x, t)`. -/
noncomputable def partialT (K : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p ↦ deriv (fun t ↦ K (p.1, t)) p.2

theorem partialT_def (K : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialT K p = deriv (fun t ↦ K (p.1, t)) p.2 := rfl

/-- Iterated coordinate partial derivative `∂_x^α ∂_t^β K`. -/
noncomputable def partialDeriv (α β : ℕ) (K : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialX^[α] (partialT^[β] K)

theorem partialDeriv_def (α β : ℕ) (K : ℝ × ℝ → ℝ) :
    partialDeriv α β K = partialX^[α] (partialT^[β] K) := rfl

@[simp] theorem partialDeriv_zero_zero (K : ℝ × ℝ → ℝ) : partialDeriv 0 0 K = K := rfl

@[simp] theorem partialX_zero : partialX 0 = 0 := by ext p; simp [partialX]

@[simp] theorem partialT_zero : partialT 0 = 0 := by ext p; simp [partialT]

@[simp] theorem partialDeriv_zero (α β : ℕ) : partialDeriv α β 0 = 0 := by
  have hT : partialT^[β] 0 = 0 := by
    induction β with | zero => rfl | succ _ ih => rw [iterate_succ_apply', ih, partialT_zero]
  rw [partialDeriv, hT]
  induction α with | zero => rfl | succ _ ih => rw [iterate_succ_apply', ih, partialX_zero]

/-- An admissible trilinear kernel `K : ℝ × ℝ → ℝ` adapted to `I ⊆ ℝ` with parameters `c₀, C₀`. -/
def IsAdmissibleTrilinearKernel (c₀ C₀ : ℝ) (I : Set ℝ) (K : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) K ∧ HasCompactSupport K ∧
  (∀ p ∈ tsupport K, ∀ j : Fin 4, p.1 + (j.val : ℝ) * p.2 ∈ I ∧
    c₀ * (volume I).toReal ≤ Metric.infDist (p.1 + (j.val : ℝ) * p.2) (frontier I)) ∧
  (∀ j : Fin 4, ∀ u : ℝ, ∫ t : ℝ, K (u - (j.val : ℝ) * t, t) = 0) ∧
  (∀ α β : ℕ, ∀ p : ℝ × ℝ, |partialDeriv α β K p| ≤
    (C₀ * ((α : ℝ) + (β : ℝ) + 2)) ^ (C₀ * ((α : ℝ) + (β : ℝ) + 2)) *
      (volume I).toReal ^ (-(2 + (α : ℝ) + (β : ℝ))))

theorem isAdmissibleTrilinearKernel_def (c₀ C₀ : ℝ) (I : Set ℝ) (K : ℝ × ℝ → ℝ) :
    IsAdmissibleTrilinearKernel c₀ C₀ I K =
      (ContDiff ℝ (⊤ : ℕ∞) K ∧ HasCompactSupport K ∧
      (∀ p ∈ tsupport K, ∀ j : Fin 4, p.1 + (j.val : ℝ) * p.2 ∈ I ∧
        c₀ * (volume I).toReal ≤ Metric.infDist (p.1 + (j.val : ℝ) * p.2) (frontier I)) ∧
      (∀ j : Fin 4, ∀ u : ℝ, ∫ t : ℝ, K (u - (j.val : ℝ) * t, t) = 0) ∧
      (∀ α β : ℕ, ∀ p : ℝ × ℝ, |partialDeriv α β K p| ≤
        (C₀ * ((α : ℝ) + (β : ℝ) + 2)) ^ (C₀ * ((α : ℝ) + (β : ℝ) + 2)) *
          (volume I).toReal ^ (-(2 + (α : ℝ) + (β : ℝ))))) := rfl

@[simp, grind =] theorem isAdmissibleTrilinearKernel_iff {c₀ C₀ : ℝ} {I : Set ℝ}
    {K : ℝ × ℝ → ℝ} :
    IsAdmissibleTrilinearKernel c₀ C₀ I K ↔
      ContDiff ℝ (⊤ : ℕ∞) K ∧ HasCompactSupport K ∧
      (∀ p ∈ tsupport K, ∀ j : Fin 4, p.1 + (j.val : ℝ) * p.2 ∈ I ∧
        c₀ * (volume I).toReal ≤ Metric.infDist (p.1 + (j.val : ℝ) * p.2) (frontier I)) ∧
      (∀ j : Fin 4, ∀ u : ℝ, ∫ t : ℝ, K (u - (j.val : ℝ) * t, t) = 0) ∧
      (∀ α β : ℕ, ∀ p : ℝ × ℝ, |partialDeriv α β K p| ≤
        (C₀ * ((α : ℝ) + (β : ℝ) + 2)) ^ (C₀ * ((α : ℝ) + (β : ℝ) + 2)) *
          (volume I).toReal ^ (-(2 + (α : ℝ) + (β : ℝ)))) := Iff.rfl

/-- The zero kernel is admissible on every set `I` whenever `0 ≤ C₀`. -/
theorem isAdmissibleTrilinearKernel_zero {c₀ C₀ : ℝ} (hC₀ : 0 ≤ C₀) (I : Set ℝ) :
    IsAdmissibleTrilinearKernel c₀ C₀ I 0 := by
  refine ⟨contDiff_const, HasCompactSupport.zero, fun p hp ↦ by simp [tsupport_zero] at hp,
    fun _ _ ↦ by simp, fun α β p ↦ ?_⟩
  rw [partialDeriv_zero, Pi.zero_apply, abs_zero]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)

/-- Four-linear integral form associated to a kernel `K : ℝ × ℝ → ℝ`. -/
noncomputable def admissibleTrilinearForm (K : ℝ × ℝ → ℝ) (f₁ f₂ f₃ f₄ : ℝ → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, K p * f₁ p.1 * f₂ (p.1 + p.2) * f₃ (p.1 + 2 * p.2) * f₄ (p.1 + 3 * p.2)

theorem admissibleTrilinearForm_def (K : ℝ × ℝ → ℝ) (f₁ f₂ f₃ f₄ : ℝ → ℝ) :
    admissibleTrilinearForm K f₁ f₂ f₃ f₄ =
      ∫ p : ℝ × ℝ, K p * f₁ p.1 * f₂ (p.1 + p.2) * f₃ (p.1 + 2 * p.2) * f₄ (p.1 + 3 * p.2) := rfl

@[simp] theorem admissibleTrilinearForm_zero_kernel (f₁ f₂ f₃ f₄ : ℝ → ℝ) :
    admissibleTrilinearForm 0 f₁ f₂ f₃ f₄ = 0 := by simp [admissibleTrilinearForm]

/-- Four-linear scalar homogeneity of `admissibleTrilinearForm`. -/
theorem admissibleTrilinearForm_const_smul (K : ℝ × ℝ → ℝ) (c₁ c₂ c₃ c₄ : ℝ)
    (f₁ f₂ f₃ f₄ : ℝ → ℝ) :
    admissibleTrilinearForm K (c₁ • f₁) (c₂ • f₂) (c₃ • f₃) (c₄ • f₄) =
      (c₁ * c₂ * c₃ * c₄) * admissibleTrilinearForm K f₁ f₂ f₃ f₄ := by
  rw [admissibleTrilinearForm, admissibleTrilinearForm, ← integral_const_mul]
  congr 1; ext p; simp only [Pi.smul_apply, smul_eq_mul]; ring

private def shearEquiv (c : ℝ) : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun := fun p ↦ (p.1 + c * p.2, p.2)
  invFun := fun p ↦ (p.1 - c * p.2, p.2)
  left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
  right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
  measurable_toFun :=
    (measurable_fst.add (measurable_const.mul measurable_snd)).prodMk measurable_snd
  measurable_invFun :=
    (measurable_fst.sub (measurable_const.mul measurable_snd)).prodMk measurable_snd

private theorem measurePreserving_shearEquiv (c : ℝ) :
    MeasurePreserving (shearEquiv c) (volume : Measure (ℝ × ℝ)) volume := by
  refine ⟨(shearEquiv c).measurable, ?_⟩; ext s hs
  rw [Measure.map_apply (shearEquiv c).measurable hs, Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_apply_symm ((shearEquiv c).measurable hs), Measure.prod_apply_symm hs]
  congr 1; ext t
  have hset : (fun x : ℝ ↦ (x, t)) ⁻¹' ((shearEquiv c) ⁻¹' s) =
      (fun x : ℝ ↦ x + c * t) ⁻¹' ((fun x : ℝ ↦ (x, t)) ⁻¹' s) := rfl
  rw [hset, measure_preimage_add_right]

private theorem aemeasurable_comp_shear {α : Type*} [MeasurableSpace α] {g : ℝ → α}
    (hg : AEMeasurable g volume) (c : ℝ) :
    AEMeasurable (fun p : ℝ × ℝ ↦ g (p.1 + c * p.2)) volume := by
  have hfst : QuasiMeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]; exact Measure.quasiMeasurePreserving_fst
  exact (hg.comp_quasiMeasurePreserving hfst).comp_quasiMeasurePreserving
    (measurePreserving_shearEquiv c).quasiMeasurePreserving

/-- Locality: if any input vanishes a.e. on `I` and `K` is admissible on `I`, then
`admissibleTrilinearForm K f₁ f₂ f₃ f₄ = 0`. -/
theorem admissibleTrilinearForm_eq_zero_of_ae_zero {c₀ C₀ : ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) {K : ℝ × ℝ → ℝ} (hK : IsAdmissibleTrilinearKernel c₀ C₀ I K)
    {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hzero : f₁ =ᵐ[volume.restrict I] 0 ∨ f₂ =ᵐ[volume.restrict I] 0 ∨
             f₃ =ᵐ[volume.restrict I] 0 ∨ f₄ =ᵐ[volume.restrict I] 0) :
    admissibleTrilinearForm K f₁ f₂ f₃ f₄ = 0 := by
  have hsh : ∀ {f : ℝ → ℝ}, f =ᵐ[volume.restrict I] 0 → ∀ j : Fin 4,
      ∀ᵐ p : ℝ × ℝ ∂volume, K p ≠ 0 → f (p.1 + (j.val : ℝ) * p.2) = 0 := fun hf j ↦ by
    have hfst : QuasiMeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) volume volume := by
      rw [Measure.volume_eq_prod ℝ ℝ]; exact Measure.quasiMeasurePreserving_fst
    exact ((measurePreserving_shearEquiv (j.val : ℝ)).quasiMeasurePreserving.ae
      (hfst.ae ((ae_restrict_iff' hI).mp hf))).mono fun p hp hKp ↦
        hp (hK.2.2.1 p (subset_tsupport K hKp) j).1
  have hae : (fun p : ℝ × ℝ ↦ K p * f₁ p.1 * f₂ (p.1 + p.2) *
      f₃ (p.1 + 2 * p.2) * f₄ (p.1 + 3 * p.2)) =ᵐ[volume] 0 := by
    rcases hzero with h1 | h2 | h3 | h4
    · filter_upwards [hsh h1 0] with p hp; by_cases hK0 : K p = 0
      · simp [hK0]
      · simp [show f₁ p.1 = 0 by simpa using hp hK0]
    · filter_upwards [hsh h2 1] with p hp; by_cases hK0 : K p = 0
      · simp [hK0]
      · simp [show f₂ (p.1 + p.2) = 0 by simpa using hp hK0]
    · filter_upwards [hsh h3 2] with p hp; by_cases hK0 : K p = 0
      · simp [hK0]
      · simp [show f₃ (p.1 + 2 * p.2) = 0 by have := hp hK0; norm_num at this; exact this]
    · filter_upwards [hsh h4 3] with p hp; by_cases hK0 : K p = 0
      · simp [hK0]
      · simp [show f₄ (p.1 + 3 * p.2) = 0 by have := hp hK0; norm_num at this; exact this]
  rw [admissibleTrilinearForm, integral_congr_ae hae]; simp

private theorem lintegral_prod_shift_one {g₁ g₂ : ℝ → ℝ≥0∞}
    (hg₁ : AEMeasurable g₁ volume) (hg₂ : AEMeasurable g₂ volume) :
    ∫⁻ p : ℝ × ℝ, g₁ p.1 * g₂ (p.1 + p.2) ∂volume =
      (∫⁻ x, g₁ x ∂volume) * (∫⁻ v, g₂ v ∂volume) := by
  have hm : AEMeasurable (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ (p.1 + p.2)) volume :=
    AEMeasurable.mul (by simpa only [zero_mul, add_zero] using aemeasurable_comp_shear hg₁ 0)
      (by simpa only [one_mul] using aemeasurable_comp_shear hg₂ 1)
  rw [Measure.volume_eq_prod ℝ ℝ,
    lintegral_prod _ (by simpa only [← Measure.volume_eq_prod] using hm)]
  have hinner : ∀ x : ℝ, ∫⁻ t : ℝ, g₁ x * g₂ (x + t) ∂volume = g₁ x * ∫⁻ v : ℝ, g₂ v ∂volume :=
    fun x ↦ by
      have hgx : AEMeasurable (fun t : ℝ ↦ g₂ (x + t)) volume :=
        hg₂.comp_quasiMeasurePreserving (measurePreserving_add_left volume x).quasiMeasurePreserving
      rw [lintegral_const_mul'' _ hgx, lintegral_add_left_eq_self]
  simp_rw [hinner]; rw [lintegral_mul_const'' _ hg₁]

/-- Elementary single-interval bound for admissible trilinear forms: for `2 ≤ q`, `0 ≤ C₀`,
`I = Ico a b` (`a < b`), and `AEMeasurable` `f₁..f₄`, `‖H_K‖ₑ ≤ (2 C₀)^{2 C₀} ∏ ⟨f_j⟩_{q, I}`. -/
theorem enorm_admissibleTrilinearForm_le {c₀ C₀ q : ℝ} (hC₀ : 0 ≤ C₀) (hq : 2 ≤ q)
    {a b : ℝ} (hab : a < b) {K : ℝ × ℝ → ℝ}
    (hK : IsAdmissibleTrilinearKernel c₀ C₀ (Ico a b) K) {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hf₁ : AEMeasurable f₁ (volume.restrict (Ico a b)))
    (hf₂ : AEMeasurable f₂ (volume.restrict (Ico a b)))
    (hf₃ : AEMeasurable f₃ (volume.restrict (Ico a b)))
    (hf₄ : AEMeasurable f₄ (volume.restrict (Ico a b))) :
    ‖admissibleTrilinearForm K f₁ f₂ f₃ f₄‖ₑ ≤ ENNReal.ofReal ((2 * C₀) ^ (2 * C₀)) *
      intervalLpAvg q f₁ (Ico a b) * intervalLpAvg q f₂ (Ico a b) *
      intervalLpAvg q f₃ (Ico a b) * intervalLpAvg q f₄ (Ico a b) := by
  set I : Set ℝ := Ico a b; have hIm : MeasurableSet I := measurableSet_Ico
  have hvol_pos : 0 < b - a := sub_pos.mpr hab
  have hvolI : volume I = ENNReal.ofReal (b - a) := Real.volume_Ico
  have hvolI_ne_zero : volume I ≠ 0 := by rw [hvolI, ne_eq, ENNReal.ofReal_eq_zero]; linarith
  let g₁ := I.indicator (fun x ↦ ‖f₁ x‖ₑ); let g₂ := I.indicator (fun x ↦ ‖f₂ x‖ₑ)
  let g₃ := I.indicator (fun x ↦ ‖f₃ x‖ₑ); let g₄ := I.indicator (fun x ↦ ‖f₄ x‖ₑ)
  have hg₁ : AEMeasurable g₁ volume := (aemeasurable_indicator_iff hIm).mpr hf₁.eNorm
  have hg₂ : AEMeasurable g₂ volume := (aemeasurable_indicator_iff hIm).mpr hf₂.eNorm
  have hg₃ : AEMeasurable g₃ volume := (aemeasurable_indicator_iff hIm).mpr hf₃.eNorm
  have hg₄ : AEMeasurable g₄ volume := (aemeasurable_indicator_iff hIm).mpr hf₄.eNorm
  have hKbound : ∀ p : ℝ × ℝ, ‖K p‖ₑ ≤
      ENNReal.ofReal ((2 * C₀) ^ (2 * C₀)) * (volume I)⁻¹ * (volume I)⁻¹ := fun p ↦ by
    have h00 := hK.2.2.2.2 0 0 p
    rw [partialDeriv_zero_zero, hvolI, ENNReal.toReal_ofReal hvol_pos.le,
      show C₀ * ((0 : ℕ) + (0 : ℕ) + 2 : ℝ) = 2 * C₀ by ring,
      show -(2 + ((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast, zpow_neg, zpow_two, mul_inv] at h00
    rw [Real.eNorm_eq_ofReal_abs]; refine (ENNReal.ofReal_le_ofReal h00).trans_eq ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ENNReal.ofReal_mul (inv_nonneg.mpr hvol_pos.le),
      ENNReal.ofReal_inv_of_pos hvol_pos, ← hvolI, mul_assoc]
  have hpt : ∀ p : ℝ × ℝ,
      ‖K p * f₁ p.1 * f₂ (p.1 + p.2) * f₃ (p.1 + 2 * p.2) * f₄ (p.1 + 3 * p.2)‖ₑ ≤
      ENNReal.ofReal ((2 * C₀) ^ (2 * C₀)) * (volume I)⁻¹ * (volume I)⁻¹ *
        ((g₁ p.1 * g₂ (p.1 + p.2)) * (g₃ (p.1 + 2 * p.2) * g₄ (p.1 + 3 * p.2))) := fun p ↦ by
    by_cases hKp : K p = 0; · simp [hKp]
    · have h0 : p.1 ∈ I := by simpa using (hK.2.2.1 p (subset_tsupport K hKp) 0).1
      have h1 : p.1 + p.2 ∈ I := by simpa using (hK.2.2.1 p (subset_tsupport K hKp) 1).1
      have h2 : p.1 + 2 * p.2 ∈ I := by simpa using (hK.2.2.1 p (subset_tsupport K hKp) 2).1
      have h3 : p.1 + 3 * p.2 ∈ I := by
        have := (hK.2.2.1 p (subset_tsupport K hKp) 3).1; norm_num at this; exact this
      simp only [g₁, g₂, g₃, g₄, Set.indicator_of_mem h0, Set.indicator_of_mem h1,
        Set.indicator_of_mem h2, Set.indicator_of_mem h3, eNorm_mul]
      calc ‖K p‖ₑ * ‖f₁ p.1‖ₑ * ‖f₂ (p.1 + p.2)‖ₑ * ‖f₃ (p.1 + 2 * p.2)‖ₑ * ‖f₄ (p.1 + 3 * p.2)‖ₑ
          = ‖K p‖ₑ * ((‖f₁ p.1‖ₑ * ‖f₂ (p.1 + p.2)‖ₑ) *
              (‖f₃ (p.1 + 2 * p.2)‖ₑ * ‖f₄ (p.1 + 3 * p.2)‖ₑ)) := by ring
        _ ≤ _ := mul_le_mul_left (hKbound p) _
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (AEMeasurable.mul (by simpa only [zero_mul, add_zero] using aemeasurable_comp_shear hg₁ 0)
      (by simpa only [one_mul] using aemeasurable_comp_shear hg₂ 1))
    (AEMeasurable.mul (aemeasurable_comp_shear hg₃ 2) (aemeasurable_comp_shear hg₄ 3))
  have hind2 : ∀ (f : ℝ → ℝ), ∫⁻ x, (I.indicator (fun y ↦ ‖f y‖ₑ) x) ^ (2 : ℝ) ∂volume =
      ∫⁻ x in I, ‖f x‖ₑ ^ (2 : ℝ) ∂volume := fun f ↦ by
    rw [← lintegral_indicator hIm]; congr 1; ext x; by_cases hx : x ∈ I <;> simp [hx]
  have hsq1 : ∫⁻ p : ℝ × ℝ, (g₁ p.1 * g₂ (p.1 + p.2)) ^ (2 : ℝ) ∂volume =
      (∫⁻ x in I, ‖f₁ x‖ₑ ^ (2 : ℝ) ∂volume) * (∫⁻ x in I, ‖f₂ x‖ₑ ^ (2 : ℝ) ∂volume) := by
    have hfn : (fun p : ℝ × ℝ ↦ (g₁ p.1 * g₂ (p.1 + p.2)) ^ (2 : ℝ)) =
        fun p ↦ g₁ p.1 ^ (2 : ℝ) * g₂ (p.1 + p.2) ^ (2 : ℝ) := by
      ext p; exact ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    rw [hfn, lintegral_prod_shift_one (hg₁.pow_const 2) (hg₂.pow_const 2), hind2, hind2]
  have hsq2 : ∫⁻ p : ℝ × ℝ, (g₃ (p.1 + 2 * p.2) * g₄ (p.1 + 3 * p.2)) ^ (2 : ℝ) ∂volume =
      (∫⁻ x in I, ‖f₃ x‖ₑ ^ (2 : ℝ) ∂volume) * (∫⁻ x in I, ‖f₄ x‖ₑ ^ (2 : ℝ) ∂volume) := by
    have hfn : (fun p : ℝ × ℝ ↦ (g₃ (p.1 + 2 * p.2) * g₄ (p.1 + 3 * p.2)) ^ (2 : ℝ)) =
        fun p ↦ g₃ (p.1 + 2 * p.2) ^ (2 : ℝ) * g₄ (p.1 + 3 * p.2) ^ (2 : ℝ) := by
      ext p; exact ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    have hcomp := (measurePreserving_shearEquiv (-2)).lintegral_comp_emb
      (shearEquiv (-2)).measurableEmbedding
      (fun q : ℝ × ℝ ↦ g₃ (q.1 + 2 * q.2) ^ (2 : ℝ) * g₄ (q.1 + 3 * q.2) ^ (2 : ℝ))
    have hsimp : (fun p : ℝ × ℝ ↦ g₃ ((shearEquiv (-2) p).1 + 2 * (shearEquiv (-2) p).2) ^ (2 : ℝ) *
        g₄ ((shearEquiv (-2) p).1 + 3 * (shearEquiv (-2) p).2) ^ (2 : ℝ)) =
        fun p : ℝ × ℝ ↦ g₃ p.1 ^ (2 : ℝ) * g₄ (p.1 + p.2) ^ (2 : ℝ) := by
      ext ⟨x, t⟩; dsimp [shearEquiv]; ring_nf
    rw [hfn, ← hcomp, hsimp,
      lintegral_prod_shift_one (hg₃.pow_const 2) (hg₄.pow_const 2), hind2, hind2]
  have hhalf_inv : (volume I)⁻¹ = ((volume I)⁻¹) ^ (1 / 2 : ℝ) * ((volume I)⁻¹) ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have havg2 : ∀ f : ℝ → ℝ, ((volume I)⁻¹) ^ (1 / 2 : ℝ) *
      (∫⁻ x in I, ‖f x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) = intervalLpAvg 2 f I := fun f ↦ by
    rw [intervalLpAvg, setLAverage_eq, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      mul_comm, ← div_eq_mul_inv]
  have h2bound : ‖admissibleTrilinearForm K f₁ f₂ f₃ f₄‖ₑ ≤
      ENNReal.ofReal ((2 * C₀) ^ (2 * C₀)) * intervalLpAvg 2 f₁ I * intervalLpAvg 2 f₂ I *
        intervalLpAvg 2 f₃ I * intervalLpAvg 2 f₄ I := by
    calc ‖admissibleTrilinearForm K f₁ f₂ f₃ f₄‖ₑ
        ≤ ∫⁻ p : ℝ × ℝ, ‖K p * f₁ p.1 * f₂ (p.1 + p.2) *
            f₃ (p.1 + 2 * p.2) * f₄ (p.1 + 3 * p.2)‖ₑ ∂volume :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((2 * C₀) ^ (2 * C₀)) * (volume I)⁻¹ * (volume I)⁻¹ *
            ((g₁ p.1 * g₂ (p.1 + p.2)) * (g₃ (p.1 + 2 * p.2) * g₄ (p.1 + 3 * p.2))) ∂volume :=
          lintegral_mono hpt
      _ = ENNReal.ofReal ((2 * C₀) ^ (2 * C₀)) * (volume I)⁻¹ * (volume I)⁻¹ *
            ∫⁻ p : ℝ × ℝ, (g₁ p.1 * g₂ (p.1 + p.2)) *
              (g₃ (p.1 + 2 * p.2) * g₄ (p.1 + 3 * p.2)) ∂volume := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hvolI_ne_zero))
            (ENNReal.inv_ne_top.mpr hvolI_ne_zero))]
      _ ≤ ENNReal.ofReal ((2 * C₀) ^ (2 * C₀)) * (volume I)⁻¹ * (volume I)⁻¹ *
            (((∫⁻ x in I, ‖f₁ x‖ₑ ^ (2 : ℝ) ∂volume) * (∫⁻ x in I, ‖f₂ x‖ₑ ^ (2 : ℝ) ∂volume)) ^
                (1 / 2 : ℝ) *
             ((∫⁻ x in I, ‖f₃ x‖ₑ ^ (2 : ℝ) ∂volume) * (∫⁻ x in I, ‖f₄ x‖ₑ ^ (2 : ℝ) ∂volume)) ^
                (1 / 2 : ℝ)) := by gcongr; simpa only [Pi.mul_apply, hsq1, hsq2] using hCS
      _ = ENNReal.ofReal ((2 * C₀) ^ (2 * C₀)) * intervalLpAvg 2 f₁ I * intervalLpAvg 2 f₂ I *
            intervalLpAvg 2 f₃ I * intervalLpAvg 2 f₄ I := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ← havg2 f₁, ← havg2 f₂, ← havg2 f₃, ← havg2 f₄]
          conv_lhs => rw [hhalf_inv]
          ring
  refine h2bound.trans ?_
  have m1 := intervalLpAvg_mono_exponent (by norm_num) hq hf₁
  have m2 := intervalLpAvg_mono_exponent (by norm_num) hq hf₂
  have m3 := intervalLpAvg_mono_exponent (by norm_num) hq hf₃
  have m4 := intervalLpAvg_mono_exponent (by norm_num) hq hf₄
  gcongr

end AdmissibleKernels

/-! ### 5. Finite Rooted Subtrees and Normalized Local Tree Constants -/

section RootedSubtrees

/-- A finite collection `𝒯` of intervals in a $b$-adic lattice `𝒟` is a finite rooted subtree with
root `J` if `J ∈ 𝒯`, every `I ∈ 𝒯` lies in `𝒟` and is contained in `J`, and `𝒯` is closed under
taking ancestors in `𝒟` inside `J`. -/
def IsFiniteRootedSubtree {b : ℕ} (𝒟 : DyadicLattice b) (J : Set ℝ) (𝒯 : Finset (Set ℝ)) : Prop :=
  J ∈ 𝒯 ∧ (∀ I ∈ 𝒯, I ∈ 𝒟.intervals ∧ I ⊆ J) ∧
    (∀ I ∈ 𝒯, ∀ K ∈ 𝒟.intervals, I ⊆ K → K ⊆ J → K ∈ 𝒯)

theorem isFiniteRootedSubtree_def {b : ℕ} (𝒟 : DyadicLattice b) (J : Set ℝ) (𝒯 : Finset (Set ℝ)) :
    IsFiniteRootedSubtree 𝒟 J 𝒯 = (J ∈ 𝒯 ∧ (∀ I ∈ 𝒯, I ∈ 𝒟.intervals ∧ I ⊆ J) ∧
      (∀ I ∈ 𝒯, ∀ K ∈ 𝒟.intervals, I ⊆ K → K ⊆ J → K ∈ 𝒯)) := rfl

@[simp, grind =] theorem isFiniteRootedSubtree_iff {b : ℕ} {𝒟 : DyadicLattice b} {J : Set ℝ}
    {𝒯 : Finset (Set ℝ)} : IsFiniteRootedSubtree 𝒟 J 𝒯 ↔ J ∈ 𝒯 ∧
      (∀ I ∈ 𝒯, I ∈ 𝒟.intervals ∧ I ⊆ J) ∧
      (∀ I ∈ 𝒯, ∀ K ∈ 𝒟.intervals, I ⊆ K → K ⊆ J → K ∈ 𝒯) := Iff.rfl

/-- A finite collection `ℱ` has $b$-adic scale spread at most `N : ℕ` if
`volume J ≤ b^N * volume I` for all `I, J ∈ ℱ`. -/
def HasScaleSpread (b N : ℕ) (ℱ : Finset (Set ℝ)) : Prop :=
  ∀ I ∈ ℱ, ∀ J ∈ ℱ, volume J ≤ (b : ℝ≥0∞) ^ N * volume I

theorem hasScaleSpread_def (b N : ℕ) (ℱ : Finset (Set ℝ)) :
    HasScaleSpread b N ℱ = (∀ I ∈ ℱ, ∀ J ∈ ℱ, volume J ≤ (b : ℝ≥0∞) ^ N * volume I) := rfl

@[simp, grind =] theorem hasScaleSpread_iff {b N : ℕ} {ℱ : Finset (Set ℝ)} :
    HasScaleSpread b N ℱ ↔ ∀ I ∈ ℱ, ∀ J ∈ ℱ, volume J ≤ (b : ℝ≥0∞) ^ N * volume I := Iff.rfl

/-- Downward monotonicity of `HasScaleSpread` under subset inclusion. -/
theorem HasScaleSpread.mono_subset {b N : ℕ} {ℱ ℱ' : Finset (Set ℝ)} (hsub : ℱ' ⊆ ℱ)
    (h : HasScaleSpread b N ℱ) : HasScaleSpread b N ℱ' := fun I hI J hJ ↦ h I (hsub hI) J (hsub hJ)

/-- Every finite subset of a $b$-adic lattice has some finite scale spread `N : ℕ`. -/
theorem exists_hasScaleSpread {b : ℕ} {𝒟 : DyadicLattice b} {ℱ : Finset (Set ℝ)}
    (hℱ : ∀ I ∈ ℱ, I ∈ 𝒟.intervals) : ∃ N : ℕ, HasScaleSpread b N ℱ := by
  classical
  by_cases hne : ℱ.Nonempty
  · refine ⟨(ℱ.sup' hne 𝒟.genOf - ℱ.inf' hne 𝒟.genOf).toNat, fun I hI J hJ ↦ ?_⟩
    rw [𝒟.volume_le_b_pow_mul_iff (hℱ I hI) (hℱ J hJ)]
    have := Finset.inf'_le 𝒟.genOf hI; have := Finset.le_sup' 𝒟.genOf hJ; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; exact ⟨0, by simp⟩

/-- Global `N`-scale maximal-function domination hypothesis for finite dyadic collections of
admissible trilinear forms. -/
def HasGlobalMaximalBound (b : ℕ) (c₀ C₀ q : ℝ) (N : ℕ) (K : ℝ) : Prop :=
  ∀ (𝒟 : DyadicLattice b) (ℱ : Finset (Set ℝ)),
    (∀ I ∈ ℱ, I ∈ 𝒟.intervals) → HasScaleSpread b N ℱ →
    ∀ (ker : Set ℝ → ℝ × ℝ → ℝ), (∀ I ∈ ℱ, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I)) →
    ∀ (g₁ g₂ g₃ g₄ : ℝ → ℝ),
      (AEMeasurable g₁ volume ∧ AEMeasurable g₂ volume ∧
       AEMeasurable g₃ volume ∧ AEMeasurable g₄ volume) →
      (HasCompactSupport g₁ ∧ HasCompactSupport g₂ ∧
       HasCompactSupport g₃ ∧ HasCompactSupport g₄) →
      (∫⁻ x, ‖g₁ x‖ₑ ^ q ∂volume < ⊤ ∧ ∫⁻ x, ‖g₂ x‖ₑ ^ q ∂volume < ⊤ ∧
       ∫⁻ x, ‖g₃ x‖ₑ ^ q ∂volume < ⊤ ∧ ∫⁻ x, ‖g₄ x‖ₑ ^ q ∂volume < ⊤) →
      ∑ I ∈ ℱ, volume I * ‖admissibleTrilinearForm (ker I) g₁ g₂ g₃ g₄‖ₑ ≤ ENNReal.ofReal K *
        ∫⁻ x, maximalLp q g₁ x * maximalLp q g₂ x * maximalLp q g₃ x * maximalLp q g₄ x ∂volume

theorem hasGlobalMaximalBound_def (b : ℕ) (c₀ C₀ q : ℝ) (N : ℕ) (K : ℝ) :
    HasGlobalMaximalBound b c₀ C₀ q N K =
      (∀ (𝒟 : DyadicLattice b) (ℱ : Finset (Set ℝ)),
        (∀ I ∈ ℱ, I ∈ 𝒟.intervals) → HasScaleSpread b N ℱ →
        ∀ (ker : Set ℝ → ℝ × ℝ → ℝ), (∀ I ∈ ℱ, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I)) →
        ∀ (g₁ g₂ g₃ g₄ : ℝ → ℝ),
          (AEMeasurable g₁ volume ∧ AEMeasurable g₂ volume ∧
           AEMeasurable g₃ volume ∧ AEMeasurable g₄ volume) →
          (HasCompactSupport g₁ ∧ HasCompactSupport g₂ ∧
           HasCompactSupport g₃ ∧ HasCompactSupport g₄) →
          (∫⁻ x, ‖g₁ x‖ₑ ^ q ∂volume < ⊤ ∧ ∫⁻ x, ‖g₂ x‖ₑ ^ q ∂volume < ⊤ ∧
           ∫⁻ x, ‖g₃ x‖ₑ ^ q ∂volume < ⊤ ∧ ∫⁻ x, ‖g₄ x‖ₑ ^ q ∂volume < ⊤) →
          ∑ I ∈ ℱ, volume I * ‖admissibleTrilinearForm (ker I) g₁ g₂ g₃ g₄‖ₑ ≤ ENNReal.ofReal K *
            ∫⁻ x, maximalLp q g₁ x * maximalLp q g₂ x * maximalLp q g₃ x * maximalLp q g₄ x ∂volume)
      := rfl

@[simp, grind =] theorem hasGlobalMaximalBound_iff {b : ℕ} {c₀ C₀ q : ℝ} {N : ℕ} {K : ℝ} :
    HasGlobalMaximalBound b c₀ C₀ q N K ↔
      ∀ (𝒟 : DyadicLattice b) (ℱ : Finset (Set ℝ)),
        (∀ I ∈ ℱ, I ∈ 𝒟.intervals) → HasScaleSpread b N ℱ →
        ∀ (ker : Set ℝ → ℝ × ℝ → ℝ), (∀ I ∈ ℱ, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I)) →
        ∀ (g₁ g₂ g₃ g₄ : ℝ → ℝ),
          (AEMeasurable g₁ volume ∧ AEMeasurable g₂ volume ∧
           AEMeasurable g₃ volume ∧ AEMeasurable g₄ volume) →
          (HasCompactSupport g₁ ∧ HasCompactSupport g₂ ∧
           HasCompactSupport g₃ ∧ HasCompactSupport g₄) →
          (∫⁻ x, ‖g₁ x‖ₑ ^ q ∂volume < ⊤ ∧ ∫⁻ x, ‖g₂ x‖ₑ ^ q ∂volume < ⊤ ∧
           ∫⁻ x, ‖g₃ x‖ₑ ^ q ∂volume < ⊤ ∧ ∫⁻ x, ‖g₄ x‖ₑ ^ q ∂volume < ⊤) →
          ∑ I ∈ ℱ, volume I * ‖admissibleTrilinearForm (ker I) g₁ g₂ g₃ g₄‖ₑ ≤ ENNReal.ofReal K *
            ∫⁻ x, maximalLp q g₁ x * maximalLp q g₂ x * maximalLp q g₃ x *
              maximalLp q g₄ x ∂volume := Iff.rfl

/-- Normalized local trilinear tree bound with an arbitrarily small global maximal-function error
term across `N`-scale finite rooted subtrees. -/
def HasNormalizedLocalTrilinearBound (b : ℕ) (c₀ C₀ q : ℝ) : Prop :=
  ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ C > 0, ∀ (N : ℕ) (K : ℝ), 0 ≤ K →
    HasGlobalMaximalBound b c₀ C₀ q N K →
    ∀ (𝒟 : DyadicLattice b) (J : Set ℝ) (𝒯 : Finset (Set ℝ)),
      IsFiniteRootedSubtree 𝒟 J 𝒯 → HasScaleSpread b N 𝒯 →
      ∀ (ker : Set ℝ → ℝ × ℝ → ℝ), (∀ I ∈ 𝒯, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I)) →
      ∀ (f₁ f₂ f₃ f₄ : ℝ → ℝ),
        (AEMeasurable f₁ volume ∧ AEMeasurable f₂ volume ∧
         AEMeasurable f₃ volume ∧ AEMeasurable f₄ volume) →
        (∀ I ∈ 𝒯, intervalLpAvg q f₁ I ≤ 1 ∧ intervalLpAvg q f₂ I ≤ 1 ∧
                  intervalLpAvg q f₃ I ≤ 1 ∧ intervalLpAvg q f₄ I ≤ 1) →
        ∑ I ∈ 𝒯, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ ≤
          (ENNReal.ofReal C + ENNReal.ofReal ε * ENNReal.ofReal K) * volume J

theorem hasNormalizedLocalTrilinearBound_def (b : ℕ) (c₀ C₀ q : ℝ) :
    HasNormalizedLocalTrilinearBound b c₀ C₀ q =
      (∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ C > 0, ∀ (N : ℕ) (K : ℝ), 0 ≤ K →
        HasGlobalMaximalBound b c₀ C₀ q N K →
        ∀ (𝒟 : DyadicLattice b) (J : Set ℝ) (𝒯 : Finset (Set ℝ)),
          IsFiniteRootedSubtree 𝒟 J 𝒯 → HasScaleSpread b N 𝒯 →
          ∀ (ker : Set ℝ → ℝ × ℝ → ℝ), (∀ I ∈ 𝒯, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I)) →
          ∀ (f₁ f₂ f₃ f₄ : ℝ → ℝ),
            (AEMeasurable f₁ volume ∧ AEMeasurable f₂ volume ∧
             AEMeasurable f₃ volume ∧ AEMeasurable f₄ volume) →
            (∀ I ∈ 𝒯, intervalLpAvg q f₁ I ≤ 1 ∧ intervalLpAvg q f₂ I ≤ 1 ∧
                      intervalLpAvg q f₃ I ≤ 1 ∧ intervalLpAvg q f₄ I ≤ 1) →
            ∑ I ∈ 𝒯, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ ≤
              (ENNReal.ofReal C + ENNReal.ofReal ε * ENNReal.ofReal K) * volume J) := rfl

@[grind =] theorem hasNormalizedLocalTrilinearBound_iff {b : ℕ} {c₀ C₀ q : ℝ} :
    HasNormalizedLocalTrilinearBound b c₀ C₀ q ↔
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ C > 0, ∀ (N : ℕ) (K : ℝ), 0 ≤ K →
        HasGlobalMaximalBound b c₀ C₀ q N K →
        ∀ (𝒟 : DyadicLattice b) (J : Set ℝ) (𝒯 : Finset (Set ℝ)),
          IsFiniteRootedSubtree 𝒟 J 𝒯 → HasScaleSpread b N 𝒯 →
          ∀ (ker : Set ℝ → ℝ × ℝ → ℝ), (∀ I ∈ 𝒯, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I)) →
          ∀ (f₁ f₂ f₃ f₄ : ℝ → ℝ),
            (AEMeasurable f₁ volume ∧ AEMeasurable f₂ volume ∧
             AEMeasurable f₃ volume ∧ AEMeasurable f₄ volume) →
            (∀ I ∈ 𝒯, intervalLpAvg q f₁ I ≤ 1 ∧ intervalLpAvg q f₂ I ≤ 1 ∧
                      intervalLpAvg q f₃ I ≤ 1 ∧ intervalLpAvg q f₄ I ≤ 1) →
            ∑ I ∈ 𝒯, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ ≤
              (ENNReal.ofReal C + ENNReal.ofReal ε * ENNReal.ofReal K) * volume J := Iff.rfl

/-- Optimal `N`-generation local constant `B_N(q)` for normalized rooted subtrees. -/
noncomputable def localTreeConst (b : ℕ) (c₀ C₀ q : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨆ (𝒟 : DyadicLattice b) (J : Set ℝ) (𝒯 : Finset (Set ℝ))
    (_ : IsFiniteRootedSubtree 𝒟 J 𝒯) (_ : HasScaleSpread b N 𝒯)
    (ker : Set ℝ → ℝ × ℝ → ℝ) (_ : ∀ I ∈ 𝒯, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I))
    (f₁ : ℝ → ℝ) (f₂ : ℝ → ℝ) (f₃ : ℝ → ℝ) (f₄ : ℝ → ℝ)
    (_ : AEMeasurable f₁ volume ∧ AEMeasurable f₂ volume ∧
         AEMeasurable f₃ volume ∧ AEMeasurable f₄ volume)
    (_ : ∀ I ∈ 𝒯, intervalLpAvg q f₁ I ≤ 1 ∧ intervalLpAvg q f₂ I ≤ 1 ∧
         intervalLpAvg q f₃ I ≤ 1 ∧ intervalLpAvg q f₄ I ≤ 1),
    (∑ I ∈ 𝒯, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ) / volume J

theorem localTreeConst_def (b : ℕ) (c₀ C₀ q : ℝ) (N : ℕ) :
    localTreeConst b c₀ C₀ q N =
      ⨆ (𝒟 : DyadicLattice b) (J : Set ℝ) (𝒯 : Finset (Set ℝ))
        (_ : IsFiniteRootedSubtree 𝒟 J 𝒯) (_ : HasScaleSpread b N 𝒯)
        (ker : Set ℝ → ℝ × ℝ → ℝ) (_ : ∀ I ∈ 𝒯, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I))
        (f₁ : ℝ → ℝ) (f₂ : ℝ → ℝ) (f₃ : ℝ → ℝ) (f₄ : ℝ → ℝ)
        (_ : AEMeasurable f₁ volume ∧ AEMeasurable f₂ volume ∧
             AEMeasurable f₃ volume ∧ AEMeasurable f₄ volume)
        (_ : ∀ I ∈ 𝒯, intervalLpAvg q f₁ I ≤ 1 ∧ intervalLpAvg q f₂ I ≤ 1 ∧
             intervalLpAvg q f₃ I ≤ 1 ∧ intervalLpAvg q f₄ I ≤ 1),
        (∑ I ∈ 𝒯, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ) / volume J := rfl

/-- Every normalized `N`-scale rooted subtree sum is bounded by `localTreeConst * volume J`. -/
theorem sum_admissibleTrilinearForm_le_localTreeConst {b : ℕ} {c₀ C₀ q : ℝ} {N : ℕ}
    {𝒟 : DyadicLattice b} {J : Set ℝ} {𝒯 : Finset (Set ℝ)}
    (h𝒯 : IsFiniteRootedSubtree 𝒟 J 𝒯) (hN : HasScaleSpread b N 𝒯)
    {ker : Set ℝ → ℝ × ℝ → ℝ} (hker : ∀ I ∈ 𝒯, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I))
    {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hf : AEMeasurable f₁ volume ∧ AEMeasurable f₂ volume ∧
          AEMeasurable f₃ volume ∧ AEMeasurable f₄ volume)
    (hnorm : ∀ I ∈ 𝒯, intervalLpAvg q f₁ I ≤ 1 ∧ intervalLpAvg q f₂ I ≤ 1 ∧
                      intervalLpAvg q f₃ I ≤ 1 ∧ intervalLpAvg q f₄ I ≤ 1) :
    ∑ I ∈ 𝒯, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ ≤
      localTreeConst b c₀ C₀ q N * volume J := by
  have hJ := (h𝒯.2.1 J h𝒯.1).1
  refine (ENNReal.div_le_iff (𝒟.volume_ne_zero_of_mem_intervals hJ)
    (𝒟.volume_ne_top_of_mem_intervals hJ)).mp ?_
  rw [localTreeConst]
  exact le_iSup_of_le 𝒟 <| le_iSup_of_le J <| le_iSup_of_le 𝒯 <| le_iSup_of_le h𝒯 <|
    le_iSup_of_le hN <| le_iSup_of_le ker <| le_iSup_of_le hker <| le_iSup_of_le f₁ <|
    le_iSup_of_le f₂ <| le_iSup_of_le f₃ <| le_iSup_of_le f₄ <| le_iSup_of_le hf <|
    le_iSup_of_le hnorm le_rfl

/-- Upper-bound characterization of `localTreeConst`: any uniform normalized `N`-scale tree bound
`B` dominates `localTreeConst b c₀ C₀ q N`. -/
theorem localTreeConst_le {b : ℕ} {c₀ C₀ q : ℝ} {N : ℕ} {B : ℝ≥0∞}
    (hB : ∀ (𝒟 : DyadicLattice b) (J : Set ℝ) (𝒯 : Finset (Set ℝ)),
      IsFiniteRootedSubtree 𝒟 J 𝒯 → HasScaleSpread b N 𝒯 →
      ∀ (ker : Set ℝ → ℝ × ℝ → ℝ), (∀ I ∈ 𝒯, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I)) →
      ∀ (f₁ f₂ f₃ f₄ : ℝ → ℝ),
        (AEMeasurable f₁ volume ∧ AEMeasurable f₂ volume ∧
         AEMeasurable f₃ volume ∧ AEMeasurable f₄ volume) →
        (∀ I ∈ 𝒯, intervalLpAvg q f₁ I ≤ 1 ∧ intervalLpAvg q f₂ I ≤ 1 ∧
                  intervalLpAvg q f₃ I ≤ 1 ∧ intervalLpAvg q f₄ I ≤ 1) →
        ∑ I ∈ 𝒯, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ ≤ B * volume J) :
    localTreeConst b c₀ C₀ q N ≤ B := by
  rw [localTreeConst]
  refine iSup_le fun 𝒟 ↦ iSup_le fun J ↦ iSup_le fun 𝒯 ↦ iSup_le fun h𝒯 ↦
    iSup_le fun hN ↦ iSup_le fun ker ↦ iSup_le fun hker ↦ iSup_le fun f₁ ↦
    iSup_le fun f₂ ↦ iSup_le fun f₃ ↦ iSup_le fun f₄ ↦ iSup_le fun hf ↦
    iSup_le fun hnorm ↦ ?_
  have hJ := (h𝒯.2.1 J h𝒯.1).1
  exact (ENNReal.div_le_iff (𝒟.volume_ne_zero_of_mem_intervals hJ)
    (𝒟.volume_ne_top_of_mem_intervals hJ)).mpr (hB 𝒟 J 𝒯 h𝒯 hN ker hker f₁ f₂ f₃ f₄ hf hnorm)

end RootedSubtrees

end MeasureTheory
