module

public import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Hermite
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.BrokenSobolev
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Broken Polynomial Spaces and Clamped Biharmonic 1D Regularity

This module builds on `PaperLib.NumericalAnalysis.DiscontinuousGalerkin.BrokenSobolev` to
establish:

1. **Embedding of `C^m` functions and polynomials into `W^{m,2}(a, b)` and `IntervalHs a b s`**:
   every `f : ℝ → ℝ` with `ContDiff ℝ m f` (in particular every polynomial `P : ℝ[X]`) defines a
   canonical element of `W^{m,2}(a, b)` and `IntervalHs a b s` whose `j`-th weak derivative and
   continuous trace `intervalHsTrace hab j` agree with `iteratedDeriv j f` on `[a, b]`.
2. **Global Sobolev restriction `H^s(a, b) →ₗ[ℝ] H^s(ℰ_h)` and vanishing interior jumps**:
   restricting a global `u ∈ IntervalHs a b s` to a strict mesh `x` yields an element of
   `BrokenHs hx s` whose interior jumps `[∂^j u(x_n)]` (`1 ≤ n ≤ N - 1`) vanish whenever
   `(j : ℝ) + 1 / 2 < s`.
3. **Broken polynomial space `D_k(ℰ_h)` on a 1D mesh**:
   defined as a submodule of `BrokenHs hx s` consisting of classes agreeing on each cell `I_i` with
   a polynomial in `Polynomial.degreeLE ℝ k`, together with piecewise polynomial assembly from any
   tuple `P : Fin N → ℝ[X]` of cell polynomials of degree at most `k`, exact evaluation of
   `brokenCellTrace` as classical polynomial derivatives, linear isomorphism
   `(Fin N → Polynomial.degreeLE ℝ k) ≃ₗ[ℝ] BrokenHsPolySpace hx s k`, and
   `FiniteDimensional ℝ (BrokenHsPolySpace hx s k)`.
4. **Clamped biharmonic 1D boundary-value regularity (`u'''' = f` in `(a, b)`,
   `u(a) = u'(a) = u(b) = u'(b) = 0`)**:
   explicit Green/Hermite lifting showing that for every `f ∈ L²(a, b)` there exists a unique
   `u ∈ W^{4,2}(a, b)` with `wkpIntervalDeriv a b 4 4 u = f` and vanishing clamped endpoint traces
   at `a` and `b`, satisfying the elliptic regularity bound
   `‖u‖ ≤ clampedBiharmonicConst a b * ‖f‖`.

## Main declarations

* `wkpOfContDiff`, `wkpIntervalDeriv_wkpOfContDiff_ae_eq`, `wkpIntervalTrace_wkpOfContDiff`
* `intervalHsOfContDiff`, `intervalHsOfPolynomial`, `intervalHsTrace_intervalHsOfPolynomial`
* `brokenHsOfGlobal`, `nodeJump_brokenHsOfGlobal_interior_eq_zero`
* `brokenHsPolySubmodule`, `BrokenHsPolySpace`, `brokenPolyOfTuple`,
  `brokenCellTrace_brokenPolyOfTuple`, `brokenPolyLinearEquiv`,
  `finiteDimensional_brokenPolySpace`
* `clampedBiharmonicConst`, `existsUnique_clampedBiharmonic_wkp4`
-/

public section

noncomputable section

namespace NumericalAnalysis.DiscontinuousGalerkin

open Filter MeasureTheory PaperLib Polynomial Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal NNReal Polynomial Topology

/-! ### 1. Classical `C^m` Functions and Polynomials in `W^{m, 2}(a, b)` and `IntervalHs a b s` -/

private lemma contDiff_eval_poly (n : ℕ) (P : ℝ[X]) : ContDiff ℝ n (fun t ↦ P.eval t) := by
  induction n generalizing P with
  | zero => exact contDiff_zero.mpr P.continuous
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨P.differentiable, by simp, ?_⟩
    rw [show deriv (fun t ↦ P.eval t) = fun t ↦ P.derivative.eval t from
      funext fun t ↦ (P.hasDerivAt t).deriv]
    exact ih P.derivative

private lemma iteratedDeriv_eval_poly (j : ℕ) (P : ℝ[X]) (t : ℝ) :
    iteratedDeriv j (fun x ↦ P.eval x) t = (Polynomial.derivative^[j] P).eval t := by
  induction j generalizing P t with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ',
      show iteratedDeriv j (fun x ↦ P.eval x) = fun x ↦ (Polynomial.derivative^[j] P).eval x from
        funext fun x ↦ ih P x, Function.comp_apply]
    exact (Polynomial.hasDerivAt _ t).deriv

private lemma hasWeakLineDerivOn_of_contDiff (a b : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (v : ℝ) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f (fun t ↦ v * deriv f t) v := by
  have hF : TauCeti.HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f (fderiv ℝ f) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hf.continuous_fderiv one_ne_zero).continuousOn.locallyIntegrableOn measurableSet_Ioo)
      (fun x _ ↦ hf.differentiable one_ne_zero x)
  exact (hF.hasWeakLineDerivOn v).congr_ae_deriv (Eventually.of_forall fun t ↦ by
    have hsm := (fderiv ℝ f t).map_smul v (1 : ℝ)
    rw [smul_eq_mul, mul_one, smul_eq_mul] at hsm
    exact hsm)

private lemma exists_wkp_of_contDiff (a b : ℝ) :
    ∀ (m : ℕ) {f : ℝ → ℝ}, ContDiff ℝ m f →
      ∃ u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m,
        (TauCeti.Wkp.value m u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f
  | 0, f, hf =>
      have hmem : MemLp f 2 (volume.restrict (Ioo a b)) :=
        hf.continuous.continuousOn.memLp_restrict_of_subset_isCompact
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
      ⟨hmem.toLp f, by rw [TauCeti.Wkp.value_zero]; exact hmem.coeFn_toLp⟩
  | m + 1, f, hf => by
      have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.le_add_left 1 m)
      have hfd : ContDiff ℝ m (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
      obtain ⟨d, hd⟩ := exists_wkp_of_contDiff a b m hfd
      have hmem : MemLp f 2 (volume.restrict (Ioo a b)) :=
        hf.continuous.continuousOn.memLp_restrict_of_subset_isCompact
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
      refine TauCeti.Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn m hmem
        (fun v ↦ v • d) fun v ↦ ?_
      rw [TauCeti.Wkp.value_smul]
      exact (hasWeakLineDerivOn_of_contDiff a b hf1 v).congr_ae_deriv
        ((hd.const_smul v).symm.trans (Lp.coeFn_smul v _).symm)

/-- Canonical `W^{m, 2}(a, b)` class induced by a `C^m` function `f : ℝ → ℝ`. -/
noncomputable def wkpOfContDiff (a b : ℝ) (m : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ m f) :
    TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m :=
  (exists_wkp_of_contDiff a b m hf).choose

theorem wkpOfContDiff_value_ae_eq (a b : ℝ) (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ m f) :
    (TauCeti.Wkp.value m (wkpOfContDiff a b m f hf) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f :=
  (exists_wkp_of_contDiff a b m hf).choose_spec

/-- The `j`-th scalar weak derivative of `wkpOfContDiff a b m f hf` (`j ≤ m`) agrees almost
everywhere on `(a, b)` with the classical `iteratedDeriv j f`. -/
theorem wkpIntervalDeriv_wkpOfContDiff_ae_eq (a b : ℝ) :
    ∀ (m j : ℕ) (_ : j ≤ m) {f : ℝ → ℝ} (hf : ContDiff ℝ m f),
      (wkpIntervalDeriv a b m j (wkpOfContDiff a b m f hf) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo a b)] iteratedDeriv j f
  | m, 0, _, f, hf => by
      rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, iteratedDeriv_zero]
      exact wkpOfContDiff_value_ae_eq a b m hf
  | m + 1, j + 1, hjm, f, hf => by
      have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.le_add_left 1 m)
      have hfd : ContDiff ℝ m (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
      have hstep : wkpIntervalDerivStep a b m (wkpOfContDiff a b (m + 1) f hf) =
          wkpOfContDiff a b m (deriv f) hfd := by
        apply TauCeti.Wkp.ext m; apply Lp.ext
        have hw1 := hasWeakLineDerivOn_wkpIntervalDerivStep a b m (wkpOfContDiff a b (m + 1) f hf)
        have hw2 := hasWeakLineDerivOn_of_contDiff a b hf1 1
        have heq_d := (hw1.congr_ae (wkpOfContDiff_value_ae_eq a b (m + 1) hf)).ae_eq hw2
        have hone : (fun t ↦ (1 : ℝ) * deriv f t) =ᵐ[volume.restrict (Ioo a b)] deriv f :=
          Eventually.of_forall fun t ↦ one_mul (deriv f t)
        exact heq_d.trans (hone.trans (wkpOfContDiff_value_ae_eq a b m hfd).symm)
      rw [wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hstep,
        iteratedDeriv_succ']
      exact wkpIntervalDeriv_wkpOfContDiff_ae_eq a b m j (Nat.le_of_succ_le_succ hjm) hfd

private lemma continuousMap_eq_of_projIcc_ae_eq {a b : ℝ} (hab : a < b) {w₁ w₂ : C(Icc a b, ℝ)}
    (hae_eq : (fun t ↦ w₁ (projIcc a b hab.le t)) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ w₂ (projIcc a b hab.le t)) (p : Icc a b) :
    w₁ p = w₂ p := by
  have heq_Ioo : EqOn (fun t ↦ w₁ (projIcc a b hab.le t))
      (fun t ↦ w₂ (projIcc a b hab.le t)) (Ioo a b) :=
    Measure.eqOn_open_of_ae_eq hae_eq isOpen_Ioo
      (w₁.continuous.comp continuous_projIcc).continuousOn
      (w₂.continuous.comp continuous_projIcc).continuousOn
  have heq_cl := heq_Ioo.closure
    (w₁.continuous.comp continuous_projIcc) (w₂.continuous.comp continuous_projIcc)
  rw [closure_Ioo hab.ne] at heq_cl
  simpa [projIcc_of_mem hab.le p.2] using heq_cl p.2

/-- For `a < b` and `j < m`, the trace `wkpIntervalTrace hab m j (wkpOfContDiff a b m f hf)`
equals `(x : Icc a b) ↦ iteratedDeriv j f x` everywhere on `[a, b]`. -/
theorem wkpIntervalTrace_wkpOfContDiff {a b : ℝ} (hab : a < b) (m j : ℕ) (hjm : j < m)
    {f : ℝ → ℝ} (hf : ContDiff ℝ m f) (p : Icc a b) :
    wkpIntervalTrace hab m j (wkpOfContDiff a b m f hf) p = iteratedDeriv j f p.1 := by
  let w₁ := wkpIntervalTrace hab m j (wkpOfContDiff a b m f hf)
  have hcont_it : Continuous (iteratedDeriv j f) :=
    hf.continuous_iteratedDeriv j (by exact_mod_cast hjm.le)
  let w₂ : C(Icc a b, ℝ) := ⟨fun q ↦ iteratedDeriv j f q.1, hcont_it.comp continuous_subtype_val⟩
  have hae1 := wkpIntervalDeriv_ae_eq_wkpIntervalTrace hab m j hjm (wkpOfContDiff a b m f hf)
  have hae2 := wkpIntervalDeriv_wkpOfContDiff_ae_eq a b m j hjm.le hf
  have hae_eq : (fun t ↦ w₁ (projIcc a b hab.le t)) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ w₂ (projIcc a b hab.le t) := by
    filter_upwards [hae1.symm.trans hae2, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem hab.le (Ioo_subset_Icc_self htI)]; rfl
  exact continuousMap_eq_of_projIcc_ae_eq hab hae_eq p

private lemma slobodeckijEnergy1D_lt_top_of_contDiff {σ a b : ℝ} (hσ : σ < 1)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    FiniteElement.slobodeckijEnergy1D σ a b g < ⊤ := by
  rcases le_or_gt b a with hba | hlt
  · simp [FiniteElement.slobodeckijEnergy1D_def, Ioo_eq_empty_of_le hba]
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      (hg.continuous_deriv le_rfl).continuousOn
    let L : ℝ := max M 0
    have hL : 0 ≤ L := le_max_right _ _
    have hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ L * |x - y| := by
      intro x hx y hy
      rcases le_total x y with hxy | hyx
      · have hd : ∀ t ∈ Icc x y, HasDerivWithinAt g (deriv g t) (Icc x y) t := fun t _ ↦
          (hg.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt
        have hbd : ∀ t ∈ Ico x y, ‖deriv g t‖ ≤ L := fun t ht ↦
          (hM t ⟨hx.1.trans ht.1, ht.2.le.trans hy.2⟩).trans (le_max_left _ _)
        have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hd hbd y ⟨hxy, le_rfl⟩
        rw [Real.norm_eq_abs] at hmv
        rwa [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      · have hd : ∀ t ∈ Icc y x, HasDerivWithinAt g (deriv g t) (Icc y x) t := fun t _ ↦
          (hg.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt
        have hbd : ∀ t ∈ Ico y x, ‖deriv g t‖ ≤ L := fun t ht ↦
          (hM t ⟨hy.1.trans ht.1, ht.2.le.trans hx.2⟩).trans (le_max_left _ _)
        have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hd hbd x ⟨hyx, le_rfl⟩
        rw [Real.norm_eq_abs] at hmv
        rwa [abs_of_nonneg (sub_nonneg.mpr hyx)]
    have hpt : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b,
        ‖g x - g y‖ₑ ^ 2 / ENNReal.ofReal (|x - y| ^ (1 + 2 * σ)) ≤
          ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (|x - y| ^ (1 - 2 * σ)) := by
      intro x hx y hy
      by_cases hxy : x = y
      · subst hxy; simp
      · have hd_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
        have hsq : |g x - g y| ^ 2 ≤ L ^ 2 * |x - y| ^ 2 := by
          have hl := hlip x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy)
          nlinarith [abs_nonneg (g x - g y)]
        have hdiv : |g x - g y| ^ 2 / |x - y| ^ (1 + 2 * σ) ≤
            L ^ 2 * |x - y| ^ (1 - 2 * σ) := by
          rw [div_le_iff₀ (Real.rpow_pos_of_pos hd_pos _), mul_assoc,
            ← Real.rpow_add hd_pos]
          convert hsq using 2
          have : (1 - 2 * σ) + (1 + 2 * σ) = (2 : ℝ) := by ring
          rw [this, Real.rpow_two]
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
          ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hd_pos _),
          ← ENNReal.ofReal_mul (sq_nonneg L)]
        exact ENNReal.ofReal_le_ofReal hdiv
    have h2s : 0 < 2 - 2 * σ := by linarith
    have h1eq : 1 - 2 * σ + 1 = 2 - 2 * σ := by ring
    let B : ℝ := 2 * (b - a) ^ (2 - 2 * σ) / (2 - 2 * σ)
    have hinner : ∀ x ∈ Ioo a b,
        ∫⁻ y in Ioo a b, ENNReal.ofReal (|x - y| ^ (1 - 2 * σ)) ≤ ENNReal.ofReal B := by
      intro x hx
      have hsub_union : Ioo a b = (Ioo a x ∪ {x}) ∪ Ioo x b := by
        ext y; simp only [mem_Ioo, mem_union, mem_singleton_iff]
        constructor
        · intro ⟨hya, hyb⟩
          rcases lt_trichotomy y x with hyx | rfl | hxy
          · exact Or.inl (Or.inl ⟨hya, hyx⟩)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨hxy, hyb⟩
        · rintro ((⟨hya, hyx⟩ | rfl) | ⟨hxy, hyb⟩)
          · exact ⟨hya, hyx.trans hx.2⟩
          · exact hx
          · exact ⟨hx.1.trans hxy, hyb⟩
      have h2s_gt : -1 < 1 - 2 * σ := by linarith
      have hint1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (1 - 2 * σ)) volume 0 (x - a) :=
        intervalIntegral.intervalIntegrable_rpow' h2s_gt
      have hint2 : IntervalIntegrable (fun u : ℝ ↦ u ^ (1 - 2 * σ)) volume 0 (b - x) :=
        intervalIntegral.intervalIntegrable_rpow' h2s_gt
      have hleft : ∫⁻ y in Ioo a x, ENNReal.ofReal (|x - y| ^ (1 - 2 * σ)) ≤
          ENNReal.ofReal ((b - a) ^ (2 - 2 * σ) / (2 - 2 * σ)) := by
        have hxa : 0 < x - a := sub_pos.mpr hx.1
        have heq_on : ∀ y ∈ Ioo a x,
            ENNReal.ofReal (|x - y| ^ (1 - 2 * σ)) = ENNReal.ofReal ((x - y) ^ (1 - 2 * σ)) :=
          fun y hy ↦ by rw [abs_of_pos (sub_pos.mpr hy.2)]
        rw [setLIntegral_congr_fun measurableSet_Ioo heq_on]
        have hint_sub : IntegrableOn (fun y ↦ (x - y) ^ (1 - 2 * σ)) (Ioo a x) volume := by
          rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
            ← intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le]
          exact (by simpa using hint1.comp_sub_left x :
            IntervalIntegrable (fun y ↦ (x - y) ^ (1 - 2 * σ)) volume x a).symm
        rw [← ofReal_integral_eq_lintegral_ofReal hint_sub
          (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦
            Real.rpow_nonneg (sub_pos.mpr hy.2).le _),
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1.le]
        have hcv := intervalIntegral.integral_comp_sub_left
          (fun u : ℝ ↦ u ^ (1 - 2 * σ)) x (a := a) (b := x)
        rw [sub_self] at hcv
        rw [hcv, integral_rpow (Or.inl h2s_gt), h1eq, Real.zero_rpow h2s.ne', sub_zero]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hxa.le (by linarith [hx.2]) h2s.le) h2s.le)
      have hright : ∫⁻ y in Ioo x b, ENNReal.ofReal (|x - y| ^ (1 - 2 * σ)) ≤
          ENNReal.ofReal ((b - a) ^ (2 - 2 * σ) / (2 - 2 * σ)) := by
        have hbx : 0 < b - x := sub_pos.mpr hx.2
        have heq_on : ∀ y ∈ Ioo x b,
            ENNReal.ofReal (|x - y| ^ (1 - 2 * σ)) = ENNReal.ofReal ((y - x) ^ (1 - 2 * σ)) :=
          fun y hy ↦ by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hy.1)]
        rw [setLIntegral_congr_fun measurableSet_Ioo heq_on]
        have hint_sub : IntegrableOn (fun y ↦ (y - x) ^ (1 - 2 * σ)) (Ioo x b) volume := by
          rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
            ← intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2.le]
          simpa using hint2.comp_sub_right x
        rw [← ofReal_integral_eq_lintegral_ofReal hint_sub
          (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦
            Real.rpow_nonneg (sub_pos.mpr hy.1).le _),
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.2.le]
        have hcv := intervalIntegral.integral_comp_sub_right
          (fun u : ℝ ↦ u ^ (1 - 2 * σ)) x (a := x) (b := b)
        rw [sub_self] at hcv
        rw [hcv, integral_rpow (Or.inl h2s_gt), h1eq, Real.zero_rpow h2s.ne', sub_zero]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hbx.le (by linarith [hx.1]) h2s.le) h2s.le)
      have hsing : ∫⁻ y in ({x} : Set ℝ), ENNReal.ofReal (|x - y| ^ (1 - 2 * σ)) = 0 := by simp
      have hle_u1 := lintegral_union_le
        (μ := volume) (fun y ↦ ENNReal.ofReal (|x - y| ^ (1 - 2 * σ))) (Ioo a x ∪ {x}) (Ioo x b)
      have hle_u2 := lintegral_union_le
        (μ := volume) (fun y ↦ ENNReal.ofReal (|x - y| ^ (1 - 2 * σ))) (Ioo a x) {x}
      rw [hsing, add_zero] at hle_u2
      rw [hsub_union]
      refine hle_u1.trans ((add_le_add hle_u2 le_rfl).trans ((add_le_add hleft hright).trans_eq ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact congrArg ENNReal.ofReal (by dsimp [B]; ring)
    rw [FiniteElement.slobodeckijEnergy1D_def]
    have houter : ∫⁻ x in Ioo a b, ∫⁻ y in Ioo a b,
        ‖g x - g y‖ₑ ^ 2 / ENNReal.ofReal (|x - y| ^ (1 + 2 * σ)) ≤
        ∫⁻ _ in Ioo a b, ENNReal.ofReal (L ^ 2) * ENNReal.ofReal B := by
      refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
      calc ∫⁻ y in Ioo a b, ‖g x - g y‖ₑ ^ 2 / ENNReal.ofReal (|x - y| ^ (1 + 2 * σ))
          ≤ ∫⁻ y in Ioo a b, ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (|x - y| ^ (1 - 2 * σ)) :=
            setLIntegral_mono' measurableSet_Ioo fun y hy ↦ hpt x hx y hy
        _ = ENNReal.ofReal (L ^ 2) * ∫⁻ y in Ioo a b, ENNReal.ofReal (|x - y| ^ (1 - 2 * σ)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (L ^ 2) * ENNReal.ofReal B := mul_le_mul_right (hinner x hx) _
    refine houter.trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (by simp [Real.volume_Ioo])

private lemma contDiff_one_iteratedDeriv :
    ∀ (k : ℕ) {f : ℝ → ℝ}, ContDiff ℝ (k + 1 : ℕ) f → ContDiff ℝ 1 (iteratedDeriv k f)
  | 0, f, hf => by simpa using hf
  | k + 1, f, hf => by
      rw [iteratedDeriv_succ']
      exact contDiff_one_iteratedDeriv k (contDiff_succ_iff_deriv.mp hf).2.2

/-- Canonical `IntervalHs a b s` element induced by `f : ℝ → ℝ` with `ContDiff ℝ (⌊s⌋₊ + 1) f`. -/
noncomputable def intervalHsOfContDiff (a b s : ℝ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⌊s⌋₊ + 1 : ℕ) f) : IntervalHs a b s :=
  ⟨wkpOfContDiff a b ⌊s⌋₊ f (hf.of_le (by exact_mod_cast Nat.le_succ ⌊s⌋₊)), by
    rw [mem_intervalHsSubmodule_iff]
    by_cases h0 : Int.fract s = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have hae := wkpIntervalDeriv_wkpOfContDiff_ae_eq a b ⌊s⌋₊ ⌊s⌋₊ le_rfl
        (hf.of_le (by exact_mod_cast Nat.le_succ ⌊s⌋₊))
      rw [slobodeckijEnergy1D_congr_ae hae]
      exact slobodeckijEnergy1D_lt_top_of_contDiff (Int.fract_lt_one s)
        (contDiff_one_iteratedDeriv ⌊s⌋₊ hf)⟩

/-- Canonical `IntervalHs a b s` element induced by a polynomial `P : ℝ[X]`. -/
noncomputable def intervalHsOfPolynomial (a b s : ℝ) (P : ℝ[X]) : IntervalHs a b s :=
  intervalHsOfContDiff a b s (fun t ↦ P.eval t) (contDiff_eval_poly _ P)

theorem intervalHsOfPolynomial_value_ae_eq (a b s : ℝ) (P : ℝ[X]) :
    (TauCeti.Wkp.value ⌊s⌋₊ (intervalHsOfPolynomial a b s P).1 : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo a b)] fun t ↦ P.eval t :=
  wkpOfContDiff_value_ae_eq a b ⌊s⌋₊
    ((contDiff_eval_poly (⌊s⌋₊ + 1) P).of_le (by exact_mod_cast Nat.le_succ ⌊s⌋₊))

/-- For `(j : ℝ) + 1 / 2 < s` (`0 ≤ s`) and `a < b`, `intervalHsTrace` of `intervalHsOfContDiff`
evaluates to `iteratedDeriv j f`. -/
theorem intervalHsTrace_intervalHsOfContDiff {a b : ℝ} (hab : a < b) {s : ℝ} (hs : 0 ≤ s)
    {j : ℕ} (hj : (j : ℝ) + 1 / 2 < s) {f : ℝ → ℝ} (hf : ContDiff ℝ (⌊s⌋₊ + 1 : ℕ) f)
    (p : Icc a b) :
    intervalHsTrace hab j (intervalHsOfContDiff a b s f hf) p = iteratedDeriv j f p.1 := by
  have hj_le : j ≤ ⌊s⌋₊ := by
    have hfl := Int.floor_add_fract s
    have hnat : (⌊s⌋ : ℝ) = (⌊s⌋₊ : ℝ) := by
      exact_mod_cast (Int.natCast_floor_eq_floor hs).symm
    have hlt1 : Int.fract s < 1 := Int.fract_lt_one s
    have hlt : (j : ℝ) < (⌊s⌋₊ : ℝ) + 1 := by linarith
    have hjlt : j < ⌊s⌋₊ + 1 := by exact_mod_cast hlt
    omega
  let w₁ := intervalHsTrace hab j (intervalHsOfContDiff a b s f hf)
  have hcont_it : Continuous (iteratedDeriv j f) :=
    hf.continuous_iteratedDeriv j (by exact_mod_cast hj_le.trans (Nat.le_succ _))
  let w₂ : C(Icc a b, ℝ) := ⟨fun q ↦ iteratedDeriv j f q.1, hcont_it.comp continuous_subtype_val⟩
  have hae1 := wkpIntervalDeriv_ae_eq_intervalHsTrace hab hs hj (intervalHsOfContDiff a b s f hf)
  have hae2 := wkpIntervalDeriv_wkpOfContDiff_ae_eq a b ⌊s⌋₊ j hj_le
    (hf.of_le (by exact_mod_cast Nat.le_succ ⌊s⌋₊))
  have hae_eq : (fun t ↦ w₁ (projIcc a b hab.le t)) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ w₂ (projIcc a b hab.le t) := by
    filter_upwards [hae1.symm.trans hae2, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem hab.le (Ioo_subset_Icc_self htI)]; rfl
  exact continuousMap_eq_of_projIcc_ae_eq hab hae_eq p

/-- Trace evaluation of `intervalHsOfPolynomial` as `(Polynomial.derivative^[j] P).eval`. -/
theorem intervalHsTrace_intervalHsOfPolynomial {a b : ℝ} (hab : a < b) {s : ℝ} (hs : 0 ≤ s)
    {j : ℕ} (hj : (j : ℝ) + 1 / 2 < s) (P : ℝ[X]) (p : Icc a b) :
    intervalHsTrace hab j (intervalHsOfPolynomial a b s P) p =
      (Polynomial.derivative^[j] P).eval p.1 := by
  rw [intervalHsOfPolynomial,
    intervalHsTrace_intervalHsOfContDiff hab hs hj (contDiff_eval_poly _ P),
    iteratedDeriv_eval_poly]

/-! ### 2. Global Sobolev Restriction `H^s(a, b) →ₗ[ℝ] H^s(ℰ_h)` and Vanishing Interior Jumps -/

private lemma wkpIntervalDerivStep_restrictL {a b c d : ℝ} (hca : a ≤ c) (hdb : d ≤ b) :
    ∀ (k : ℕ) (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + 1)),
      wkpIntervalDerivStep c d k
        (TauCeti.Wkp.restrictL (show (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ from
          Ioo_subset_Ioo hca hdb) (k + 1) u) =
        TauCeti.Wkp.restrictL (show (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ from
          Ioo_subset_Ioo hca hdb) k (wkpIntervalDerivStep a b k u) := by
  intro k u
  let hU : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ := Ioo_subset_Ioo hca hdb
  apply TauCeti.Wkp.ext k; apply Lp.ext
  have hw1 := hasWeakLineDerivOn_wkpIntervalDerivStep c d k (TauCeti.Wkp.restrictL hU (k + 1) u)
  have hw2 := (hasWeakLineDerivOn_wkpIntervalDerivStep a b k u).mono hU
  have hv_ae := TauCeti.Wkp.value_restrictL_ae hU (k + 1) u
  have hd_ae := TauCeti.Wkp.value_restrictL_ae hU k (wkpIntervalDerivStep a b k u)
  exact ((hw1.congr_ae hv_ae).ae_eq hw2).trans hd_ae.symm

private lemma wkpIntervalDeriv_restrictL_ae {a b c d : ℝ} (hca : a ≤ c) (hdb : d ≤ b) :
    ∀ (m j : ℕ) (_ : j ≤ m) (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m),
      (wkpIntervalDeriv c d m j
        (TauCeti.Wkp.restrictL (show (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ from
          Ioo_subset_Ioo hca hdb) m u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c d)]
        wkpIntervalDeriv a b m j u
  | m, 0, _, u => by
      rw [wkpIntervalDeriv_zero, wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply,
        TauCeti.Wkp.valueL_apply]
      exact TauCeti.Wkp.value_restrictL_ae (Ioo_subset_Ioo hca hdb) m u
  | m + 1, j + 1, hjm, u => by
      rw [wkpIntervalDeriv_succ_succ, wkpIntervalDeriv_succ_succ,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        wkpIntervalDerivStep_restrictL hca hdb m u]
      exact wkpIntervalDeriv_restrictL_ae hca hdb m j (Nat.le_of_succ_le_succ hjm) _

/-- Restriction of `IntervalHs a b s` to a subinterval `(c, d) ⊆ (a, b)`. -/
noncomputable def intervalHsRestrict {a b c d : ℝ} (hca : a ≤ c) (hdb : d ≤ b) (s : ℝ) :
    IntervalHs a b s →ₗ[ℝ] IntervalHs c d s where
  toFun u :=
    ⟨TauCeti.Wkp.restrictL (show (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ from
        Ioo_subset_Ioo hca hdb) ⌊s⌋₊ u.1, by
      rw [mem_intervalHsSubmodule_iff]
      rcases (mem_intervalHsSubmodule_iff.mp u.2) with h0 | hslob
      · exact Or.inl h0
      · refine Or.inr ?_
        have hae := wkpIntervalDeriv_restrictL_ae hca hdb ⌊s⌋₊ ⌊s⌋₊ le_rfl u.1
        rw [slobodeckijEnergy1D_congr_ae hae]
        exact (FiniteElement.slobodeckijEnergy1D_mono hca hdb _).trans_lt hslob⟩
  map_add' _ _ := Subtype.ext (by simp [AddMemClass.coe_add])
  map_smul' _ _ := Subtype.ext (by simp [SetLike.val_smul])

theorem intervalHsTrace_intervalHsRestrict {a b c d : ℝ} (hca : a ≤ c) (hcd : c < d)
    (hdb : d ≤ b) {s : ℝ} (hs : 0 ≤ s) {j : ℕ} (hj : (j : ℝ) + 1 / 2 < s)
    (u : IntervalHs a b s) (p : Icc c d) :
    intervalHsTrace hcd j (intervalHsRestrict hca hdb s u) p =
      intervalHsTrace (lt_of_le_of_lt hca (lt_of_lt_of_le hcd hdb)) j u
        ⟨p.1, ⟨hca.trans p.2.1, p.2.2.trans hdb⟩⟩ := by
  have hab : a < b := lt_of_le_of_lt hca (lt_of_lt_of_le hcd hdb)
  have hj_le : j ≤ ⌊s⌋₊ := by
    have hfl := Int.floor_add_fract s
    have hnat : (⌊s⌋ : ℝ) = (⌊s⌋₊ : ℝ) := by
      exact_mod_cast (Int.natCast_floor_eq_floor hs).symm
    have hlt1 : Int.fract s < 1 := Int.fract_lt_one s
    have hlt : (j : ℝ) < (⌊s⌋₊ : ℝ) + 1 := by linarith
    have hjlt : j < ⌊s⌋₊ + 1 := by exact_mod_cast hlt
    omega
  let w₁ := intervalHsTrace hcd j (intervalHsRestrict hca hdb s u)
  let w_glob := intervalHsTrace hab j u
  let emb : C(Icc c d, Icc a b) :=
    ⟨fun q ↦ ⟨q.1, ⟨hca.trans q.2.1, q.2.2.trans hdb⟩⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  let w₂ : C(Icc c d, ℝ) := w_glob.comp emb
  have hae_loc := wkpIntervalDeriv_ae_eq_intervalHsTrace hcd hs hj (intervalHsRestrict hca hdb s u)
  have hae_glob := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hca hdb)
    (wkpIntervalDeriv_ae_eq_intervalHsTrace hab hs hj u)
  have hae_rest := wkpIntervalDeriv_restrictL_ae hca hdb ⌊s⌋₊ j hj_le u.1
  have hae_eq : (fun t ↦ w₁ (projIcc c d hcd.le t)) =ᵐ[volume.restrict (Ioo c d)]
      fun t ↦ w₂ (projIcc c d hcd.le t) := by
    filter_upwards [hae_loc.symm.trans (hae_rest.trans hae_glob),
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht]
    have ht_cd : t ∈ Icc c d := Ioo_subset_Icc_self htI
    have ht_ab : t ∈ Icc a b := ⟨hca.trans ht_cd.1, ht_cd.2.trans hdb⟩
    change w_glob (projIcc a b hab.le t) = w_glob (emb (projIcc c d hcd.le t))
    congr 1; ext
    simp [emb, projIcc_of_mem hab.le ht_ab, projIcc_of_mem hcd.le ht_cd]
  exact continuousMap_eq_of_projIcc_ae_eq hcd hae_eq p

private lemma node_castSucc_ge_a {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (i : Fin N) :
    a ≤ x i.castSucc :=
  (hx.isIntervalSubdivision.mem_Icc i.castSucc).1

private lemma node_succ_le_b {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (i : Fin N) :
    x i.succ ≤ b :=
  (hx.isIntervalSubdivision.mem_Icc i.succ).2

/-- Canonical linear embedding `H^s(a, b) →ₗ[ℝ] H^s(ℰ_h)` restricting a global Sobolev function
to a strict interval subdivision `x`. -/
noncomputable def brokenHsOfGlobal {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (s : ℝ) :
    IntervalHs a b s →ₗ[ℝ] BrokenHs hx s where
  toFun u :=
    ⟨TauCeti.Wkp.value ⌊s⌋₊ u.1, by
      rw [mem_brokenHsSubmodule_iff]
      intro i
      rw [memIntervalHs_iff]
      exact ⟨intervalHsRestrict (hx.isIntervalSubdivision.mem_Icc i.castSucc).1
          (hx.isIntervalSubdivision.mem_Icc i.succ).2 s u,
        TauCeti.Wkp.value_restrictL_ae
          (show (⟨Ioo (x i.castSucc) (x i.succ), isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ from
            Ioo_subset_Ioo (hx.isIntervalSubdivision.mem_Icc i.castSucc).1
              (hx.isIntervalSubdivision.mem_Icc i.succ).2) ⌊s⌋₊ u.1⟩⟩
  map_add' u₁ u₂ := by
    apply Subtype.ext
    change TauCeti.Wkp.value ⌊s⌋₊ (u₁ + u₂).1 =
      TauCeti.Wkp.value ⌊s⌋₊ u₁.1 + TauCeti.Wkp.value ⌊s⌋₊ u₂.1
    rw [AddMemClass.coe_add, TauCeti.Wkp.value_add]
  map_smul' c u := by
    apply Subtype.ext
    change TauCeti.Wkp.value ⌊s⌋₊ (c • u).1 = c • TauCeti.Wkp.value ⌊s⌋₊ u.1
    rw [SetLike.val_smul, TauCeti.Wkp.value_smul]

@[simp]
theorem brokenCell_brokenHsOfGlobal {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (u : IntervalHs a b s) (i : Fin N) :
    brokenCell hx i (brokenHsOfGlobal hx s u) =
      intervalHsRestrict (hx.isIntervalSubdivision.mem_Icc i.castSucc).1
        (hx.isIntervalSubdivision.mem_Icc i.succ).2 s u :=
  intervalHs_witness_unique (brokenCell_value_ae_eq hx i _)
    (TauCeti.Wkp.value_restrictL_ae
      (show (⟨Ioo (x i.castSucc) (x i.succ), isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ from
        Ioo_subset_Ioo (hx.isIntervalSubdivision.mem_Icc i.castSucc).1
          (hx.isIntervalSubdivision.mem_Icc i.succ).2) ⌊s⌋₊ u.1)

/-- Vanishing of all interior jumps `[∂^j u(x_n)] = 0` (`0 < n < N`) for any global Sobolev
element `u ∈ IntervalHs a b s` whenever `(j : ℝ) + 1 / 2 < s` and `0 ≤ s`. -/
theorem nodeJump_brokenHsOfGlobal_interior_eq_zero {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 0 ≤ s)
    {j : ℕ} (hj : (j : ℝ) + 1 / 2 < s) (u : IntervalHs a b s)
    (n : Fin (N + 1)) (hn0 : 0 < n.1) (hnN : n.1 < N) :
    nodeJump hx j n (brokenHsOfGlobal hx s u) = 0 := by
  have hn_ne : n.1 ≠ 0 := hn0.ne'
  let iL : Fin N := ⟨n.1 - 1, by omega⟩
  let iR : Fin N := ⟨n.1, hnN⟩
  rw [nodeJump_def]
  simp only [hn_ne, ↓reduceDIte, hnN, LinearMap.sub_apply]
  rw [brokenTraceLeft_apply, brokenTraceRight_apply, brokenCellTrace_def, brokenCellTrace_def,
    LinearMap.comp_apply, LinearMap.comp_apply, brokenCell_brokenHsOfGlobal,
    brokenCell_brokenHsOfGlobal,
    intervalHsTrace_intervalHsRestrict (node_castSucc_ge_a hx iL)
      (hx.apply_castSucc_lt_succ iL) (node_succ_le_b hx iL) hs hj,
    intervalHsTrace_intervalHsRestrict (node_castSucc_ge_a hx iR)
      (hx.apply_castSucc_lt_succ iR) (node_succ_le_b hx iR) hs hj]
  have hval_eq : x iL.succ = x iR.castSucc := by
    congr 1; ext; dsimp [iL, iR]; omega
  exact sub_eq_zero.mpr (congrArg (intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) j u)
    (Subtype.ext hval_eq))

/-! ### 3. Broken Polynomial Space `D_k(ℰ_h)` on a 1D Mesh -/

/-- Broken polynomial submodule `D_k(ℰ_h) ≤ BrokenHs hx s` consisting of broken Sobolev classes
whose restriction to each cell `I_i` is represented by a polynomial of degree at most `k`. -/
noncomputable def brokenHsPolySubmodule {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (s : ℝ) (k : ℕ) :
    Submodule ℝ (BrokenHs hx s) where
  carrier := {v | ∀ i : Fin N, ∃ P ∈ Polynomial.degreeLE ℝ k,
    brokenCell hx i v = intervalHsOfPolynomial (x i.castSucc) (x i.succ) s P}
  zero_mem' i := ⟨0, zero_mem _, by
    rw [map_zero]
    refine intervalHs_witness_unique ?_ (intervalHsOfPolynomial_value_ae_eq _ _ s 0)
    rw [ZeroMemClass.coe_zero, ← TauCeti.Wkp.valueL_apply, map_zero]
    exact (Lp.coeFn_zero ℝ 2 _).trans (Eventually.of_forall fun _ ↦ by simp)⟩
  add_mem' {v₁ v₂} hv₁ hv₂ i := by
    obtain ⟨P₁, hP₁, heq₁⟩ := hv₁ i
    obtain ⟨P₂, hP₂, heq₂⟩ := hv₂ i
    refine ⟨P₁ + P₂, add_mem hP₁ hP₂, ?_⟩
    rw [map_add, heq₁, heq₂]
    refine intervalHs_witness_unique ?_ (intervalHsOfPolynomial_value_ae_eq _ _ s (P₁ + P₂))
    rw [AddMemClass.coe_add, TauCeti.Wkp.value_add]
    exact (Lp.coeFn_add _ _).trans (((intervalHsOfPolynomial_value_ae_eq _ _ s P₁).add
      (intervalHsOfPolynomial_value_ae_eq _ _ s P₂)).trans
      (Eventually.of_forall fun t ↦ (Polynomial.eval_add (p := P₁) (q := P₂) (x := t)).symm))
  smul_mem' c {v} hv i := by
    obtain ⟨P, hP, heq⟩ := hv i
    refine ⟨c • P, Submodule.smul_mem _ c hP, ?_⟩
    rw [map_smul, heq]
    refine intervalHs_witness_unique ?_ (intervalHsOfPolynomial_value_ae_eq _ _ s (c • P))
    rw [SetLike.val_smul, TauCeti.Wkp.value_smul]
    exact (Lp.coeFn_smul c _).trans
      (((intervalHsOfPolynomial_value_ae_eq _ _ s P).const_smul c).trans
        (Eventually.of_forall fun t ↦ (Polynomial.eval_smul c P t).symm))

/-- Broken polynomial space `D_k(ℰ_h)` of piecewise polynomials of degree at most `k`. -/
abbrev BrokenHsPolySpace {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (s : ℝ) (k : ℕ) : Type :=
  brokenHsPolySubmodule hx s k

private def piecewisePolyRaw {N : ℕ} (x : Fin (N + 1) → ℝ) (P : Fin N → ℝ[X]) (t : ℝ) : ℝ :=
  ∑ i : Fin N, (Ioo (x i.castSucc) (x i.succ)).indicator (fun y ↦ (P i).eval y) t

private lemma piecewisePolyRaw_memLp {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (_ : Order.IsStrictIntervalSubdivision x a b) (P : Fin N → ℝ[X]) :
    MemLp (piecewisePolyRaw x P) 2 (volume.restrict (Ioo a b)) := by
  have hsum : ∀ s : Finset (Fin N),
      MemLp (fun t ↦ ∑ i ∈ s, (Ioo (x i.castSucc) (x i.succ)).indicator
        (fun y ↦ (P i).eval y) t) 2 (volume.restrict (Ioo a b)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
        have hmem : MemLp (fun y ↦ (P j).eval y) 2 (volume.restrict (Ioo a b)) :=
          (P j).continuous.continuousOn.memLp_restrict_of_subset_isCompact
            isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
        have hsum_eq : (fun t ↦ ∑ i ∈ insert j s, (Ioo (x i.castSucc) (x i.succ)).indicator
            (fun y ↦ (P i).eval y) t) =
            (Ioo (x j.castSucc) (x j.succ)).indicator (fun y ↦ (P j).eval y) +
              fun t ↦ ∑ i ∈ s, (Ioo (x i.castSucc) (x i.succ)).indicator
                (fun y ↦ (P i).eval y) t :=
          funext fun t ↦ Finset.sum_insert hj
        rw [hsum_eq]
        exact (MemLp.indicator measurableSet_Ioo.nullMeasurableSet hmem).add ih
  exact hsum Finset.univ

private lemma piecewisePolyRaw_eqOn_cell {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (P : Fin N → ℝ[X]) (i : Fin N) :
    EqOn (piecewisePolyRaw x P) (fun t ↦ (P i).eval t) (Ioo (x i.castSucc) (x i.succ)) := by
  intro t ht
  unfold piecewisePolyRaw
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem ht _
  · intro j _ hji
    refine indicator_of_notMem (fun htj ↦ ?_) _
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · have hle : j.succ ≤ i.castSucc := by
        rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
        rw [Fin.lt_def] at hlt; omega
      exact lt_irrefl t ((htj.2.trans_le (hx.isIntervalSubdivision.monotone hle)).trans ht.1)
    · have hle : i.succ ≤ j.castSucc := by
        rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
        rw [Fin.lt_def] at hgt; omega
      exact lt_irrefl t ((ht.2.trans_le (hx.isIntervalSubdivision.monotone hle)).trans htj.1)
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private def brokenPolyOfTupleVal {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {k : ℕ}
    (P : Fin N → Polynomial.degreeLE ℝ k) : Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  (piecewisePolyRaw_memLp hx (fun i ↦ (P i).1)).toLp (piecewisePolyRaw x (fun i ↦ (P i).1))

private lemma brokenPolyOfTupleVal_ae_eq_cell {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {k : ℕ}
    (P : Fin N → Polynomial.degreeLE ℝ k) (i : Fin N) :
    (brokenPolyOfTupleVal hx P : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
      fun t ↦ (P i).1.eval t := by
  have hsub : Ioo (x i.castSucc) (x i.succ) ⊆ Ioo a b :=
    Ioo_subset_Ioo (node_castSucc_ge_a hx i) (node_succ_le_b hx i)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (piecewisePolyRaw_memLp hx (fun j ↦ (P j).1)).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioo] with t ht htI
  rw [brokenPolyOfTupleVal, ht, piecewisePolyRaw_eqOn_cell hx _ i htI]

/-- Linear assembly of a tuple `P : Fin N → Polynomial.degreeLE ℝ k` of cell polynomials into an
element of `BrokenHsPolySpace hx s k`. -/
noncomputable def brokenPolyOfTuple {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (s : ℝ) (k : ℕ) :
    (Fin N → Polynomial.degreeLE ℝ k) →ₗ[ℝ] BrokenHsPolySpace hx s k where
  toFun P :=
    have hv_mem : brokenPolyOfTupleVal hx P ∈ brokenHsSubmodule hx s := by
      rw [mem_brokenHsSubmodule_iff]; intro i; rw [memIntervalHs_iff]
      exact ⟨intervalHsOfPolynomial (x i.castSucc) (x i.succ) s (P i).1,
        (intervalHsOfPolynomial_value_ae_eq _ _ s (P i).1).trans
          (brokenPolyOfTupleVal_ae_eq_cell hx P i).symm⟩
    ⟨⟨brokenPolyOfTupleVal hx P, hv_mem⟩, fun i ↦ ⟨(P i).1, (P i).2,
      intervalHs_witness_unique (brokenCell_value_ae_eq hx i _)
        ((intervalHsOfPolynomial_value_ae_eq _ _ s (P i).1).trans
          (brokenPolyOfTupleVal_ae_eq_cell hx P i).symm)⟩⟩
  map_add' P Q := by
    ext : 2
    apply Lp.ext
    filter_upwards [(piecewisePolyRaw_memLp hx (fun i ↦ ((P + Q) i).1)).coeFn_toLp,
      Lp.coeFn_add (brokenPolyOfTupleVal hx P) (brokenPolyOfTupleVal hx Q),
      (piecewisePolyRaw_memLp hx (fun i ↦ (P i).1)).coeFn_toLp,
      (piecewisePolyRaw_memLp hx (fun i ↦ (Q i).1)).coeFn_toLp] with t ht1 ht_add htP htQ
    change brokenPolyOfTupleVal hx (P + Q) t =
      (brokenPolyOfTupleVal hx P + brokenPolyOfTupleVal hx Q) t
    rw [brokenPolyOfTupleVal, ht1, ht_add, Pi.add_apply, brokenPolyOfTupleVal, htP,
      brokenPolyOfTupleVal, htQ]
    simp only [piecewisePolyRaw, Pi.add_apply, AddMemClass.coe_add, Polynomial.eval_add,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases htI : t ∈ Ioo (x i.castSucc) (x i.succ) <;> simp [htI]
  map_smul' c P := by
    ext : 2
    apply Lp.ext
    filter_upwards [(piecewisePolyRaw_memLp hx (fun i ↦ ((c • P) i).1)).coeFn_toLp,
      Lp.coeFn_smul c (brokenPolyOfTupleVal hx P),
      (piecewisePolyRaw_memLp hx (fun i ↦ (P i).1)).coeFn_toLp] with t ht1 ht_smul htP
    change brokenPolyOfTupleVal hx (c • P) t = (c • brokenPolyOfTupleVal hx P) t
    rw [brokenPolyOfTupleVal, ht1, ht_smul, Pi.smul_apply, brokenPolyOfTupleVal, htP, smul_eq_mul]
    simp only [piecewisePolyRaw, Pi.smul_apply, SetLike.val_smul, Polynomial.eval_smul,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases htI : t ∈ Ioo (x i.castSucc) (x i.succ) <;> simp [htI]

@[simp]
theorem brokenCell_brokenPolyOfTuple {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} {k : ℕ}
    (P : Fin N → Polynomial.degreeLE ℝ k) (i : Fin N) :
    brokenCell hx i (brokenPolyOfTuple hx s k P).1 =
      intervalHsOfPolynomial (x i.castSucc) (x i.succ) s (P i).1 :=
  intervalHs_witness_unique (brokenCell_value_ae_eq hx i _)
    ((intervalHsOfPolynomial_value_ae_eq _ _ s (P i).1).trans
      (brokenPolyOfTupleVal_ae_eq_cell hx P i).symm)

/-- Cellwise trace evaluation of `brokenPolyOfTuple` as `(Polynomial.derivative^[j] (P i)).eval`. -/
theorem brokenCellTrace_brokenPolyOfTuple {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 0 ≤ s) {k j : ℕ}
    (hj : (j : ℝ) + 1 / 2 < s) (P : Fin N → Polynomial.degreeLE ℝ k) (i : Fin N)
    (p : Icc (x i.castSucc) (x i.succ)) :
    brokenCellTrace hx j i (brokenPolyOfTuple hx s k P).1 p =
      (Polynomial.derivative^[j] (P i).1).eval p.1 := by
  rw [brokenCellTrace_def, LinearMap.comp_apply, brokenCell_brokenPolyOfTuple,
    intervalHsTrace_intervalHsOfPolynomial (hx.apply_castSucc_lt_succ i) hs hj]

/-- Surjectivity of `brokenPolyOfTuple`: every `v ∈ BrokenHsPolySpace hx s k` is represented by a
tuple of cell polynomials in `Polynomial.degreeLE ℝ k`. -/
theorem brokenPolyOfTuple_surjective {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (s : ℝ) (k : ℕ) :
    Function.Surjective (brokenPolyOfTuple hx s k) := by
  intro v
  choose P hP_deg hP_cell using v.2
  refine ⟨fun i ↦ ⟨P i, hP_deg i⟩, ?_⟩
  ext : 2
  apply Lp.ext
  have hcover : (Ioo a b \ ⋃ i : Fin N, Ioo (x i.castSucc) (x i.succ)) ⊆ Set.range x := by
    intro t ⟨htab, htnot⟩
    by_contra hnotx
    let S : Finset (Fin (N + 1)) := Finset.univ.filter fun m ↦ x m ≤ t
    have h0S : (0 : Fin (N + 1)) ∈ S := by
      simp [S, hx.isIntervalSubdivision.apply_zero, htab.1.le]
    let m := S.max' ⟨0, h0S⟩
    have hxm_le : x m ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
    have hxm_lt : x m < t := lt_of_le_of_ne hxm_le fun heq ↦ hnotx ⟨m, heq⟩
    have hm_lt_N : m.1 < N := by
      by_contra hmN; push Not at hmN
      have hm_last : m = Fin.last N := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hm_last, hx.isIntervalSubdivision.apply_last] at hxm_lt
      linarith [htab.2]
    let idx : Fin N := ⟨m.1, hm_lt_N⟩
    have hcast : idx.castSucc = m := Fin.ext rfl
    have ht_lt_succ : t < x idx.succ := by
      by_contra hge; push Not at hge
      have hsucc_mem : idx.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have hle_max := Finset.le_max' S idx.succ hsucc_mem
      rw [Fin.le_iff_val_le_val] at hle_max
      dsimp [idx] at hle_max; omega
    exact htnot (mem_iUnion.mpr ⟨idx, ⟨hcast ▸ hxm_lt, ht_lt_succ⟩⟩)
  have hnull_diff : volume (Ioo a b \ ⋃ i : Fin N, Ioo (x i.castSucc) (x i.succ)) = 0 :=
    measure_mono_null hcover ((Set.finite_range x).countable.measure_zero volume)
  have hae_cell : ∀ i : Fin N,
      (((brokenPolyOfTuple hx s k fun j ↦ ⟨P j, hP_deg j⟩).1).1 : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (x i.castSucc) (x i.succ))] (v.1.1 : ℝ → ℝ) := by
    intro i
    have h1 := brokenCell_value_ae_eq hx i (brokenPolyOfTuple hx s k fun j ↦ ⟨P j, hP_deg j⟩).1
    have h2 := brokenCell_value_ae_eq hx i v.1
    rw [brokenCell_brokenPolyOfTuple, ← hP_cell i] at h1
    exact h1.symm.trans h2
  have hae_union : (((brokenPolyOfTuple hx s k fun j ↦ ⟨P j, hP_deg j⟩).1).1 : ℝ → ℝ) =ᵐ[
      volume.restrict (⋃ i : Fin N, Ioo (x i.castSucc) (x i.succ))] (v.1.1 : ℝ → ℝ) := by
    rw [EventuallyEq, ae_restrict_iUnion_iff]; exact hae_cell
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  have hu_iff := (ae_restrict_iff' (MeasurableSet.iUnion fun i : Fin N ↦ measurableSet_Ioo)).mp
    hae_union
  filter_upwards [hu_iff, compl_mem_ae_iff.mpr hnull_diff] with t ht_u ht_compl ht_ab
  exact ht_u (by_contra fun hnot ↦ ht_compl ⟨ht_ab, hnot⟩)

/-- Injectivity of `brokenPolyOfTuple`: cell polynomials are uniquely determined by their broken
Sobolev class on a strict subdivision. -/
theorem brokenPolyOfTuple_injective {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (s : ℝ) (k : ℕ) :
    Function.Injective (brokenPolyOfTuple hx s k) := by
  intro P Q hPQ
  ext i : 1
  apply Subtype.ext
  have hcell : brokenCell hx i (brokenPolyOfTuple hx s k P).1 =
      brokenCell hx i (brokenPolyOfTuple hx s k Q).1 := by rw [hPQ]
  rw [brokenCell_brokenPolyOfTuple, brokenCell_brokenPolyOfTuple] at hcell
  have hval : (TauCeti.Wkp.value ⌊s⌋₊
      (intervalHsOfPolynomial (x i.castSucc) (x i.succ) s (P i).1).1 : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (x i.castSucc) (x i.succ))]
      (TauCeti.Wkp.value ⌊s⌋₊
      (intervalHsOfPolynomial (x i.castSucc) (x i.succ) s (Q i).1).1 : ℝ → ℝ) := by
    rw [hcell]
  have hae_eval : (fun t ↦ (P i).1.eval t) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
      fun t ↦ (Q i).1.eval t :=
    (intervalHsOfPolynomial_value_ae_eq _ _ s (P i).1).symm.trans
      (hval.trans (intervalHsOfPolynomial_value_ae_eq _ _ s (Q i).1))
  have heq_on : EqOn (fun t ↦ ((P i).1 - (Q i).1).eval t) 0 (Ioo (x i.castSucc) (x i.succ)) := by
    have heq_pq := Measure.eqOn_open_of_ae_eq hae_eval isOpen_Ioo
      (P i).1.continuous.continuousOn (Q i).1.continuous.continuousOn
    intro t ht; simp [heq_pq ht]
  by_contra hne
  have hsub_ne : (P i).1 - (Q i).1 ≠ 0 := sub_ne_zero.mpr hne
  exact (Ioo_infinite (hx.apply_castSucc_lt_succ i))
    (((P i).1 - (Q i).1).roots.toFinset.finite_toSet.subset fun t ht ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub_ne).mpr (heq_on ht)))

/-- Linear isomorphism `(Fin N → Polynomial.degreeLE ℝ k) ≃ₗ[ℝ] BrokenHsPolySpace hx s k`. -/
noncomputable def brokenPolyLinearEquiv {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (s : ℝ) (k : ℕ) :
    (Fin N → Polynomial.degreeLE ℝ k) ≃ₗ[ℝ] BrokenHsPolySpace hx s k :=
  LinearEquiv.ofBijective (brokenPolyOfTuple hx s k)
    ⟨brokenPolyOfTuple_injective hx s k, brokenPolyOfTuple_surjective hx s k⟩

private def degreeLELinearEquivCoeff (k : ℕ) :
    Polynomial.degreeLE ℝ k ≃ₗ[ℝ] (Fin (k + 1) → ℝ) where
  toFun p i := p.1.coeff i
  invFun c := ⟨∑ i : Fin (k + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ), by
    rw [Polynomial.mem_degreeLE]
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans
      (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ i.2))⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv p := Subtype.ext (by
    change ∑ i : Fin (k + 1), Polynomial.C (p.1.coeff i) * Polynomial.X ^ (i : ℕ) = p.1
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ Polynomial.C (p.1.coeff i) * Polynomial.X ^ i)]
    exact (p.1.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le
      (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp p.2)))).symm)
  right_inv c := by
    ext i
    change (∑ j : Fin (k + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).coeff (i : ℕ) = c i
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Fin.val_inj.ne.mpr hji.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
    simp

/-- Finite-dimensionality of the broken polynomial space `D_k(ℰ_h)`. -/
instance finiteDimensional_brokenPolySpace {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (s : ℝ) (k : ℕ) :
    FiniteDimensional ℝ (BrokenHsPolySpace hx s k) := by
  have : FiniteDimensional ℝ (Polynomial.degreeLE ℝ k) :=
    LinearEquiv.finiteDimensional (degreeLELinearEquivCoeff k).symm
  exact LinearEquiv.finiteDimensional (brokenPolyLinearEquiv hx s k)

/-! ### 4. Clamped Biharmonic 1D Boundary-Value Regularity (`u'''' = f`) -/

private lemma norm_lp_two_sq_eq_setIntegral {a b : ℝ} (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ‖f‖ ^ 2 = ∫ t in Ioo a b, (f t) ^ 2 := by
  have h := (Lp.integral_norm_sq_eq_norm_sq f).symm
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact h

private lemma norm_lp_two_le_of_pointwise_bound {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo a b)))
    (hbd : ∀ t ∈ Icc a b, |g t| ≤ M) :
    ‖hg.toLp g‖ ≤ (b - a) ^ (1 / 2 : ℝ) * M := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hae : (hg.toLp g : ℝ → ℝ) ^ 2 ≤ᵐ[volume.restrict (Ioo a b)] fun _ ↦ M ^ 2 := by
    filter_upwards [hg.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht htI
    simp only [Pi.pow_apply]
    rw [ht]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hM]; exact hbd t (Ioo_subset_Icc_self htI))
  have hsq : ‖hg.toLp g‖ ^ 2 ≤ ((b - a) ^ (1 / 2 : ℝ) * M) ^ 2 := by
    rw [norm_lp_two_sq_eq_setIntegral, mul_pow, ← Real.rpow_natCast ((b - a) ^ (1 / 2 : ℝ)) 2,
      Nat.cast_ofNat, ← Real.rpow_mul hba.le, show (1 / 2 : ℝ) * 2 = 1 by ring, Real.rpow_one]
    refine (integral_mono_ae (Lp.memLp _).integrable_sq (integrableOn_const (by simp)) hae).trans_eq
      ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hba.le]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma exists_fourfold_primitive_wkp4 {a b : ℝ} (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ∃ (G₀ G₁ G₂ G₃ : ℝ → ℝ) (w : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4),
      ContinuousOn G₀ (Icc a b) ∧ ContinuousOn G₁ (Icc a b) ∧
      ContinuousOn G₂ (Icc a b) ∧ ContinuousOn G₃ (Icc a b) ∧
      G₃ a = 0 ∧ G₂ a = 0 ∧ G₁ a = 0 ∧ G₀ a = 0 ∧
      (∀ t ∈ Icc a b, |G₃ t| ≤ (b - a) ^ (1 / 2 : ℝ) * ‖f‖) ∧
      (∀ t ∈ Icc a b, |G₂ t| ≤ (b - a) * (b - a) ^ (1 / 2 : ℝ) * ‖f‖) ∧
      (∀ t ∈ Icc a b, |G₁ t| ≤ (b - a) ^ 2 * (b - a) ^ (1 / 2 : ℝ) * ‖f‖) ∧
      (∀ t ∈ Icc a b, |G₀ t| ≤ (b - a) ^ 3 * (b - a) ^ (1 / 2 : ℝ) * ‖f‖) ∧
      (wkpIntervalDeriv a b 4 0 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] G₀ ∧
      (wkpIntervalDeriv a b 4 1 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] G₁ ∧
      (wkpIntervalDeriv a b 4 2 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] G₂ ∧
      (wkpIntervalDeriv a b 4 3 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] G₃ ∧
      wkpIntervalDeriv a b 4 4 w = f := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have : IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo a b
  have hf_int : IntegrableOn (f : ℝ → ℝ) (Ioo a b) volume := (Lp.memLp f).integrable one_le_two
  have hf_l1 : ∫ s in a..b, ‖(f : ℝ → ℝ) s‖ ≤ (b - a) ^ (1 / 2 : ℝ) * ‖f‖ := by
    have h := Lp.integral_norm_le_mul_norm f
    simp only [Measure.restrict_apply_univ] at h
    rw [Real.volume_Ioo, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hba.le,
      ENNReal.toReal_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le] at h
    exact h
  have hfn_ii : IntervalIntegrable (fun s ↦ ‖(f : ℝ → ℝ) s‖) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hf_int.norm
  have prim_step : ∀ {g : ℝ → ℝ} {M : ℝ}, 0 ≤ M → ContinuousOn g (Icc a b) →
      (∀ t ∈ Icc a b, |g t| ≤ M) →
      let G : ℝ → ℝ := fun t ↦ ∫ s in a..t, g s
      ContinuousOn G (Icc a b) ∧ G a = 0 ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ G g 1 ∧
      (∀ t ∈ Icc a b, |G t| ≤ (b - a) * M) := by
    intro g M hM hgc hgbd G
    have hgi : IntegrableOn g (Ioo a b) volume :=
      hgc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    refine ⟨TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hgi
        (left_mem_Icc.mpr hab.le),
      intervalIntegral.integral_same,
      TauCeti.hasWeakLineDerivOn_intervalIntegral_left hgi, fun t ht ↦ ?_⟩
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (C := M) fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs
      rw [Real.norm_eq_abs]; exact hgbd s ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at h1
    exact h1.trans (by nlinarith [ht.2])
  let G₃ : ℝ → ℝ := fun t ↦ ∫ s in a..t, (f : ℝ → ℝ) s
  have hG₃_cont : ContinuousOn G₃ (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hf_int
      (left_mem_Icc.mpr hab.le)
  have hG₃_a : G₃ a = 0 := intervalIntegral.integral_same
  have hG₃_wk : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ G₃ f 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left hf_int
  have hG₃_bd : ∀ t ∈ Icc a b, |G₃ t| ≤ (b - a) ^ (1 / 2 : ℝ) * ‖f‖ := fun t ht ↦ by
    have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc_left (Icc_subset_uIcc ht)
    have hfi : IntervalIntegrable (f : ℝ → ℝ) volume a t :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hf_int).mono_set hsub
    calc |G₃ t| = ‖∫ s in a..t, (f : ℝ → ℝ) s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in a..t, ‖(f : ℝ → ℝ) s‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in a..b, ‖(f : ℝ → ℝ) s‖ :=
          intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
            (ae_of_all _ fun _ ↦ norm_nonneg _) hfn_ii
      _ ≤ (b - a) ^ (1 / 2 : ℝ) * ‖f‖ := hf_l1
  let M₃ := (b - a) ^ (1 / 2 : ℝ) * ‖f‖
  have hM₃ : 0 ≤ M₃ := by positivity
  let G₂ : ℝ → ℝ := fun t ↦ ∫ s in a..t, G₃ s
  obtain ⟨hG₂_cont, hG₂_a, hG₂_wk, hG₂_bd⟩ := prim_step hM₃ hG₃_cont hG₃_bd
  let M₂ := (b - a) * M₃
  have hM₂ : 0 ≤ M₂ := by positivity
  let G₁ : ℝ → ℝ := fun t ↦ ∫ s in a..t, G₂ s
  obtain ⟨hG₁_cont, hG₁_a, hG₁_wk, hG₁_bd⟩ := prim_step hM₂ hG₂_cont hG₂_bd
  let M₁ := (b - a) * M₂
  have hM₁ : 0 ≤ M₁ := by positivity
  let G₀ : ℝ → ℝ := fun t ↦ ∫ s in a..t, G₁ s
  obtain ⟨hG₀_cont, hG₀_a, hG₀_wk, hG₀_bd⟩ := prim_step hM₁ hG₁_cont hG₁_bd
  -- Lift G₃ -> w₁ ∈ W^{1,2}, G₂ -> w₂ ∈ W^{2,2}, G₁ -> w₃ ∈ W^{3,2}, G₀ -> w₄ ∈ W^{4,2}
  have lift_step : ∀ (m : ℕ) {g g' : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
      (hwk : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g g' 1)
      (d : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m)
      (hd : (TauCeti.Wkp.value m d : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g'),
      ∃ w : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 (m + 1),
        (TauCeti.Wkp.value (m + 1) w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g ∧
        wkpIntervalDerivStep a b m w = d := by
    intro m g g' hg hwk d hd
    have hmem : MemLp g 2 (volume.restrict (Ioo a b)) :=
      hg.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
    obtain ⟨w, hw⟩ := TauCeti.Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn m hmem
      (fun v ↦ v • d) fun v ↦ by
        rw [TauCeti.Wkp.value_smul]
        have hv := hwk.smul_direction v
        rw [smul_eq_mul, mul_one] at hv
        exact hv.congr_ae_deriv ((hd.const_smul v).symm.trans (Lp.coeFn_smul v _).symm)
    refine ⟨w, hw, ?_⟩
    apply TauCeti.Wkp.ext m; apply Lp.ext
    have hw_step := hasWeakLineDerivOn_wkpIntervalDerivStep a b m w
    exact ((hw_step.congr_ae hw).ae_eq hwk).trans hd.symm
  obtain ⟨w₁, hw₁, hstep₁⟩ := lift_step 0 hG₃_cont hG₃_wk f (by rw [TauCeti.Wkp.value_zero])
  obtain ⟨w₂, hw₂, hstep₂⟩ := lift_step 1 hG₂_cont hG₂_wk w₁ hw₁
  obtain ⟨w₃, hw₃, hstep₃⟩ := lift_step 2 hG₁_cont hG₁_wk w₂ hw₂
  obtain ⟨w₄, hw₄, hstep₄⟩ := lift_step 3 hG₀_cont hG₀_wk w₃ hw₃
  refine ⟨G₀, G₁, G₂, G₃, w₄, hG₀_cont, hG₁_cont, hG₂_cont, hG₃_cont,
    hG₃_a, hG₂_a, hG₁_a, hG₀_a, hG₃_bd,
    fun t ht ↦ (hG₂_bd t ht).trans_eq (by dsimp [M₃]; ring),
    fun t ht ↦ (hG₁_bd t ht).trans_eq (by dsimp [M₂, M₃]; ring),
    fun t ht ↦ (hG₀_bd t ht).trans_eq (by dsimp [M₁, M₂, M₃]; ring), ?_, ?_, ?_, ?_, ?_⟩
  · rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply]; exact hw₄
  · rw [wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hstep₄,
      wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply]; exact hw₃
  · rw [wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hstep₄,
      wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hstep₃,
      wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply]; exact hw₂
  · rw [wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hstep₄,
      wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hstep₃,
      wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hstep₂,
      wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply]; exact hw₁
  · rw [wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hstep₄,
      wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hstep₃,
      wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hstep₂,
      wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hstep₁,
      wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_zero]

private lemma wkpIntervalTrace_eq_of_ae_continuousOn {a b : ℝ} (hab : a < b) {m j : ℕ}
    (hjm : j < m) {u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m} {G : ℝ → ℝ}
    (hG : ContinuousOn G (Icc a b))
    (hae : (wkpIntervalDeriv a b m j u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] G)
    (p : Icc a b) :
    wkpIntervalTrace hab m j u p = G p.1 := by
  let w₁ := wkpIntervalTrace hab m j u
  let w₂ : C(Icc a b, ℝ) := ⟨fun q ↦ G q.1, hG.comp_continuous continuous_subtype_val fun q ↦ q.2⟩
  have hae1 := wkpIntervalDeriv_ae_eq_wkpIntervalTrace hab m j hjm u
  have hae_eq : (fun t ↦ w₁ (projIcc a b hab.le t)) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ w₂ (projIcc a b hab.le t) := by
    filter_upwards [hae1.symm.trans hae, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem hab.le (Ioo_subset_Icc_self htI)]; rfl
  exact continuousMap_eq_of_projIcc_ae_eq hab hae_eq p

/-- Explicit elliptic regularity constant for the 1D clamped biharmonic boundary-value problem
`u'''' = f` on `(a, b)` with `u(a) = u'(a) = u(b) = u'(b) = 0`. -/
noncomputable def clampedBiharmonicConst (a b : ℝ) : ℝ :=
  Real.sqrt (1 + 361 * (b - a) ^ 2 + 169 * (b - a) ^ 4 + 49 * (b - a) ^ 6 + 9 * (b - a) ^ 8)

theorem clampedBiharmonicConst_def (a b : ℝ) :
    clampedBiharmonicConst a b =
      Real.sqrt (1 + 361 * (b - a) ^ 2 + 169 * (b - a) ^ 4 + 49 * (b - a) ^ 6 +
        9 * (b - a) ^ 8) := by
  simp [clampedBiharmonicConst]

theorem clampedBiharmonicConst_pos (a b : ℝ) : 0 < clampedBiharmonicConst a b := by
  rw [clampedBiharmonicConst_def]
  exact Real.sqrt_pos.mpr (by positivity)

private lemma derivative_hermitePoly_explicit (a b fa fb da db : ℝ) :
    let m := (fb - fa) / (b - a)
    (CubicSpline.hermitePoly a b fa fb da db).derivative =
      Polynomial.C da + Polynomial.C (2 * ((m - da) / (b - a))) * (Polynomial.X - Polynomial.C a) +
        Polynomial.C ((db + da - 2 * m) / (b - a) ^ 2) *
          (Polynomial.C 2 * (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) +
            (Polynomial.X - Polynomial.C a) ^ 2) := by
  intro m; rw [CubicSpline.hermitePoly_def]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
    zero_mul, zero_add, sub_zero, mul_one, Nat.cast_ofNat, map_mul, map_ofNat]
  ring

private lemma derivative2_hermitePoly_explicit (a b fa fb da db : ℝ) :
    let m := (fb - fa) / (b - a)
    (CubicSpline.hermitePoly a b fa fb da db).derivative.derivative =
      Polynomial.C (2 * ((m - da) / (b - a))) +
        Polynomial.C ((db + da - 2 * m) / (b - a) ^ 2) *
          (Polynomial.C 2 * (Polynomial.X - Polynomial.C b) +
            Polynomial.C 4 * (Polynomial.X - Polynomial.C a)) := by
  intro m; rw [derivative_hermitePoly_explicit]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_ofNat, zero_mul, zero_add, sub_zero, mul_one, Nat.cast_ofNat,
    map_ofNat]
  ring

private lemma derivative3_hermitePoly_explicit (a b fa fb da db : ℝ) :
    let m := (fb - fa) / (b - a)
    (CubicSpline.hermitePoly a b fa fb da db).derivative.derivative.derivative =
      Polynomial.C (6 * ((db + da - 2 * m) / (b - a) ^ 2)) := by
  intro m; rw [derivative2_hermitePoly_explicit]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_sub, Polynomial.derivative_X,
    zero_mul, zero_add, sub_zero, mul_one, ← Polynomial.C_mul, ← Polynomial.C_add]
  congr 1; ring

private lemma hermitePoly_clamped_bounds {a b gb0 gb1 M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    (hgb0 : |gb0| ≤ (b - a) ^ 3 * M) (hgb1 : |gb1| ≤ (b - a) ^ 2 * M)
    {t : ℝ} (ht : t ∈ Icc a b) :
    let H := CubicSpline.hermitePoly a b 0 gb0 0 gb1
    |H.eval t| ≤ 2 * (b - a) ^ 3 * M ∧
    |H.derivative.eval t| ≤ 6 * (b - a) ^ 2 * M ∧
    |H.derivative.derivative.eval t| ≤ 12 * (b - a) * M ∧
    |H.derivative.derivative.derivative.eval t| ≤ 18 * M := by
  intro H
  have hba : 0 < b - a := sub_pos.mpr hab
  have hta_nn : 0 ≤ t - a := sub_nonneg.mpr ht.1
  set m := (gb0 - 0) / (b - a)
  have hm_bd : |m| ≤ (b - a) ^ 2 * M := by
    dsimp [m]; rw [sub_zero, abs_div, abs_of_pos hba, div_le_iff₀ hba]
    linarith [show (b - a) ^ 2 * M * (b - a) = (b - a) ^ 3 * M by ring]
  have hcoef3 : |(gb1 + 0 - 2 * m) / (b - a) ^ 2| ≤ 3 * M := by
    rw [add_zero, abs_div, abs_pow, abs_of_pos hba, div_le_iff₀ (pow_pos hba 2)]
    have h2m : |2 * m| ≤ 2 * ((b - a) ^ 2 * M) := by
      rw [abs_mul, abs_of_pos two_pos]; linarith
    have hnum : |gb1 - 2 * m| ≤ 3 * (b - a) ^ 2 * M :=
      (abs_sub gb1 (2 * m)).trans (by linarith)
    linarith [show 3 * M * (b - a) ^ 2 = 3 * (b - a) ^ 2 * M by ring]
  have h0 : |H.eval t| ≤ 2 * (b - a) ^ 3 * M := by
    set τ := (t - a) / (b - a)
    have hτ0 : 0 ≤ τ := div_nonneg hta_nn hba.le
    have hτ1 : τ ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right ht.2 a)
    have ht_eq : t = a + τ * (b - a) := by dsimp [τ]; field_simp [hba.ne']; ring
    rw [ht_eq, CubicSpline.eval_hermitePoly_cardinal hab.ne]
    simp only [zero_mul, zero_add, mul_zero, add_zero]
    have hw1_nn : 0 ≤ 3 * τ ^ 2 - 2 * τ ^ 3 := by nlinarith [sq_nonneg τ]
    have hw1_le : 3 * τ ^ 2 - 2 * τ ^ 3 ≤ 1 := by
      have : 1 - (3 * τ ^ 2 - 2 * τ ^ 3) = (1 - τ) ^ 2 * (1 + 2 * τ) := by ring
      nlinarith [sq_nonneg (1 - τ)]
    have hw2_nn : 0 ≤ τ ^ 2 * (1 - τ) := mul_nonneg (sq_nonneg τ) (sub_nonneg.mpr hτ1)
    have hw2_le : τ ^ 2 * (1 - τ) ≤ 1 := by nlinarith [sq_nonneg τ, pow_nonneg hτ0 3]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hw1_nn, abs_mul, abs_mul, abs_of_pos hba, abs_of_nonneg hw2_nn]
    have h1 : |gb0| * (3 * τ ^ 2 - 2 * τ ^ 3) ≤ (b - a) ^ 3 * M :=
      (mul_le_mul hgb0 hw1_le hw1_nn (by positivity)).trans_eq (mul_one _)
    have h2 : (b - a) * |gb1| * (τ ^ 2 * (1 - τ)) ≤ (b - a) ^ 3 * M := by
      have hb1 : (b - a) * |gb1| ≤ (b - a) ^ 3 * M := by
        have := mul_le_mul_of_nonneg_left hgb1 hba.le
        linarith [show (b - a) * ((b - a) ^ 2 * M) = (b - a) ^ 3 * M by ring]
      exact (mul_le_mul hb1 hw2_le hw2_nn (by positivity)).trans_eq (mul_one _)
    linarith
  have h1 : |H.derivative.eval t| ≤ 6 * (b - a) ^ 2 * M := by
    set τ := (t - a) / (b - a)
    have hτ0 : 0 ≤ τ := div_nonneg hta_nn hba.le
    have hτ1 : τ ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right ht.2 a)
    have ht_eq : t = a + τ * (b - a) := by dsimp [τ]; field_simp [hba.ne']; ring
    rw [ht_eq, CubicSpline.eval_derivative_hermitePoly_cardinal hab.ne]
    rw [show 3 * (0 + gb1 - 2 * m) * τ ^ 2 + 2 * (3 * m - 2 * 0 - gb1) * τ + 0 =
      gb1 * (3 * τ ^ 2 - 2 * τ) + m * (6 * τ - 6 * τ ^ 2) by ring]
    have hv1 : |3 * τ ^ 2 - 2 * τ| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (3 * τ - 1)],
      by
        have : 1 - (3 * τ ^ 2 - 2 * τ) = (1 - τ) * (1 + 3 * τ) := by ring
        nlinarith [mul_nonneg (sub_nonneg.mpr hτ1) (by linarith : 0 ≤ 1 + 3 * τ)]⟩
    have hv2_nn : 0 ≤ 6 * τ - 6 * τ ^ 2 := by
      have : 6 * τ - 6 * τ ^ 2 = 6 * τ * (1 - τ) := by ring
      nlinarith [mul_nonneg hτ0 (sub_nonneg.mpr hτ1)]
    have hv2 : 6 * τ - 6 * τ ^ 2 ≤ 2 := by
      have : 2 - (6 * τ - 6 * τ ^ 2) = 6 * (τ - 1 / 2) ^ 2 + 1 / 2 := by ring
      nlinarith [sq_nonneg (τ - 1 / 2)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hv2_nn]
    have p1 : |gb1| * |3 * τ ^ 2 - 2 * τ| ≤ (b - a) ^ 2 * M :=
      (mul_le_mul hgb1 hv1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have p2 : |m| * (6 * τ - 6 * τ ^ 2) ≤ 2 * (b - a) ^ 2 * M :=
      (mul_le_mul hm_bd hv2 hv2_nn (by positivity)).trans_eq (by ring)
    linarith [show 0 ≤ (b - a) ^ 2 * M by positivity]
  have h2 : |H.derivative.derivative.eval t| ≤ 12 * (b - a) * M := by
    rw [derivative2_hermitePoly_explicit]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [show 2 * ((m - 0) / (b - a)) +
        (gb1 + 0 - 2 * m) / (b - a) ^ 2 * (2 * (t - b) + 4 * (t - a)) =
        (gb1 * (6 * (t - a) - 2 * (b - a)) + m * (6 * (b - a) - 12 * (t - a))) / (b - a) ^ 2 by
      field_simp [hba.ne']; ring, abs_div, abs_pow, abs_of_pos hba, div_le_iff₀ (pow_pos hba 2)]
    have hb_term1 : |6 * (t - a) - 2 * (b - a)| ≤ 4 * (b - a) :=
      abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    have hb_term2 : |6 * (b - a) - 12 * (t - a)| ≤ 6 * (b - a) :=
      abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    have hp1 : |gb1 * (6 * (t - a) - 2 * (b - a))| ≤ 4 * (b - a) ^ 3 * M := by
      rw [abs_mul]
      exact (mul_le_mul hgb1 hb_term1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hp2 : |m * (6 * (b - a) - 12 * (t - a))| ≤ 6 * (b - a) ^ 3 * M := by
      rw [abs_mul]
      exact (mul_le_mul hm_bd hb_term2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hsum := (abs_add_le _ _).trans (add_le_add hp1 hp2)
    linarith [show 0 ≤ (b - a) ^ 3 * M by positivity,
      show 12 * (b - a) * M * (b - a) ^ 2 = 12 * (b - a) ^ 3 * M by ring]
  have h3 : |H.derivative.derivative.derivative.eval t| ≤ 18 * M := by
    rw [derivative3_hermitePoly_explicit, Polynomial.eval_C, abs_mul, abs_of_pos (by norm_num)]
    linarith
  exact ⟨h0, h1, h2, h3⟩

/-- **Clamped 1D biharmonic boundary-value existence, uniqueness, and `W^{4,2}` elliptic
regularity**: for `a < b` and every `f ∈ L²(a, b)`, there exists a unique
`u ∈ W^{4,2}(a, b)` solving `u'''' = f` in `(a, b)` with clamped boundary values
`u(a) = u'(a) = u(b) = u'(b) = 0`, and its `W^{4,2}(a, b)` norm satisfies
`‖u‖ ≤ clampedBiharmonicConst a b * ‖f‖`. -/
theorem existsUnique_clampedBiharmonic_wkp4 {a b : ℝ} (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ∃! u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4,
      wkpIntervalDeriv a b 4 4 u = f ∧
      wkpIntervalTrace hab 4 0 u ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 ∧
      wkpIntervalTrace hab 4 0 u ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 ∧
      wkpIntervalTrace hab 4 1 u ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 ∧
      wkpIntervalTrace hab 4 1 u ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 ∧
      ‖u‖ ≤ clampedBiharmonicConst a b * ‖f‖ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨G₀, G₁, G₂, G₃, w, hG₀c, hG₁c, hG₂c, hG₃c, hG₃a, hG₂a, hG₁a, hG₀a,
    hG₃bd, hG₂bd, hG₁bd, hG₀bd, hw₀, hw₁, hw₂, hw₃, hw₄⟩ := exists_fourfold_primitive_wkp4 hab f
  set H := CubicSpline.hermitePoly a b 0 (G₀ b) 0 (G₁ b)
  let hW := wkpOfContDiff a b 4 (fun t ↦ H.eval t) (contDiff_eval_poly 4 H)
  let u := w - hW
  have hH_deg : H.natDegree ≤ 3 := CubicSpline.natDegree_hermitePoly_le ..
  have hH4_zero : wkpIntervalDeriv a b 4 4 hW = 0 := by
    apply Lp.ext
    have hae := wkpIntervalDeriv_wkpOfContDiff_ae_eq a b 4 4 le_rfl (contDiff_eval_poly 4 H)
    have hz : (iteratedDeriv 4 fun t ↦ H.eval t) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ (0 : ℝ) :=
      Eventually.of_forall fun t ↦ by
        rw [iteratedDeriv_eval_poly,
          Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hH_deg), Polynomial.eval_zero]
    exact hae.trans (hz.trans (Lp.coeFn_zero ℝ 2 _).symm)
  have hu4 : wkpIntervalDeriv a b 4 4 u = f := by rw [map_sub, hw₄, hH4_zero, sub_zero]
  let pt_a : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
  let pt_b : Icc a b := ⟨b, right_mem_Icc.mpr hab.le⟩
  have htr_w0a : wkpIntervalTrace hab 4 0 w pt_a = 0 := by
    rw [wkpIntervalTrace_eq_of_ae_continuousOn hab (by omega) hG₀c hw₀]; exact hG₀a
  have htr_w0b : wkpIntervalTrace hab 4 0 w pt_b = G₀ b :=
    wkpIntervalTrace_eq_of_ae_continuousOn hab (by omega) hG₀c hw₀ pt_b
  have htr_w1a : wkpIntervalTrace hab 4 1 w pt_a = 0 := by
    rw [wkpIntervalTrace_eq_of_ae_continuousOn hab (by omega) hG₁c hw₁]; exact hG₁a
  have htr_w1b : wkpIntervalTrace hab 4 1 w pt_b = G₁ b :=
    wkpIntervalTrace_eq_of_ae_continuousOn hab (by omega) hG₁c hw₁ pt_b
  have hu0a : wkpIntervalTrace hab 4 0 u pt_a = 0 := by
    change (wkpIntervalTrace hab 4 0 (w - hW)) pt_a = 0
    rw [map_sub, ContinuousMap.sub_apply, htr_w0a,
      wkpIntervalTrace_wkpOfContDiff hab 4 0 (by omega) (contDiff_eval_poly 4 H) pt_a]
    simp [pt_a, H]
  have hu0b : wkpIntervalTrace hab 4 0 u pt_b = 0 := by
    change (wkpIntervalTrace hab 4 0 (w - hW)) pt_b = 0
    rw [map_sub, ContinuousMap.sub_apply, htr_w0b,
      wkpIntervalTrace_wkpOfContDiff hab 4 0 (by omega) (contDiff_eval_poly 4 H) pt_b]
    simp [pt_b, H, CubicSpline.eval_hermitePoly_right hab.ne]
  have hu1a : wkpIntervalTrace hab 4 1 u pt_a = 0 := by
    change (wkpIntervalTrace hab 4 1 (w - hW)) pt_a = 0
    rw [map_sub, ContinuousMap.sub_apply, htr_w1a,
      wkpIntervalTrace_wkpOfContDiff hab 4 1 (by omega) (contDiff_eval_poly 4 H) pt_a]
    simp [pt_a, iteratedDeriv_eval_poly, H]
  have hu1b : wkpIntervalTrace hab 4 1 u pt_b = 0 := by
    change (wkpIntervalTrace hab 4 1 (w - hW)) pt_b = 0
    rw [map_sub, ContinuousMap.sub_apply, htr_w1b,
      wkpIntervalTrace_wkpOfContDiff hab 4 1 (by omega) (contDiff_eval_poly 4 H) pt_b]
    simp [pt_b, iteratedDeriv_eval_poly, H, CubicSpline.eval_derivative_hermitePoly_right hab.ne]
  have hnorm_u : ‖u‖ ≤ clampedBiharmonicConst a b * ‖f‖ := by
    set M_base := (b - a) ^ (1 / 2 : ℝ) * ‖f‖
    have hMb : 0 ≤ M_base := by positivity
    have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
    have hH_bd : ∀ t ∈ Icc a b,
        |H.eval t| ≤ 2 * (b - a) ^ 3 * M_base ∧
        |H.derivative.eval t| ≤ 6 * (b - a) ^ 2 * M_base ∧
        |H.derivative.derivative.eval t| ≤ 12 * (b - a) * M_base ∧
        |H.derivative.derivative.derivative.eval t| ≤ 18 * M_base := fun t ht ↦
      hermitePoly_clamped_bounds hab hMb (by simpa [M_base, mul_assoc] using hG₀bd b hb_mem)
        (by simpa [M_base, mul_assoc] using hG₁bd b hb_mem) ht
    have bound_deriv : ∀ (j : ℕ) (hj : j ≤ 3) {G : ℝ → ℝ} {c : ℝ},
        0 ≤ c → ContinuousOn G (Icc a b) →
        (wkpIntervalDeriv a b 4 j w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] G →
        (∀ t ∈ Icc a b, |G t - (Polynomial.derivative^[j] H).eval t| ≤ c * M_base) →
        ‖wkpIntervalDeriv a b 4 j u‖ ≤ c * (b - a) * ‖f‖ := by
      intro j hj G c hc hGc hwj hpt
      have hsub_cont : ContinuousOn (fun t ↦ G t - (Polynomial.derivative^[j] H).eval t)
          (Icc a b) := hGc.sub (Polynomial.continuous _).continuousOn
      have hmem : MemLp (fun t ↦ G t - (Polynomial.derivative^[j] H).eval t) 2
          (volume.restrict (Ioo a b)) :=
        hsub_cont.memLp_restrict_of_subset_isCompact
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
      have hae_u : wkpIntervalDeriv a b 4 j u = hmem.toLp _ := by
        apply Lp.ext
        have hhW := wkpIntervalDeriv_wkpOfContDiff_ae_eq a b 4 j (by omega)
          (contDiff_eval_poly 4 H)
        have hlin : (wkpIntervalDeriv a b 4 j u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
            (wkpIntervalDeriv a b 4 j w : ℝ → ℝ) - (wkpIntervalDeriv a b 4 j hW : ℝ → ℝ) := by
          dsimp [u]; rw [map_sub]; exact Lp.coeFn_sub _ _
        have hsub_eq : G - iteratedDeriv j (fun t ↦ H.eval t) =ᵐ[volume.restrict (Ioo a b)]
            fun t ↦ G t - (Polynomial.derivative^[j] H).eval t :=
          Eventually.of_forall fun t ↦ by simp [Pi.sub_apply, iteratedDeriv_eval_poly]
        exact hlin.trans ((hwj.sub hhW).trans (hsub_eq.trans hmem.coeFn_toLp.symm))
      rw [hae_u]
      refine (norm_lp_two_le_of_pointwise_bound hab (by positivity) hmem hpt).trans_eq ?_
      dsimp [M_base]
      have hsq_rpow : (b - a) ^ (1 / 2 : ℝ) * (b - a) ^ (1 / 2 : ℝ) = b - a := by
        rw [← Real.rpow_add hba]; norm_num
      calc (b - a) ^ (1 / 2 : ℝ) * (c * ((b - a) ^ (1 / 2 : ℝ) * ‖f‖))
          = c * ((b - a) ^ (1 / 2 : ℝ) * (b - a) ^ (1 / 2 : ℝ)) * ‖f‖ := by ring
        _ = c * (b - a) * ‖f‖ := by rw [hsq_rpow]
    have hn0 : ‖wkpIntervalDeriv a b 4 0 u‖ ≤ 3 * (b - a) ^ 4 * ‖f‖ := by
      refine (bound_deriv 0 (by omega) (c := 3 * (b - a) ^ 3) (by positivity) hG₀c hw₀
        fun t ht ↦ ?_).trans_eq (by ring)
      simp only [Function.iterate_zero, id_eq]
      refine (abs_sub _ _).trans ?_
      have h1 := hG₀bd t ht; have h2 := (hH_bd t ht).1
      dsimp [M_base] at h2 ⊢; linarith
    have hn1 : ‖wkpIntervalDeriv a b 4 1 u‖ ≤ 7 * (b - a) ^ 3 * ‖f‖ := by
      refine (bound_deriv 1 (by omega) (c := 7 * (b - a) ^ 2) (by positivity) hG₁c hw₁
        fun t ht ↦ ?_).trans_eq (by ring)
      simp only [Function.iterate_one]
      refine (abs_sub _ _).trans ?_
      have h1 := hG₁bd t ht; have h2 := (hH_bd t ht).2.1
      dsimp [M_base] at h2 ⊢; linarith
    have hn2 : ‖wkpIntervalDeriv a b 4 2 u‖ ≤ 13 * (b - a) ^ 2 * ‖f‖ := by
      refine (bound_deriv 2 (by omega) (c := 13 * (b - a)) (by positivity) hG₂c hw₂
        fun t ht ↦ ?_).trans_eq (by ring)
      simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply]
      refine (abs_sub _ _).trans ?_
      have h1 := hG₂bd t ht; have h2 := (hH_bd t ht).2.2.1
      dsimp [M_base] at h2 ⊢; linarith
    have hn3 : ‖wkpIntervalDeriv a b 4 3 u‖ ≤ 19 * (b - a) * ‖f‖ := by
      refine bound_deriv 3 (by omega) (c := 19) (by positivity) hG₃c hw₃ fun t ht ↦ ?_
      simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply]
      refine (abs_sub _ _).trans ?_
      have h1 := hG₃bd t ht; have h2 := (hH_bd t ht).2.2.2
      dsimp [M_base] at h2 ⊢; linarith
    have hsq_sum : ‖u‖ ^ 2 ≤ (clampedBiharmonicConst a b * ‖f‖) ^ 2 := by
      rw [norm_sq_wkp_eq_sum_wkpIntervalDeriv a b 4 u]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [hu4, mul_pow, clampedBiharmonicConst_def, Real.sq_sqrt (by positivity)]
      have s0 := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hn0
      have s1 := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hn1
      have s2 := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hn2
      have s3 := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hn3
      nlinarith
    exact le_of_sq_le_sq hsq_sum (mul_nonneg (clampedBiharmonicConst_pos a b).le (norm_nonneg f))
  refine ⟨u, ⟨hu4, hu0a, hu0b, hu1a, hu1b, hnorm_u⟩, fun v ⟨hv4, hv0a, hv0b, hv1a, hv1b, _⟩ ↦ ?_⟩
  have hd4 : wkpIntervalDeriv a b 4 4 (v - u) = 0 := by rw [map_sub, hv4, hu4, sub_self]
  let d := v - u
  have : IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo a b
  have hwk3 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (wkpIntervalDeriv a b 4 3 d) 0 1 :=
    (hasWeakLineDerivOn_wkpIntervalDeriv a b 4 3 le_rfl d).congr_ae_deriv
      (by rw [hd4]; exact Lp.coeFn_zero ℝ 2 _)
  obtain ⟨c₃, hc₃⟩ := hwk3.exists_ae_eq_const
  have hwk2 := (hasWeakLineDerivOn_wkpIntervalDeriv a b 4 2 (by omega) d).congr_ae_deriv hc₃
  obtain ⟨c₂, hc₂⟩ := hwk2.exists_ae_eq_add_intervalIntegral_left (integrableOn_const (by simp))
  have hc₂' : (wkpIntervalDeriv a b 4 2 d : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ c₂ + c₃ * (t - a) :=
    hc₂.mono fun t ht ↦ by
      rw [ht]; dsimp only
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hwk1 := (hasWeakLineDerivOn_wkpIntervalDeriv a b 4 1 (by omega) d).congr_ae_deriv hc₂'
  have hint2 : IntegrableOn (fun t ↦ c₂ + c₃ * (t - a)) (Ioo a b) volume :=
    (continuous_const.add (continuous_const.mul
      (continuous_id.sub continuous_const))).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  obtain ⟨c₁, hc₁⟩ := hwk1.exists_ae_eq_add_intervalIntegral_left hint2
  let P : ℝ[X] := Polynomial.C (wkpIntervalTrace hab 4 0 d pt_a) +
    Polynomial.C c₁ * (Polynomial.X - Polynomial.C a) +
    Polynomial.C (c₂ / 2) * (Polynomial.X - Polynomial.C a) ^ 2 +
    Polynomial.C (c₃ / 6) * (Polynomial.X - Polynomial.C a) ^ 3
  have hP_deg : P.natDegree ≤ 3 := by
    dsimp [P]
    have d0 : (Polynomial.C (wkpIntervalTrace hab 4 0 d pt_a) : ℝ[X]).natDegree ≤ 3 := by simp
    have d1 : (Polynomial.C c₁ * (Polynomial.X - Polynomial.C a)).natDegree ≤ 3 :=
      Polynomial.natDegree_mul_le.trans (by simp)
    have d2 : (Polynomial.C (c₂ / 2) * (Polynomial.X - Polynomial.C a) ^ 2).natDegree ≤ 3 :=
      Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_pow_le.trans (by simp))
    have d3 : (Polynomial.C (c₃ / 6) * (Polynomial.X - Polynomial.C a) ^ 3).natDegree ≤ 3 :=
      Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_pow_le.trans (by simp))
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le d0 d1)) d2)) d3)
  let pW := wkpOfContDiff a b 4 (fun t ↦ P.eval t) (contDiff_eval_poly 4 P)
  have hP1 : ∀ t, P.derivative.eval t =
      c₁ + c₂ * (t - a) + c₃ / 2 * (t - a) ^ 2 := fun t ↦ by
    dsimp [P]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
      zero_mul, zero_add, sub_zero, mul_one, Nat.cast_ofNat, map_ofNat,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
    ring
  have hc₁' : (wkpIntervalDeriv a b 4 1 d : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ P.derivative.eval t := by
    refine hc₁.mono fun t ht ↦ ?_
    rw [ht]; dsimp only
    rw [hP1]
    have hftc : ∫ s in a..t, (c₂ + c₃ * (s - a)) = c₂ * (t - a) + c₃ / 2 * (t - a) ^ 2 := by
      have hd_antideriv : ∀ x ∈ uIcc a t,
          HasDerivAt (fun s ↦ c₂ * (s - a) + c₃ / 2 * (s - a) ^ 2) (c₂ + c₃ * (x - a)) x := by
        intro x _
        have h1 : HasDerivAt (fun s ↦ c₂ * (s - a)) (c₂ * 1) x :=
          ((hasDerivAt_id x).sub_const a).const_mul c₂
        have h2 : HasDerivAt (fun s ↦ c₃ / 2 * (s - a) ^ 2)
            (c₃ / 2 * ((2 : ℕ) * (x - a) ^ 1 * 1)) x :=
          (((hasDerivAt_id x).sub_const a).pow 2).const_mul (c₃ / 2)
        exact (h1.add h2).congr_deriv (by norm_num; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_antideriv
        ((continuous_const.add (continuous_const.mul
          (continuous_id.sub continuous_const))).intervalIntegrable a t)]
      ring
    rw [hftc]; ring
  have hwk0_diff : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (wkpIntervalDeriv a b 4 0 (d - pW)) 0 1 := by
    have h := hasWeakLineDerivOn_wkpIntervalDeriv a b 4 0 (by omega) (d - pW)
    refine h.congr_ae_deriv ?_
    have hlin : (wkpIntervalDeriv a b 4 1 (d - pW) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        (wkpIntervalDeriv a b 4 1 d : ℝ → ℝ) - (wkpIntervalDeriv a b 4 1 pW : ℝ → ℝ) := by
      rw [map_sub]; exact Lp.coeFn_sub _ _
    have hpW1 := wkpIntervalDeriv_wkpOfContDiff_ae_eq a b 4 1 (by omega) (contDiff_eval_poly 4 P)
    have hsub0 : (fun t ↦ P.derivative.eval t) - iteratedDeriv 1 (fun t ↦ P.eval t) =ᵐ[
        volume.restrict (Ioo a b)] (0 : ℝ → ℝ) :=
      Eventually.of_forall fun t ↦ by
        rw [Pi.sub_apply, iteratedDeriv_eval_poly, Function.iterate_one, sub_self]; rfl
    exact hlin.trans ((hc₁'.sub hpW1).trans hsub0)
  obtain ⟨c₀, hc₀⟩ := hwk0_diff.exists_ae_eq_const
  have htr_diff0 : ∀ p : Icc a b, wkpIntervalTrace hab 4 0 (d - pW) p = c₀ := fun p ↦
    wkpIntervalTrace_eq_of_ae_continuousOn hab (by omega) continuousOn_const hc₀ p
  have hc₀_zero : c₀ = 0 := by
    have h := (htr_diff0 pt_a).symm
    rw [map_sub, ContinuousMap.sub_apply,
      wkpIntervalTrace_wkpOfContDiff hab 4 0 (by omega) (contDiff_eval_poly 4 P) pt_a,
      iteratedDeriv_zero] at h
    have hPa : P.eval a = wkpIntervalTrace hab 4 0 d pt_a := by simp [P, pt_a]
    linarith
  have hd_eq_pW : d = pW := by
    apply TauCeti.Wkp.ext 4; apply Lp.ext
    have hlin : (TauCeti.Wkp.value 4 (d - pW) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        (TauCeti.Wkp.value 4 d : ℝ → ℝ) - (TauCeti.Wkp.value 4 pW : ℝ → ℝ) := by
      rw [show TauCeti.Wkp.value 4 (d - pW) = TauCeti.Wkp.value 4 d - TauCeti.Wkp.value 4 pW by
        rw [← TauCeti.Wkp.valueL_apply, ← TauCeti.Wkp.valueL_apply,
          ← TauCeti.Wkp.valueL_apply, map_sub]]
      exact Lp.coeFn_sub _ _
    have h0_val : wkpIntervalDeriv a b 4 0 (d - pW) = TauCeti.Wkp.value 4 (d - pW) := by
      rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply]
    rw [h0_val] at hc₀
    filter_upwards [hlin.symm.trans hc₀] with t ht
    rw [Pi.sub_apply, hc₀_zero] at ht
    linarith
  have hd0a : wkpIntervalTrace hab 4 0 d pt_a = 0 := by
    change (wkpIntervalTrace hab 4 0 (v - u)) pt_a = 0
    rw [map_sub, ContinuousMap.sub_apply, hv0a, hu0a, sub_self]
  have hd0b : wkpIntervalTrace hab 4 0 d pt_b = 0 := by
    change (wkpIntervalTrace hab 4 0 (v - u)) pt_b = 0
    rw [map_sub, ContinuousMap.sub_apply, hv0b, hu0b, sub_self]
  have hd1a : wkpIntervalTrace hab 4 1 d pt_a = 0 := by
    change (wkpIntervalTrace hab 4 1 (v - u)) pt_a = 0
    rw [map_sub, ContinuousMap.sub_apply, hv1a, hu1a, sub_self]
  have hd1b : wkpIntervalTrace hab 4 1 d pt_b = 0 := by
    change (wkpIntervalTrace hab 4 1 (v - u)) pt_b = 0
    rw [map_sub, ContinuousMap.sub_apply, hv1b, hu1b, sub_self]
  have hP_eval_a : P.eval a = 0 := by
    have h := hd0a; rw [hd_eq_pW, wkpIntervalTrace_wkpOfContDiff hab 4 0 (by omega)] at h
    simpa [pt_a] using h
  have hP_eval_b : P.eval b = 0 := by
    have h := hd0b; rw [hd_eq_pW, wkpIntervalTrace_wkpOfContDiff hab 4 0 (by omega)] at h
    simpa [pt_b] using h
  have hP_deriv_a : P.derivative.eval a = 0 := by
    have h := hd1a; rw [hd_eq_pW, wkpIntervalTrace_wkpOfContDiff hab 4 1 (by omega)] at h
    simpa [pt_a, iteratedDeriv_eval_poly] using h
  have hP_deriv_b : P.derivative.eval b = 0 := by
    have h := hd1b; rw [hd_eq_pW, wkpIntervalTrace_wkpOfContDiff hab 4 1 (by omega)] at h
    simpa [pt_b, iteratedDeriv_eval_poly] using h
  have hP_zero : P = 0 := by
    have hrep := CubicSpline.hermitePoly_of_natDegree_le_three hab.ne hP_deg
    rw [hP_eval_a, hP_eval_b, hP_deriv_a, hP_deriv_b, CubicSpline.hermitePoly_const,
      map_zero] at hrep
    exact hrep.symm
  have hpW_zero : pW = 0 := by
    apply TauCeti.Wkp.ext 4; apply Lp.ext
    have h0v : TauCeti.Wkp.value 4 (0 : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4) = 0 := by
      rw [← TauCeti.Wkp.valueL_apply, map_zero]
    rw [h0v]
    refine (wkpOfContDiff_value_ae_eq a b 4 (contDiff_eval_poly 4 P)).trans ?_
    simp only [hP_zero, Polynomial.eval_zero]
    exact (Lp.coeFn_zero ℝ 2 _).symm
  exact sub_eq_zero.mp (hd_eq_pW.trans hpW_zero)

end NumericalAnalysis.DiscontinuousGalerkin
