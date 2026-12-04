module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polynomial Oscillatory Integrals and Vaughan's Decay Bound

This module establishes van der Corput's oscillatory integral decay bound for smooth phases and
Vaughan's oscillatory integral bound for arbitrary degree-$K$ real polynomials on $[-1, 1]$,
together with multivariable box integrability and tail-decay estimates for circle-method singular
integrals:

- The symmetric degree-$K$ polynomial oscillatory integral `CircleMethod.polyOscIntegral` on
  $[-P, P]$, its continuity, trivial length bound $2P$, scaling identity, and a concrete $K = 1$
  vanishing witness (`CircleMethod.polyOscIntegral_one_one_one`).
- **Van der Corput's oscillatory integral lemma**
  (`CircleMethod.norm_integral_stdExp_le_of_deriv_ge` for $k = 1$ with monotone derivative, and
  `CircleMethod.norm_integral_stdExp_le_of_iteratedDeriv_ge` for arbitrary order $k \ge 1$ by
  induction).
- **Taylor lower bound for polynomial derivatives** (`CircleMethod.exists_deriv_ge_of_poly`): at
  every point $z \in [-1, 1]$, the largest coefficient $|\xi_k|$ of
  $P(z) = \sum_{k=0}^{K-1} \xi_k z^{k+1}$ is bounded by $3 \max_{1 \le j \le K} |P^{(j)}(z)|$.
- **Vaughan's polynomial oscillatory integral bound**
  (`CircleMethod.exists_vaughan_polyOscIntegral_bound` and
  `CircleMethod.exists_vaughan_polyOscIntegral_min_bound`): partitioning $[-1, 1]$ by the finite
  root sets of $P''$ and $P^{(j)} \pm M/3$ yields
  $\|\mathrm{polyOscIntegral}\; K\; 1\; \xi\| \le C (1 + \sup_k |\xi_k|)^{-1/K}$ and the
  corresponding $\min(1, M^{-1/K})$ bound when $M > 0$.
- **Multivariable box integrability and tail decay**
  (`CircleMethod.integrable_one_add_supNorm_rpow_neg`,
  `CircleMethod.integrable_norm_polyOscIntegral_pow`, and
  `CircleMethod.exists_setIntegral_one_add_supNorm_tail_le`): integrability of
  $(1 + \|\xi\|)^{-p}$ for $p > K$, integrability of $\|\mathrm{polyOscIntegral}\; K\; 1\; \xi\|^m$
  for $m > K^2$ (and in particular for $m = K(K + 1)$), and $O(Q^{-1})$ tail decay of
  $\int_{\|\xi\| \ge Q} (1 + \|\xi\|)^{-(K+1)}\, d\xi$ for $Q \ge 1$.

## Main declarations

- `CircleMethod.polyOscIntegral`, `CircleMethod.polyOscIntegral_def`,
  `CircleMethod.continuous_polyOscIntegral`, `CircleMethod.norm_polyOscIntegral_le`,
  `CircleMethod.polyOscIntegral_scale`, `CircleMethod.polyOscIntegral_one_one_one`:
  polynomial oscillatory integral, basic estimates, scaling, and $K = 1$ witness.
- `CircleMethod.norm_integral_stdExp_le_of_deriv_ge`,
  `CircleMethod.norm_integral_stdExp_le_of_iteratedDeriv_ge`: first-derivative and arbitrary-order
  van der Corput oscillatory integral estimates.
- `CircleMethod.exists_deriv_ge_of_poly`: Taylor derivative lower bound on $[-1, 1]$.
- `CircleMethod.exists_vaughan_polyOscIntegral_bound`,
  `CircleMethod.exists_vaughan_polyOscIntegral_min_bound`: Vaughan's polynomial oscillatory integral
  decay bounds.
- `CircleMethod.integrable_one_add_supNorm_rpow_neg`,
  `CircleMethod.integrable_norm_polyOscIntegral_pow`,
  `CircleMethod.exists_setIntegral_one_add_supNorm_tail_le`: multivariable Lebesgue integrability
  and tail decay for circle-method singular integrals.
-/

public section

namespace CircleMethod

/-! ### Polynomial oscillatory integral: definition, continuity, trivial bound, and scaling -/

/-- Symmetric polynomial oscillatory integral
$\int_{-P}^{P} e\!\left(\sum_{k=0}^{K-1} \xi_k z^{k+1}\right)\, dz$. -/
noncomputable def polyOscIntegral (K : ℕ) (P : ℝ) (ξ : Fin K → ℝ) : ℂ :=
  ∫ z in (-P)..P, stdExp (∑ k : Fin K, ξ k * z ^ (k.val + 1))

/-- Definitional equality for `CircleMethod.polyOscIntegral`. -/
theorem polyOscIntegral_def (K : ℕ) (P : ℝ) (ξ : Fin K → ℝ) :
    polyOscIntegral K P ξ = ∫ z in (-P)..P, stdExp (∑ k : Fin K, ξ k * z ^ (k.val + 1)) := by
  rfl

/-- The polynomial oscillatory integral `CircleMethod.polyOscIntegral K P` depends continuously on
the coefficient vector $\xi \in \mathbb{R}^K$. -/
@[fun_prop]
theorem continuous_polyOscIntegral (K : ℕ) (P : ℝ) : Continuous (polyOscIntegral K P) := by
  have hcont : Continuous (fun p : (Fin K → ℝ) × ℝ ↦
      stdExp (∑ k : Fin K, p.1 k * p.2 ^ (k.val + 1))) := by
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont (-P) P

/-- Trivial length bound $\|\mathrm{polyOscIntegral}\; K\; P\; \xi\| \le 2P$ for $P \ge 0$. -/
theorem norm_polyOscIntegral_le {K : ℕ} {P : ℝ} (hP : 0 ≤ P) (ξ : Fin K → ℝ) :
    ‖polyOscIntegral K P ξ‖ ≤ 2 * P := by
  rw [polyOscIntegral_def]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (a := -P) (b := P) (f := fun z ↦ stdExp (∑ k : Fin K, ξ k * z ^ (k.val + 1)))
    fun z _ ↦ (norm_stdExp _).le
  rw [one_mul, show P - -P = 2 * P by ring, abs_of_nonneg (by linarith)] at h1
  exact h1

/-- Change-of-variables scaling identity for `CircleMethod.polyOscIntegral` when $P > 0$. -/
theorem polyOscIntegral_scale {K : ℕ} {P : ℝ} (hP : 0 < P) (ξ : Fin K → ℝ) :
    polyOscIntegral K P ξ =
      (P : ℂ) * polyOscIntegral K 1 (fun k ↦ ξ k * P ^ (k.val + 1)) := by
  rw [polyOscIntegral_def, polyOscIntegral_def]
  have hsub := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1) (c := P)
    (f := fun z : ℝ ↦ stdExp (∑ k : Fin K, ξ k * z ^ (k.val + 1))) hP.ne'
  rw [mul_neg, mul_one, Complex.real_smul, Complex.ofReal_inv] at hsub
  have hP_ne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
  have hmul : (P : ℂ) * ∫ t in (-1 : ℝ)..1, stdExp (∑ k : Fin K, ξ k * (P * t) ^ (k.val + 1)) =
      ∫ z in (-P)..P, stdExp (∑ k : Fin K, ξ k * z ^ (k.val + 1)) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hP_ne, one_mul]
  rw [← hmul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, mul_assoc]

/-- Concrete vanishing witness at $K = 1$: $\int_{-1}^{1} e(z)\, dz = 0$. -/
theorem polyOscIntegral_one_one_one : polyOscIntegral 1 1 (fun _ ↦ 1) = 0 := by
  rw [polyOscIntegral_def]
  have hrew : (fun z : ℝ ↦ stdExp (∑ k : Fin 1, (1 : ℝ) * z ^ (k.val + 1))) = stdExp := by
    ext z; simp
  rw [hrew]
  set c : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hc_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hderiv : ∀ z ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ c * stdExp t) (stdExp z) z := fun z _ ↦ by
    have h := (hasDerivAt_stdExp z).const_mul c
    rwa [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul] at h
  have hint : IntervalIntegrable stdExp MeasureTheory.volume (-1 : ℝ) 1 :=
    continuous_stdExp.intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hneg : stdExp (-1 : ℝ) = 1 := by simpa using stdExp_intCast (-1)
  rw [stdExp_one, hneg, sub_self]

/-! ### Van der Corput's oscillatory integral lemma -/

private lemma contDiff_iteratedDeriv_top {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ) (n : ℕ) :
    ContDiff ℝ ⊤ (iteratedDeriv n φ) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hφ
  | succ n ih =>
    have hsucc : iteratedDeriv (n + 1) φ = deriv (iteratedDeriv n φ) := iteratedDeriv_succ
    rw [hsucc]
    have h := ih.deriv' (n := (⊤ : WithTop ℕ∞))
    exact h

private lemma deriv_nonneg_on_Ioo_of_monotoneOn {g : ℝ → ℝ} {a b : ℝ}
    (hg : Differentiable ℝ g) (hmono : MonotoneOn g (Set.Icc a b)) :
    ∀ t ∈ Set.Ioo a b, 0 ≤ deriv g t := by
  intro t ht
  have hwithin : derivWithin g (Set.Icc a b) t = deriv g t :=
    (hg t).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_of_mem_nhds (Icc_mem_nhds ht.1 ht.2))
  rw [← hwithin]
  exact hmono.derivWithin_nonneg

private lemma deriv_nonpos_on_Ioo_of_antitoneOn {g : ℝ → ℝ} {a b : ℝ}
    (hg : Differentiable ℝ g) (hanti : AntitoneOn g (Set.Icc a b)) :
    ∀ t ∈ Set.Ioo a b, deriv g t ≤ 0 := by
  intro t ht
  have hwithin : derivWithin g (Set.Icc a b) t = deriv g t :=
    (hg t).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_of_mem_nhds (Icc_mem_nhds ht.1 ht.2))
  rw [← hwithin]
  exact hanti.derivWithin_nonpos

/-- First-derivative van der Corput oscillatory integral bound: if $\varphi$ is $C^2$ on $[a, b]$
($a \le b$) with monotone (or antitone) first derivative satisfying $|\varphi'(t)| \ge \lambda > 0$
on $[a, b]$, then $\left\|\int_a^b e(\varphi(t))\, dt\right\| \le \frac{2}{\pi \lambda}$. -/
theorem norm_integral_stdExp_le_of_deriv_ge {φ : ℝ → ℝ} {a b lam : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam)
    (hφ : ContDiff ℝ 2 φ)
    (hmono : MonotoneOn (deriv φ) (Set.Icc a b) ∨ AntitoneOn (deriv φ) (Set.Icc a b))
    (hge : ∀ t ∈ Set.Icc a b, lam ≤ |deriv φ t|) :
    ‖∫ t in a..b, stdExp (φ t)‖ ≤ 2 / (Real.pi * lam) := by
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ'_contDiff : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hφ'_cont : Continuous (deriv φ) := hφ'_contDiff.continuous
  have hφ''_cont : Continuous (deriv (deriv φ)) := hφ'_contDiff.continuous_deriv le_rfl
  have hφ_diff : ∀ t : ℝ, HasDerivAt φ (deriv φ t) t := fun t ↦
    (hφ.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0) t).hasDerivAt
  have hφ'_diff : Differentiable ℝ (deriv φ) := hφ'_contDiff.differentiable one_ne_zero
  have hne : ∀ t ∈ Set.Icc a b, deriv φ t ≠ 0 := fun t ht ↦
    abs_pos.mp (lt_of_lt_of_le hlam (hge t ht))
  -- Integration by parts with F(t) = stdExp(φ(t)) / (2πi φ'(t))
  set κ : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hκ_norm : ‖κ‖ = 1 / (2 * Real.pi) := by
    dsimp [κ]
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, one_div]
  have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  set F : ℝ → ℂ := fun t ↦ κ * (((deriv φ t)⁻¹ : ℝ) : ℂ) * stdExp (φ t)
  set G : ℝ → ℂ := fun t ↦
    κ * (((-(deriv (deriv φ) t / (deriv φ t) ^ 2) : ℝ)) : ℂ) * stdExp (φ t)
  have hinv_cont : ContinuousOn (fun t ↦ (deriv φ t)⁻¹) (Set.Icc a b) :=
    hφ'_cont.continuousOn.inv₀ hne
  have hF_cont : ContinuousOn F (Set.Icc a b) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hinv_cont)).mul
      (continuous_stdExp.comp hφ_cont).continuousOn
  have hG_cont : ContinuousOn G (Set.Icc a b) := by
    have hq : ContinuousOn (fun t ↦ -(deriv (deriv φ) t / (deriv φ t) ^ 2)) (Set.Icc a b) :=
      (hφ''_cont.continuousOn.div (hφ'_cont.continuousOn.pow 2)
        fun t ht ↦ pow_ne_zero 2 (hne t ht)).neg
    exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hq)).mul
      (continuous_stdExp.comp hφ_cont).continuousOn
  have hinv_hasDeriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s ↦ (deriv φ s)⁻¹) (-(deriv (deriv φ) t / (deriv φ t) ^ 2)) t := by
    intro t ht
    have ht_ne : deriv φ t ≠ 0 := hne t (Set.Ioo_subset_Icc_self ht)
    have h := (hφ'_diff t).hasDerivAt.inv ht_ne
    rw [neg_div] at h
    exact h
  have hF_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt F (G t + stdExp (φ t)) t := fun t ht ↦ by
    have ht_ne : deriv φ t ≠ 0 := hne t (Set.Ioo_subset_Icc_self ht)
    have hinvC : HasDerivAt (fun s ↦ (((deriv φ s)⁻¹ : ℝ) : ℂ))
        (((-(deriv (deriv φ) t / (deriv φ t) ^ 2) : ℝ)) : ℂ) t := by
      have h1 := (Complex.ofRealCLM.hasDerivAt (x := (deriv φ t)⁻¹)).scomp t (hinv_hasDeriv t ht)
      simpa only [Function.comp_def, Complex.real_smul, Complex.ofRealCLM_apply,
        Complex.ofReal_one, mul_one] using h1
    have hexp : HasDerivAt (fun s ↦ stdExp (φ s))
        (((deriv φ t : ℝ) : ℂ) * (2 * Real.pi * Complex.I * stdExp (φ t))) t := by
      simpa only [Function.comp_def, Complex.real_smul] using
        (hasDerivAt_stdExp (φ t)).scomp t (hφ_diff t)
    have hprod := (hinvC.const_mul κ).mul hexp
    have hsimp : κ * (((-(deriv (deriv φ) t / (deriv φ t) ^ 2) : ℝ)) : ℂ) * stdExp (φ t) +
        κ * (((deriv φ t)⁻¹ : ℝ) : ℂ) *
          (((deriv φ t : ℝ) : ℂ) * (2 * Real.pi * Complex.I * stdExp (φ t))) =
        G t + stdExp (φ t) := by
      dsimp [G, κ]
      have htC : ((deriv φ t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
      rw [Complex.ofReal_inv]
      have hcancel : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((deriv φ t : ℝ) : ℂ)⁻¹ *
          (((deriv φ t : ℝ) : ℂ) * (2 * Real.pi * Complex.I * stdExp (φ t))) = stdExp (φ t) := by
        field_simp [h2piI_ne, htC]
      rw [hcancel]
    exact hsimp ▸ hprod
  have hint_G : IntervalIntegrable G MeasureTheory.volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hG_cont.integrableOn_Icc
  have hint_exp : IntervalIntegrable (fun t ↦ stdExp (φ t)) MeasureTheory.volume a b :=
    (continuous_stdExp.comp hφ_cont).intervalIntegrable a b
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont hF_deriv
    (hint_G.add hint_exp)
  rw [intervalIntegral.integral_add hint_G hint_exp] at hFTC
  have heq : ∫ t in a..b, stdExp (φ t) = F b - F a - ∫ t in a..b, G t := by
    linear_combination hFTC
  have hF_le : ∀ x ∈ Set.Icc a b, ‖F x‖ ≤ 1 / (2 * Real.pi * lam) := fun x hx ↦ by
    dsimp [F]
    rw [norm_mul, norm_mul, hκ_norm, Complex.norm_real, Real.norm_eq_abs, abs_inv, norm_stdExp,
      mul_one]
    have hinv_le : |deriv φ x|⁻¹ ≤ lam⁻¹ := inv_anti₀ hlam (hge x hx)
    calc 1 / (2 * Real.pi) * |deriv φ x|⁻¹
        ≤ 1 / (2 * Real.pi) * lam⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = 1 / (2 * Real.pi * lam) := by field_simp [Real.pi_ne_zero, hlam.ne']
  have hsign'' : (∀ t ∈ Set.Ioo a b, 0 ≤ deriv (deriv φ) t) ∨
      (∀ t ∈ Set.Ioo a b, deriv (deriv φ) t ≤ 0) :=
    hmono.imp (deriv_nonneg_on_Ioo_of_monotoneOn hφ'_diff)
      (deriv_nonpos_on_Ioo_of_antitoneOn hφ'_diff)
  have hinv_ftc : ∫ t in a..b, -(deriv (deriv φ) t / (deriv φ t) ^ 2) =
      (deriv φ b)⁻¹ - (deriv φ a)⁻¹ := by
    have hint_inv : IntervalIntegrable (fun t ↦ -(deriv (deriv φ) t / (deriv φ t) ^ 2))
        MeasureTheory.volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((hφ''_cont.continuousOn.div (hφ'_cont.continuousOn.pow 2)
          fun t ht ↦ pow_ne_zero 2 (hne t ht)).neg).integrableOn_Icc
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hinv_cont hinv_hasDeriv hint_inv
  have hae_ne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ b := by
    rw [MeasureTheory.ae_iff]
    simp
  have hintG_le : ‖∫ t in a..b, G t‖ ≤ 1 / (Real.pi * lam) := by
    have h1 : ‖∫ t in a..b, G t‖ ≤ ∫ t in a..b, ‖G t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have h2 : ∫ t in a..b, ‖G t‖ =
        1 / (2 * Real.pi) * ∫ t in a..b, |-(deriv (deriv φ) t / (deriv φ t) ^ 2)| := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [G]
      rw [norm_mul, norm_mul, hκ_norm, Complex.norm_real, Real.norm_eq_abs, norm_stdExp, mul_one]
    have h3 : ∫ t in a..b, |-(deriv (deriv φ) t / (deriv φ t) ^ 2)| =
        |(deriv φ b)⁻¹ - (deriv φ a)⁻¹| := by
      rcases hsign'' with hnn | hnp
      · have hcongr : ∫ t in a..b, |-(deriv (deriv φ) t / (deriv φ t) ^ 2)| =
            -(∫ t in a..b, -(deriv (deriv φ) t / (deriv φ t) ^ 2)) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [hae_ne] with t ht hmem
          rw [Set.uIoc_of_le hab] at hmem
          have hdiv_nn : 0 ≤ deriv (deriv φ) t / (deriv φ t) ^ 2 :=
            div_nonneg (hnn t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩) (sq_nonneg _)
          rw [abs_neg, abs_of_nonneg hdiv_nn, neg_neg]
        rw [hcongr, hinv_ftc]
        have hnonneg : 0 ≤ -((deriv φ b)⁻¹ - (deriv φ a)⁻¹) := by
          rw [← hinv_ftc, ← hcongr]
          exact intervalIntegral.integral_nonneg hab fun t _ ↦ abs_nonneg _
        rw [← abs_neg, abs_of_nonneg hnonneg]
      · have hcongr : ∫ t in a..b, |-(deriv (deriv φ) t / (deriv φ t) ^ 2)| =
            ∫ t in a..b, -(deriv (deriv φ) t / (deriv φ t) ^ 2) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [hae_ne] with t ht hmem
          rw [Set.uIoc_of_le hab] at hmem
          have hdiv_np : deriv (deriv φ) t / (deriv φ t) ^ 2 ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (hnp t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩) (sq_nonneg _)
          rw [abs_of_nonneg (neg_nonneg.mpr hdiv_np)]
        rw [hcongr, hinv_ftc]
        have hnonneg : 0 ≤ (deriv φ b)⁻¹ - (deriv φ a)⁻¹ := by
          rw [← hinv_ftc, ← hcongr]
          exact intervalIntegral.integral_nonneg hab fun t _ ↦ abs_nonneg _
        rw [abs_of_nonneg hnonneg]
    have hdiff_le : |(deriv φ b)⁻¹ - (deriv φ a)⁻¹| ≤ 2 / lam := by
      have ha_le : |(deriv φ a)⁻¹| ≤ lam⁻¹ := by
        rw [abs_inv]; exact inv_anti₀ hlam (hge a (Set.left_mem_Icc.mpr hab))
      have hb_le : |(deriv φ b)⁻¹| ≤ lam⁻¹ := by
        rw [abs_inv]; exact inv_anti₀ hlam (hge b (Set.right_mem_Icc.mpr hab))
      calc |(deriv φ b)⁻¹ - (deriv φ a)⁻¹|
          ≤ |(deriv φ b)⁻¹| + |(deriv φ a)⁻¹| := abs_sub _ _
        _ ≤ lam⁻¹ + lam⁻¹ := add_le_add hb_le ha_le
        _ = 2 / lam := by ring
    calc ‖∫ t in a..b, G t‖
        ≤ 1 / (2 * Real.pi) * |(deriv φ b)⁻¹ - (deriv φ a)⁻¹| := by rw [← h3, ← h2]; exact h1
      _ ≤ 1 / (2 * Real.pi) * (2 / lam) :=
          mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      _ = 1 / (Real.pi * lam) := by field_simp [Real.pi_ne_zero, hlam.ne']
  rw [heq]
  have hFb := hF_le b (Set.right_mem_Icc.mpr hab)
  have hFa := hF_le a (Set.left_mem_Icc.mpr hab)
  calc ‖F b - F a - ∫ t in a..b, G t‖
      ≤ ‖F b - F a‖ + ‖∫ t in a..b, G t‖ := norm_sub_le _ _
    _ ≤ (‖F b‖ + ‖F a‖) + ‖∫ t in a..b, G t‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (1 / (2 * Real.pi * lam) + 1 / (2 * Real.pi * lam)) + 1 / (Real.pi * lam) :=
        add_le_add (add_le_add hFb hFa) hintG_le
    _ = 2 / (Real.pi * lam) := by field_simp [Real.pi_ne_zero, hlam.ne']; ring

private lemma norm_integral_stdExp_le_length {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ‖∫ t in a..b, stdExp (φ t)‖ ≤ b - a := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (a := a) (b := b) (f := fun t ↦ stdExp (φ t)) fun t _ ↦ (norm_stdExp _).le
  simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h1

private lemma abs_sub_ge_of_deriv_ge {g : ℝ → ℝ} {a b lam : ℝ} (hg : ContDiff ℝ 1 g)
    (hge : ∀ t ∈ Set.Icc a b, lam ≤ |deriv g t|) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, lam * |y - x| ≤ |g y - g x| := by
  have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  intro x hx y hy
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · rcases lt_or_gt_of_ne hxy with hlt | hgt
    · obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g hlt
        hg.continuous.continuousOn hdiff.differentiableOn
      have hcIcc : c ∈ Set.Icc a b := ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
      have hsub : g y - g x = deriv g c * (y - x) := by
        rw [hmv, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      rw [hsub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hge c hcIcc) (abs_nonneg _)
    · obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g hgt
        hg.continuous.continuousOn hdiff.differentiableOn
      have hcIcc : c ∈ Set.Icc a b := ⟨hy.1.trans hc.1.le, hc.2.le.trans hx.2⟩
      have hsub : g x - g y = deriv g c * (x - y) := by
        rw [hmv, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
      rw [abs_sub_comm y x, abs_sub_comm (g y) (g x), hsub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hge c hcIcc) (abs_nonneg _)

private lemma abs_sub_min_le_abs {g : ℝ → ℝ} {a b c : ℝ} (hg : Continuous g)
    (hc : c ∈ Set.Icc a b) (hmin : IsMinOn (fun x ↦ |g x|) (Set.Icc a b) c) :
    ∀ t ∈ Set.Icc a b, |g t - g c| ≤ |g t| := by
  intro t ht
  rcases lt_trichotomy (g c) 0 with hneg | hzero | hpos
  · have hle : g t ≤ g c := by
      by_contra hgt
      push Not at hgt
      rcases le_or_gt (g t) 0 with ht0 | ht0
      · have hm : |g c| ≤ |g t| := hmin ht
        rw [abs_of_nonpos ht0, abs_of_neg hneg] at hm
        linarith
      · rcases le_total c t with hct | htc
        · have hsub : Set.Icc c t ⊆ Set.Icc a b := Set.Icc_subset_Icc hc.1 ht.2
          obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hct hg.continuousOn ⟨hneg.le, ht0.le⟩
          have hm : |g c| ≤ |g w| := hmin (hsub hw)
          rw [hw0, abs_zero, abs_of_neg hneg] at hm
          linarith
        · have hsub : Set.Icc t c ⊆ Set.Icc a b := Set.Icc_subset_Icc ht.1 hc.2
          obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' htc hg.continuousOn ⟨hneg.le, ht0.le⟩
          have hm : |g c| ≤ |g w| := hmin (hsub hw)
          rw [hw0, abs_zero, abs_of_neg hneg] at hm
          linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_neg (lt_of_le_of_lt hle hneg)]
    linarith
  · rw [hzero, sub_zero]
  · have hge' : g c ≤ g t := by
      by_contra hlt
      push Not at hlt
      rcases le_or_gt 0 (g t) with ht0 | ht0
      · have hm : |g c| ≤ |g t| := hmin ht
        rw [abs_of_nonneg ht0, abs_of_pos hpos] at hm
        linarith
      · rcases le_total c t with hct | htc
        · have hsub : Set.Icc c t ⊆ Set.Icc a b := Set.Icc_subset_Icc hc.1 ht.2
          obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hct hg.continuousOn ⟨ht0.le, hpos.le⟩
          have hm : |g c| ≤ |g w| := hmin (hsub hw)
          rw [hw0, abs_zero, abs_of_pos hpos] at hm
          linarith
        · have hsub : Set.Icc t c ⊆ Set.Icc a b := Set.Icc_subset_Icc ht.1 hc.2
          obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc htc hg.continuousOn ⟨ht0.le, hpos.le⟩
          have hm : |g c| ≤ |g w| := hmin (hsub hw)
          rw [hw0, abs_zero, abs_of_pos hpos] at hm
          linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hge'), abs_of_pos (lt_of_lt_of_le hpos hge')]
    linarith

private lemma monotoneOn_or_antitoneOn_of_deriv_ne_zero {g : ℝ → ℝ} {a b p q : ℝ}
    (hab : a ≤ b) (hap : a ≤ p) (hqb : q ≤ b) (hg : ContDiff ℝ 2 g)
    (hne : ∀ t ∈ Set.Icc a b, deriv g t ≠ 0) :
    MonotoneOn g (Set.Icc p q) ∨ AntitoneOn g (Set.Icc p q) := by
  have hg_diff : Differentiable ℝ g := hg.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hg'_cont : Continuous (deriv g) := hg.continuous_deriv (by decide : (1 : WithTop ℕ∞) ≤ 2)
  by_cases hpos : 0 < deriv g a
  · left
    refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
      hg.continuous.continuousOn hg_diff.differentiableOn fun t ht ↦ ?_
    have htIcc : t ∈ Set.Icc a b :=
      ⟨hap.trans (interior_subset ht).1, (interior_subset ht).2.trans hqb⟩
    by_contra hlt
    push Not at hlt
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right htIcc.2
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' htIcc.1 hg'_cont.continuousOn ⟨hlt.le, hpos.le⟩
    exact hne w (hsub hw) hw0
  · right
    have hneg : deriv g a < 0 :=
      lt_of_le_of_ne (not_lt.mp hpos) (hne a (Set.left_mem_Icc.mpr hab))
    refine antitoneOn_of_deriv_nonpos (convex_Icc p q)
      hg.continuous.continuousOn hg_diff.differentiableOn fun t ht ↦ ?_
    have htIcc : t ∈ Set.Icc a b :=
      ⟨hap.trans (interior_subset ht).1, (interior_subset ht).2.trans hqb⟩
    by_contra hgt
    push Not at hgt
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right htIcc.2
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc htIcc.1 hg'_cont.continuousOn ⟨hneg.le, hgt.le⟩
    exact hne w (hsub hw) hw0

/-- Van der Corput's $k$-th derivative oscillatory integral lemma: if $\varphi : \mathbb{R} \to
\mathbb{R}$ is smooth (`ContDiff ℝ ⊤ φ`), $a \le b$, $k \ge 1$, $\lambda > 0$,
$|\varphi^{(k)}(t)| \ge \lambda$ on $[a, b]$ (with $\varphi'$ monotone or antitone on $[a, b]$ when
$k = 1$), then
$\left\|\int_a^b e(\varphi(t))\, dt\right\| \le (5 \cdot 2^{k-1} - 2) \lambda^{-1/k}$. -/
theorem norm_integral_stdExp_le_of_iteratedDeriv_ge {φ : ℝ → ℝ} {a b lam : ℝ} {k : ℕ}
    (hab : a ≤ b) (hk : 1 ≤ k) (hlam : 0 < lam) (hφ : ContDiff ℝ ⊤ φ)
    (hmono : k = 1 → MonotoneOn (deriv φ) (Set.Icc a b) ∨ AntitoneOn (deriv φ) (Set.Icc a b))
    (hge : ∀ t ∈ Set.Icc a b, lam ≤ |iteratedDeriv k φ t|) :
    ‖∫ t in a..b, stdExp (φ t)‖ ≤ (5 * (2 : ℝ) ^ (k - 1) - 2) * lam ^ (-(1 / (k : ℝ))) := by
  induction k generalizing a b lam with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · have hge1 : ∀ t ∈ Set.Icc a b, lam ≤ |deriv φ t| := fun t ht ↦ by
        simpa [iteratedDeriv_one] using hge t ht
      have h1 := norm_integral_stdExp_le_of_deriv_ge hab hlam (hφ.of_le le_top) (hmono rfl) hge1
      have hpi : 2 / (Real.pi * lam) ≤
          (5 * (2 : ℝ) ^ (0 + 1 - 1) - 2) * lam ^ (-(1 / ((0 + 1 : ℕ) : ℝ))) := by
        rw [show (0 + 1 - 1 : ℕ) = 0 by rfl, pow_zero, mul_one, show (5 : ℝ) - 2 = 3 by norm_num,
          Nat.cast_one, div_one, Real.rpow_neg_one,
          show 2 / (Real.pi * lam) = (2 / Real.pi) * lam⁻¹ by
            field_simp [Real.pi_ne_zero, hlam.ne']]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hlam.le)
        rw [div_le_iff₀ Real.pi_pos]
        linarith [Real.two_le_pi]
      exact h1.trans hpi
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      set g : ℝ → ℝ := iteratedDeriv k φ
      have hg_smooth : ContDiff ℝ ⊤ g := contDiff_iteratedDeriv_top hφ k
      have hdg : deriv g = iteratedDeriv (k + 1) φ := iteratedDeriv_succ.symm
      have hge_g : ∀ t ∈ Set.Icc a b, lam ≤ |deriv g t| := fun t ht ↦ by
        rw [hdg]; exact hge t ht
      obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab)
        hg_smooth.continuous.abs.continuousOn
      set δ : ℝ := lam ^ (-(1 / ((k + 1 : ℕ) : ℝ)))
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hlam _
      have hcont_exp : Continuous (fun t ↦ stdExp (φ t)) :=
        continuous_stdExp.comp hφ.continuous
      set u : ℝ := max a (c - δ)
      set v : ℝ := min b (c + δ)
      have hau : a ≤ u := le_max_left a (c - δ)
      have huv : u ≤ v := by
        simp only [u, v, max_le_iff, le_min_iff]
        exact ⟨⟨hab, by linarith [hc.2, hδ_pos]⟩, ⟨by linarith [hc.1, hδ_pos], by linarith⟩⟩
      have hvb : v ≤ b := min_le_left b (c + δ)
      have hsplit : ∫ t in a..b, stdExp (φ t) =
          (∫ t in a..u, stdExp (φ t)) + (∫ t in u..v, stdExp (φ t)) +
            (∫ t in v..b, stdExp (φ t)) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hcont_exp.intervalIntegrable a u) (hcont_exp.intervalIntegrable u v),
          intervalIntegral.integral_add_adjacent_intervals
          (hcont_exp.intervalIntegrable a v) (hcont_exp.intervalIntegrable v b)]
      have hmid : ‖∫ t in u..v, stdExp (φ t)‖ ≤ 2 * δ := by
        have hlen : v - u ≤ 2 * δ := by
          have hv : v ≤ c + δ := min_le_right b (c + δ)
          have hu : c - δ ≤ u := le_max_right a (c - δ)
          linarith
        exact (norm_integral_stdExp_le_length huv).trans hlen
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hrpow_id : (lam * δ) ^ (-(1 / (k : ℝ))) = δ := by
        have hexp_ne : (1 : ℝ) + -(1 / ((k + 1 : ℕ) : ℝ)) ≠ 0 := by
          have hlt : 1 / ((k + 1 : ℕ) : ℝ) < 1 := by
            rw [div_lt_one hk1_pos]
            exact_mod_cast (by omega : 1 < k + 1)
          linarith
        have h1 : lam * δ = lam ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          dsimp [δ]
          rw [← Real.rpow_one_add' hlam.le hexp_ne]
          congr 1
          push_cast
          field_simp [hk1_pos.ne']
          ring
        rw [h1, ← Real.rpow_mul hlam.le]
        dsimp [δ]
        congr 1
        field_simp [hk_pos.ne', hk1_pos.ne']
      have hmono_sub : ∀ {p q : ℝ}, a ≤ p → q ≤ b → k = 1 →
          MonotoneOn (deriv φ) (Set.Icc p q) ∨ AntitoneOn (deriv φ) (Set.Icc p q) := by
        intro p q hap hqb hk_eq
        subst hk_eq
        refine monotoneOn_or_antitoneOn_of_deriv_ne_zero hab hap hqb
          ((contDiff_iteratedDeriv_top hφ 1).of_le le_top |> fun h ↦ by
            simpa [iteratedDeriv_one] using h) fun t ht ↦ ?_
        have h := hge t ht
        rw [iteratedDeriv_succ, iteratedDeriv_one] at h
        exact abs_pos.mp (lt_of_lt_of_le hlam h)
      have hge_away : ∀ t ∈ Set.Icc a b, lam * |t - c| ≤ |g t| := fun t ht ↦
        (abs_sub_ge_of_deriv_ge (hg_smooth.of_le le_top) hge_g c hc t ht).trans
          (abs_sub_min_le_abs hg_smooth.continuous hc hmin t ht)
      have hleft : ‖∫ t in a..u, stdExp (φ t)‖ ≤ (5 * (2 : ℝ) ^ (k - 1) - 2) * δ := by
        rcases eq_or_lt_of_le hau with heq | hlt
        · rw [heq, intervalIntegral.integral_same, norm_zero]
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
          nlinarith
        · have hu_eq : u = c - δ := by
            dsimp [u] at hlt ⊢
            rcases lt_max_iff.mp hlt with h1 | h2
            · exact absurd h1 (lt_irrefl a)
            · exact max_eq_right h2.le
          have hge_l : ∀ t ∈ Set.Icc a u, lam * δ ≤ |iteratedDeriv k φ t| := fun t ht ↦ by
            have htIcc : t ∈ Set.Icc a b := ⟨ht.1, ht.2.trans (huv.trans hvb)⟩
            have hdist : δ ≤ |t - c| := by
              rw [abs_of_nonpos (by linarith [ht.2, hu_eq])]
              linarith [ht.2, hu_eq]
            exact (mul_le_mul_of_nonneg_left hdist hlam.le).trans (hge_away t htIcc)
          have hIH := ih hau hk1 (mul_pos hlam hδ_pos)
            (hmono_sub le_rfl (huv.trans hvb)) hge_l
          rwa [hrpow_id] at hIH
      have hright : ‖∫ t in v..b, stdExp (φ t)‖ ≤ (5 * (2 : ℝ) ^ (k - 1) - 2) * δ := by
        rcases eq_or_lt_of_le hvb with heq | hlt
        · rw [heq, intervalIntegral.integral_same, norm_zero]
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
          nlinarith
        · have hv_eq : v = c + δ := by
            dsimp [v] at hlt ⊢
            rcases min_lt_iff.mp hlt with h1 | h2
            · exact absurd h1 (lt_irrefl b)
            · exact min_eq_right h2.le
          have hge_r : ∀ t ∈ Set.Icc v b, lam * δ ≤ |iteratedDeriv k φ t| := fun t ht ↦ by
            have htIcc : t ∈ Set.Icc a b := ⟨(hau.trans huv).trans ht.1, ht.2⟩
            have hdist : δ ≤ |t - c| := by
              rw [abs_of_nonneg (by linarith [ht.1, hv_eq])]
              linarith [ht.1, hv_eq]
            exact (mul_le_mul_of_nonneg_left hdist hlam.le).trans (hge_away t htIcc)
          have hIH := ih hvb hk1 (mul_pos hlam hδ_pos)
            (hmono_sub (hau.trans huv) le_rfl) hge_r
          rwa [hrpow_id] at hIH
      have hconst : (5 * (2 : ℝ) ^ (k - 1) - 2) + 2 + (5 * (2 : ℝ) ^ (k - 1) - 2) =
          5 * (2 : ℝ) ^ k - 2 := by
        have hpow : (2 : ℝ) * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
          simpa [Nat.sub_add_cancel hk1] using (pow_succ' (2 : ℝ) (k - 1)).symm
        linarith
      rw [hsplit]
      calc ‖(∫ t in a..u, stdExp (φ t)) + (∫ t in u..v, stdExp (φ t)) +
              (∫ t in v..b, stdExp (φ t))‖
          ≤ ‖(∫ t in a..u, stdExp (φ t)) + (∫ t in u..v, stdExp (φ t))‖ +
              ‖∫ t in v..b, stdExp (φ t)‖ := norm_add_le _ _
        _ ≤ ‖∫ t in a..u, stdExp (φ t)‖ + ‖∫ t in u..v, stdExp (φ t)‖ +
              ‖∫ t in v..b, stdExp (φ t)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (5 * (2 : ℝ) ^ (k - 1) - 2) * δ + 2 * δ + (5 * (2 : ℝ) ^ (k - 1) - 2) * δ :=
            add_le_add (add_le_add hleft hmid) hright
        _ = (5 * (2 : ℝ) ^ k - 2) * δ := by
            rw [← add_mul, ← add_mul, hconst]
        _ = (5 * (2 : ℝ) ^ (k + 1 - 1) - 2) * lam ^ (-(1 / ((k + 1 : ℕ) : ℝ))) := by
            simp [δ]

/-! ### Taylor lower bound on polynomial derivatives -/

private lemma two_pow_le_factorial_succ (m : ℕ) : 2 ^ m ≤ (m + 1).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega : 2 ≤ m + 2) ih

private lemma sum_range_inv_factorial_le_three (n : ℕ) :
    ∑ m ∈ Finset.range n, (1 : ℝ) / (m.factorial : ℝ) ≤ 3 := by
  have hterm : ∀ m : ℕ, (1 : ℝ) / (m.factorial : ℝ) ≤
      if m = 0 then 1 else (1 / 2 : ℝ) ^ (m - 1) := by
    intro m
    rcases m with _ | m
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [one_div_pow, one_div_le_one_div (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)]
      exact_mod_cast two_pow_le_factorial_succ m
  refine (Finset.sum_le_sum fun m _ ↦ hterm m).trans ?_
  rcases n with _ | n
  · norm_num
  · rw [Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    have hgeom : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 * (1 - (1 / 2 : ℝ) ^ n) := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      ring
    rw [hgeom]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith

private lemma iteratedDeriv_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) (m : ℕ) (z : ℝ) :
    iteratedDeriv m (fun x : ℝ ↦ ∑ i ∈ s, f i x) z = ∑ i ∈ s, iteratedDeriv m (f i) z := by
  induction m generalizing z with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    have hfun : iteratedDeriv m (fun x : ℝ ↦ ∑ i ∈ s, f i x) =
        fun x : ℝ ↦ ∑ i ∈ s, iteratedDeriv m (f i) x := funext ih
    rw [iteratedDeriv_succ, hfun]
    have hdiff : ∀ i ∈ s, DifferentiableAt ℝ (iteratedDeriv m (f i)) z := fun i hi ↦
      (contDiff_iteratedDeriv_top (hf i hi) m).differentiable (by simp) z
    simpa [iteratedDeriv_succ] using (HasDerivAt.fun_sum fun i hi ↦ (hdiff i hi).hasDerivAt).deriv

private lemma iteratedDeriv_polyFun {K : ℕ} (ξ : Fin K → ℝ) (m : ℕ) (z : ℝ) :
    iteratedDeriv m (fun x : ℝ ↦ ∑ k : Fin K, ξ k * x ^ (k.val + 1)) z =
      ∑ k : Fin K, ξ k * ((k.val + 1).descFactorial m : ℝ) * z ^ (k.val + 1 - m) := by
  have hsm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      ContDiff ℝ ⊤ (fun x : ℝ ↦ ξ k * x ^ (k.val + 1)) := fun k _ ↦
    contDiff_const.mul (contDiff_id.pow _)
  rw [iteratedDeriv_finset_sum_real Finset.univ hsm m z]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow, mul_assoc]

private lemma iteratedDeriv_polyFun_zero {K : ℕ} (ξ : Fin K → ℝ) (k : Fin K) :
    iteratedDeriv (k.val + 1) (fun x : ℝ ↦ ∑ j : Fin K, ξ j * x ^ (j.val + 1)) 0 =
      ξ k * ((k.val + 1).factorial : ℝ) := by
  rw [iteratedDeriv_polyFun, Finset.sum_eq_single k]
  · rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
  · intro j _ hjk
    have hne : j.val + 1 ≠ k.val + 1 := fun h ↦ hjk (Fin.ext (by omega))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
    · rw [zero_pow (by omega : j.val + 1 - (k.val + 1) ≠ 0)]; simp
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma iteratedDeriv_polyFun_of_gt {K : ℕ} (ξ : Fin K → ℝ) {m : ℕ} (hm : K < m) (z : ℝ) :
    iteratedDeriv m (fun x : ℝ ↦ ∑ j : Fin K, ξ j * x ^ (j.val + 1)) z = 0 := by
  rw [iteratedDeriv_polyFun]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hlt : j.val + 1 < m := by omega
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp

/-- Taylor lower bound on polynomial derivatives: for $P(z) = \sum_{k=0}^{K-1} \xi_k z^{k+1}$
with $K \ge 1$ and every $z \in [-1, 1]$, every coefficient satisfies
$|\xi_k| \le 3 \max_{j \in \mathrm{Fin}\, K} |P^{(j+1)}(z)|$. -/
theorem exists_deriv_ge_of_poly {K : ℕ} (hK : 1 ≤ K) (ξ : Fin K → ℝ)
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) (k : Fin K) :
    |ξ k| ≤ 3 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
      (fun j : Fin K ↦ |iteratedDeriv (j.val + 1)
        (fun x : ℝ ↦ ∑ i : Fin K, ξ i * x ^ (i.val + 1)) z|) := by
  set P : ℝ → ℝ := fun x ↦ ∑ i : Fin K, ξ i * x ^ (i.val + 1)
  have hP_smooth : ContDiff ℝ ⊤ P :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow _)
  set M : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
    (fun j : Fin K ↦ |iteratedDeriv (j.val + 1) P z|)
  have hM_ge : ∀ j : Fin K, |iteratedDeriv (j.val + 1) P z| ≤ M := fun j ↦
    Finset.le_sup' (f := fun j : Fin K ↦ |iteratedDeriv (j.val + 1) P z|) (Finset.mem_univ j)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM_ge ⟨0, hK⟩)
  set Q : ℝ → ℝ := iteratedDeriv (k.val + 1) P
  have hQ_smooth : ContDiff ℝ ⊤ Q := contDiff_iteratedDeriv_top hP_smooth (k.val + 1)
  set d : ℕ := K - (k.val + 1)
  have hQ_deriv : ∀ m : ℕ, ∀ x : ℝ,
      iteratedDeriv m Q x = iteratedDeriv (m + (k.val + 1)) P x := fun m x ↦ by
    dsimp [Q]
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply]
  have hQ_zero : Q 0 = ∑ m ∈ Finset.range (d + 1),
      iteratedDeriv m Q z * (-z) ^ m / (m.factorial : ℝ) := by
    by_cases hz0 : z = 0
    · subst hz0
      rw [Finset.sum_range_succ', neg_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        div_one, iteratedDeriv_zero]
      have h0 : ∑ m ∈ Finset.range d,
          iteratedDeriv (m + 1) Q 0 * (0 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by simp [zero_pow (Nat.succ_ne_zero m)]
      rw [h0, zero_add]
    · obtain ⟨x', _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := Q) (x := 0)
        (x₀ := z) (n := d) hz0 (hQ_smooth.contDiffOn.of_le le_top)
      have hrem0 : iteratedDeriv (d + 1) Q x' = 0 := by
        rw [hQ_deriv]
        exact iteratedDeriv_polyFun_of_gt ξ (by omega) x'
      rw [hrem0, zero_mul, zero_div, sub_eq_zero] at hrem
      rw [hrem, taylor_within_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [zero_sub, smul_eq_mul]
      have hwithin : iteratedDerivWithin m Q (Set.uIcc z 0) z = iteratedDeriv m Q z := by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hz0)
          (hQ_smooth.contDiffAt.of_le le_top) Set.left_mem_uIcc]
      rw [hwithin]
      ring
  have hQ0_val : Q 0 = ξ k * ((k.val + 1).factorial : ℝ) := iteratedDeriv_polyFun_zero ξ k
  have hfac_ge : (1 : ℝ) ≤ ((k.val + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k.val + 1)
  have hz_abs : |z| ≤ 1 := abs_le.mpr hz
  have hQ0_le : |Q 0| ≤ 3 * M := by
    rw [hQ_zero]
    calc |∑ m ∈ Finset.range (d + 1), iteratedDeriv m Q z * (-z) ^ m / (m.factorial : ℝ)|
        ≤ ∑ m ∈ Finset.range (d + 1), |iteratedDeriv m Q z * (-z) ^ m / (m.factorial : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range (d + 1), M * ((1 : ℝ) / (m.factorial : ℝ)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [Finset.mem_range] at hm
          rw [abs_div, abs_mul, abs_pow, abs_neg,
            abs_of_pos (a := (m.factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos m))]
          have hpow_le : |z| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg z) hz_abs
          have hidx_lt : m + k.val < K := by omega
          have hder_le : |iteratedDeriv m Q z| ≤ M := by
            rw [hQ_deriv, show m + (k.val + 1) = (⟨m + k.val, hidx_lt⟩ : Fin K).val + 1 by
              simp; omega]
            exact hM_ge ⟨m + k.val, hidx_lt⟩
          have hnum : |iteratedDeriv m Q z| * |z| ^ m ≤ M :=
            (mul_le_mul hder_le hpow_le (pow_nonneg (abs_nonneg z) m) hM_nn).trans_eq (mul_one M)
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
      _ = M * ∑ m ∈ Finset.range (d + 1), (1 : ℝ) / (m.factorial : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ M * 3 := mul_le_mul_of_nonneg_left (sum_range_inv_factorial_le_three (d + 1)) hM_nn
      _ = 3 * M := mul_comm M 3
  have hξ_le : |ξ k| ≤ |Q 0| := by
    rw [hQ0_val, abs_mul,
      abs_of_pos (a := ((k.val + 1).factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    exact le_mul_of_one_le_right (abs_nonneg _) hfac_ge
  exact hξ_le.trans hQ0_le

/-! ### Polynomial root partitioning and Vaughan's Theorem 7.3 -/

private noncomputable def polyDerivPoly {K : ℕ} (ξ : Fin K → ℝ) (m : ℕ) : Polynomial ℝ :=
  ∑ k : Fin K, Polynomial.C (ξ k * ((k.val + 1).descFactorial m : ℝ)) *
    Polynomial.X ^ (k.val + 1 - m)

private lemma eval_polyDerivPoly {K : ℕ} (ξ : Fin K → ℝ) (m : ℕ) (z : ℝ) :
    (polyDerivPoly ξ m).eval z =
      iteratedDeriv m (fun x : ℝ ↦ ∑ k : Fin K, ξ k * x ^ (k.val + 1)) z := by
  rw [polyDerivPoly, iteratedDeriv_polyFun]
  change Polynomial.evalRingHom z _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

private lemma natDegree_polyDerivPoly_le {K : ℕ} (ξ : Fin K → ℝ) (m : ℕ) :
    (polyDerivPoly ξ m).natDegree ≤ K := by
  rw [polyDerivPoly]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le K, fun k _ ↦ ?_⟩
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private lemma card_roots_sub_C_le {K : ℕ} (ξ : Fin K → ℝ) (m : ℕ) (c : ℝ) :
    (polyDerivPoly ξ m - Polynomial.C c).roots.toFinset.card ≤ K := by
  refine (Multiset.toFinset_card_le _).trans ?_
  refine (Polynomial.card_roots' _).trans ?_
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le (natDegree_polyDerivPoly_le ξ m) (by simp))

private lemma intervalIntegral_eq_sum_chain {f : ℝ → ℂ} (hf : Continuous f) :
    ∀ (l : List ℝ) (a b : ℝ),
      (hhead : l.head? = some a) → (hlast : l.getLast? = some b) →
      ∫ t in a..b, f t =
        ∑ i : Fin (l.length - 1),
          ∫ t in l[i.val]'(by omega)..l[i.val + 1]'(by omega), f t := by
  intro l
  induction l with
  | nil => intro a b h; simp at h
  | cons x xs ih =>
    intro a b hhead hlast
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp
    | cons y ys =>
      have hlast' : (y :: ys).getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hlast
      have hih := ih y b rfl hlast'
      have hadj := (intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := MeasureTheory.volume) x y)
        (hf.intervalIntegrable (μ := MeasureTheory.volume) y b)).symm
      rw [hadj, hih]
      have hrhs :
          (∑ i : Fin ((x :: y :: ys).length - 1),
              ∫ t in (x :: y :: ys)[i.val]'(by omega)..(x :: y :: ys)[i.val + 1]'(by omega), f t) =
            (∫ t in x..y, f t) +
              ∑ i : Fin ((y :: ys).length - 1),
                ∫ t in (y :: ys)[i.val]'(by omega)..(y :: ys)[i.val + 1]'(by omega), f t := by
        simpa using Fin.sum_univ_succ (n := ys.length)
          (fun i : Fin (ys.length + 1) ↦
            ∫ t in (x :: y :: ys)[i.val]'(by simp only [List.length_cons]; omega)..
              (x :: y :: ys)[i.val + 1]'(by simp only [List.length_cons]; omega), f t)
      exact hrhs.symm

private lemma list_no_mem_Ioo_of_sorted_toFinset {S : Finset ℝ} {l : List ℝ}
    (hl : l = S.sort (· ≤ ·)) {i : ℕ} (hi : i + 1 < l.length) :
    ∀ z ∈ S, z ∉ Set.Ioo (l[i]'(by omega)) (l[i + 1]'hi) := by
  intro z hz hmem
  have hmem_l : z ∈ l := by rw [hl, Finset.mem_sort]; exact hz
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem_l
  have hpair : l.Pairwise (· ≤ ·) := by rw [hl]; exact Finset.pairwise_sort S (· ≤ ·)
  have hpw := List.pairwise_iff_getElem.mp hpair
  rcases le_or_gt j i with hji | hij
  · rcases eq_or_lt_of_le hji with rfl | hlt
    · exact lt_irrefl _ hmem.1
    · exact not_lt_of_ge (hpw j i hj (by omega) hlt) hmem.1
  · have hi1j : i + 1 ≤ j := hij
    rcases eq_or_lt_of_le hi1j with rfl | hlt
    · exact lt_irrefl _ hmem.2
    · exact not_lt_of_ge (hpw (i + 1) j hi hj hlt) hmem.2

private lemma abs_ge_on_Icc_of_no_crossing {f : ℝ → ℝ} {a b m lam : ℝ}
    (hab : a < b) (hlam : 0 < lam) (hf : Continuous f) (hm : m ∈ Set.Ioo a b)
    (hjm : lam ≤ |f m|)
    (hne_pos : ∀ w ∈ Set.Ioo a b, f w ≠ lam)
    (hne_neg : ∀ w ∈ Set.Ioo a b, f w ≠ -lam) :
    ∀ t ∈ Set.Icc a b, lam ≤ |f t| := by
  rcases le_or_gt 0 (f m) with hm_nn | hm_neg
  · have hm_gt : lam < f m :=
      lt_of_le_of_ne (by rwa [abs_of_nonneg hm_nn] at hjm) (hne_pos m hm).symm
    have hIoo_gt : ∀ t ∈ Set.Ioo a b, lam < f t := by
      intro t ht
      by_contra hle
      push Not at hle
      rcases le_total t m with htm | hmt
      · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc htm hf.continuousOn ⟨hle, hm_gt.le⟩
        exact hne_pos w ⟨lt_of_lt_of_le ht.1 hw.1, lt_of_le_of_lt hw.2 hm.2⟩ hw0
      · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hmt hf.continuousOn ⟨hle, hm_gt.le⟩
        exact hne_pos w ⟨lt_of_lt_of_le hm.1 hw.1, lt_of_le_of_lt hw.2 ht.2⟩ hw0
    intro t ht
    have hcl : t ∈ closure (Set.Ioo a b) := by rw [closure_Ioo hab.ne]; exact ht
    have : (nhdsWithin t (Set.Ioo a b)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have htge : lam ≤ f t := ge_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun w hw ↦ (hIoo_gt w hw).le)
    rw [abs_of_pos (lt_of_lt_of_le hlam htge)]
    exact htge
  · have hm_lt : f m < -lam := by
      rw [abs_of_neg hm_neg] at hjm
      exact lt_of_le_of_ne (by linarith) (hne_neg m hm)
    have hIoo_lt : ∀ t ∈ Set.Ioo a b, f t < -lam := by
      intro t ht
      by_contra hge
      push Not at hge
      rcases le_total t m with htm | hmt
      · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' htm hf.continuousOn ⟨hm_lt.le, hge⟩
        exact hne_neg w ⟨lt_of_lt_of_le ht.1 hw.1, lt_of_le_of_lt hw.2 hm.2⟩ hw0
      · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hmt hf.continuousOn ⟨hm_lt.le, hge⟩
        exact hne_neg w ⟨lt_of_lt_of_le hm.1 hw.1, lt_of_le_of_lt hw.2 ht.2⟩ hw0
    intro t ht
    have hcl : t ∈ closure (Set.Ioo a b) := by rw [closure_Ioo hab.ne]; exact ht
    have : (nhdsWithin t (Set.Ioo a b)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have htle : f t ≤ -lam := le_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun w hw ↦ (hIoo_lt w hw).le)
    rw [abs_of_neg (by linarith)]
    linarith

private lemma monotoneOn_or_antitoneOn_of_no_zero_Ioo {g : ℝ → ℝ} {a b m : ℝ}
    (hg : ContDiff ℝ 2 g) (hm : m ∈ Set.Ioo a b)
    (hne : ∀ w ∈ Set.Ioo a b, deriv g w ≠ 0) :
    MonotoneOn g (Set.Icc a b) ∨ AntitoneOn g (Set.Icc a b) := by
  have hg_diff : Differentiable ℝ g := hg.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hg'_cont : Continuous (deriv g) := hg.continuous_deriv (by decide : (1 : WithTop ℕ∞) ≤ 2)
  rcases lt_or_gt_of_ne (hne m hm) with hm_neg | hm_pos
  · right
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      hg.continuous.continuousOn hg_diff.differentiableOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    by_contra hgt
    push Not at hgt
    rcases le_total t m with htm | hmt
    · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' htm hg'_cont.continuousOn ⟨hm_neg.le, hgt.le⟩
      exact hne w ⟨lt_of_lt_of_le ht.1 hw.1, lt_of_le_of_lt hw.2 hm.2⟩ hw0
    · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hmt hg'_cont.continuousOn ⟨hm_neg.le, hgt.le⟩
      exact hne w ⟨lt_of_lt_of_le hm.1 hw.1, lt_of_le_of_lt hw.2 ht.2⟩ hw0
  · left
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      hg.continuous.continuousOn hg_diff.differentiableOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    by_contra hlt
    push Not at hlt
    rcases le_total t m with htm | hmt
    · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc htm hg'_cont.continuousOn ⟨hlt.le, hm_pos.le⟩
      exact hne w ⟨lt_of_lt_of_le ht.1 hw.1, lt_of_le_of_lt hw.2 hm.2⟩ hw0
    · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hmt hg'_cont.continuousOn ⟨hlt.le, hm_pos.le⟩
      exact hne w ⟨lt_of_lt_of_le hm.1 hw.1, lt_of_le_of_lt hw.2 ht.2⟩ hw0

private lemma sort_head?_getLast?_of_Icc {S : Finset ℝ} {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hsub : ∀ z ∈ S, z ∈ Set.Icc a b) :
    (S.sort (· ≤ ·)).head? = some a ∧ (S.sort (· ≤ ·)).getLast? = some b := by
  set l : List ℝ := S.sort (· ≤ ·)
  have hl_pair : l.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hl_ne : l ≠ [] := fun hnil ↦ by
    have : a ∈ l := (Finset.mem_sort (r := (· ≤ ·))).mpr ha
    simp [hnil] at this
  refine ⟨?_, ?_⟩
  · cases hl_eq : l with
    | nil => exact absurd hl_eq hl_ne
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq]
      have hx_mem_l : x ∈ l := by rw [hl_eq]; simp
      have hxS : x ∈ S := (Finset.mem_sort (r := (· ≤ ·))).mp hx_mem_l
      have hge : a ≤ x := (hsub x hxS).1
      have hmem : a ∈ x :: xs := by rw [← hl_eq, Finset.mem_sort]; exact ha
      have hle : x ≤ a := by
        rcases List.mem_cons.mp hmem with rfl | hxs
        · exact le_rfl
        · exact (List.pairwise_cons.mp (hl_eq ▸ hl_pair)).1 a hxs
      exact le_antisymm hle hge
  · rw [List.getLast?_eq_some_getLast hl_ne, Option.some.injEq]
    set y := l.getLast hl_ne
    have hyS : y ∈ S := (Finset.mem_sort (r := (· ≤ ·))).mp (List.getLast_mem hl_ne)
    have hle : y ≤ b := (hsub y hyS).2
    have hbmem : b ∈ l := (Finset.mem_sort (r := (· ≤ ·))).mpr hb
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hbmem
    have hlast_idx :
        y = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl_ne) zero_lt_one) :=
      List.getLast_eq_getElem hl_ne
    have hge : b ≤ y := by
      rw [hlast_idx, ← hjeq]
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with heq | hlt
      · simp [heq]
      · exact List.pairwise_iff_getElem.mp hl_pair j (l.length - 1) hj
          (Nat.sub_lt (List.length_pos_of_ne_nil hl_ne) zero_lt_one) hlt
    exact le_antisymm hle hge

private lemma norm_polyOscIntegral_subinterval_le {K : ℕ} (hK : 1 ≤ K) (ξ : Fin K → ℝ)
    {a b : ℝ} (hab : a < b) (hIcc_sub : Set.Icc a b ⊆ Set.Icc (-1 : ℝ) 1)
    {lam : ℝ} (hlam_gt1 : 1 < lam)
    (hlam_eq : lam = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun k ↦ |ξ k|) / 3)
    (hno2 : ∀ w ∈ Set.Ioo a b, polyDerivPoly ξ 2 ≠ 0 →
      iteratedDeriv 2 (fun x : ℝ ↦ ∑ k : Fin K, ξ k * x ^ (k.val + 1)) w ≠ 0)
    (hno_pm : ∀ j : Fin K, ∀ c ∈ ({lam, -lam} : Set ℝ), ∀ w ∈ Set.Ioo a b,
      polyDerivPoly ξ (j.val + 1) - Polynomial.C c ≠ 0 →
      iteratedDeriv (j.val + 1) (fun x : ℝ ↦ ∑ k : Fin K, ξ k * x ^ (k.val + 1)) w ≠ c) :
    ‖∫ t in a..b, stdExp (∑ k : Fin K, ξ k * t ^ (k.val + 1))‖ ≤
      (5 * (2 : ℝ) ^ (K - 1) - 2) * lam ^ (-(1 / (K : ℝ))) := by
  set M : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun k ↦ |ξ k|)
  set P : ℝ → ℝ := fun x ↦ ∑ k : Fin K, ξ k * x ^ (k.val + 1)
  have hP_smooth : ContDiff ℝ ⊤ P :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_id.pow _)
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt1
  set m : ℝ := (a + b) / 2
  have hm_Ioo : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hm_Icc : m ∈ Set.Icc (-1 : ℝ) 1 := hIcc_sub (Set.Ioo_subset_Icc_self hm_Ioo)
  have hM_le_sup : M ≤ 3 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
      (fun j : Fin K ↦ |iteratedDeriv (j.val + 1) P m|) := by
    dsimp [M]; rw [Finset.sup'_le_iff]; intro k _; exact exists_deriv_ge_of_poly hK ξ hm_Icc k
  obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
    (fun j : Fin K ↦ |iteratedDeriv (j.val + 1) P m|)
  have hjm : lam ≤ |iteratedDeriv (j.val + 1) P m| := by
    rw [← hj_eq, hlam_eq]; linarith [hM_le_sup]
  have hge_Icc : ∀ t ∈ Set.Icc a b, lam ≤ |iteratedDeriv (j.val + 1) P t| := by
    have hcont_j : Continuous (iteratedDeriv (j.val + 1) P) :=
      (contDiff_iteratedDeriv_top hP_smooth (j.val + 1)).continuous
    by_cases hconst_pos : polyDerivPoly ξ (j.val + 1) - Polynomial.C lam = 0
    · intro t _
      have h0 : (polyDerivPoly ξ (j.val + 1) - Polynomial.C lam).eval t = 0 := by
        rw [hconst_pos, Polynomial.eval_zero]
      rw [Polynomial.eval_sub, eval_polyDerivPoly, Polynomial.eval_C, sub_eq_zero] at h0
      rw [h0, abs_of_pos hlam_pos]
    · by_cases hconst_neg : polyDerivPoly ξ (j.val + 1) - Polynomial.C (-lam) = 0
      · intro t _
        have h0 : (polyDerivPoly ξ (j.val + 1) - Polynomial.C (-lam)).eval t = 0 := by
          rw [hconst_neg, Polynomial.eval_zero]
        rw [Polynomial.eval_sub, eval_polyDerivPoly, Polynomial.eval_C, sub_eq_zero] at h0
        rw [h0, abs_neg, abs_of_pos hlam_pos]
      · exact abs_ge_on_Icc_of_no_crossing hab hlam_pos hcont_j hm_Ioo hjm
          (fun w hw ↦ hno_pm j lam (Or.inl rfl) w hw hconst_pos)
          (fun w hw ↦ hno_pm j (-lam) (Or.inr rfl) w hw hconst_neg)
  have hmono_P : MonotoneOn (deriv P) (Set.Icc a b) ∨ AntitoneOn (deriv P) (Set.Icc a b) := by
    have hP'_c2 : ContDiff ℝ 2 (deriv P) := by
      simpa [iteratedDeriv_one] using (contDiff_iteratedDeriv_top hP_smooth 1).of_le le_top
    have hP''_eq : ∀ t : ℝ, deriv (deriv P) t = iteratedDeriv 2 P t := fun t ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    by_cases hzero2 : polyDerivPoly ξ 2 = 0
    · left
      have hP'_diff : Differentiable ℝ (deriv P) :=
        hP'_c2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
        hP'_c2.continuous.continuousOn hP'_diff.differentiableOn fun t _ ↦ ?_
      rw [hP''_eq t, ← eval_polyDerivPoly, hzero2, Polynomial.eval_zero]
    · refine monotoneOn_or_antitoneOn_of_no_zero_Ioo hP'_c2 hm_Ioo fun w hw heq ↦ ?_
      rw [hP''_eq w] at heq
      exact hno2 w hw hzero2 heq
  have hvdc := norm_integral_stdExp_le_of_iteratedDeriv_ge hab.le (Nat.succ_pos j.val) hlam_pos
    hP_smooth (fun _ ↦ hmono_P) hge_Icc
  have hpow_le : (5 * (2 : ℝ) ^ (j.val + 1 - 1) - 2) ≤ 5 * (2 : ℝ) ^ (K - 1) - 2 := by
    have h2 : (2 : ℝ) ^ j.val ≤ (2 : ℝ) ^ (K - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    simpa using (by linarith : 5 * (2 : ℝ) ^ j.val - 2 ≤ 5 * (2 : ℝ) ^ (K - 1) - 2)
  have hj_le_K : j.val + 1 ≤ K := j.isLt
  have hrpow_le : lam ^ (-(1 / ((j.val + 1 : ℕ) : ℝ))) ≤ lam ^ (-(1 / (K : ℝ))) := by
    refine Real.rpow_le_rpow_of_exponent_le hlam_gt1.le ?_
    rw [neg_le_neg_iff]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.succ_pos j.val))
      (by exact_mod_cast hj_le_K)
  exact hvdc.trans (mul_le_mul hpow_le hrpow_le (Real.rpow_nonneg hlam_pos.le _) (by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (K - 1) := one_le_pow₀ (by norm_num); linarith))

private lemma norm_polyOscIntegral_one_le_of_pos {K : ℕ} (hK : 1 ≤ K) (ξ : Fin K → ℝ)
    (hM : 0 < Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun k ↦ |ξ k|)) :
    ‖polyOscIntegral K 1 ξ‖ ≤
      ((2 * K ^ 2 + K + 1 : ℕ) : ℝ) * (5 * (2 : ℝ) ^ (K - 1) - 2) *
        (3 : ℝ) ^ (1 / (K : ℝ)) *
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
          (fun k ↦ |ξ k|)) ^ (-(1 / (K : ℝ))) := by
  classical
  set M : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun k ↦ |ξ k|)
  set P : ℝ → ℝ := fun x ↦ ∑ k : Fin K, ξ k * x ^ (k.val + 1)
  have hP_smooth : ContDiff ℝ ⊤ P :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_id.pow _)
  by_cases hM3 : M ≤ 3
  · have htriv : ‖polyOscIntegral K 1 ξ‖ ≤ 2 := by
      simpa using norm_polyOscIntegral_le (K := K) zero_le_one ξ
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have h1 : (1 : ℝ) ≤ ((2 * K ^ 2 + K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    have h2 : (3 : ℝ) ≤ 5 * (2 : ℝ) ^ (K - 1) - 2 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (K - 1) := one_le_pow₀ (by norm_num); linarith
    have h3M : (1 : ℝ) ≤ (3 : ℝ) ^ (1 / (K : ℝ)) * M ^ (-(1 / (K : ℝ))) := by
      rw [Real.rpow_neg hM.le, ← div_eq_mul_inv, ← Real.div_rpow (by norm_num) hM.le]
      exact Real.one_le_rpow ((one_le_div hM).mpr hM3) (by positivity)
    have h12 : (3 : ℝ) ≤ ((2 * K ^ 2 + K + 1 : ℕ) : ℝ) * (5 * (2 : ℝ) ^ (K - 1) - 2) := by
      nlinarith
    have hprod : (2 : ℝ) ≤ ((2 * K ^ 2 + K + 1 : ℕ) : ℝ) * (5 * (2 : ℝ) ^ (K - 1) - 2) *
        ((3 : ℝ) ^ (1 / (K : ℝ)) * M ^ (-(1 / (K : ℝ)))) := by nlinarith
    exact htriv.trans (by linarith)
  push Not at hM3
  set lam : ℝ := M / 3
  have hlam_gt1 : 1 < lam := by dsimp [lam]; linarith
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt1
  set R₂ : Finset ℝ := (polyDerivPoly ξ 2).roots.toFinset
  set Rpos : Finset ℝ := Finset.univ.biUnion fun j : Fin K ↦
    (polyDerivPoly ξ (j.val + 1) - Polynomial.C lam).roots.toFinset
  set Rneg : Finset ℝ := Finset.univ.biUnion fun j : Fin K ↦
    (polyDerivPoly ξ (j.val + 1) - Polynomial.C (-lam)).roots.toFinset
  set Rall : Finset ℝ := R₂ ∪ Rpos ∪ Rneg
  set S : Finset ℝ := ({-1, 1} : Finset ℝ) ∪ Rall.filter (fun z ↦ -1 ≤ z ∧ z ≤ 1)
  have hS_sub : ∀ z ∈ S, z ∈ Set.Icc (-1 : ℝ) 1 := by
    intro z hz
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter] at hz
    rcases hz with (rfl | rfl) | ⟨_, h1, h2⟩
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨by norm_num, le_rfl⟩
    · exact ⟨h1, h2⟩
  have hR₂_card : R₂.card ≤ K := by simpa [R₂] using card_roots_sub_C_le ξ 2 0
  have hRpos_card : Rpos.card ≤ K * K := by
    calc Rpos.card
        ≤ ∑ j : Fin K, (polyDerivPoly ξ (j.val + 1) - Polynomial.C lam).roots.toFinset.card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin K, K := Finset.sum_le_sum fun j _ ↦ card_roots_sub_C_le ξ (j.val + 1) lam
      _ = K * K := by simp
  have hRneg_card : Rneg.card ≤ K * K := by
    calc Rneg.card
        ≤ ∑ j : Fin K, (polyDerivPoly ξ (j.val + 1) - Polynomial.C (-lam)).roots.toFinset.card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin K, K := Finset.sum_le_sum fun j _ ↦ card_roots_sub_C_le ξ (j.val + 1) (-lam)
      _ = K * K := by simp
  have hS_card : S.card ≤ 2 * K ^ 2 + K + 2 := by
    have h1 : S.card ≤ ({-1, 1} : Finset ℝ).card + (Rall.filter (fun z ↦ -1 ≤ z ∧ z ≤ 1)).card :=
      Finset.card_union_le _ _
    have h2 : ({-1, 1} : Finset ℝ).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have h3 : (Rall.filter (fun z ↦ -1 ≤ z ∧ z ≤ 1)).card ≤ Rall.card := Finset.card_filter_le _ _
    have h4 : Rall.card ≤ R₂.card + Rpos.card + Rneg.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hsq : K ^ 2 = K * K := sq K
    omega
  set l : List ℝ := S.sort (· ≤ ·)
  have hl_len : l.length = S.card := Finset.length_sort _
  have hl_pair : l.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hl_nodup : l.Nodup := Finset.sort_nodup S (· ≤ ·)
  obtain ⟨hhead, hlast⟩ := sort_head?_getLast?_of_Icc (by simp [S]) (by simp [S]) hS_sub
  have hcont_exp : Continuous (fun t ↦ stdExp (P t)) := continuous_stdExp.comp hP_smooth.continuous
  rw [polyOscIntegral_def,
    show (fun z ↦ stdExp (∑ k : Fin K, ξ k * z ^ (k.val + 1))) = fun z ↦ stdExp (P z) from rfl,
    intervalIntegral_eq_sum_chain hcont_exp l (-1) 1 hhead hlast]
  have hsub_bound : ∀ i : Fin (l.length - 1),
      ‖∫ t in l[i.val]'(by omega)..l[i.val + 1]'(by omega), stdExp (P t)‖ ≤
        (5 * (2 : ℝ) ^ (K - 1) - 2) * lam ^ (-(1 / (K : ℝ))) := by
    intro i
    set a := l[i.val]'(by omega)
    set b := l[i.val + 1]'(by omega)
    have hab : a < b := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hl_pair i.val (i.val + 1) (by omega) (by omega)
        (Nat.lt_succ_self _))
      (fun heq ↦ by
        have hinj := (List.nodup_iff_injective_getElem.mp hl_nodup)
          (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨i.val + 1, by omega⟩) heq
        have hval : i.val = i.val + 1 := congrArg Fin.val hinj
        omega)
    have hIcc_sub : Set.Icc a b ⊆ Set.Icc (-1 : ℝ) 1 :=
      Set.Icc_subset_Icc
        (hS_sub a ((Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _))).1
        (hS_sub b ((Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _))).2
    refine norm_polyOscIntegral_subinterval_le hK ξ hab hIcc_sub hlam_gt1 rfl ?_ ?_
    · intro w hw hzero2 heq
      have hw1 : w ∈ Set.Icc (-1 : ℝ) 1 := hIcc_sub (Set.Ioo_subset_Icc_self hw)
      have hw_root : w ∈ R₂ := by
        dsimp [R₂]
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hzero2, Polynomial.IsRoot.def,
          eval_polyDerivPoly]
        exact heq
      have hw_S : w ∈ S := by
        simp only [S, Rall, Finset.mem_union, Finset.mem_filter]
        exact Or.inr ⟨Or.inl (Or.inl hw_root), hw1.1, hw1.2⟩
      exact list_no_mem_Ioo_of_sorted_toFinset rfl (by omega : i.val + 1 < l.length) w hw_S hw
    · intro j c hc w hw hconst heq
      have hw1 : w ∈ Set.Icc (-1 : ℝ) 1 := hIcc_sub (Set.Ioo_subset_Icc_self hw)
      have hw_root : w ∈ (polyDerivPoly ξ (j.val + 1) - Polynomial.C c).roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hconst, Polynomial.IsRoot.def,
          Polynomial.eval_sub, eval_polyDerivPoly, Polynomial.eval_C, heq, sub_self]
      have hw_S : w ∈ S := by
        simp only [S, Rall, Rpos, Rneg, Finset.mem_union, Finset.mem_filter,
          Finset.mem_biUnion, Finset.mem_univ, true_and]
        rcases hc with rfl | rfl
        · exact Or.inr ⟨Or.inl (Or.inr ⟨j, hw_root⟩), hw1.1, hw1.2⟩
        · exact Or.inr ⟨Or.inr ⟨j, hw_root⟩, hw1.1, hw1.2⟩
      exact list_no_mem_Ioo_of_sorted_toFinset rfl (by omega : i.val + 1 < l.length) w hw_S hw
  have hsum_le : ‖∑ i : Fin (l.length - 1),
      ∫ t in l[i.val]'(by omega)..l[i.val + 1]'(by omega), stdExp (P t)‖ ≤
      ((l.length - 1 : ℕ) : ℝ) * ((5 * (2 : ℝ) ^ (K - 1) - 2) * lam ^ (-(1 / (K : ℝ)))) := by
    calc ‖∑ i : Fin (l.length - 1),
            ∫ t in l[i.val]'(by omega)..l[i.val + 1]'(by omega), stdExp (P t)‖
        ≤ ∑ i : Fin (l.length - 1),
            ‖∫ t in l[i.val]'(by omega)..l[i.val + 1]'(by omega), stdExp (P t)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin (l.length - 1),
            (5 * (2 : ℝ) ^ (K - 1) - 2) * lam ^ (-(1 / (K : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ hsub_bound i
      _ = ((l.length - 1 : ℕ) : ℝ) * ((5 * (2 : ℝ) ^ (K - 1) - 2) * lam ^ (-(1 / (K : ℝ)))) := by
          simp
  have hlen_le : ((l.length - 1 : ℕ) : ℝ) ≤ ((2 * K ^ 2 + K + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show l.length - 1 ≤ 2 * K ^ 2 + K + 1 by omega)
  have hlam_eq : lam ^ (-(1 / (K : ℝ))) = (3 : ℝ) ^ (1 / (K : ℝ)) * M ^ (-(1 / (K : ℝ))) := by
    dsimp [lam]
    rw [Real.div_rpow hM.le (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      div_inv_eq_mul, mul_comm]
  have hfac_nn : 0 ≤ (5 * (2 : ℝ) ^ (K - 1) - 2) * lam ^ (-(1 / (K : ℝ))) :=
    mul_nonneg (by have : (1 : ℝ) ≤ (2 : ℝ) ^ (K - 1) := one_le_pow₀ (by norm_num); linarith)
      (Real.rpow_nonneg hlam_pos.le _)
  refine hsum_le.trans ?_
  calc ((l.length - 1 : ℕ) : ℝ) * ((5 * (2 : ℝ) ^ (K - 1) - 2) * lam ^ (-(1 / (K : ℝ))))
      ≤ ((2 * K ^ 2 + K + 1 : ℕ) : ℝ) * ((5 * (2 : ℝ) ^ (K - 1) - 2) * lam ^ (-(1 / (K : ℝ)))) :=
        mul_le_mul_of_nonneg_right hlen_le hfac_nn
    _ = ((2 * K ^ 2 + K + 1 : ℕ) : ℝ) * (5 * (2 : ℝ) ^ (K - 1) - 2) *
          (3 : ℝ) ^ (1 / (K : ℝ)) * M ^ (-(1 / (K : ℝ))) := by
        rw [hlam_eq]; ring

/-- Vaughan's polynomial oscillatory integral bound (unguarded form free of $0^{-1/K}$ junk values):
for every $K \ge 1$, there exists $C > 0$ such that for all $\xi : \mathrm{Fin}\, K \to \mathbb{R}$,
$\|\mathrm{polyOscIntegral}\; K\; 1\; \xi\| \le C (1 + \sup_k |\xi_k|)^{-1/K}$. -/
theorem exists_vaughan_polyOscIntegral_bound {K : ℕ} (hK : 1 ≤ K) :
    ∃ C > 0, ∀ (ξ : Fin K → ℝ),
      ‖polyOscIntegral K 1 ξ‖ ≤
        C * (1 + Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
          (fun k ↦ |ξ k|)) ^ (-(1 / (K : ℝ))) := by
  set C₀ : ℝ := ((2 * K ^ 2 + K + 1 : ℕ) : ℝ) * (5 * (2 : ℝ) ^ (K - 1) - 2) *
    (3 : ℝ) ^ (1 / (K : ℝ))
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (K - 1) := one_le_pow₀ (by norm_num)
  have hC₀_pos : 0 < C₀ := by
    dsimp [C₀]
    have h1 : (0 : ℝ) < ((2 * K ^ 2 + K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h2 : (0 : ℝ) < 5 * (2 : ℝ) ^ (K - 1) - 2 := by linarith
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (1 / (K : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  set C : ℝ := max 2 C₀ * (2 : ℝ) ^ (1 / (K : ℝ))
  have hC_pos : 0 < C := by
    dsimp [C]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 / (K : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    exact mul_pos (lt_of_lt_of_le two_pos (le_max_left _ _)) h2pos
  refine ⟨C, hC_pos, fun ξ ↦ ?_⟩
  set M : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun k ↦ |ξ k|)
  have hM_nn : 0 ≤ M := (abs_nonneg (ξ ⟨0, hK⟩)).trans
    (Finset.le_sup' (f := fun k ↦ |ξ k|) (Finset.mem_univ ⟨0, hK⟩))
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h2cancel : (2 : ℝ) ^ (1 / (K : ℝ)) * (2 : ℝ) ^ (-(1 / (K : ℝ))) = 1 := by
    rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  rcases le_or_gt M 1 with hM1 | hM1
  · have htriv : ‖polyOscIntegral K 1 ξ‖ ≤ 2 := by
      simpa using norm_polyOscIntegral_le (K := K) zero_le_one ξ
    have hrpow : (2 : ℝ) ^ (-(1 / (K : ℝ))) ≤ (1 + M) ^ (-(1 / (K : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by rw [neg_nonpos]; positivity)
    calc ‖polyOscIntegral K 1 ξ‖
        ≤ 2 := htriv
      _ = 2 * ((2 : ℝ) ^ (1 / (K : ℝ)) * (2 : ℝ) ^ (-(1 / (K : ℝ)))) := by rw [h2cancel, mul_one]
      _ ≤ max 2 C₀ * ((2 : ℝ) ^ (1 / (K : ℝ)) * (1 + M) ^ (-(1 / (K : ℝ)))) :=
          mul_le_mul (le_max_left _ _)
            (mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg (by norm_num) _))
            (by positivity) (le_trans zero_le_two (le_max_left _ _))
      _ = C * (1 + M) ^ (-(1 / (K : ℝ))) := by dsimp [C]; ring
  · have hM_pos : 0 < M := zero_lt_one.trans hM1
    have hmain := norm_polyOscIntegral_one_le_of_pos hK ξ hM_pos
    have h1M_le : 1 + M ≤ 2 * M := by linarith
    have hrpow : (2 * M) ^ (-(1 / (K : ℝ))) ≤ (1 + M) ^ (-(1 / (K : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) h1M_le (by rw [neg_nonpos]; positivity)
    have hM_eq : M ^ (-(1 / (K : ℝ))) =
        (2 : ℝ) ^ (1 / (K : ℝ)) * (2 * M) ^ (-(1 / (K : ℝ))) := by
      rw [Real.mul_rpow zero_le_two hM_pos.le, ← mul_assoc, h2cancel, one_mul]
    calc ‖polyOscIntegral K 1 ξ‖
        ≤ C₀ * M ^ (-(1 / (K : ℝ))) := hmain
      _ = C₀ * ((2 : ℝ) ^ (1 / (K : ℝ)) * (2 * M) ^ (-(1 / (K : ℝ)))) := by rw [hM_eq]
      _ ≤ max 2 C₀ * ((2 : ℝ) ^ (1 / (K : ℝ)) * (1 + M) ^ (-(1 / (K : ℝ)))) :=
          mul_le_mul (le_max_right _ _)
            (mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg (by norm_num) _))
            (by positivity) (le_trans zero_le_two (le_max_left _ _))
      _ = C * (1 + M) ^ (-(1 / (K : ℝ))) := by dsimp [C]; ring

/-- Vaughan's polynomial oscillatory integral bound in $\min(1, M^{-1/K})$ form for nonzero $\xi$
(where $M = \sup_k |\xi_k| > 0$). -/
theorem exists_vaughan_polyOscIntegral_min_bound {K : ℕ} (hK : 1 ≤ K) :
    ∃ C > 0, ∀ (ξ : Fin K → ℝ),
      0 < Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun k ↦ |ξ k|) →
      ‖polyOscIntegral K 1 ξ‖ ≤
        C * min 1 ((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
          (fun k ↦ |ξ k|)) ^ (-(1 / (K : ℝ)))) := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_vaughan_polyOscIntegral_bound hK
  refine ⟨C, hC_pos, fun ξ hM ↦ ?_⟩
  set M : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun k ↦ |ξ k|)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h1 : (1 + M) ^ (-(1 / (K : ℝ))) ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ?_
    rw [neg_nonpos]; positivity
  have h2 : (1 + M) ^ (-(1 / (K : ℝ))) ≤ M ^ (-(1 / (K : ℝ))) :=
    Real.rpow_le_rpow_of_nonpos hM (by linarith) (by rw [neg_nonpos]; positivity)
  exact (hbound ξ).trans (mul_le_mul_of_nonneg_left (le_min h1 h2) hC_pos.le)

/-! ### Multivariable box integrability and tail decay -/

/-- Multivariable box integrability: for $K \ge 1$ and $p > K$, the function
$\xi \mapsto (1 + \|\xi\|)^{-p}$ is Lebesgue integrable on $\mathrm{Fin}\, K \to \mathbb{R}$. -/
theorem integrable_one_add_supNorm_rpow_neg {K : ℕ} {p : ℝ} (hp : (K : ℝ) < p) :
    MeasureTheory.Integrable (fun x : Fin K → ℝ ↦ (1 + ‖x‖) ^ (-p)) MeasureTheory.volume := by
  have hfr : (Module.finrank ℝ (Fin K → ℝ) : ℝ) < p := by
    simpa [Module.finrank_fin_fun] using hp
  exact integrable_one_add_norm hfr

/-- Integrability of powers of the polynomial oscillatory integral: for $K \ge 1$ and $m > K^2$,
$\xi \mapsto \|\mathrm{polyOscIntegral}\; K\; 1\; \xi\|^m$ is Lebesgue integrable on
$\mathrm{Fin}\, K \to \mathbb{R}$. -/
theorem integrable_norm_polyOscIntegral_pow {K m : ℕ} (hK : 1 ≤ K) (hm : K ^ 2 < m) :
    MeasureTheory.Integrable (fun ξ : Fin K → ℝ ↦ ‖polyOscIntegral K 1 ξ‖ ^ m)
      MeasureTheory.volume := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_vaughan_polyOscIntegral_bound hK
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hp : (K : ℝ) < (m : ℝ) / (K : ℝ) := by
    rw [lt_div_iff₀ hK_pos]
    exact_mod_cast (by simpa [sq] using hm : K * K < m)
  have hint := (integrable_one_add_supNorm_rpow_neg hp).const_mul (C ^ m)
  refine hint.mono' ((continuous_polyOscIntegral K 1).norm.pow m).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ξ ↦ ?_
  have hsup_eq :
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun k ↦ |ξ k|) = ‖ξ‖ := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro k _
      exact le_trans (le_of_eq (Real.norm_eq_abs (ξ k)).symm) (norm_le_pi_norm ξ k)
    · rw [pi_norm_le_iff_of_nonneg]
      · intro k
        rw [Real.norm_eq_abs]
        exact Finset.le_sup' (f := fun j ↦ |ξ j|) (Finset.mem_univ k)
      · exact (abs_nonneg (ξ ⟨0, hK⟩)).trans
          (Finset.le_sup' (f := fun j ↦ |ξ j|) (Finset.mem_univ ⟨0, hK⟩))
  have hstep : ‖polyOscIntegral K 1 ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-(1 / (K : ℝ))) := by
    simpa [hsup_eq] using hbound ξ
  have hpow_le : ‖polyOscIntegral K 1 ξ‖ ^ m ≤
      (C * (1 + ‖ξ‖) ^ (-(1 / (K : ℝ)))) ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) hstep m
  have hrpow : ((1 + ‖ξ‖) ^ (-(1 / (K : ℝ)))) ^ m = (1 + ‖ξ‖) ^ (-((m : ℝ) / (K : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]
  exact hpow_le.trans_eq (by rw [mul_pow, hrpow])

/-- Tail decay estimate on $\mathrm{Fin}\, K \to \mathbb{R}$: for $K \ge 1$, there exists $C_K > 0$
such that for all $Q \ge 1$,
$\int_{\|\xi\| \ge Q} (1 + \|\xi\|)^{-(K+1)}\, d\xi \le C_K Q^{-1}$. -/
theorem exists_setIntegral_one_add_supNorm_tail_le {K : ℕ} (hK : 1 ≤ K) :
    ∃ C > 0, ∀ Q : ℝ, 1 ≤ Q →
      ∫ ξ in {x : Fin K → ℝ | Q ≤ ‖x‖}, (1 + ‖ξ‖) ^ (-((K + 1 : ℕ) : ℝ)) ≤ C * Q⁻¹ := by
  set p : ℝ := ((K + 1 : ℕ) : ℝ)
  have hp_gt : (K : ℝ) < p := by dsimp [p]; push_cast; linarith
  have hp_pos : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg K) hp_gt
  set C : ℝ := (2 : ℝ) ^ K * p
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun Q hQ ↦ ?_⟩
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  set S : Set (Fin K → ℝ) := {x : Fin K → ℝ | Q ≤ ‖x‖}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  set μ : MeasureTheory.Measure (Fin K → ℝ) := MeasureTheory.volume.restrict S
  set f : (Fin K → ℝ) → ℝ := fun x ↦ (1 + ‖x‖) ^ (-p)
  have hf_meas : Measurable f := by
    dsimp [f]
    exact (measurable_const.add measurable_norm).pow_const (-p)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ Real.rpow_nonneg (by positivity) _
  have hint_eq : ∫ x in S, f x = (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal :=
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nn)
      hf_meas.aestronglyMeasurable
  rw [hint_eq, MeasureTheory.lintegral_eq_lintegral_meas_le μ
    (Filter.Eventually.of_forall hf_nn) hf_meas.aemeasurable]
  set T : ℝ := (1 + Q) ^ (-p)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos (by linarith) _
  have hmeas_le : ∀ t : ℝ, 0 < t → t ≤ T →
      μ {x : Fin K → ℝ | t ≤ f x} ≤ ENNReal.ofReal ((2 : ℝ) ^ K * t ^ (-(K : ℝ) / p)) := by
    intro t ht _
    have hsub : {x : Fin K → ℝ | t ≤ f x} ∩ S ⊆ Metric.closedBall (0 : Fin K → ℝ) (t ^ (-p⁻¹)) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖x‖ ≤ t ^ (-p⁻¹) - 1 :=
        (le_rpow_one_add_norm_iff_norm_le hp_pos ht x).mp hx.1
      linarith
    have hvol : μ {x : Fin K → ℝ | t ≤ f x} ≤
        MeasureTheory.volume (Metric.closedBall (0 : Fin K → ℝ) (t ^ (-p⁻¹))) := by
      rw [MeasureTheory.Measure.restrict_apply' hS_meas]
      exact MeasureTheory.measure_mono hsub
    have hr_nn : 0 ≤ t ^ (-p⁻¹) := Real.rpow_nonneg ht.le _
    rw [Real.volume_pi_closedBall (0 : Fin K → ℝ) hr_nn, Fintype.card_fin] at hvol
    have hpow_eq : (2 * t ^ (-p⁻¹)) ^ K = (2 : ℝ) ^ K * t ^ (-(K : ℝ) / p) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ (-p⁻¹)) K, ← Real.rpow_mul ht.le]
      congr 2; ring
    rw [hpow_eq] at hvol
    exact hvol
  have hmeas_zero : ∀ t : ℝ, T < t → μ {x : Fin K → ℝ | t ≤ f x} = 0 := by
    intro t ht
    rw [MeasureTheory.Measure.restrict_apply' hS_meas]
    have hemp : {x : Fin K → ℝ | t ≤ f x} ∩ S = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hfx hxQ
      have hle : f x ≤ T :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [show Q ≤ ‖x‖ from hxQ])
          (neg_nonpos.mpr hp_pos.le)
      linarith
    rw [hemp, MeasureTheory.measure_empty]
  have hlint_le : ∫⁻ t in Set.Ioi (0 : ℝ), μ {x : Fin K → ℝ | t ≤ f x} ≤
      ∫⁻ t in Set.Ioc (0 : ℝ) T, ENNReal.ofReal ((2 : ℝ) ^ K * t ^ (-(K : ℝ) / p)) := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T :=
      (Set.Ioc_union_Ioi_eq_Ioi hT_pos.le).symm
    rw [hsplit]
    calc ∫⁻ t in Set.Ioc 0 T ∪ Set.Ioi T, μ {x : Fin K → ℝ | t ≤ f x}
        ≤ (∫⁻ t in Set.Ioc 0 T, μ {x : Fin K → ℝ | t ≤ f x}) +
            ∫⁻ t in Set.Ioi T, μ {x : Fin K → ℝ | t ≤ f x} := MeasureTheory.lintegral_union_le _ _ _
      _ = ∫⁻ t in Set.Ioc 0 T, μ {x : Fin K → ℝ | t ≤ f x} := by
          have hz : ∫⁻ t in Set.Ioi T, μ {x : Fin K → ℝ | t ≤ f x} = 0 := by
            rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hmeas_zero t ht,
              MeasureTheory.lintegral_zero]
          rw [hz, add_zero]
      _ ≤ ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal ((2 : ℝ) ^ K * t ^ (-(K : ℝ) / p)) :=
          MeasureTheory.setLIntegral_mono' measurableSet_Ioc fun t ht ↦ hmeas_le t ht.1 ht.2
  have hexp_gt : -1 < -(K : ℝ) / p := by
    rw [lt_div_iff₀ hp_pos]; dsimp [p]; push_cast; linarith
  have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(K : ℝ) / p))
      MeasureTheory.volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' hexp_gt
  have hint_scaled : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (2 : ℝ) ^ K * t ^ (-(K : ℝ) / p)) (Set.Ioc 0 T) MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mp (hint_rpow.const_mul _)
  have hlint_eval : ∫⁻ t in Set.Ioc (0 : ℝ) T, ENNReal.ofReal ((2 : ℝ) ^ K * t ^ (-(K : ℝ) / p)) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..T, (2 : ℝ) ^ K * t ^ (-(K : ℝ) / p)) := by
    have hnn_ae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) T)),
        0 ≤ (2 : ℝ) ^ K * t ^ (-(K : ℝ) / p) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_scaled hnn_ae,
      intervalIntegral.integral_of_le hT_pos.le]
  have hval : ∫ t in (0 : ℝ)..T, (2 : ℝ) ^ K * t ^ (-(K : ℝ) / p) = C * (1 + Q)⁻¹ := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hexp_gt)]
    have hexp_add : -(K : ℝ) / p + 1 = 1 / p := by
      dsimp [p]; push_cast; field_simp [hp_pos.ne']; ring
    rw [hexp_add, Real.zero_rpow (by positivity), sub_zero]
    have hT_pow : T ^ (1 / p) = (1 + Q)⁻¹ := by
      dsimp [T]
      rw [← Real.rpow_mul (by linarith), show -p * (1 / p) = -1 by field_simp [hp_pos.ne'],
        Real.rpow_neg_one]
    rw [hT_pow]
    dsimp [C]
    field_simp [hp_pos.ne']
  have hfin : (∫⁻ t in Set.Ioc (0 : ℝ) T,
      ENNReal.ofReal ((2 : ℝ) ^ K * t ^ (-(K : ℝ) / p))) ≠ ⊤ := by
    rw [hlint_eval]; exact ENNReal.ofReal_ne_top
  have htoReal : (∫⁻ t in Set.Ioi (0 : ℝ), μ {x : Fin K → ℝ | t ≤ f x}).toReal ≤
      C * (1 + Q)⁻¹ := by
    have h1 := ENNReal.toReal_mono hfin hlint_le
    rw [hlint_eval, hval, ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  have hinv_le : (1 + Q)⁻¹ ≤ Q⁻¹ := inv_anti₀ hQ_pos (by linarith)
  exact htoReal.trans (mul_le_mul_of_nonneg_left hinv_le hC_pos.le)

end CircleMethod
