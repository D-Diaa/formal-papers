module

public import PaperLib.Analysis.Fourier.CayleyHardyLine
public import PaperLib.Analysis.Fourier.WienerDoublyInvariant
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Helson's Invariant Subspace Theorem on $L^2(\mathbb{R})$

This module formalizes Helson's classification of closed subspaces of $L^2(\mathbb{R})$
invariant under the forward modulation semigroup $(\mathcal{S}_t f)(x) = e^{i t x} f(x)$ for
$t > 0$ (H. Helson, *Lectures on Invariant Subspaces*, Academic Press, 1964, Lecture V; N.
Nikolski, *Hardy Spaces*, Cambridge Univ. Press, 2019, p. 204), proved under standard Lean axioms.

Every closed subspace $N \subseteq L^2(\mathbb{R})$ satisfying $\mathcal{S}_t N \subseteq N$ for
all $t > 0$ falls into one of two regimes:
1. **Doubly invariant** ($\mathcal{S}_t N \subseteq N$ for all $t \in \mathbb{R}$, equivalently
   $\mathcal{S}_t N = N$ for all $t > 0$): there exists a measurable set $A \subseteq \mathbb{R}$
   such that $N = \{f \in L^2(\mathbb{R}) : f = 0 \text{ a.e. on } \mathbb{R} \setminus A\}$.
2. **Simply invariant** ($\mathcal{S}_{t_0} N \not\subseteq N$ for some $t_0 < 0$): there exists
   an almost-everywhere unimodular measurable function $q : \mathbb{R} \to \mathbb{C}$
   ($|q(x)| = 1$ a.e.) such that $N = q \cdot H^2_+(\mathbb{R})$, where
   $H^2_+(\mathbb{R}) = \mathcal{F}_B^{-1}(\chi_{(0, \infty)} L^2(\mathbb{R}))$ is the upper
   half-plane boundary Hardy space `MeasureTheory.hardyLineSubmodule`.

## Main declarations

* `MeasureTheory.helson_invariantSubspace_classification`: Helson's dichotomy classifying all
  closed subspaces of $L^2(\mathbb{R})$ invariant under $\{\mathcal{S}_t : t > 0\}$.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal InnerProductSpace FourierTransform ComplexConjugate

namespace MeasureTheory

section HelsonClassification

private noncomputable def cayleyMz :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
  Lp.multiplicationOperator (fourierLp (T := 1) ∞ (1 : ℤ))

private theorem adjoint_cayleyMz :
    ContinuousLinearMap.adjoint cayleyMz =
      Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1 : ℤ)) := by
  rw [cayleyMz, Lp.adjoint_multiplicationOperator, TauCeti.star_fourierLp]

private theorem adjoint_cayleyMz_comp_self :
    ContinuousLinearMap.adjoint cayleyMz ∘L cayleyMz =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  refine ContinuousLinearMap.ext fun F ↦ Lp.ext ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, adjoint_cayleyMz, cayleyMz]
  filter_upwards [Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (-1 : ℤ))
      (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (1 : ℤ)) F),
    Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (1 : ℤ)) F,
    coeFn_fourierLp (T := 1) ∞ (-1 : ℤ), coeFn_fourierLp (T := 1) ∞ (1 : ℤ)] with b h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← fourier_add]; simp

private theorem cayleyMz_comp_adjoint :
    cayleyMz ∘L ContinuousLinearMap.adjoint cayleyMz =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  refine ContinuousLinearMap.ext fun F ↦ Lp.ext ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, adjoint_cayleyMz, cayleyMz]
  filter_upwards [Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (1 : ℤ))
      (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1 : ℤ)) F),
    Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (-1 : ℤ)) F,
    coeFn_fourierLp (T := 1) ∞ (1 : ℤ), coeFn_fourierLp (T := 1) ∞ (-1 : ℤ)] with b h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← fourier_add]; simp

private theorem cayleyMz_pow (n : ℕ) :
    cayleyMz ^ n = Lp.multiplicationOperator (fourierLp (T := 1) ∞ (n : ℤ)) := by
  induction n with
  | zero =>
    refine ContinuousLinearMap.ext fun F ↦ Lp.ext ?_
    filter_upwards [Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (0 : ℤ)) F,
      coeFn_fourierLp (T := 1) ∞ (0 : ℤ)] with b h1 h2
    simp only [Nat.cast_zero, pow_zero, one_apply_eq_self] at *
    rw [h1, h2, smul_eq_mul, fourier_zero, one_mul]
  | succ n ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ih, cayleyMz]
    refine ContinuousLinearMap.ext fun F ↦ Lp.ext ?_
    filter_upwards [Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (n : ℤ))
        (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (1 : ℤ)) F),
      Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (1 : ℤ)) F,
      Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ)) F,
      coeFn_fourierLp (T := 1) ∞ (n : ℤ), coeFn_fourierLp (T := 1) ∞ (1 : ℤ),
      coeFn_fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ)] with b h1 h2 h3 h4 h5 h6
    rw [ContinuousLinearMap.comp_apply, h1, h2, h3, h4, h5, h6, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← fourier_add]; push_cast; rfl

private theorem integrableOn_Ioi_exp_neg {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Set.Ioi 0) volume := by
  have hcomp : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 0) volume := by
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s : ℝ ↦ -Real.exp (-s))
        (Real.exp (-t)) t := fun t _ ↦ by
      convert ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg using 1
      · ext s; simp
      · ring
    have htend : Tendsto (fun s : ℝ ↦ -Real.exp (-s)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
    exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ ↦ (Real.exp_pos _).le) htend
  have h1 := (hcomp.integrable_indicator measurableSet_Ioi).comp_mul_left' ha.ne'
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi, integrableOn_union] at h1
  refine h1.2.congr_fun (fun t (ht : t ∈ Set.Ioi 0) ↦ ?_) measurableSet_Ioi
  dsimp only; rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (mul_pos ha (Set.mem_Ioi.mp ht))), neg_mul]

private theorem integral_Ioi_exp_neg_complex {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) = z⁻¹ := by
  have hneg : (-z).re < 0 := by simp [hz]
  have hres := integral_exp_mul_complex_Ioi hneg 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_neg] at hres
  rw [hres, neg_div, neg_neg, one_div]

private theorem inner_cayleyMz_conj (y g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪y, cayleyUnitary (cayleyMz (cayleyUnitary.symm g))⟫_ℂ =
      -⟪y, g⟫_ℂ +
        2 * ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-t) : ℝ) : ℂ) * ⟪y, modulationOp t g⟫_ℂ := by
  have hb_mem : MemLp (fun x : ℝ ↦ fourier (1 : ℤ) (cayleyCircle x)) ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound
      ((fourier (1 : ℤ)).continuous.comp continuous_cayleyCircle).aestronglyMeasurable
      1 (.of_forall fun _ ↦ (Circle.norm_coe _).le)
  have hint_conj : cayleyUnitary (cayleyMz (cayleyUnitary.symm g)) =
      Lp.multiplicationOperator (hb_mem.toLp _) g := by
    have hcomp := DFunLike.congr_fun
      (cayleyUnitary_multiplicationOperator (fourierLp (T := 1) ∞ (1 : ℤ))
        (hb_mem.toLp _) (by
          filter_upwards [hb_mem.coeFn_toLp,
            ae_cayleyCircle (coeFn_fourierLp (T := 1) ∞ (1 : ℤ))] with x h1 h2
          rw [h1, h2]))
      (cayleyUnitary.symm g)
    simpa [cayleyMz] using hcomp
  rw [hint_conj, L2.inner_def, L2.inner_def]
  let F : ℝ × ℝ → ℂ := fun p ↦
    star (y p.2) * (((Real.exp (-p.1) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) * g p.2)
  have hF_meas : AEStronglyMeasurable F ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    ((Lp.aestronglyMeasurable y).star.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).mul
      ((((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).comp
          continuous_fst).aestronglyMeasurable.mul
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ))).aestronglyMeasurable)).mul
        ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd))
  have hyg_int : Integrable (fun x : ℝ ↦ ‖y x‖ * ‖g x‖) (volume : Measure ℝ) :=
    (L2.integrable_inner (𝕜 := ℂ) y g).norm.congr
      (.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])
  have hF_int : Integrable F ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    refine Integrable.mono' ((integrableOn_Ioi_exp_neg one_pos).mul_prod hyg_int) hF_meas
      (.of_forall fun p ↦ ?_)
    dsimp only [F]
    have hexp1 : ‖Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ))‖ = 1 := by
      rw [show Complex.I * (p.1 : ℂ) * (p.2 : ℂ) = ((p.1 * p.2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, norm_mul, hexp1, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_one, neg_one_mul]
    linarith [mul_nonneg (Real.exp_pos (-p.1)).le
      (mul_nonneg (norm_nonneg (y p.2)) (norm_nonneg (g p.2)))]
  have hterm : ∀ x : ℝ, (∫ t in Set.Ioi (0 : ℝ), F (t, x)) =
      star (y x) * (((1 : ℂ) - Complex.I * (x : ℂ))⁻¹ * g x) := fun x ↦ by
    have hres := integral_Ioi_exp_neg_complex (z := (1 : ℂ) - Complex.I * (x : ℂ)) (by simp)
    have h1 : (∫ t in Set.Ioi (0 : ℝ), F (t, x)) = star (y x) *
        (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-((1 : ℂ) - Complex.I * (x : ℂ)) * (t : ℂ))) *
          g x := by
      rw [← integral_const_mul, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [F]
      rw [Complex.ofReal_exp, ← mul_assoc (star (y x)), mul_assoc (star (y x)), ← Complex.exp_add,
        ← mul_assoc (star (y x))]
      refine congr_arg (fun w ↦ star (y x) * Complex.exp w * g x) ?_; push_cast; ring
    rw [h1, hres, mul_assoc]
  have hswap : (∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-t) : ℝ) : ℂ) * ⟪y, modulationOp t g⟫_ℂ) =
      ∫ x : ℝ, star (y x) * (((1 : ℂ) - Complex.I * (x : ℂ))⁻¹ * g x) := by
    have h1 : (∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-t) : ℝ) : ℂ) * ⟪y, modulationOp t g⟫_ℂ) =
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, F (t, x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [L2.inner_def, ← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [modulationOp_ae t g] with x hx
      dsimp only [F, RCLike.star_def]; rw [hx, RCLike.inner_apply]; ring
    rw [h1, integral_integral_swap hF_int]
    exact integral_congr_ae (.of_forall fun x ↦ hterm x)
  have hadd_inv : ∀ x : ℝ, fourier (1 : ℤ) (cayleyCircle x) =
      -1 + 2 * ((1 : ℂ) - Complex.I * (x : ℂ))⁻¹ := fun x ↦ by
    rw [fourier_one_cayleyCircle]
    have hden : ((1 : ℂ) - Complex.I * (x : ℂ)) ≠ 0 := by
      intro h; have hre := congr_arg Complex.re h; simp at hre
    field_simp [hden]; ring
  rw [hswap, ← integral_const_mul, ← integral_neg, ← integral_add]
  · refine integral_congr_ae ?_
    filter_upwards [Lp.multiplicationOperator_ae (hb_mem.toLp _) g, hb_mem.coeFn_toLp] with x h1 h2
    rw [h1, h2, smul_eq_mul, RCLike.inner_apply, RCLike.inner_apply, RCLike.star_def, hadd_inv]
    ring
  · exact (L2.integrable_inner (𝕜 := ℂ) y g).neg
  · exact (Integrable.congr (f := fun x ↦ ∫ t in Set.Ioi (0 : ℝ), F (t, x))
      (g := fun x ↦ star (y x) * (((1 : ℂ) - Complex.I * (x : ℂ))⁻¹ * g x))
      hF_int.integral_prod_right (.of_forall hterm)).const_mul 2

private theorem inner_resolvent_neg_eq_laplace {a : ℝ} (ha : 0 < a)
    (y g : Lp ℂ 2 (volume : Measure ℝ)) :
    let R_mem : MemLp (fun x : ℝ ↦ ((a : ℂ) + Complex.I * (x : ℂ))⁻¹) ∞ (volume : Measure ℝ) :=
      memLp_top_of_bound (by fun_prop) a⁻¹ (.of_forall fun x ↦ by
        rw [norm_inv]; refine inv_anti₀ ha ?_
        have hre : ((a : ℂ) + Complex.I * (x : ℂ)).re = a := by simp
        calc a = |((a : ℂ) + Complex.I * (x : ℂ)).re| := by rw [hre, abs_of_pos ha]
          _ ≤ ‖(a : ℂ) + Complex.I * (x : ℂ)‖ := Complex.abs_re_le_norm _)
    ⟪y, Lp.multiplicationOperator (R_mem.toLp _) g⟫_ℂ =
      ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-a * t) : ℝ) : ℂ) * ⟪y, modulationOp (-t) g⟫_ℂ := by
  intro R_mem
  rw [L2.inner_def]
  let F : ℝ × ℝ → ℂ := fun p ↦
    star (y p.2) * (((Real.exp (-a * p.1) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) * g p.2)
  have hF_meas : AEStronglyMeasurable F ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    ((Lp.aestronglyMeasurable y).star.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).mul
      ((((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).comp continuous_fst).aestronglyMeasurable.mul
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ))).aestronglyMeasurable)).mul
        ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd))
  have hyg_int : Integrable (fun x : ℝ ↦ ‖y x‖ * ‖g x‖) (volume : Measure ℝ) :=
    (L2.integrable_inner (𝕜 := ℂ) y g).norm.congr
      (.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])
  have hF_int : Integrable F ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    refine Integrable.mono' ((integrableOn_Ioi_exp_neg ha).mul_prod hyg_int) hF_meas
      (.of_forall fun p ↦ ?_)
    dsimp only [F]
    have hexp1 : ‖Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ))‖ = 1 := by
      rw [show -Complex.I * (p.1 : ℂ) * (p.2 : ℂ) = ((-(p.1 * p.2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, norm_mul, hexp1, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_one]
    linarith [mul_nonneg (Real.exp_pos (-a * p.1)).le
      (mul_nonneg (norm_nonneg (y p.2)) (norm_nonneg (g p.2)))]
  have hterm : ∀ x : ℝ, (∫ t in Set.Ioi (0 : ℝ), F (t, x)) =
      star (y x) * (((a : ℂ) + Complex.I * (x : ℂ))⁻¹ * g x) := fun x ↦ by
    have hres := integral_Ioi_exp_neg_complex (z := (a : ℂ) + Complex.I * (x : ℂ)) (by simp [ha])
    have h1 : (∫ t in Set.Ioi (0 : ℝ), F (t, x)) = star (y x) *
        (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-((a : ℂ) + Complex.I * (x : ℂ)) * (t : ℂ))) *
          g x := by
      rw [← integral_const_mul, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [F]
      rw [Complex.ofReal_exp, ← mul_assoc (star (y x)), mul_assoc (star (y x)), ← Complex.exp_add,
        ← mul_assoc (star (y x))]
      refine congr_arg (fun w ↦ star (y x) * Complex.exp w * g x) ?_; push_cast; ring
    rw [h1, hres, mul_assoc]
  have hswap :
      (∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-a * t) : ℝ) : ℂ) * ⟪y, modulationOp (-t) g⟫_ℂ) =
        ∫ x : ℝ, star (y x) * (((a : ℂ) + Complex.I * (x : ℂ))⁻¹ * g x) := by
    have h1 : (∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-a * t) : ℝ) : ℂ) * ⟪y, modulationOp (-t) g⟫_ℂ) =
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, F (t, x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [L2.inner_def, ← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [modulationOp_ae (-t) g] with x hx
      dsimp only [F, RCLike.star_def]; rw [hx, RCLike.inner_apply,
        show Complex.I * ((-t : ℝ) : ℂ) * (x : ℂ) = -Complex.I * (t : ℂ) * (x : ℂ) by
          push_cast; ring]; ring
    rw [h1, integral_integral_swap hF_int]
    exact integral_congr_ae (.of_forall fun x ↦ hterm x)
  rw [hswap]; refine integral_congr_ae ?_
  filter_upwards [Lp.multiplicationOperator_ae (R_mem.toLp _) g, R_mem.coeFn_toLp] with x h1 h2
  rw [h1, h2, smul_eq_mul, RCLike.inner_apply, RCLike.star_def]; ring

private theorem continuous_inner_modulationOp_neg (y g : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous fun t : ℝ ↦ ⟪y, modulationOp (-t) g⟫_ℂ := by
  have heq : (fun t : ℝ ↦ ⟪y, modulationOp (-t) g⟫_ℂ) =
      fun t : ℝ ↦ ∫ x : ℝ, star (y x) * (Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * g x) := by
    ext t; rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [modulationOp_ae (-t) g] with x hx
    rw [hx, RCLike.inner_apply, RCLike.star_def,
      show Complex.I * ((-t : ℝ) : ℂ) * (x : ℂ) = -Complex.I * (t : ℂ) * (x : ℂ) by
        push_cast; ring]; ring
  rw [heq]
  refine continuous_of_dominated (bound := fun x : ℝ ↦ ‖y x‖ * ‖g x‖) ?_ ?_ ?_ ?_
  · intro t
    exact ((Lp.aestronglyMeasurable y).star.mul
      (((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable g)))
  · intro t; refine .of_forall fun x ↦ ?_
    have hexp1 : ‖Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
      rw [show -Complex.I * (t : ℂ) * (x : ℂ) = ((-(t * x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hexp1, norm_star, one_mul]
  · exact (L2.integrable_inner (𝕜 := ℂ) y g).norm.congr
      (.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])
  · exact .of_forall fun x ↦ by fun_prop

private theorem mem_of_inner_orthogonal_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N : Submodule ℂ H)
    (hN : IsClosed (N : Set H)) {z : H} (hz : ∀ y ∈ Nᗮ, ⟪y, z⟫_ℂ = 0) : z ∈ N := by
  have : N.HasOrthogonalProjection := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hN
  have h0 : ⟪z - N.starProjection z, z - N.starProjection z⟫_ℂ = 0 := by
    rw [inner_sub_right, hz _ (N.sub_starProjection_mem_orthogonal z),
      Submodule.inner_left_of_mem_orthogonal (N.starProjection_apply_mem z)
        (N.sub_starProjection_mem_orthogonal z), sub_zero]
  rw [sub_eq_zero.mp (inner_self_eq_zero.mp h0)]
  exact N.starProjection_apply_mem z

private theorem map_cayleyMz_le_of_forward_invariant
    (N : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (hN_closed : IsClosed (N : Set (Lp ℂ 2 (volume : Measure ℝ))))
    (hN_inv : ∀ t : ℝ, 0 < t → N.map (modulationOp t).toLinearMap ≤ N) :
    (N.map cayleyUnitary.symm.toLinearMap).map cayleyMz.toLinearMap ≤
      N.map cayleyUnitary.symm.toLinearMap := by
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  refine ⟨cayleyUnitary (cayleyMz (cayleyUnitary.symm g)), ?_, cayleyUnitary.symm_apply_apply _⟩
  refine mem_of_inner_orthogonal_eq_zero N hN_closed fun y hy ↦ ?_
  rw [inner_cayleyMz_conj y g, Submodule.inner_left_of_mem_orthogonal hg hy, neg_zero, zero_add]
  have hzero : ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-t) : ℝ) : ℂ) * ⟪y, modulationOp t g⟫_ℂ =
      ∫ _ in Set.Ioi (0 : ℝ), (0 : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      rw [Submodule.inner_left_of_mem_orthogonal
        (show modulationOp t g ∈ N from hN_inv t ht ⟨g, hg, rfl⟩) hy, mul_zero]
  rw [hzero, integral_zero, mul_zero]

private theorem not_backward_invariant_of_not_adjoint_cayleyMz_le
    (N : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (hN_closed : IsClosed (N : Set (Lp ℂ 2 (volume : Measure ℝ))))
    (hnot : ¬ ((N.map cayleyUnitary.symm.toLinearMap).map
      (ContinuousLinearMap.adjoint cayleyMz).toLinearMap ≤ N.map cayleyUnitary.symm.toLinearMap)) :
    ∃ t₀ : ℝ, t₀ < 0 ∧ ¬ (N.map (modulationOp t₀).toLinearMap ≤ N) := by
  by_contra hback; push Not at hback; refine hnot ?_
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  refine ⟨cayleyUnitary ((ContinuousLinearMap.adjoint cayleyMz) (cayleyUnitary.symm g)),
    ?_, cayleyUnitary.symm_apply_apply _⟩
  refine mem_of_inner_orthogonal_eq_zero N hN_closed fun y hy ↦ ?_
  have h1 : ⟪y, cayleyUnitary ((ContinuousLinearMap.adjoint cayleyMz) (cayleyUnitary.symm g))⟫_ℂ =
      star ⟪g, cayleyUnitary (cayleyMz (cayleyUnitary.symm y))⟫_ℂ := by
    calc ⟪y, cayleyUnitary ((ContinuousLinearMap.adjoint cayleyMz) (cayleyUnitary.symm g))⟫_ℂ
        = ⟪cayleyUnitary.symm y, (ContinuousLinearMap.adjoint cayleyMz)
            (cayleyUnitary.symm g)⟫_ℂ := by
          simpa only [LinearIsometryEquiv.apply_symm_apply] using
            cayleyUnitary.inner_map_map (cayleyUnitary.symm y)
              ((ContinuousLinearMap.adjoint cayleyMz) (cayleyUnitary.symm g))
      _ = ⟪cayleyMz (cayleyUnitary.symm y), cayleyUnitary.symm g⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right cayleyMz _ _
      _ = ⟪cayleyUnitary (cayleyMz (cayleyUnitary.symm y)), g⟫_ℂ :=
          (cayleyUnitary.inner_map_map _ _).symm.trans (by simp)
      _ = star ⟪g, cayleyUnitary (cayleyMz (cayleyUnitary.symm y))⟫_ℂ :=
          (inner_conj_symm _ _).symm
  rw [h1, inner_cayleyMz_conj g y, Submodule.inner_right_of_mem_orthogonal hg hy,
    neg_zero, zero_add]
  have hzero : ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-t) : ℝ) : ℂ) * ⟪g, modulationOp t y⟫_ℂ =
      ∫ _ in Set.Ioi (0 : ℝ), (0 : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      have hadj : ⟪g, modulationOp t y⟫_ℂ = ⟪modulationOp (-t) g, y⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_modulationOp]
      rw [hadj, (inner_conj_symm _ _).symm,
        Submodule.inner_left_of_mem_orthogonal
          (show modulationOp (-t) g ∈ N from hback (-t) (neg_lt_zero.mpr ht) ⟨g, hg, rfl⟩) hy,
        map_zero, mul_zero]
  rw [hzero, integral_zero, mul_zero, star_zero]

private theorem telescoping_operator_sum {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (U : H →L[ℂ] H) (r : ℂ) (v : H) (n : ℕ) :
    let s : ℕ → H := fun m ↦ ∑ k ∈ Finset.range m, ((-r) ^ k) • ((U ^ k) v)
    s n + r • U (s n) = v - ((-r) ^ n) • ((U ^ n) v) := by
  intro s
  induction n with
  | zero => simp [s]
  | succ n ih =>
    have hstep : s (n + 1) = s n + ((-r) ^ n) • ((U ^ n) v) := by
      simp [s, Finset.sum_range_succ]
    rw [hstep, map_add, map_smul, smul_add, smul_smul]
    have hpow : U ((U ^ n) v) = (U ^ (n + 1)) v := by
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [hpow]
    have hcoeff : r * (-r) ^ n = -((-r) ^ (n + 1)) := by rw [pow_succ']; ring
    rw [hcoeff, neg_smul]
    calc s n + (-r) ^ n • (U ^ n) v + (r • U (s n) + -((-r) ^ (n + 1) • (U ^ (n + 1)) v))
        = (s n + r • U (s n)) + (-r) ^ n • (U ^ n) v - (-r) ^ (n + 1) • (U ^ (n + 1)) v := by abel
      _ = (v - (-r) ^ n • (U ^ n) v) + (-r) ^ n • (U ^ n) v -
            (-r) ^ (n + 1) • (U ^ (n + 1)) v := by rw [ih]
      _ = v - (-r) ^ (n + 1) • (U ^ (n + 1)) v := by abel

private theorem resolvent_neg_mem_of_adjoint_cayleyMz_le
    (N : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (hN_closed : IsClosed (N : Set (Lp ℂ 2 (volume : Measure ℝ))))
    (hM_adj : (N.map cayleyUnitary.symm.toLinearMap).map
      (ContinuousLinearMap.adjoint cayleyMz).toLinearMap ≤ N.map cayleyUnitary.symm.toLinearMap)
    {a : ℝ} (ha : 0 < a) {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : g ∈ N) :
    let R_mem : MemLp (fun x : ℝ ↦ ((a : ℂ) + Complex.I * (x : ℂ))⁻¹) ∞ (volume : Measure ℝ) :=
      memLp_top_of_bound (by fun_prop) a⁻¹ (.of_forall fun x ↦ by
        rw [norm_inv]; refine inv_anti₀ ha ?_
        have hre : ((a : ℂ) + Complex.I * (x : ℂ)).re = a := by simp
        calc a = |((a : ℂ) + Complex.I * (x : ℂ)).re| := by rw [hre, abs_of_pos ha]
          _ ≤ ‖(a : ℂ) + Complex.I * (x : ℂ)‖ := Complex.abs_re_le_norm _)
    Lp.multiplicationOperator (R_mem.toLp _) g ∈ N := by
  intro R_mem
  let U : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (cayleyUnitary.toContinuousLinearEquiv : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
        Lp ℂ 2 (volume : Measure ℝ)) ∘L
      (ContinuousLinearMap.adjoint cayleyMz) ∘L
      (cayleyUnitary.symm.toContinuousLinearEquiv : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
  have hU_norm : ∀ f, ‖U f‖ = ‖f‖ := fun f ↦ by
    change ‖cayleyUnitary ((ContinuousLinearMap.adjoint cayleyMz) (cayleyUnitary.symm f))‖ = ‖f‖
    rw [cayleyUnitary.norm_map, adjoint_cayleyMz,
      Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
        (TauCeti.ae_norm_fourierLp_eq_one ∞ (-1 : ℤ)), cayleyUnitary.symm.norm_map]
  have hU_pow_norm : ∀ k : ℕ, ∀ f, ‖(U ^ k) f‖ = ‖f‖ := fun k ↦ by
    induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f; rw [pow_succ', ContinuousLinearMap.mul_def]
      change ‖U ((U ^ k) f)‖ = ‖f‖; rw [hU_norm, ih]
  have hU_mem : ∀ {f}, f ∈ N → U f ∈ N := fun {f} hf ↦ by
    obtain ⟨w, hw, hweq⟩ := hM_adj ⟨cayleyUnitary.symm f, ⟨f, hf, rfl⟩, rfl⟩
    change cayleyUnitary.symm w =
      (ContinuousLinearMap.adjoint cayleyMz) (cayleyUnitary.symm f) at hweq
    change cayleyUnitary ((ContinuousLinearMap.adjoint cayleyMz) (cayleyUnitary.symm f)) ∈ N
    rw [← hweq, cayleyUnitary.apply_symm_apply]; exact hw
  have hU_pow_mem : ∀ k : ℕ, ∀ {f}, f ∈ N → (U ^ k) f ∈ N := fun k {f} hf ↦ by
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact hU_mem ih
  have hU_mult : MemLp (fun x : ℝ ↦ fourier (-1 : ℤ) (cayleyCircle x)) ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound
      ((fourier (-1 : ℤ)).continuous.comp continuous_cayleyCircle).aestronglyMeasurable
      1 (.of_forall fun _ ↦ (Circle.norm_coe _).le)
  have hU_eq : U = Lp.multiplicationOperator (hU_mult.toLp _) := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    have hcomp := DFunLike.congr_fun
      (cayleyUnitary_multiplicationOperator (fourierLp (T := 1) ∞ (-1 : ℤ))
        (hU_mult.toLp _) (by
          filter_upwards [hU_mult.coeFn_toLp,
            ae_cayleyCircle (coeFn_fourierLp (T := 1) ∞ (-1 : ℤ))] with x h1 h2
          rw [h1, h2]))
      (cayleyUnitary.symm f)
    simpa [U, adjoint_cayleyMz] using hcomp
  have hf_neg1 : ∀ x : ℝ, fourier (-1 : ℤ) (cayleyCircle x) =
      ((1 : ℂ) - Complex.I * (x : ℂ)) / ((1 : ℂ) + Complex.I * (x : ℂ)) := fun x ↦ by
    have hprod : fourier (-1 : ℤ) (cayleyCircle x) * fourier (1 : ℤ) (cayleyCircle x) = 1 := by
      rw [← fourier_add]; simp
    have h1 := fourier_one_cayleyCircle x
    have hden1 : ((1 : ℂ) + Complex.I * (x : ℂ)) ≠ 0 := fun h ↦ by
      have hre := congr_arg Complex.re h; simp at hre
    have hden2 : ((1 : ℂ) - Complex.I * (x : ℂ)) ≠ 0 := fun h ↦ by
      have hre := congr_arg Complex.re h; simp at hre
    rw [h1] at hprod; field_simp [hden1, hden2] at hprod ⊢; linear_combination hprod
  let r : ℝ := (a - 1) / (a + 1)
  have hr_abs : |r| < 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < a + 1), div_lt_one (by positivity), abs_lt]
    constructor <;> linarith
  let v : Lp ℂ 2 (volume : Measure ℝ) := ((a + 1 : ℂ)⁻¹) • (g + U g)
  have hv_mem : v ∈ N := N.smul_mem _ (N.add_mem hg (hU_mem hg))
  let z : Lp ℂ 2 (volume : Measure ℝ) := Lp.multiplicationOperator (R_mem.toLp _) g
  have hz_eq : z + (r : ℂ) • U z = v := Lp.ext <| by
    filter_upwards [Lp.coeFn_add z ((r : ℂ) • U z), Lp.coeFn_smul (r : ℂ) (U z),
      Lp.multiplicationOperator_ae (R_mem.toLp _) g, R_mem.coeFn_toLp,
      (by rw [hU_eq]; exact Lp.multiplicationOperator_ae (hU_mult.toLp _) z :
        (U z : ℝ → ℂ) =ᵐ[volume] fun x ↦ (hU_mult.toLp _) x * z x),
      (by rw [hU_eq]; exact Lp.multiplicationOperator_ae (hU_mult.toLp _) g :
        (U g : ℝ → ℂ) =ᵐ[volume] fun x ↦ (hU_mult.toLp _) x * g x),
      hU_mult.coeFn_toLp, Lp.coeFn_smul ((a + 1 : ℂ)⁻¹) (g + U g), Lp.coeFn_add g (U g)] with
      x h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h5, h3, h4, h7, smul_eq_mul,
      h8, Pi.smul_apply, h9, Pi.add_apply, h6, h7, smul_eq_mul, smul_eq_mul, hf_neg1 x]
    have hden1 : ((1 : ℂ) + Complex.I * (x : ℂ)) ≠ 0 := fun h ↦ by
      have hre := congr_arg Complex.re h; simp at hre
    have hdena : ((a : ℂ) + Complex.I * (x : ℂ)) ≠ 0 := fun h ↦ by
      have hre := congr_arg Complex.re h; simp [ha.ne'] at hre
    have hdena1 : ((a : ℂ) + 1) ≠ 0 := by norm_cast; positivity
    dsimp only [r]; push_cast; field_simp [hden1, hdena, hdena1]; ring
  let s : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦
    ∑ k ∈ Finset.range n, ((-(r : ℂ)) ^ k) • ((U ^ k) v)
  have hs_mem : ∀ n : ℕ, s n ∈ N := fun n ↦
    N.sum_mem fun k _ ↦ N.smul_mem _ (hU_pow_mem k hv_mem)
  have hs_tele : ∀ n : ℕ, s n + (r : ℂ) • U (s n) = v - ((-(r : ℂ)) ^ n) • ((U ^ n) v) :=
    fun n ↦ telescoping_operator_sum U (r : ℂ) v n
  have hs_bound : ∀ n : ℕ, ‖z - s n‖ ≤ (|r| ^ n * ‖v‖) / (1 - |r|) := fun n ↦ by
    have hdiff : (z - s n) + (r : ℂ) • U (z - s n) = ((-(r : ℂ)) ^ n) • ((U ^ n) v) := by
      rw [map_sub, smul_sub]
      calc z - s n + ((r : ℂ) • U z - (r : ℂ) • U (s n))
          = (z + (r : ℂ) • U z) - (s n + (r : ℂ) • U (s n)) := by abel
        _ = v - (v - (-(r : ℂ)) ^ n • (U ^ n) v) := by rw [hz_eq, hs_tele n]
        _ = (-(r : ℂ)) ^ n • (U ^ n) v := by abel
    have hnorm_smul : ‖(r : ℂ) • U (z - s n)‖ = |r| * ‖z - s n‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hU_norm]
    have hsub_le := norm_sub_le ((z - s n) + (r : ℂ) • U (z - s n)) ((r : ℂ) • U (z - s n))
    rw [show (z - s n) + (r : ℂ) • U (z - s n) - (r : ℂ) • U (z - s n) = z - s n by abel,
      hnorm_smul] at hsub_le
    have htri : ‖z - s n‖ - |r| * ‖z - s n‖ ≤
        ‖(z - s n) + (r : ℂ) • U (z - s n)‖ := by linarith
    rw [hdiff, norm_smul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      hU_pow_norm n] at htri
    rw [le_div_iff₀ (sub_pos.mpr hr_abs)]; linarith
  have hs_tend : Tendsto s atTop (𝓝 z) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (g := fun n : ℕ ↦ (|r| ^ n * ‖v‖) / (1 - |r|))
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [norm_sub_rev]; exact hs_bound n
    · have hlim : Tendsto (fun n : ℕ ↦ (|r| ^ n * ‖v‖) / (1 - |r|)) atTop
          (𝓝 ((0 * ‖v‖) / (1 - |r|))) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hr_abs).mul_const _).div_const _
      simpa using hlim
  exact hN_closed.mem_of_tendsto hs_tend (Filter.Eventually.of_forall hs_mem)

private theorem doublyInvariant_of_adjoint_cayleyMz_le
    (N : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (hN_closed : IsClosed (N : Set (Lp ℂ 2 (volume : Measure ℝ))))
    (hN_inv : ∀ t : ℝ, 0 < t → N.map (modulationOp t).toLinearMap ≤ N)
    (hM_adj : (N.map cayleyUnitary.symm.toLinearMap).map
      (ContinuousLinearMap.adjoint cayleyMz).toLinearMap ≤ N.map cayleyUnitary.symm.toLinearMap) :
    (∀ t : ℝ, N.map (modulationOp t).toLinearMap ≤ N) ∧
      ∃ A : Set ℝ, MeasurableSet A ∧
        (N : Set (Lp ℂ 2 (volume : Measure ℝ))) =
          {f : Lp ℂ 2 (volume : Measure ℝ) | ∀ᵐ x ∂volume, x ∉ A → f x = 0} := by
  have hN_all : ∀ t : ℝ, N.map (modulationOp t).toLinearMap ≤ N := by
    suffices hneg : ∀ t : ℝ, 0 < t → N.map (modulationOp (-t)).toLinearMap ≤ N by
      intro t
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · simpa using hneg (-t) (neg_pos.mpr ht)
      · rw [modulationOp_zero]; exact fun f hf ↦ by rcases hf with ⟨x, hx, rfl⟩; exact hx
      · exact hN_inv t ht
    intro t ht x hx
    obtain ⟨g, hg, rfl⟩ := hx
    refine mem_of_inner_orthogonal_eq_zero N hN_closed fun y hy ↦ ?_
    let ψ : ℝ → ℂ := fun u ↦ if 0 < u then (u : ℂ) * ⟪y, modulationOp (Real.log u) g⟫_ℂ else 0
    have hψ_pos : ContinuousOn ψ (Set.Ioi 0) := by
      refine ContinuousOn.congr (f := fun u : ℝ ↦
          (u : ℂ) * ⟪y, modulationOp (-(-Real.log u)) g⟫_ℂ) (fun u (hu : 0 < u) ↦ ?_) ?_
      · exact (Complex.continuous_ofReal.continuousAt.mul
          (((continuous_inner_modulationOp_neg y g).continuousAt.comp
            (Real.continuousAt_log hu.ne').neg))).continuousWithinAt
      · intro u (hu : 0 < u); simp [ψ, hu, neg_neg]
    have hψ_zero : ContinuousAt ψ 0 := by
      rw [ContinuousAt, show ψ 0 = 0 by simp [ψ], tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun u : ℝ ↦ |u| * (‖y‖ * ‖g‖))
        (fun _ ↦ norm_nonneg _) (fun u ↦ ?_) ?_
      · by_cases hu : 0 < u
        · simp only [ψ, ite_eq_left_iff.mpr fun h ↦ (h hu).elim, norm_mul, Complex.norm_real,
            Real.norm_eq_abs]
          calc |u| * ‖⟪y, modulationOp (Real.log u) g⟫_ℂ‖
              ≤ |u| * (‖y‖ * ‖modulationOp (Real.log u) g‖) :=
                mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _)
            _ = |u| * (‖y‖ * ‖g‖) := by rw [norm_modulationOp_apply]
        · simp only [ψ, ite_eq_right_iff.mpr fun h ↦ (hu h).elim, norm_zero]; positivity
      · simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mul_const (‖y‖ * ‖g‖)
    have hψ_Icc : ContinuousOn ψ (Set.Icc 0 1) := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with rfl | hupos
      · exact hψ_zero.continuousWithinAt
      · exact (hψ_pos.continuousAt (Ioi_mem_nhds hupos)).continuousWithinAt
    have hmom : ∀ n : ℕ, ∫ u in Set.Ioo (0 : ℝ) 1, ((u ^ n : ℝ) : ℂ) * ψ u = 0 := fun n ↦ by
      have ha : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hres := resolvent_neg_mem_of_adjoint_cayleyMz_le N hN_closed hM_adj ha hg
      have hlap := Submodule.inner_right_of_mem_orthogonal hres hy
      have hlap' := congr_arg star hlap
      rw [star_zero, RCLike.star_def, inner_conj_symm] at hlap'
      rw [inner_resolvent_neg_eq_laplace ha y g] at hlap'
      have himg : (fun t : ℝ ↦ Real.exp (-t)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
        ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]; constructor
        · rintro ⟨s, hs, rfl⟩; exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)⟩
        · rintro ⟨hu0, hu1⟩; exact ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), by
            rw [neg_neg, Real.exp_log hu0]⟩
      have hchg := integral_image_eq_integral_abs_deriv_smul (f := fun t : ℝ ↦ Real.exp (-t))
        (f' := fun t : ℝ ↦ -Real.exp (-t)) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
        (fun s _ ↦ ((Real.hasDerivAt_exp (-s)).comp s
          (hasDerivAt_neg s)).hasDerivWithinAt.congr_deriv (by ring))
        (fun x _ y _ hxy ↦ neg_inj.mp (Real.exp_injective hxy))
        (fun u ↦ ((u ^ n : ℝ) : ℂ) * ψ u)
      rw [himg] at hchg; rw [hchg, ← hlap']
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      have hes : 0 < Real.exp (-s) := Real.exp_pos _
      rw [abs_neg, abs_of_pos hes, Complex.real_smul]
      simp only [ψ, ite_eq_left_iff.mpr fun h ↦ (h hes).elim, Real.log_exp]
      rw [← Real.exp_nat_mul, ← mul_assoc _ _ ⟪y, modulationOp (-s) g⟫_ℂ,
        ← mul_assoc _ _ ⟪y, modulationOp (-s) g⟫_ℂ,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      congr 3; ring
    have hpoly : ∀ p q : Polynomial ℝ,
        ∫ u in Set.Ioo (0 : ℝ) 1,
          (((p.eval u : ℝ) : ℂ) + Complex.I * ((q.eval u : ℝ) : ℂ)) * ψ u = 0 := by
      intro p q
      have heval : ∀ P : Polynomial ℝ,
          ∫ u in Set.Ioo (0 : ℝ) 1, ((P.eval u : ℝ) : ℂ) * ψ u = 0 := fun P ↦ by
        refine P.induction_on' (fun P Q hP hQ ↦ ?_) (fun k c ↦ ?_)
        · have heq : (fun u : ℝ ↦ (((P + Q).eval u : ℝ) : ℂ) * ψ u) =
              fun u ↦ ((P.eval u : ℝ) : ℂ) * ψ u + ((Q.eval u : ℝ) : ℂ) * ψ u := by
            ext u; simp [add_mul]
          have hiP : IntegrableOn (fun u : ℝ ↦ ((P.eval u : ℝ) : ℂ) * ψ u)
              (Set.Ioo (0 : ℝ) 1) volume :=
            ((Complex.continuous_ofReal.comp_continuousOn P.continuous.continuousOn).mul
              hψ_Icc).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
          have hiQ : IntegrableOn (fun u : ℝ ↦ ((Q.eval u : ℝ) : ℂ) * ψ u)
              (Set.Ioo (0 : ℝ) 1) volume :=
            ((Complex.continuous_ofReal.comp_continuousOn Q.continuous.continuousOn).mul
              hψ_Icc).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
          rw [heq, integral_add hiP hiQ, hP, hQ, add_zero]
        · have heq : (fun u : ℝ ↦ (((Polynomial.monomial k c).eval u : ℝ) : ℂ) * ψ u) =
              fun u ↦ (c : ℂ) * (((u ^ k : ℝ) : ℂ) * ψ u) := by
            ext u; simp [Polynomial.eval_monomial]; ring
          rw [heq, integral_const_mul, hmom k, mul_zero]
      have h1 : IntegrableOn (fun u : ℝ ↦ ((p.eval u : ℝ) : ℂ) * ψ u)
          (Set.Ioo (0 : ℝ) 1) volume :=
        ((Complex.continuous_ofReal.comp_continuousOn p.continuous.continuousOn).mul
          hψ_Icc).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have h2 : IntegrableOn (fun u : ℝ ↦ Complex.I * (((q.eval u : ℝ) : ℂ) * ψ u))
          (Set.Ioo (0 : ℝ) 1) volume :=
        (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
          q.continuous.continuousOn).mul hψ_Icc)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have heq : (fun u : ℝ ↦ (((p.eval u : ℝ) : ℂ) + Complex.I * ((q.eval u : ℝ) : ℂ)) * ψ u) =
          fun u ↦ ((p.eval u : ℝ) : ℂ) * ψ u + Complex.I * (((q.eval u : ℝ) : ℂ) * ψ u) := by
        ext u; ring
      rw [heq, integral_add h1 h2, heval p, integral_const_mul, heval q, mul_zero, add_zero]
    have hint_normsq : ∫ u in Set.Ioo (0 : ℝ) 1, ‖ψ u‖ ^ 2 = 0 := by
      have hint_star : ∫ u in Set.Ioo (0 : ℝ) 1, star (ψ u) * ψ u = 0 := by
        refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
        let Cnorm : ℝ := ∫ u in Set.Ioo (0 : ℝ) 1, ‖ψ u‖
        have hC_nn : 0 ≤ Cnorm := integral_nonneg fun _ ↦ norm_nonneg _
        let δ : ℝ := ε / (2 * (Cnorm + 1))
        have hδ : 0 < δ := by positivity
        obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun u ↦ (ψ u).re)
          (Complex.continuous_re.comp_continuousOn hψ_Icc) δ hδ
        obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun u ↦ -(ψ u).im)
          (Complex.continuous_im.neg.comp_continuousOn hψ_Icc) δ hδ
        let Fpq : ℝ → ℂ := fun u ↦ ((p.eval u : ℝ) : ℂ) + Complex.I * ((q.eval u : ℝ) : ℂ)
        have hdiff_int : ∫ u in Set.Ioo (0 : ℝ) 1, (star (ψ u) - Fpq u) * ψ u =
            ∫ u in Set.Ioo (0 : ℝ) 1, star (ψ u) * ψ u := by
          have hi1 : IntegrableOn (fun u ↦ star (ψ u) * ψ u) (Set.Ioo 0 1) volume :=
            (hψ_Icc.star.mul hψ_Icc).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
          have hi2 : IntegrableOn (fun u ↦ Fpq u * ψ u) (Set.Ioo 0 1) volume :=
            (((Complex.continuous_ofReal.comp_continuousOn p.continuous.continuousOn).add
              (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
                q.continuous.continuousOn))).mul hψ_Icc).integrableOn_Icc.mono_set
              Set.Ioo_subset_Icc_self
          simp only [sub_mul]; rw [integral_sub hi1 hi2, hpoly p q, sub_zero]
        rw [← hdiff_int]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hbd : ∫ u in Set.Ioo (0 : ℝ) 1, ‖(star (ψ u) - Fpq u) * ψ u‖ ≤
            ∫ u in Set.Ioo (0 : ℝ) 1, (2 * δ) * ‖ψ u‖ := by
          refine setIntegral_mono_on
            (((hψ_Icc.star.sub ((Complex.continuous_ofReal.comp_continuousOn
              p.continuous.continuousOn).add
              (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
                q.continuous.continuousOn)))).mul hψ_Icc).norm.integrableOn_Icc.mono_set
              Set.Ioo_subset_Icc_self)
            ((continuousOn_const.mul hψ_Icc.norm).integrableOn_Icc.mono_set
              Set.Ioo_subset_Icc_self) measurableSet_Ioo fun u hu ↦ ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
          have hsub : star (ψ u) - Fpq u =
              (((ψ u).re - p.eval u : ℝ) : ℂ) +
                Complex.I * (((-(ψ u).im - q.eval u : ℝ) : ℂ)) := by
            apply Complex.ext <;> simp [Fpq]
          rw [hsub]
          calc ‖(((ψ u).re - p.eval u : ℝ) : ℂ) +
                Complex.I * (((-(ψ u).im - q.eval u : ℝ) : ℂ))‖
              ≤ ‖(((ψ u).re - p.eval u : ℝ) : ℂ)‖ +
                  ‖Complex.I * (((-(ψ u).im - q.eval u : ℝ) : ℂ))‖ := norm_add_le _ _
            _ = |p.eval u - (ψ u).re| + |q.eval u - -(ψ u).im| := by
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
                  Complex.norm_real, Real.norm_eq_abs, abs_sub_comm ((ψ u).re),
                  abs_sub_comm (-(ψ u).im)]
            _ ≤ δ + δ := add_le_add (hp u huIcc).le (hq u huIcc).le
            _ = 2 * δ := by ring
        refine hbd.trans ?_
        rw [integral_const_mul]
        calc 2 * δ * Cnorm = ε * (Cnorm / (Cnorm + 1)) := by dsimp [δ]; field_simp
          _ ≤ ε * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) hε.le
          _ = 0 + ε := by ring
      have heq_re : (fun u : ℝ ↦ (‖ψ u‖ ^ 2 : ℝ)) = fun u : ℝ ↦ (star (ψ u) * ψ u).re := by
        ext u; rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [heq_re]
      simp_rw [← Complex.reCLM_apply]
      have hstar_int : IntegrableOn (fun u : ℝ ↦ star (ψ u) * ψ u) (Set.Ioo (0 : ℝ) 1) volume :=
        (hψ_Icc.star.mul hψ_Icc).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      rw [Complex.reCLM.integral_comp_comm hstar_int, hint_star, map_zero]
    have hae_zero : (fun u : ℝ ↦ ‖ψ u‖ ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 1)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun u ↦ sq_nonneg _)
        ((hψ_Icc.norm.pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)).mp hint_normsq
    have hψ_vanish : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ψ u = 0 := fun u hu ↦ by
      by_contra hne
      have hcont : ContinuousOn (fun v : ℝ ↦ ‖ψ v‖ ^ 2) (Set.Ioo 0 1) :=
        (hψ_Icc.mono Set.Ioo_subset_Icc_self).norm.pow 2
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont u hu (‖ψ u‖ ^ 2) (by positivity)
      have hinter : (volume.restrict (Set.Ioo (0 : ℝ) 1))
          (Metric.ball u δ ∩ Set.Ioo (0 : ℝ) 1) ≠ 0 := by
        intro hzero
        rw [Measure.restrict_apply_eq_zero
            (measurableSet_ball.inter measurableSet_Ioo).nullMeasurableSet,
          Set.inter_assoc, Set.inter_self] at hzero
        have hsub : Set.Ioo (max 0 (u - δ)) (min 1 (u + δ)) ⊆
            Metric.ball u δ ∩ Set.Ioo (0 : ℝ) 1 := fun v hv ↦ by
          refine ⟨Metric.mem_ball.mpr (abs_lt.mpr ⟨?_, ?_⟩),
            lt_of_le_of_lt (le_max_left _ _) hv.1, lt_of_lt_of_le hv.2 (min_le_left _ _)⟩
          · linarith [le_max_right 0 (u - δ), hv.1]
          · linarith [min_le_right 1 (u + δ), hv.2]
        have hpos : max 0 (u - δ) < min 1 (u + δ) := by
          simp only [lt_min_iff, max_lt_iff]
          exact ⟨⟨zero_lt_one, by linarith [hu.2]⟩, ⟨by linarith [hu.1], by linarith⟩⟩
        have hvol_pos : 0 < volume (Set.Ioo (max 0 (u - δ)) (min 1 (u + δ))) := by
          rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
        exact absurd hzero (ne_of_gt (hvol_pos.trans_le (measure_mono hsub)))
      have hfilt : ∃ v ∈ Metric.ball u δ ∩ Set.Ioo (0 : ℝ) 1, ‖ψ v‖ ^ 2 = 0 := by
        by_contra hall; push Not at hall
        have hnull : Metric.ball u δ ∩ Set.Ioo (0 : ℝ) 1 ⊆
            {v : ℝ | (fun w ↦ ‖ψ w‖ ^ 2) v ≠ 0} := fun v hv ↦ hall v hv
        exact hinter (measure_mono_null hnull (ae_iff.mp hae_zero))
      obtain ⟨v, ⟨hv_ball, hv_Ioo⟩, hv0⟩ := hfilt
      have hdist := hball v hv_Ioo hv_ball
      rw [Real.dist_eq, hv0, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)] at hdist
      exact lt_irrefl _ hdist
    have hexp_mem : Real.exp (-t) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
    have h0 := hψ_vanish _ hexp_mem
    simp only [ψ, ite_eq_left_iff.mpr fun h ↦ (h (Real.exp_pos _)).elim, Real.log_exp,
      mul_eq_zero, Complex.ofReal_eq_zero] at h0
    exact h0.resolve_left (Real.exp_pos _).ne'
  exact ⟨hN_all, doublyInvariantSubspace_classification N hN_closed hN_all⟩

private theorem simplyInvariant_of_not_adjoint_cayleyMz_le
    (N : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (hN_closed : IsClosed (N : Set (Lp ℂ 2 (volume : Measure ℝ))))
    (hN_inv : ∀ t : ℝ, 0 < t → N.map (modulationOp t).toLinearMap ≤ N)
    (hnot : ¬ ((N.map cayleyUnitary.symm.toLinearMap).map
      (ContinuousLinearMap.adjoint cayleyMz).toLinearMap ≤ N.map cayleyUnitary.symm.toLinearMap)) :
    (∃ t₀ : ℝ, t₀ < 0 ∧ ¬ (N.map (modulationOp t₀).toLinearMap ≤ N)) ∧
      ∃ (q : ℝ → ℂ) (hq : IsUnimodularAE q),
        N = hardyLineSubmodule.map (Lp.multiplicationOperator hq.toLpLinf).toLinearMap := by
  refine ⟨not_backward_invariant_of_not_adjoint_cayleyMz_le N hN_closed hnot, ?_⟩
  let M : Submodule ℂ (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :=
    N.map cayleyUnitary.symm.toLinearMap
  have hM_closed : IsClosed (M : Set (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
    have heq : (M : Set (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) =
        cayleyUnitary ⁻¹' (N : Set _) := by
      ext F; constructor
      · rintro ⟨g, hg, rfl⟩; simpa using hg
      · intro hF; exact ⟨cayleyUnitary F, hF, cayleyUnitary.symm_apply_apply F⟩
    rw [heq]; exact hN_closed.preimage cayleyUnitary.continuous
  let M₁ : Submodule ℂ (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :=
    M.map cayleyMz.toLinearMap
  have hM₁_eq : (M₁ : Set (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) =
      (ContinuousLinearMap.adjoint cayleyMz) ⁻¹' (M : Set _) := by
    ext F; constructor
    · rintro ⟨G, hG, rfl⟩
      have hadj := DFunLike.congr_fun adjoint_cayleyMz_comp_self G
      simpa using hadj ▸ hG
    · intro hF
      have hcmp := DFunLike.congr_fun cayleyMz_comp_adjoint F
      exact ⟨(ContinuousLinearMap.adjoint cayleyMz) F, hF, by simpa using hcmp⟩
  have hM₁_closed : IsClosed (M₁ : Set (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
    rw [hM₁_eq]; exact hM_closed.preimage (ContinuousLinearMap.adjoint cayleyMz).continuous
  have hM₁_le : M₁ ≤ M := map_cayleyMz_le_of_forward_invariant N hN_closed hN_inv
  have hM₁_ne : M₁ ≠ M := fun heq ↦ hnot fun F hF ↦ by
    rcases hF with ⟨G, hG, rfl⟩
    change G ∈ M at hG; rw [← heq] at hG
    rw [← SetLike.mem_coe, hM₁_eq] at hG; exact hG
  obtain ⟨e, heM, heM₁⟩ : ∃ e ∈ M, e ∉ M₁ := by
    by_contra hall; push Not at hall; exact hM₁_ne (le_antisymm hM₁_le hall)
  have : M₁.HasOrthogonalProjection := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hM₁_closed
  let e₀ := e - M₁.starProjection e
  have he₀_M : e₀ ∈ M := M.sub_mem heM (hM₁_le (M₁.starProjection_apply_mem e))
  have he₀_orth : e₀ ∈ M₁ᗮ := M₁.sub_starProjection_mem_orthogonal e
  have he₀_ne : e₀ ≠ 0 := fun h ↦ heM₁ ((sub_eq_zero.mp h) ▸ M₁.starProjection_apply_mem e)
  let u := (‖e₀‖⁻¹ : ℂ) • e₀
  have hu_M : u ∈ M := M.smul_mem _ he₀_M
  have hu_orth : u ∈ M₁ᗮ := M₁ᗮ.smul_mem _ he₀_orth
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀_ne)]
  have hu_pow_orth : ∀ k : ℕ, ⟪u, (cayleyMz ^ (k + 1)) u⟫_ℂ = 0 := fun k ↦ by
    have hk_M : (cayleyMz ^ k) u ∈ M := by
      induction k with
      | zero => simpa using hu_M
      | succ k ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        exact hM₁_le ⟨(cayleyMz ^ k) u, ih, rfl⟩
    have hmem : (cayleyMz ^ (k + 1)) u ∈ M₁ := by
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact ⟨(cayleyMz ^ k) u, hk_M, rfl⟩
    exact Submodule.inner_left_of_mem_orthogonal (K := M₁) hmem hu_orth
  let w : AddCircle (1 : ℝ) → ℂ := fun b ↦ star (u b) * u b
  have hw_int : Integrable w (AddCircle.haarAddCircle (T := 1)) :=
    (Lp.memLp u).star.integrable_mul (Lp.memLp u)
  have hfc_neg : ∀ k : ℕ, fourierCoeff w (-((k + 1 : ℕ) : ℤ)) = 0 := fun k ↦ by
    have h0 := hu_pow_orth k; rw [cayleyMz_pow (k + 1), L2.inner_def] at h0
    rw [fourierCoeff, neg_neg, ← h0]
    refine integral_congr_ae ?_
    filter_upwards [Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ ((k + 1 : ℕ) : ℤ)) u,
      coeFn_fourierLp (T := 1) ∞ ((k + 1 : ℕ) : ℤ)] with b h1 h2
    rw [h1, h2, smul_eq_mul, smul_eq_mul, RCLike.inner_apply, ← Complex.star_def]
    dsimp only [w]; ring
  have hfc_pos : ∀ k : ℕ, fourierCoeff w ((k + 1 : ℕ) : ℤ) = 0 := fun k ↦ by
    have hstar : fourierCoeff w ((k + 1 : ℕ) : ℤ) =
        star (fourierCoeff w (-((k + 1 : ℕ) : ℤ))) := by
      rw [fourierCoeff, fourierCoeff, neg_neg, RCLike.star_def, ← integral_conj]
      refine integral_congr_ae (.of_forall fun b ↦ ?_)
      dsimp only
      rw [smul_eq_mul, smul_eq_mul, map_mul, ← _root_.fourier_neg, ← Complex.star_def,
        show star (w b) = w b by simp [w, star_mul]]
    rw [hstar, hfc_neg k, star_zero]
  have hfc_zero : fourierCoeff w (0 : ℤ) = 1 := by
    have h0 : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
    rw [fourierCoeff, ← h0, L2.inner_def]
    refine integral_congr_ae (.of_forall fun b ↦ ?_)
    dsimp only [w]
    rw [neg_zero, fourier_zero, one_smul, RCLike.inner_apply, ← Complex.star_def, mul_comm]
  have hw_one : w =ᵐ[AddCircle.haarAddCircle (T := 1)] fun _ ↦ (1 : ℂ) := by
    refine hw_int.ae_eq_of_forall_fourierCoeff_eq (integrable_const (1 : ℂ)) fun n ↦ ?_
    rw [fourierCoeff_const]
    rcases Int.lt_trichotomy n 0 with hn | rfl | hn
    · have hk : ((-n - 1).toNat + 1 : ℤ) = -n := by omega
      rw [Pi.single_apply, ite_eq_right hn.ne, ← neg_neg n, ← hk]; exact hfc_neg _
    · simp [hfc_zero]
    · have hk : ((n - 1).toNat + 1 : ℤ) = n := by omega
      rw [Pi.single_apply, ite_eq_right hn.ne', ← hk]; exact hfc_pos _
  have hu_norm_ae : ∀ᵐ b ∂AddCircle.haarAddCircle (T := 1), ‖u b‖ = 1 := by
    filter_upwards [hw_one] with b hb
    have hsq : ‖u b‖ ^ 2 = 1 := by
      rw [← Complex.ofReal_inj]; simpa [w, Complex.conj_mul'] using hb
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (u b)])
  let u₀ : AddCircle (1 : ℝ) → ℂ := (Lp.aestronglyMeasurable u).mk u
  have hu₀_ae : (u : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)] u₀ :=
    (Lp.aestronglyMeasurable u).ae_eq_mk
  have hu₀_mem : MemLp u₀ ∞ (AddCircle.haarAddCircle (T := 1)) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.aestronglyMeasurable 1
      (by filter_upwards [hu_norm_ae, hu₀_ae] with b h1 h2; rw [← h2, h1])
  let u_inf := hu₀_mem.toLp u₀
  let Mu := Lp.multiplicationOperator (E := ℂ) u_inf
  let Mu_adj := ContinuousLinearMap.adjoint Mu
  have hMu_adj_comp : Mu_adj ∘L Mu =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
    refine ContinuousLinearMap.ext fun F ↦ Lp.ext ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, show Mu_adj =
      Lp.multiplicationOperator (star u_inf) from Lp.adjoint_multiplicationOperator u_inf]
    filter_upwards [Lp.multiplicationOperator_ae (star u_inf) (Mu F),
      Lp.multiplicationOperator_ae u_inf F, Lp.coeFn_star u_inf, hu₀_mem.coeFn_toLp,
      hu₀_ae, hw_one] with b h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, Pi.star_apply, h4, ← h5, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have h6' : star (u b) * u b = 1 := h6
    rw [h6', one_mul]
  have hMu_comp_adj : Mu ∘L Mu_adj =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
    refine ContinuousLinearMap.ext fun F ↦ Lp.ext ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, show Mu_adj =
      Lp.multiplicationOperator (star u_inf) from Lp.adjoint_multiplicationOperator u_inf]
    filter_upwards [Lp.multiplicationOperator_ae u_inf
        (Lp.multiplicationOperator (star u_inf) F),
      Lp.multiplicationOperator_ae (star u_inf) F, Lp.coeFn_star u_inf, hu₀_mem.coeFn_toLp,
      hu₀_ae, hw_one] with b h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, Pi.star_apply, h4, ← h5, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm (u b)]
    have h6' : star (u b) * u b = 1 := h6
    rw [h6', one_mul]
  let K : Submodule ℂ (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := M.map Mu_adj.toLinearMap
  have hK_eq : (K : Set (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) = Mu ⁻¹' (M : Set _) := by
    ext F; constructor
    · rintro ⟨G, hG, rfl⟩
      have hcmp := DFunLike.congr_fun hMu_comp_adj G
      simpa using hcmp ▸ hG
    · intro hF
      have hcmp := DFunLike.congr_fun hMu_adj_comp F
      exact ⟨Mu F, hF, by simpa using hcmp⟩
  have hK_closed : IsClosed (K : Set (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
    rw [hK_eq]; exact hM_closed.preimage Mu.continuous
  have hK_eq_hardy : K = TauCeti.hardySubmodule := by
    refine le_antisymm ?_ ?_
    · rintro H ⟨F, hF, rfl⟩
      rw [TauCeti.mem_hardySubmodule_iff]; intro k hk
      let m : ℕ := (-k - 1).toNat
      have hkm : k = -((m + 1 : ℕ) : ℤ) := by dsimp [m]; omega
      rw [hkm]
      have hadj : ⟪u, (cayleyMz ^ (m + 1)) F⟫_ℂ = 0 := by
        have hm_M : (cayleyMz ^ m) F ∈ M := by
          induction m with
          | zero => simpa using hF
          | succ m ih =>
            rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
            exact hM₁_le ⟨(cayleyMz ^ m) F, ih, rfl⟩
        have hmem : (cayleyMz ^ (m + 1)) F ∈ M₁ := by
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          exact ⟨(cayleyMz ^ m) F, hm_M, rfl⟩
        exact Submodule.inner_left_of_mem_orthogonal (K := M₁) hmem hu_orth
      rw [fourierCoeff, neg_neg, ← hadj, cayleyMz_pow (m + 1), L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ ((m + 1 : ℕ) : ℤ)) F,
        coeFn_fourierLp (T := 1) ∞ ((m + 1 : ℕ) : ℤ),
        (show (Mu_adj F : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle]
            fun b ↦ star (u b) * F b by
          rw [show Mu_adj = Lp.multiplicationOperator (star u_inf) from
            Lp.adjoint_multiplicationOperator u_inf]
          filter_upwards [Lp.multiplicationOperator_ae (star u_inf) F, Lp.coeFn_star u_inf,
            hu₀_mem.coeFn_toLp, hu₀_ae] with b ha hb hc hd
          rw [ha, hb, Pi.star_apply, hc, ← hd, smul_eq_mul])] with b h1 h2 h3
      change (fourier ((m + 1 : ℕ) : ℤ)) b • (Mu_adj F : AddCircle (1 : ℝ) → ℂ) b =
        ⟪u b, ((Lp.multiplicationOperator (fourierLp (T := 1) ∞ ((m + 1 : ℕ) : ℤ))) F :
          AddCircle (1 : ℝ) → ℂ) b⟫_ℂ
      rw [h1, h2, h3, smul_eq_mul, smul_eq_mul, RCLike.inner_apply, ← Complex.star_def]; ring
    · rw [TauCeti.hardySubmodule_def]; refine Submodule.topologicalClosure_minimal _ ?_ hK_closed
      refine Submodule.span_le.mpr ?_; rintro _ ⟨n, rfl⟩
      have h0 : fourierBasis (T := 1) (0 : ℤ) ∈ K := by
        refine ⟨u, hu_M, Lp.ext ?_⟩
        change (Mu_adj u : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle]
          (fourierBasis (T := 1) (0 : ℤ) : AddCircle (1 : ℝ) → ℂ)
        rw [show Mu_adj = Lp.multiplicationOperator (star u_inf) from
          Lp.adjoint_multiplicationOperator u_inf, congr_fun (coe_fourierBasis (T := 1)) (0 : ℤ)]
        filter_upwards [Lp.multiplicationOperator_ae (star u_inf) u, Lp.coeFn_star u_inf,
          hu₀_mem.coeFn_toLp, hu₀_ae, hw_one, coeFn_fourierLp (T := 1) 2 (0 : ℤ)] with
          b h1 h2 h3 h4 h5 h6
        change ((Lp.multiplicationOperator (star u_inf)) u : AddCircle (1 : ℝ) → ℂ) b =
          (fourierLp (T := 1) 2 (0 : ℤ) : AddCircle (1 : ℝ) → ℂ) b
        rw [h1, h2, Pi.star_apply, h3, ← h4, smul_eq_mul, h6, fourier_zero]
        exact h5
      have hK_mz : K.map cayleyMz.toLinearMap ≤ K := by
        rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
        refine ⟨cayleyMz F, hM₁_le ⟨F, hF, rfl⟩, ?_⟩
        have hcomm := DFunLike.congr_fun
          (Lp.commute_multiplicationOperator (E := ℂ) (star u_inf)
            (fourierLp (T := 1) ∞ (1 : ℤ))).eq F
        dsimp only [Mu_adj, Mu, cayleyMz]
        rw [Lp.adjoint_multiplicationOperator u_inf]
        exact hcomm
      induction n with
      | zero => exact h0
      | succ n ih =>
        change (fourierBasis (T := 1) ((n + 1 : ℕ) : ℤ) :
            Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ∈ K
        have hstep : (fourierBasis (T := 1) ((n + 1 : ℕ) : ℤ) :
              Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
            cayleyMz (fourierBasis (T := 1) (n : ℤ)) := by
          apply Lp.ext
          rw [congr_fun (coe_fourierBasis (T := 1)) ((n + 1 : ℕ) : ℤ),
            congr_fun (coe_fourierBasis (T := 1)) (n : ℤ), cayleyMz]
          filter_upwards [coeFn_fourierLp (T := 1) 2 ((n + 1 : ℕ) : ℤ),
            Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (1 : ℤ))
              (fourierLp (T := 1) 2 (n : ℤ)),
            coeFn_fourierLp (T := 1) ∞ (1 : ℤ),
            coeFn_fourierLp (T := 1) 2 (n : ℤ)] with b h1 h2 h3 h4
          rw [h1, h2, h3, h4, smul_eq_mul, ← fourier_add]
          congr 1; push_cast; ring_nf
        rw [hstep]; exact hK_mz ⟨_, ih, rfl⟩
  have hM_eq : M = TauCeti.hardySubmodule.map Mu.toLinearMap := by
    rw [← hK_eq_hardy]; ext F; constructor
    · intro hF; exact ⟨Mu_adj F, ⟨F, hF, rfl⟩, by simpa using DFunLike.congr_fun hMu_comp_adj F⟩
    · rintro ⟨_, ⟨G, hG, rfl⟩, rfl⟩
      simpa using (DFunLike.congr_fun hMu_comp_adj G) ▸ hG
  let q : ℝ → ℂ := fun x ↦ u₀ (cayleyCircle x)
  have hq : IsUnimodularAE q := by
    rw [isUnimodularAE_iff]
    refine ⟨((Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable.comp
      continuous_cayleyCircle.measurable).aestronglyMeasurable, ?_⟩
    filter_upwards [ae_cayleyCircle hu_norm_ae, ae_cayleyCircle hu₀_ae] with x h1 h2
    dsimp only [q]; rw [← h2, h1]
  refine ⟨q, hq, ?_⟩
  have hN_eq : N = M.map cayleyUnitary.toLinearMap := by
    ext g; constructor
    · intro hg; exact ⟨cayleyUnitary.symm g, ⟨g, hg, rfl⟩, cayleyUnitary.apply_symm_apply g⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; simpa using hg
  rw [hN_eq, hM_eq, ← map_hardySubmodule_cayleyUnitary]
  have hcomp := cayleyUnitary_multiplicationOperator u_inf hq.toLpLinf (by
    filter_upwards [IsUnimodularAE.coeFn_toLpLinf hq,
      ae_cayleyCircle hu₀_mem.coeFn_toLp] with x hx1 hx2
    exact hx1.trans hx2.symm)
  ext g; simp only [Submodule.mem_map]; constructor
  · rintro ⟨_, ⟨F, hF, rfl⟩, rfl⟩
    exact ⟨cayleyUnitary F, ⟨F, hF, rfl⟩, (DFunLike.congr_fun hcomp F).symm⟩
  · rintro ⟨_, ⟨F, hF, rfl⟩, rfl⟩
    exact ⟨Mu F, ⟨F, hF, rfl⟩, DFunLike.congr_fun hcomp F⟩

/-- **Helson's Invariant Subspace Theorem on $L^2(\mathbb{R})$**: every closed subspace
$N \subseteq L^2(\mathbb{R})$ invariant under the forward modulation semigroup
$\{\mathcal{S}_t : t > 0\}$ is either
1. *doubly invariant* ($\mathcal{S}_t N \subseteq N$ for all $t \in \mathbb{R}$), in which case
   $N = \{f \in L^2(\mathbb{R}) : f = 0 \text{ a.e. on } \mathbb{R} \setminus A\}$ for a
   measurable set $A \subseteq \mathbb{R}$; or
2. *simply invariant* ($\mathcal{S}_{t_0} N \not\subseteq N$ for some $t_0 < 0$), in which case
   $N = q \cdot H^2_+(\mathbb{R})$ for an almost-everywhere unimodular measurable function
   $q : \mathbb{R} \to \mathbb{C}$. -/
theorem helson_invariantSubspace_classification
    (N : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (hN_closed : IsClosed (N : Set (Lp ℂ 2 (volume : Measure ℝ))))
    (hN_inv : ∀ t : ℝ, 0 < t → N.map (modulationOp t).toLinearMap ≤ N) :
    ((∀ t : ℝ, N.map (modulationOp t).toLinearMap ≤ N) ∧
      ∃ A : Set ℝ, MeasurableSet A ∧
        (N : Set (Lp ℂ 2 (volume : Measure ℝ))) =
          {f : Lp ℂ 2 (volume : Measure ℝ) | ∀ᵐ x ∂volume, x ∉ A → f x = 0}) ∨
    ((∃ t₀ : ℝ, t₀ < 0 ∧ ¬ (N.map (modulationOp t₀).toLinearMap ≤ N)) ∧
      ∃ (q : ℝ → ℂ) (hq : IsUnimodularAE q),
        N = hardyLineSubmodule.map (Lp.multiplicationOperator hq.toLpLinf).toLinearMap) := by
  by_cases hM_adj :
      (N.map cayleyUnitary.symm.toLinearMap).map
          (ContinuousLinearMap.adjoint cayleyMz).toLinearMap ≤
        N.map cayleyUnitary.symm.toLinearMap
  · exact Or.inl (doublyInvariant_of_adjoint_cayleyMz_le N hN_closed hN_inv hM_adj)
  · exact Or.inr (simplyInvariant_of_not_adjoint_cayleyMz_le N hN_closed hN_inv hM_adj)

end HelsonClassification

end MeasureTheory
