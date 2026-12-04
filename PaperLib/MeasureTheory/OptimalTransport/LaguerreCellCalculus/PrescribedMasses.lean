/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import PaperLib.MeasureTheory.OptimalTransport.LaguerreCellCalculus.Calculus

/-!
# Prescribed Masses for Semi-Discrete Laguerre / Power Cell Partitions

This module establishes the global existence, uniqueness, and $C^1$ dependence of weighted-zero-mean
Laguerre cell intercepts achieving any strictly positive probability vector $m \in \Delta_N^\circ$
for any configuration of pairwise distinct sites $y \in \mathcal{Y}_N$ under a positive continuous
sub-Gaussian probability density $f$ on a finite-dimensional real inner product space $E$,
together with concrete non-vacuity witnesses and a sharpness counterexample.

## Main declarations

- `MeasureTheory.weightedZeroMeanSubspace`: the weighted zero-mean subspace
  $\mathcal{H}_m = \{c \in \mathbb{R}^N \mid \sum_i m_i c_i = 0\}$ (a codimension-one hyperplane
  whenever $m \neq 0$).
- `MeasureTheory.existsUnique_prescribedMassIntercepts`: global existence and uniqueness of
  $c \in \mathcal{H}_m$ with $M_i(c, y) = m_i$ for all $i$.
- `MeasureTheory.prescribedMassIntercepts`: the unique intercept map $y \mapsto c(y)$ on
  $\mathcal{Y}_N$.
- `MeasureTheory.contDiffOn_prescribedMassIntercepts`: $C^1$ regularity of
  `prescribedMassIntercepts f m` on `distinctSites N E`.
- `MeasureTheory.isSubgaussianPositiveDensity_stdGaussian`: positive witness on $\mathbb{R}$.
- `MeasureTheory.not_isSubgaussianPositiveDensity_zero`: negative witness on $\mathbb{R}$.
- `MeasureTheory.prescribedMassIntercepts_stdGaussian_symm_two`: explicit $N = 2$ symmetric witness.
- `MeasureTheory.not_exists_prescribedMass_of_not_distinctSites`: sharpness counterexample showing
  that pairwise distinctness of sites cannot be omitted.
-/

public section

open scoped RealInnerProductSpace Topology ContDiff
open Filter MeasureTheory Set

namespace MeasureTheory

/-! ### Weighted Zero-Mean Subspace -/

/-- The weighted zero-mean subspace
$\mathcal{H}_m = \{c \in \mathbb{R}^N \mid \sum_i m_i c_i = 0\}$ (a codimension-one hyperplane
whenever $m \neq 0$). -/
def weightedZeroMeanSubspace {N : ℕ} (m : Fin N → ℝ) : Submodule ℝ (Fin N → ℝ) where
  carrier := {c | ∑ i : Fin N, m i * c i = 0}
  add_mem' := fun {a b} ha hb ↦ by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at *
    have h : ∑ i : Fin N, m i * (a i + b i) =
        (∑ i : Fin N, m i * a i) + ∑ i : Fin N, m i * b i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  zero_mem' := by simp
  smul_mem' := fun r {c} hc ↦ by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *
    have h : ∑ i : Fin N, m i * (r * c i) = r * ∑ i : Fin N, m i * c i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h, hc, mul_zero]

/-- Membership characterization for `weightedZeroMeanSubspace`. -/
@[simp]
theorem mem_weightedZeroMeanSubspace_iff {N : ℕ} {m c : Fin N → ℝ} :
    c ∈ weightedZeroMeanSubspace m ↔ ∑ i : Fin N, m i * c i = 0 :=
  Iff.rfl

/-! ### Dual Variational Potential for Semi-Discrete Optimal Transport -/

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The dual Kantorovich potential
$J(c) = \int_E \max_i (\langle x, y_i \rangle + c_i)\, f(x)\, dx - \sum_i m_i c_i$. -/
private noncomputable def dualObj (f : E → ℝ) {N : ℕ} [NeZero N] (m : Fin N → ℝ) (y : Fin N → E)
    (c : Fin N → ℝ) : ℝ :=
  (∫ x : E, affinePowerPotential c y x * f x ∂volume) - ∑ i : Fin N, m i * c i

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_affinePowerPotential_sub_c_le {N : ℕ} [NeZero N] (c₁ c₂ : Fin N → ℝ)
    (y : Fin N → E) (x : E) :
    |affinePowerPotential c₁ y x - affinePowerPotential c₂ y x| ≤ ‖c₁ - c₂‖ := by
  have hstep : ∀ a b : Fin N → ℝ,
      affinePowerPotential a y x - affinePowerPotential b y x ≤ ‖a - b‖ := fun a b ↦ by
    rw [sub_le_iff_le_add, affinePowerPotential_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hb : ⟪x, y i⟫ + b i ≤ affinePowerPotential b y x := le_affinePowerPotential b y x i
    have hdiff : a i - b i ≤ ‖a - b‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (a - b) i)
    linarith
  rw [abs_le]
  refine ⟨?_, hstep c₁ c₂⟩
  have h := hstep c₂ c₁
  rw [norm_sub_rev] at h
  linarith

private lemma integrable_affinePowerPotential_mul {f : E → ℝ}
    (hf : IsSubgaussianPositiveDensity f) {N : ℕ} [NeZero N] (c : Fin N → ℝ) (y : Fin N → E) :
    Integrable (fun x : E ↦ affinePowerPotential c y x * f x) volume := by
  let My : ℝ := ∑ i : Fin N, ‖y i‖
  let Mc : ℝ := ∑ i : Fin N, |c i|
  have hdom : Integrable (fun x : E ↦ My * (‖x‖ * f x) + Mc * f x) volume :=
    ((hf.integrable_norm_pow_mul 1).congr (Eventually.of_forall fun x ↦ by simp)).const_mul My
      |>.add (hf.integrable.const_mul Mc)
  have hcont : Continuous (fun x : E ↦ affinePowerPotential c y x) := by
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ ‖y i‖
    have hM_nn : 0 ≤ M :=
      (norm_nonneg (y 0)).trans
        (Finset.le_sup' (fun i : Fin N ↦ ‖y i‖) (Finset.mem_univ (0 : Fin N)))
    refine (LipschitzWith.of_dist_le_mul (K := M.toNNReal) fun x₁ x₂ ↦ ?_).continuous
    rw [Real.dist_eq, Real.coe_toNNReal _ hM_nn, dist_eq_norm]
    exact abs_affinePowerPotential_sub_le c y x₁ x₂
  refine Integrable.mono' hdom (hcont.mul hf.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg x)]
  have habs : |affinePowerPotential c y x| ≤ My * ‖x‖ + Mc := by
    have hle_i : ∀ i : Fin N, |⟪x, y i⟫ + c i| ≤ My * ‖x‖ + Mc := fun i ↦ by
      have h1 : |⟪x, y i⟫ + c i| ≤ |⟪x, y i⟫| + |c i| := abs_add_le _ _
      have h2 : |⟪x, y i⟫| ≤ ‖x‖ * ‖y i‖ := abs_real_inner_le_norm x (y i)
      have h3 : ‖y i‖ ≤ My := Finset.single_le_sum (fun j _ ↦ norm_nonneg (y j)) (Finset.mem_univ i)
      have h4 : |c i| ≤ Mc := Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j)) (Finset.mem_univ i)
      nlinarith [norm_nonneg x]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin N ↦ ⟪x, y i⟫ + c i)
    rw [affinePowerPotential_def, hi₀]
    exact hle_i i₀
  calc
    |affinePowerPotential c y x| * f x ≤ (My * ‖x‖ + Mc) * f x :=
      mul_le_mul_of_nonneg_right habs (hf.nonneg x)
    _ = My * (‖x‖ * f x) + Mc * f x := by ring

private lemma convexOn_dualObj {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) {N : ℕ} [NeZero N]
    (m : Fin N → ℝ) (y : Fin N → E) :
    ConvexOn ℝ Set.univ (dualObj f m y) := by
  refine ⟨convex_univ, fun c₁ _ c₂ _ a b ha hb hab ↦ ?_⟩
  dsimp [dualObj]
  have hpt : ∀ x : E,
      affinePowerPotential (a • c₁ + b • c₂) y x * f x ≤
        a * (affinePowerPotential c₁ y x * f x) + b * (affinePowerPotential c₂ y x * f x) := by
    intro x
    have hsup : affinePowerPotential (a • c₁ + b • c₂) y x ≤
        a * affinePowerPotential c₁ y x + b * affinePowerPotential c₂ y x := by
      rw [affinePowerPotential_def]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have h1 : ⟪x, y i⟫ + c₁ i ≤ affinePowerPotential c₁ y x := le_affinePowerPotential c₁ y x i
      have h2 : ⟪x, y i⟫ + c₂ i ≤ affinePowerPotential c₂ y x := le_affinePowerPotential c₂ y x i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ha' := mul_le_mul_of_nonneg_left h1 ha
      have hb' := mul_le_mul_of_nonneg_left h2 hb
      have heq : ⟪x, y i⟫ + (a * c₁ i + b * c₂ i) =
          a * (⟪x, y i⟫ + c₁ i) + b * (⟪x, y i⟫ + c₂ i) := by
        linear_combination ⟪x, y i⟫ * hab.symm
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsup (hf.nonneg x)
    linarith
  have hint1 := integrable_affinePowerPotential_mul hf c₁ y
  have hint2 := integrable_affinePowerPotential_mul hf c₂ y
  have hint12 := integrable_affinePowerPotential_mul hf (a • c₁ + b • c₂) y
  have hle : (∫ x : E, affinePowerPotential (a • c₁ + b • c₂) y x * f x ∂volume) ≤
      ∫ x : E, (a * (affinePowerPotential c₁ y x * f x) +
        b * (affinePowerPotential c₂ y x * f x)) ∂volume :=
    integral_mono hint12 ((hint1.const_mul a).add (hint2.const_mul b)) hpt
  rw [integral_add (hint1.const_mul a) (hint2.const_mul b), integral_const_mul,
    integral_const_mul] at hle
  have hlin : ∑ i : Fin N, m i * (a * c₁ i + b * c₂ i) =
      a * (∑ i : Fin N, m i * c₁ i) + b * (∑ i : Fin N, m i * c₂ i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlin]
  linarith

private lemma continuous_dualObj {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) {N : ℕ}
    [NeZero N] (m : Fin N → ℝ) (y : Fin N → E) :
    Continuous (dualObj f m y) := by
  have hlip : LipschitzWith (1 + ∑ i : Fin N, |m i|).toNNReal (dualObj f m y) := by
    refine LipschitzWith.of_dist_le_mul fun c₁ c₂ ↦ ?_
    rw [Real.dist_eq]
    dsimp [dualObj]
    have h1 := integrable_affinePowerPotential_mul hf c₁ y
    have h2 := integrable_affinePowerPotential_mul hf c₂ y
    have hdiff_int :
        |(∫ x : E, affinePowerPotential c₁ y x * f x ∂volume) -
          (∫ x : E, affinePowerPotential c₂ y x * f x ∂volume)| ≤ ‖c₁ - c₂‖ := by
      rw [← integral_sub h1 h2]
      calc
        |∫ x : E, (affinePowerPotential c₁ y x * f x - affinePowerPotential c₂ y x * f x) ∂volume|
          ≤ ∫ x : E, |affinePowerPotential c₁ y x * f x - affinePowerPotential c₂ y x * f x|
              ∂volume := abs_integral_le_integral_abs
        _ ≤ ∫ x : E, ‖c₁ - c₂‖ * f x ∂volume := by
            refine integral_mono (h1.sub h2).abs (hf.integrable.const_mul ‖c₁ - c₂‖) fun x ↦ ?_
            rw [← sub_mul, abs_mul, abs_of_nonneg (hf.nonneg x)]
            exact mul_le_mul_of_nonneg_right
              (abs_affinePowerPotential_sub_c_le c₁ c₂ y x) (hf.nonneg x)
        _ = ‖c₁ - c₂‖ := by rw [integral_const_mul, hf.integral_eq_one, mul_one]
    have hdiff_lin : |(∑ i : Fin N, m i * c₁ i) - (∑ i : Fin N, m i * c₂ i)| ≤
        (∑ i : Fin N, |m i|) * ‖c₁ - c₂‖ := by
      rw [← Finset.sum_sub_distrib]
      calc
        |∑ i : Fin N, (m i * c₁ i - m i * c₂ i)|
          ≤ ∑ i : Fin N, |m i * c₁ i - m i * c₂ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, |m i| * ‖c₁ - c₂‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← mul_sub, abs_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (c₁ - c₂) i) (abs_nonneg _)
        _ = (∑ i : Fin N, |m i|) * ‖c₁ - c₂‖ := (Finset.sum_mul _ _ _).symm
    have hnn : 0 ≤ 1 + ∑ i : Fin N, |m i| := by
      have : 0 ≤ ∑ i : Fin N, |m i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      linarith
    rw [max_eq_left hnn, dist_eq_norm]
    have htri : |((∫ x, affinePowerPotential c₁ y x * f x ∂volume) - ∑ i, m i * c₁ i) -
        ((∫ x, affinePowerPotential c₂ y x * f x ∂volume) - ∑ i, m i * c₂ i)| ≤
        |(∫ x, affinePowerPotential c₁ y x * f x ∂volume) -
          (∫ x, affinePowerPotential c₂ y x * f x ∂volume)| +
        |(∑ i, m i * c₁ i) - (∑ i, m i * c₂ i)| := by
      have heq : ((∫ x, affinePowerPotential c₁ y x * f x ∂volume) - ∑ i, m i * c₁ i) -
          ((∫ x, affinePowerPotential c₂ y x * f x ∂volume) - ∑ i, m i * c₂ i) =
          ((∫ x, affinePowerPotential c₁ y x * f x ∂volume) -
            (∫ x, affinePowerPotential c₂ y x * f x ∂volume)) -
          ((∑ i, m i * c₁ i) - (∑ i, m i * c₂ i)) := by ring
      rw [heq]; exact abs_sub _ _
    nlinarith
  exact hlip.continuous

/-- Directional derivative of `dualObj f m y` at `c` along `q` for `y ∈ distinctSites N E`. -/
private lemma hasDerivAt_dualObj_line {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f)
    {N : ℕ} [NeZero N] (m : Fin N → ℝ) {y : Fin N → E} (hy : y ∈ distinctSites N E)
    (c q : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ ↦ dualObj f m y (c + t • q))
      (∑ i : Fin N, (cellMass f c y i - m i) * q i) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin N, m i * (c + t • q) i)
      (∑ i : Fin N, m i * q i) 0 := by
    have heq : (fun t : ℝ ↦ ∑ i : Fin N, m i * (c + t • q) i) =
        fun t : ℝ ↦ (∑ i : Fin N, m i * c i) + t * ∑ i : Fin N, m i * q i := by
      funext t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∑ i : Fin N, m i * q i)).const_add
      (∑ i : Fin N, m i * c i)
  have hint_deriv : HasDerivAt (fun t : ℝ ↦ ∫ x : E, affinePowerPotential (c + t • q) y x * f x
      ∂volume) (∑ i : Fin N, cellMass f c y i * q i) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    have hslope_eq : ∀ t : ℝ,
        t⁻¹ * ((∫ x : E, affinePowerPotential (c + t • q) y x * f x ∂volume) -
          (∫ x : E, affinePowerPotential c y x * f x ∂volume)) =
        ∫ x : E, (t⁻¹ * (affinePowerPotential (c + t • q) y x - affinePowerPotential c y x)) * f x
          ∂volume := fun t ↦ by
      rw [← integral_sub (integrable_affinePowerPotential_mul hf (c + t • q) y)
        (integrable_affinePowerPotential_mul hf c y), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      ring
    simp_rw [hslope_eq]
    let g_lim (x : E) : ℝ :=
      (∑ i : Fin N, (openAffinePowerCell c y i).indicator (fun _ ↦ q i) x) * f x
    have htarget : ∑ i : Fin N, cellMass f c y i * q i = ∫ x : E, g_lim x ∂volume := by
      have heq_sum : (fun x : E ↦ g_lim x) =
          fun x ↦ ∑ i : Fin N, (openAffinePowerCell c y i).indicator (fun x ↦ q i * f x) x := by
        funext x
        dsimp [g_lim]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hx : x ∈ openAffinePowerCell c y i
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx]
      rw [heq_sum, integral_finsetSum _ fun i _ ↦
        (hf.integrable.const_mul (q i)).indicator (isOpen_openAffinePowerCell c y i).measurableSet]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_indicator (isOpen_openAffinePowerCell c y i).measurableSet,
        integral_const_mul, mul_comm, cellMass_def]
      congr 1
      have hdiff_null : volume (affinePowerCell c y i \ openAffinePowerCell c y i) = 0 := by
        have hsub : affinePowerCell c y i \ openAffinePowerCell c y i ⊆
            (⋃ j : Fin N, openAffinePowerCell c y j)ᶜ := by
          intro x ⟨hxi, hxnot⟩ hxU
          obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxU
          by_cases hji : j = i
          · exact hxnot (hji ▸ hxj)
          · have hlt := mem_openAffinePowerCell_iff.mp hxj i (Ne.symm hji)
            have hle := mem_affinePowerCell_iff.mp hxi j
            linarith
        exact measure_mono_null hsub (volume_compl_iUnion_openAffinePowerCell_eq_zero c hy)
      have hae_eq : (openAffinePowerCell c y i : Set E) =ᵐ[volume] affinePowerCell c y i := by
        have hsub : openAffinePowerCell c y i ⊆ affinePowerCell c y i := fun x hx ↦
          mem_affinePowerCell_iff.mpr fun j ↦ by
            by_cases hji : j = i
            · subst hji; exact le_rfl
            · exact (mem_openAffinePowerCell_iff.mp hx j hji).le
        exact MeasureTheory.ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hsub], hdiff_null⟩
      exact (setIntegral_congr_set hae_eq).symm
    rw [htarget]
    refine tendsto_integral_filter_of_dominated_convergence (fun x : E ↦ ‖q‖ * f x) ?_ ?_
      (hf.integrable.const_mul ‖q‖) ?_
    · refine Eventually.of_forall fun t ↦ ?_
      have h1 := (integrable_affinePowerPotential_mul hf (c + t • q) y).aestronglyMeasurable
      have h2 := (integrable_affinePowerPotential_mul hf c y).aestronglyMeasurable
      refine ((h1.sub h2).const_mul t⁻¹).congr (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.sub_apply]
      ring
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg x), abs_mul, abs_inv]
      have hlip : |affinePowerPotential (c + t • q) y x - affinePowerPotential c y x| ≤
          |t| * ‖q‖ := by
        have h := abs_affinePowerPotential_sub_c_le (c + t • q) c y x
        simpa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] using h
      have hle : |t|⁻¹ * |affinePowerPotential (c + t • q) y x - affinePowerPotential c y x| ≤
          ‖q‖ := by
        calc |t|⁻¹ * |affinePowerPotential (c + t • q) y x - affinePowerPotential c y x|
            ≤ |t|⁻¹ * (|t| * ‖q‖) := mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (abs_nonneg t))
          _ = ‖q‖ := inv_mul_cancel_left₀ (abs_ne_zero.mpr ht) ‖q‖
      exact mul_le_mul_of_nonneg_right hle (hf.nonneg x)
    · have hae_open : ∀ᵐ x : E ∂volume, x ∈ ⋃ i : Fin N, openAffinePowerCell c y i := by
        rw [ae_iff]
        exact volume_compl_iUnion_openAffinePowerCell_eq_zero c hy
      filter_upwards [hae_open] with x hxU
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxU
      have hg_eq : g_lim x = q i * f x := by
        dsimp [g_lim]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Set.indicator_of_mem hxi]
        have hzero : ∀ j ∈ Finset.univ.erase i,
            (openAffinePowerCell c y j).indicator (fun _ : E ↦ q j) x = 0 := fun j hj ↦ by
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hnot : x ∉ openAffinePowerCell c y j :=
            Set.disjoint_left.mp (disjoint_openAffinePowerCell c y hji.symm) hxi
          exact Set.indicator_of_notMem hnot _
        rw [Finset.sum_eq_zero hzero, add_zero]
      rw [hg_eq]
      have hgap : ∀ j : Fin N, j ≠ i →
          0 < (⟪x, y i⟫ + c i) - (⟪x, y j⟫ + c j) := fun j hji ↦
        sub_pos.mpr (mem_openAffinePowerCell_iff.mp hxi j hji)
      have hev_eq : ∀ᶠ t : ℝ in 𝓝[≠] 0,
          affinePowerPotential (c + t • q) y x = ⟪x, y i⟫ + (c i + t * q i) := by
        have hall : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ j : Fin N,
            ⟪x, y j⟫ + (c + t • q) j ≤ ⟪x, y i⟫ + (c + t • q) i := by
          rw [Filter.eventually_all]
          intro j
          by_cases hji : j = i
          · subst hji; exact Eventually.of_forall fun _ ↦ le_rfl
          · have hcont : ContinuousAt (fun t : ℝ ↦
                (⟪x, y i⟫ + (c i + t * q i)) - (⟪x, y j⟫ + (c j + t * q j))) 0 :=
              ((continuous_const.add
                  (continuous_const.add (continuous_id.mul continuous_const))).sub
                (continuous_const.add (continuous_const.add
                  (continuous_id.mul continuous_const)))).continuousAt
            have hpos : 0 < (⟪x, y i⟫ + (c i + (0 : ℝ) * q i)) -
                (⟪x, y j⟫ + (c j + (0 : ℝ) * q j)) := by
              simpa using hgap j hji
            filter_upwards [(hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (Ioi_mem_nhds hpos)] with t ht
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            linarith
        filter_upwards [hall] with t ht
        rw [affinePowerPotential_def]
        refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ht j) ?_
        have hle := Finset.le_sup' (fun j : Fin N ↦ ⟪x, y j⟫ + (c + t • q) j) (Finset.mem_univ i)
        exact hle
      have h0_eq : affinePowerPotential c y x = ⟪x, y i⟫ + c i := by
        rw [affinePowerPotential_def]
        refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
          (Finset.le_sup' (fun j : Fin N ↦ ⟪x, y j⟫ + c j) (Finset.mem_univ i))
        by_cases hji : j = i
        · subst hji; exact le_rfl
        · exact (mem_openAffinePowerCell_iff.mp hxi j hji).le
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_eq, self_mem_nhdsWithin] with t ht ht_ne
      rw [ht, h0_eq]
      have hsub : ⟪x, y i⟫ + (c i + t * q i) - (⟪x, y i⟫ + c i) = t * q i := by ring
      rw [hsub, inv_mul_cancel_left₀ ht_ne]
  have hsub := hint_deriv.sub hlin
  have hsum : (∑ i : Fin N, cellMass f c y i * q i) - (∑ i : Fin N, m i * q i) =
      ∑ i : Fin N, (cellMass f c y i - m i) * q i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← hsum]
  exact hsub

/-- Linear coercivity of `dualObj f m y` on `weightedZeroMeanSubspace m`. -/
private lemma dualObj_coercive_on_weightedZeroMeanSubspace {f : E → ℝ}
    (hf : IsSubgaussianPositiveDensity f) {N : ℕ} [NeZero N] {m : Fin N → ℝ}
    (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1) (y : Fin N → E) :
    ∃ a b : ℝ, 0 < a ∧ ∀ c ∈ weightedZeroMeanSubspace m, a * ‖c‖ - b ≤ dualObj f m y c := by
  let mMin : ℝ := Finset.univ.inf' Finset.univ_nonempty m
  have hmMin_pos : 0 < mMin := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty m
    rw [show mMin = m i₀ from hi₀]; exact hm_pos i₀
  have hmMin_le : ∀ i : Fin N, mMin ≤ m i := fun i ↦ Finset.inf'_le m (Finset.mem_univ i)
  let a : ℝ := min 1 mMin
  have ha_pos : 0 < a := lt_min zero_lt_one hmMin_pos
  let My : ℝ := ∑ i : Fin N, ‖y i‖
  let I1 : ℝ := ∫ x : E, ‖x‖ * f x ∂volume
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun x ↦ mul_nonneg (norm_nonneg x) (hf.nonneg x)
  refine ⟨a, My * I1, ha_pos, fun c hc ↦ ?_⟩
  have hcm0 : ∑ i : Fin N, m i * c i = 0 := mem_weightedZeroMeanSubspace_iff.mp hc
  -- Lower bound `dualObj f m y c ≥ c k - My * I1` for every `k : Fin N`:
  have hlb_k : ∀ k : Fin N, c k - My * I1 ≤ dualObj f m y c := fun k ↦ by
    dsimp [dualObj]
    rw [hcm0, sub_zero]
    have hpt : ∀ x : E,
        c k * f x - My * (‖x‖ * f x) ≤ affinePowerPotential c y x * f x := fun x ↦ by
      have h1 : ⟪x, y k⟫ + c k ≤ affinePowerPotential c y x := by
        rw [affinePowerPotential_def]
        exact Finset.le_sup' (fun j : Fin N ↦ ⟪x, y j⟫ + c j) (Finset.mem_univ k)
      have h2 : -‖x‖ * ‖y k‖ ≤ ⟪x, y k⟫ := by
        have := abs_real_inner_le_norm x (y k)
        linarith [(abs_le.mp this).1]
      have h3 : ‖y k‖ ≤ My := Finset.single_le_sum (fun j _ ↦ norm_nonneg (y j)) (Finset.mem_univ k)
      have h4 : c k - My * ‖x‖ ≤ affinePowerPotential c y x := by nlinarith [norm_nonneg x]
      have h5 := mul_le_mul_of_nonneg_right h4 (hf.nonneg x)
      linarith
    have hint_lb : Integrable (fun x : E ↦ c k * f x - My * (‖x‖ * f x)) volume :=
      (hf.integrable.const_mul (c k)).sub
        (((hf.integrable_norm_pow_mul 1).congr (Eventually.of_forall fun x ↦ by simp)).const_mul My)
    have hint_le := integral_mono hint_lb (integrable_affinePowerPotential_mul hf c y) hpt
    rw [integral_sub (hf.integrable.const_mul (c k))
      (((hf.integrable_norm_pow_mul 1).congr (Eventually.of_forall fun x ↦ by simp)).const_mul My),
      integral_const_mul, hf.integral_eq_one, mul_one, integral_const_mul] at hint_le
    exact hint_le
  -- Bound `a * ‖c‖ ≤ max_k (c k)`:
  let cMax : ℝ := Finset.univ.sup' Finset.univ_nonempty c
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty c
  have hcMax_lb : cMax - My * I1 ≤ dualObj f m y c := by
    rw [show cMax = c k₀ from hk₀]; exact hlb_k k₀
  have hcMax_nn : 0 ≤ cMax := by
    have hsum_le : ∑ i : Fin N, m i * c i ≤ ∑ i : Fin N, m i * cMax :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' c (Finset.mem_univ i)) (hm_pos i).le
    rw [hcm0, ← Finset.sum_mul, hm_sum, one_mul] at hsum_le
    exact hsum_le
  have hnorm_le : a * ‖c‖ ≤ cMax := by
    have hall_i : ∀ i : Fin N, a * |c i| ≤ cMax := fun i ↦ by
      by_cases hci : 0 ≤ c i
      · rw [abs_of_nonneg hci]
        calc a * c i ≤ 1 * c i := mul_le_mul_of_nonneg_right (min_le_left _ _) hci
          _ = c i := one_mul _
          _ ≤ cMax := Finset.le_sup' c (Finset.mem_univ i)
      · push Not at hci
        rw [abs_of_neg hci]
        have hpos_sum : m i * (-c i) ≤ cMax := by
          have h1 : m i * (-c i) = ∑ j ∈ Finset.univ.erase i, m j * c j := by
            have := Finset.add_sum_erase Finset.univ (fun j ↦ m j * c j) (Finset.mem_univ i)
            linarith
          have h2 : ∑ j ∈ Finset.univ.erase i, m j * c j ≤
              ∑ j ∈ Finset.univ.erase i, m j * cMax :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (Finset.le_sup' c (Finset.mem_univ j)) (hm_pos j).le
          have h3 : ∑ j ∈ Finset.univ.erase i, m j * cMax ≤ ∑ j : Fin N, m j * cMax := by
            rw [← Finset.add_sum_erase Finset.univ (fun j ↦ m j * cMax) (Finset.mem_univ i)]
            linarith [mul_nonneg (hm_pos i).le hcMax_nn]
          have htot : ∑ j : Fin N, m j * cMax = cMax := by
            rw [← Finset.sum_mul, hm_sum, one_mul]
          linarith
        calc a * (-c i) ≤ mMin * (-c i) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
          _ ≤ m i * (-c i) := mul_le_mul_of_nonneg_right (hmMin_le i) (by linarith)
          _ ≤ cMax := hpos_sum
    have hpi : ‖c‖ ≤ cMax / a := by
      rw [pi_norm_le_iff_of_nonneg (div_nonneg hcMax_nn ha_pos.le)]
      intro i
      rw [Real.norm_eq_abs, le_div_iff₀ ha_pos, mul_comm]
      exact hall_i i
    rwa [le_div_iff₀ ha_pos, mul_comm] at hpi
  linarith

/-- Existence of `c ∈ weightedZeroMeanSubspace m` achieving prescribed masses `m`
on `y ∈ distinctSites N E`. -/
private lemma exists_prescribedMassIntercepts {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f)
    {N : ℕ} [NeZero N] {m : Fin N → ℝ} (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1)
    {y : Fin N → E} (hy : y ∈ distinctSites N E) :
    ∃ c ∈ weightedZeroMeanSubspace m, ∀ i : Fin N, cellMass f c y i = m i := by
  obtain ⟨a, b, ha_pos, hcoerc⟩ :=
    dualObj_coercive_on_weightedZeroMeanSubspace hf hm_pos hm_sum y
  let R : ℝ := max 1 ((dualObj f m y 0 + b + 1) / a)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K : Set (Fin N → ℝ) :=
    (weightedZeroMeanSubspace m : Set (Fin N → ℝ)) ∩ Metric.closedBall 0 R
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : Fin N → ℝ) R).inter_left
      (Submodule.isClosed_of_finiteDimensional (weightedZeroMeanSubspace m))
  have h0_mem : (0 : Fin N → ℝ) ∈ K :=
    ⟨(weightedZeroMeanSubspace m).zero_mem, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨c₀, hc₀_K, hc₀_min⟩ :=
    hK_compact.exists_isMinOn ⟨0, h0_mem⟩ (continuous_dualObj hf m y).continuousOn
  have hc₀_H : c₀ ∈ weightedZeroMeanSubspace m := hc₀_K.1
  have hc₀_global : ∀ c ∈ weightedZeroMeanSubspace m, dualObj f m y c₀ ≤ dualObj f m y c := by
    intro c hc
    by_cases hball : c ∈ Metric.closedBall (0 : Fin N → ℝ) R
    · exact hc₀_min ⟨hc, hball⟩
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hball
      have hgt : dualObj f m y 0 < dualObj f m y c := by
        have h1 : (dualObj f m y 0 + b + 1) / a ≤ R := le_max_right _ _
        have h2 : dualObj f m y 0 + b + 1 < a * ‖c‖ := by
          have := lt_of_le_of_lt h1 hball
          rwa [div_lt_iff₀ ha_pos, mul_comm] at this
        linarith [hcoerc c hc]
      exact le_trans (hc₀_min h0_mem) hgt.le
  -- First-order optimality along every `q ∈ weightedZeroMeanSubspace m`:
  have hgrad_orth : ∀ q ∈ weightedZeroMeanSubspace m,
      ∑ i : Fin N, (cellMass f c₀ y i - m i) * q i = 0 := fun q hq ↦ by
    have hloc : IsLocalMin (fun t : ℝ ↦ dualObj f m y (c₀ + t • q)) 0 := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      simp only [zero_smul, add_zero]
      exact hc₀_global (c₀ + t • q) ((weightedZeroMeanSubspace m).add_mem hc₀_H
        ((weightedZeroMeanSubspace m).smul_mem t hq))
    exact hloc.hasDerivAt_eq_zero (hasDerivAt_dualObj_line hf m hy c₀ q)
  -- Since `∑ i, (cellMass f c₀ y i - m i) = 0`, orthogonality to `weightedZeroMeanSubspace m`
  -- forces `cellMass f c₀ y i = m i` for all `i`:
  refine ⟨c₀, hc₀_H, fun i ↦ ?_⟩
  let g : Fin N → ℝ := fun j ↦ cellMass f c₀ y j - m j
  have hg_sum : ∑ j : Fin N, g j = 0 := by
    dsimp [g]; rw [Finset.sum_sub_distrib, sum_cellMass_eq_one hf c₀ hy, hm_sum, sub_self]
  let q_test : Fin N → ℝ := fun j ↦ g j / m j - (∑ k : Fin N, g k)
  have hq_mem : q_test ∈ weightedZeroMeanSubspace m := by
    rw [mem_weightedZeroMeanSubspace_iff]
    have hsum : ∑ j : Fin N, m j * q_test j =
        (∑ j : Fin N, g j) - (∑ j : Fin N, m j) * (∑ k : Fin N, g k) := by
      dsimp [q_test]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ mul_div_cancel₀ (g j) (hm_pos j).ne'
    rw [hsum, hm_sum, one_mul, sub_self]
  have hsq_sum : ∑ j : Fin N, g j ^ 2 / m j = 0 := by
    have h0 := hgrad_orth q_test hq_mem
    have heq : ∑ j : Fin N, (cellMass f c₀ y j - m j) * q_test j =
        ∑ j : Fin N, g j ^ 2 / m j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [q_test, g]
      rw [show ∑ k : Fin N, (cellMass f c₀ y k - m k) = 0 from hg_sum, sub_zero]
      ring
    linarith
  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    div_nonneg (sq_nonneg (g j)) (hm_pos j).le).mp hsq_sum i (Finset.mem_univ i)
  have hgi0 : g i = 0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hj0).resolve_right (hm_pos i).ne')
  exact sub_eq_zero.mp hgi0

/-! ### Implicit Function Theorem & Global Uniqueness -/

/-- The restricted mass-balance map
`Φ : (Fin N → E) × weightedZeroMeanSubspace m → zeroSumSubspace N`, defined by
`Φ (y, c)_i = cellMass f c.1 y i - m i` (projected onto `zeroSumSubspace N` via subtracting
`(∑ k, (cellMass f c.1 y k - m k)) / N` so the codomain is well-defined everywhere and agrees
identically with `cellMass f c.1 y i - m i` whenever `y ∈ distinctSites N E`). -/
private noncomputable def massBalanceMap (f : E → ℝ) {N : ℕ} [NeZero N] (m : Fin N → ℝ) :
    (Fin N → E) × weightedZeroMeanSubspace m → zeroSumSubspace N := fun p ↦
  ⟨fun i ↦ (cellMass f p.2.1 p.1 i - m i) -
      (∑ k : Fin N, (cellMass f p.2.1 p.1 k - m k)) / (N : ℝ), by
    rw [mem_zeroSumSubspace_iff]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [mul_div_cancel₀ _ hN, sub_self]⟩

private lemma massBalanceMap_val_of_distinctSites {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f)
    {N : ℕ} [NeZero N] {m : Fin N → ℝ} (hm_sum : ∑ i, m i = 1)
    {y : Fin N → E} (hy : y ∈ distinctSites N E) (c : weightedZeroMeanSubspace m) (i : Fin N) :
    ((massBalanceMap f m (y, c) : Fin N → ℝ) i) = cellMass f c.1 y i - m i := by
  change (cellMass f c.1 y i - m i) -
      (∑ k : Fin N, (cellMass f c.1 y k - m k)) / (N : ℝ) = cellMass f c.1 y i - m i
  rw [Finset.sum_sub_distrib, sum_cellMass_eq_one hf c.1 hy, hm_sum, sub_self, zero_div, sub_zero]

private lemma massBalanceMap_eq_zero_iff {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f)
    {N : ℕ} [NeZero N] {m : Fin N → ℝ} (hm_sum : ∑ i, m i = 1)
    {y : Fin N → E} (hy : y ∈ distinctSites N E) (c : weightedZeroMeanSubspace m) :
    massBalanceMap f m (y, c) = 0 ↔ ∀ i : Fin N, cellMass f c.1 y i = m i := by
  constructor
  · intro h i
    have hval := congrFun (congrArg Subtype.val h) i
    rw [massBalanceMap_val_of_distinctSites hf hm_sum hy c i] at hval
    exact sub_eq_zero.mp hval
  · intro h
    ext i
    rw [massBalanceMap_val_of_distinctSites hf hm_sum hy c i, h i, sub_self]
    rfl

/-- Smoothness (`C^1`) and partial-derivative invertibility of `massBalanceMap f m` at any
solution `(y₀, c₀)` with `y₀ ∈ distinctSites N E` and `∀ i, cellMass f c₀.1 y₀ i = m i`. -/
private lemma massBalanceMap_contDiffAt_and_isInvertible {f : E → ℝ}
    (hf : IsSubgaussianPositiveDensity f) {N : ℕ} [NeZero N] {m : Fin N → ℝ}
    (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1)
    {y₀ : Fin N → E} (hy₀ : y₀ ∈ distinctSites N E) {c₀ : weightedZeroMeanSubspace m}
    (hsol : ∀ i : Fin N, cellMass f c₀.1 y₀ i = m i) :
    ContDiffAt ℝ 1 (massBalanceMap f m) (y₀, c₀) ∧
      (fderiv ℝ (massBalanceMap f m) (y₀, c₀) ∘L
        ContinuousLinearMap.inr ℝ (Fin N → E) (weightedZeroMeanSubspace m)).IsInvertible := by
  have hcy₀ : (c₀.1, y₀) ∈ posMassConfigs f N :=
    mem_posMassConfigs_iff.mpr ⟨hy₀, fun i ↦ hsol i ▸ hm_pos i⟩
  -- Continuous linear projection `P : (Fin N → ℝ) →L[ℝ] zeroSumSubspace N`:
  let P_lin : (Fin N → ℝ) →ₗ[ℝ] zeroSumSubspace N :=
    { toFun := fun z ↦ ⟨fun i ↦ z i - (∑ k : Fin N, z k) / (N : ℝ), by
        rw [mem_zeroSumSubspace_iff]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        rw [mul_div_cancel₀ _ hN, sub_self]⟩
      map_add' := fun z₁ z₂ ↦ by
        ext i; simp only [Submodule.coe_add, Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := fun r z ↦ by
        ext i
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← Finset.mul_sum]
        ring }
  let P : (Fin N → ℝ) →L[ℝ] zeroSumSubspace N := P_lin.toContinuousLinearMap
  -- Ambient map `ψ : (Fin N → E) × weightedZeroMeanSubspace m → (Fin N → ℝ)`:
  let ψ : (Fin N → E) × weightedZeroMeanSubspace m → (Fin N → ℝ) :=
    fun p i ↦ cellMass f p.2.1 p.1 i - m i
  have hΦ_eq : massBalanceMap f m = P ∘ ψ := by
    funext p; ext i; rfl
  -- `ψ` is `C^1` at `(y₀, c₀)`:
  let swapSub : (Fin N → E) × weightedZeroMeanSubspace m →L[ℝ] (Fin N → ℝ) × (Fin N → E) :=
    ((weightedZeroMeanSubspace m).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)).prod
      (ContinuousLinearMap.fst ℝ _ _)
  have hψ_cd : ContDiffAt ℝ 1 ψ (y₀, c₀) := by
    rw [contDiffAt_pi]
    intro i
    have hM_cd : ContDiffAt ℝ 1
        (fun p : (Fin N → ℝ) × (Fin N → E) ↦ cellMass f p.1 p.2 i) (c₀.1, y₀) :=
      (contDiffOn_cellMass hf N i).contDiffAt ((isOpen_posMassConfigs hf N).mem_nhds hcy₀)
    exact (hM_cd.comp (y₀, c₀) swapSub.contDiff.contDiffAt).sub contDiffAt_const
  have hcd : ContDiffAt ℝ 1 (massBalanceMap f m) (y₀, c₀) := by
    rw [hΦ_eq]
    exact P.contDiff.contDiffAt.comp (y₀, c₀) hψ_cd
  refine ⟨hcd, ?_⟩
  -- Compute the Fréchet derivative of `massBalanceMap f m` along `(0, q)`:
  have hψ_fderiv : HasFDerivAt ψ
      (ContinuousLinearMap.pi fun i ↦
        (cellMassDerivCLM f c₀.1 y₀ i).comp swapSub) (y₀, c₀) := by
    rw [hasFDerivAt_pi]
    intro i
    have hM_fd := (hasFDerivAt_cellMass hf hcy₀ i).comp (y₀, c₀) swapSub.hasFDerivAt
    exact hM_fd.sub_const (m i)
  have hΦ_fderiv : HasFDerivAt (massBalanceMap f m)
      (P.comp (ContinuousLinearMap.pi fun i ↦
        (cellMassDerivCLM f c₀.1 y₀ i).comp swapSub)) (y₀, c₀) := by
    rw [hΦ_eq]
    exact P.hasFDerivAt.comp (y₀, c₀) hψ_fderiv
  -- Let `L` be the partial derivative `q ↦ fderiv Φ (y₀, c₀) (0, q)`:
  let L : weightedZeroMeanSubspace m →L[ℝ] zeroSumSubspace N :=
    fderiv ℝ (massBalanceMap f m) (y₀, c₀) ∘L
      ContinuousLinearMap.inr ℝ (Fin N → E) (weightedZeroMeanSubspace m)
  have hL_apply : ∀ q : weightedZeroMeanSubspace m, ∀ i : Fin N,
      ((L q : Fin N → ℝ) i) = cellMassInterceptJacobian f c₀.1 y₀ q.1 i := by
    intro q i
    dsimp [L]
    rw [hΦ_fderiv.fderiv, ContinuousLinearMap.comp_apply]
    have hpi_val : (ContinuousLinearMap.pi fun k ↦
        (cellMassDerivCLM f c₀.1 y₀ k).comp swapSub) (0, q) =
        cellMassInterceptJacobian f c₀.1 y₀ q.1 := by
      ext k
      rw [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        cellMassInterceptJacobian_apply hf c₀.1 hy₀]
      change cellMassDerivCLM f c₀.1 y₀ k (q.1, (0 : Fin N → E)) = _
      rw [cellMassDerivCLM_apply hf c₀.1 hy₀]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.zero_apply, sub_zero, inner_zero_right]
      rw [mul_comm, ← integral_const_mul]
      refine setIntegral_congr_fun
        ((isClosed_affinePowerCell c₀.1 y₀ k).inter
          (isClosed_affinePowerCell c₀.1 y₀ j)).measurableSet fun x _ ↦ ?_
      ring
    rw [hpi_val]
    have hsum0 : ∑ k : Fin N, cellMassInterceptJacobian f c₀.1 y₀ q.1 k = 0 :=
      sum_cellMassInterceptJacobian_eq_zero hf c₀.1 hy₀ q.1
    change cellMassInterceptJacobian f c₀.1 y₀ q.1 i -
      (∑ k : Fin N, cellMassInterceptJacobian f c₀.1 y₀ q.1 k) / (N : ℝ) =
      cellMassInterceptJacobian f c₀.1 y₀ q.1 i
    rw [hsum0, zero_div, sub_zero]
  -- Show `L` is injective using `ker_cellMassInterceptJacobian`:
  have hL_inj : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    have hGq : cellMassInterceptJacobian f c₀.1 y₀ q.1 = 0 := by
      ext i
      rw [← hL_apply q i]
      have hLq0 : L q = 0 := hq
      rw [hLq0]; rfl
    have hmem_ker : q.1 ∈ LinearMap.ker (cellMassInterceptJacobian f c₀.1 y₀) := hGq
    rw [ker_cellMassInterceptJacobian hf hcy₀, Submodule.mem_span_singleton] at hmem_ker
    obtain ⟨r, hr⟩ := hmem_ker
    have hsum_q : ∑ i : Fin N, m i * q.1 i = 0 := mem_weightedZeroMeanSubspace_iff.mp q.2
    have hr0 : r = 0 := by
      have h1 : ∑ i : Fin N, m i * q.1 i = r := by
        rw [← hr]
        simp only [Pi.smul_apply, smul_eq_mul, mul_one, ← Finset.sum_mul, hm_sum, one_mul]
      linarith
    ext i
    rw [← hr, hr0, zero_smul]; rfl
  -- Equal finite dimensions (`N - 1`) imply `L` is bijective, hence a `ContinuousLinearEquiv`:
  have hfin_dom : Module.finrank ℝ (weightedZeroMeanSubspace m) = N - 1 := by
    let φ : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
      ∑ i : Fin N, m i • LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i
    have hker : weightedZeroMeanSubspace m = LinearMap.ker φ := by
      ext c
      simp [φ, mem_weightedZeroMeanSubspace_iff, LinearMap.mem_ker, LinearMap.sum_apply]
    have hsurj : Function.Surjective φ := by
      intro r
      refine ⟨Pi.single (0 : Fin N) (r / m 0), ?_⟩
      simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (0 : Fin N) (fun j _ hj0 ↦ by simp [Pi.single_eq_of_ne hj0])
        (fun h ↦ absurd (Finset.mem_univ 0) h)]
      simp [mul_div_cancel₀ r (hm_pos 0).ne']
    have hrk := φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, ← hker] at hrk
    have htot : Module.finrank ℝ (Fin N → ℝ) = N := by simp
    omega
  have hfin_cod : Module.finrank ℝ (zeroSumSubspace N) = N - 1 := by
    let φ : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
      ∑ i : Fin N, LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i
    have hker : zeroSumSubspace N = LinearMap.ker φ := by
      ext z
      simp [φ, mem_zeroSumSubspace_iff, LinearMap.mem_ker, LinearMap.sum_apply]
    have hsurj : Function.Surjective φ := by
      intro r
      refine ⟨Pi.single (0 : Fin N) r, ?_⟩
      simp [φ]
    have hrk := φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, ← hker] at hrk
    have htot : Module.finrank ℝ (Fin N → ℝ) = N := by simp
    omega
  have hL_bij : Function.Bijective L.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin_dom.trans hfin_cod.symm)).mp
      hL_inj |> fun hsurj ↦ ⟨hL_inj, hsurj⟩
  let e : weightedZeroMeanSubspace m ≃L[ℝ] zeroSumSubspace N :=
    (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  ext q i
  rfl

/-- Global existence and uniqueness of weighted-zero-mean Laguerre intercepts achieving any
strictly positive probability vector `m` at any pairwise-distinct site configuration `y`. -/
theorem existsUnique_prescribedMassIntercepts {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f)
    {N : ℕ} [NeZero N] {m : Fin N → ℝ} (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1)
    {y : Fin N → E} (hy : y ∈ distinctSites N E) :
    ∃! c : Fin N → ℝ, c ∈ weightedZeroMeanSubspace m ∧ ∀ i : Fin N, cellMass f c y i = m i := by
  obtain ⟨c₀, hc₀_H, hc₀_sol⟩ := exists_prescribedMassIntercepts hf hm_pos hm_sum hy
  refine ⟨c₀, ⟨hc₀_H, hc₀_sol⟩, fun c₁ ⟨hc₁_H, hc₁_sol⟩ ↦ ?_⟩
  -- Both `c₀` and `c₁` are global minimizers of the convex functional `dualObj f m y`:
  have hisMin : ∀ c : Fin N → ℝ, (∀ i : Fin N, cellMass f c y i = m i) →
      ∀ c' : Fin N → ℝ, dualObj f m y c ≤ dualObj f m y c' := by
    intro c hc c'
    let φ : ℝ → ℝ := fun t ↦ dualObj f m y (c + t • (c' - c))
    have hφ_conv : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
      dsimp [φ]
      have heq : c + (a * s + b * t) • (c' - c) =
          a • (c + s • (c' - c)) + b • (c + t • (c' - c)) := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination (c i) * hab.symm
      rw [heq]
      exact (convexOn_dualObj hf m y).2 trivial trivial ha hb hab
    have hφ_deriv : HasDerivAt φ 0 0 := by
      have h := hasDerivAt_dualObj_line hf m hy c (c' - c)
      have h0 : ∑ i : Fin N, (cellMass f c y i - m i) * (c' - c) i = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hc i, sub_self, zero_mul]
      rw [h0] at h
      exact h
    -- By convexity of `φ`, `φ(t) - φ(0) ≥ 0` for all `t > 0` via slope monotonicity as `t → 0⁺`:
    have hslope_mono : ∀ t : ℝ, 0 < t → t ≤ 1 → (φ t - φ 0) / t ≤ φ 1 - φ 0 := fun t ht0 ht1 ↦ by
      have h1t : 0 ≤ 1 - t := by linarith
      have hconv := hφ_conv.2 (x := (0 : ℝ)) trivial (y := (1 : ℝ)) trivial
        h1t ht0.le (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hconv
      rw [div_le_iff₀ ht0]
      linarith
    have hlim : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] 0) (𝓝 0) := by
      have h := hasDerivAt_iff_tendsto_slope_zero.mp hφ_deriv
      have h' := h.mono_left (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Set.Ioi 0) ↦ ht.ne')
      refine h'.congr' (Eventually.of_forall fun t ↦ ?_)
      simp [zero_add, smul_eq_mul, div_eq_inv_mul]
    have hle_0 : (0 : ℝ) ≤ φ 1 - φ 0 := by
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht0 ht1
      exact hslope_mono t ht0 (le_of_lt ht1)
    have hφ0 : φ 0 = dualObj f m y c := by simp [φ]
    have hφ1 : φ 1 = dualObj f m y c' := by simp [φ]
    linarith
  -- Every convex combination `c_t = (1 - t) • c₀ + t • c₁` is also a minimizer, hence solves
  -- `massBalanceMap f m (y, c_t) = 0`:
  have hseg_sol : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ i : Fin N, cellMass f ((1 - t) • c₀ + t • c₁) y i = m i := fun t ht ↦ by
    let ct : Fin N → ℝ := (1 - t) • c₀ + t • c₁
    have hct_min : ∀ c' : Fin N → ℝ, dualObj f m y ct ≤ dualObj f m y c' := fun c' ↦ by
      have hle_c0 : dualObj f m y ct ≤ dualObj f m y c₀ := by
        have h1t : 0 ≤ 1 - t := by linarith [ht.2]
        have hsum1 : (1 - t) + t = 1 := by ring
        have hconv := (convexOn_dualObj hf m y).2 (x := c₀) trivial (y := c₁) trivial
          h1t ht.1 hsum1
        have h01 : dualObj f m y c₁ ≤ dualObj f m y c₀ := hisMin c₁ hc₁_sol c₀
        rw [smul_eq_mul, smul_eq_mul] at hconv
        nlinarith [ht.1, ht.2]
      exact hle_c0.trans (hisMin c₀ hc₀_sol c')
    have hgrad0 : ∀ q : Fin N → ℝ, ∑ i : Fin N, (cellMass f ct y i - m i) * q i = 0 := fun q ↦ by
      have hloc : IsLocalMin (fun s : ℝ ↦ dualObj f m y (ct + s • q)) 0 := by
        refine Filter.Eventually.of_forall fun s ↦ ?_
        simp only [zero_smul, add_zero]
        exact hct_min (ct + s • q)
      exact hloc.hasDerivAt_eq_zero (hasDerivAt_dualObj_line hf m hy ct q)
    intro i
    have hi := hgrad0 (Pi.single i 1)
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same, mul_one] at hi
    exact sub_eq_zero.mp hi
  -- Apply local uniqueness from `ContDiffAt.eventually_apply_eq_iff_implicitFunction` at `(y, c₀)`:
  let c₀Sub : weightedZeroMeanSubspace m := ⟨c₀, hc₀_H⟩
  have hc₀Sub_sol : ∀ i : Fin N, cellMass f c₀Sub.1 y i = m i := hc₀_sol
  obtain ⟨hcd, hinv⟩ := massBalanceMap_contDiffAt_and_isInvertible hf hm_pos hm_sum hy hc₀Sub_sol
  have hev := hcd.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv
  have hΦ0 : massBalanceMap f m (y, c₀Sub) = 0 :=
    (massBalanceMap_eq_zero_iff hf hm_sum hy c₀Sub).mpr hc₀Sub_sol
  let path : ℝ → (Fin N → E) × weightedZeroMeanSubspace m := fun t ↦
    (y, ⟨(1 - t) • c₀ + t • c₁,
      (weightedZeroMeanSubspace m).add_mem
        ((weightedZeroMeanSubspace m).smul_mem (1 - t) hc₀_H)
        ((weightedZeroMeanSubspace m).smul_mem t hc₁_H)⟩)
  have hpath_cont : Continuous path := by
    refine continuous_const.prodMk (Continuous.subtype_mk ?_ _)
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hpath0 : path 0 = (y, c₀Sub) := by
    ext i
    · rfl
    · simp [path, c₀Sub]
  have hpath_tend : Tendsto path (𝓝[>] 0) (𝓝 (y, c₀Sub)) := by
    rw [← hpath0]
    exact hpath_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev_t : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t ∈ Ioc (0 : ℝ) 1 ∧
      (massBalanceMap f m (path t) = massBalanceMap f m (y, c₀Sub) ↔
        hcd.implicitFunction (by norm_num) hinv (path t).1 = (path t).2) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      hpath_tend.eventually hev] with t ht0 ht1 hiff
    exact ⟨⟨ht0, ht1.le⟩, hiff⟩
  obtain ⟨t, ht_Ioc, ht_iff⟩ := hev_t.exists
  have hΦt : massBalanceMap f m (path t) = massBalanceMap f m (y, c₀Sub) := by
    rw [hΦ0]
    exact (massBalanceMap_eq_zero_iff hf hm_sum hy (path t).2).mpr
      (hseg_sol t ⟨ht_Ioc.1.le, ht_Ioc.2⟩)
  have heq_sub : hcd.implicitFunction (by norm_num) hinv y = (path t).2 := ht_iff.mp hΦt
  have hself : hcd.implicitFunction (by norm_num) hinv y = c₀Sub :=
    hcd.implicitFunction_apply_self (by norm_num) hinv
  have hct_eq_c0 : (path t).2 = c₀Sub := heq_sub.symm.trans hself
  ext i
  have hi : (1 - t) * c₀ i + t * c₁ i = c₀ i := congrFun (congrArg Subtype.val hct_eq_c0) i
  have ht_ne : t ≠ 0 := ht_Ioc.1.ne'
  have hmul0 : t * (c₁ i - c₀ i) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left ht_ne)

/-! ### The Prescribed-Mass Intercept Map and its $C^1$ Regularity -/

/-- The canonical weighted-zero-mean intercept vector $c(y) \in \mathcal{H}_m$ satisfying
$M_i(c(y), y) = m_i$ for all $i \in \mathrm{Fin}\, N$, for any positive continuous sub-Gaussian
density $f$, strictly positive probability vector $m$, and distinct site configuration
$y \in \mathcal{Y}_N$. Returns `0` outside the valid domain. -/
noncomputable def prescribedMassIntercepts (f : E → ℝ) {N : ℕ} [NeZero N] (m : Fin N → ℝ)
    (y : Fin N → E) : Fin N → ℝ :=
  by
    classical
    exact if h : IsSubgaussianPositiveDensity f ∧ (∀ i, 0 < m i) ∧ (∑ i, m i = 1) ∧
        y ∈ distinctSites N E then
      (existsUnique_prescribedMassIntercepts h.1 h.2.1 h.2.2.1 h.2.2.2).choose
    else 0

/-- Definitional unfolding of `MeasureTheory.prescribedMassIntercepts`. -/
theorem prescribedMassIntercepts_def (f : E → ℝ) {N : ℕ} [NeZero N] (m : Fin N → ℝ)
    (y : Fin N → E) :
    prescribedMassIntercepts f m y = by
      classical
      exact if h : IsSubgaussianPositiveDensity f ∧ (∀ i, 0 < m i) ∧ (∑ i, m i = 1) ∧
          y ∈ distinctSites N E then
        (existsUnique_prescribedMassIntercepts h.1 h.2.1 h.2.2.1 h.2.2.2).choose
      else 0 := by
  rfl

/-- `prescribedMassIntercepts f m y` lies in `weightedZeroMeanSubspace m`. -/
theorem prescribedMassIntercepts_mem_weightedZeroMeanSubspace {f : E → ℝ}
    (hf : IsSubgaussianPositiveDensity f) {N : ℕ} [NeZero N] {m : Fin N → ℝ}
    (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1)
    {y : Fin N → E} (hy : y ∈ distinctSites N E) :
    prescribedMassIntercepts f m y ∈ weightedZeroMeanSubspace m := by
  have h : IsSubgaussianPositiveDensity f ∧ (∀ i, 0 < m i) ∧ (∑ i, m i = 1) ∧
      y ∈ distinctSites N E := ⟨hf, hm_pos, hm_sum, hy⟩
  unfold prescribedMassIntercepts
  rw [dite_eq_left h]
  exact (existsUnique_prescribedMassIntercepts hf hm_pos hm_sum hy).choose_spec.1.1

/-- `prescribedMassIntercepts f m y` achieves the prescribed cell masses `m`. -/
theorem cellMass_prescribedMassIntercepts {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f)
    {N : ℕ} [NeZero N] {m : Fin N → ℝ} (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1)
    {y : Fin N → E} (hy : y ∈ distinctSites N E) (i : Fin N) :
    cellMass f (prescribedMassIntercepts f m y) y i = m i := by
  have h : IsSubgaussianPositiveDensity f ∧ (∀ i, 0 < m i) ∧ (∑ i, m i = 1) ∧
      y ∈ distinctSites N E := ⟨hf, hm_pos, hm_sum, hy⟩
  unfold prescribedMassIntercepts
  rw [dite_eq_left h]
  exact (existsUnique_prescribedMassIntercepts hf hm_pos hm_sum hy).choose_spec.1.2 i

/-- Uniqueness characterization of `prescribedMassIntercepts f m y`. -/
theorem eq_prescribedMassIntercepts {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f)
    {N : ℕ} [NeZero N] {m : Fin N → ℝ} (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1)
    {y : Fin N → E} (hy : y ∈ distinctSites N E) {c : Fin N → ℝ}
    (hc_H : c ∈ weightedZeroMeanSubspace m) (hc_mass : ∀ i : Fin N, cellMass f c y i = m i) :
    c = prescribedMassIntercepts f m y := by
  have h : IsSubgaussianPositiveDensity f ∧ (∀ i, 0 < m i) ∧ (∑ i, m i = 1) ∧
      y ∈ distinctSites N E := ⟨hf, hm_pos, hm_sum, hy⟩
  unfold prescribedMassIntercepts
  rw [dite_eq_left h]
  exact (existsUnique_prescribedMassIntercepts hf hm_pos hm_sum hy).choose_spec.2 c ⟨hc_H, hc_mass⟩

/-- The configuration `(prescribedMassIntercepts f m y, y)` lies in `posMassConfigs f N`. -/
theorem prescribedMassIntercepts_pair_mem_posMassConfigs {f : E → ℝ}
    (hf : IsSubgaussianPositiveDensity f) {N : ℕ} [NeZero N] {m : Fin N → ℝ}
    (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1)
    {y : Fin N → E} (hy : y ∈ distinctSites N E) :
    (prescribedMassIntercepts f m y, y) ∈ posMassConfigs f N :=
  mem_posMassConfigs_iff.mpr ⟨hy, fun i ↦
    (cellMass_prescribedMassIntercepts hf hm_pos hm_sum hy i).symm ▸ hm_pos i⟩

/-- Continuous differentiability (`C^1`) of the prescribed-mass intercept map
`y ↦ prescribedMassIntercepts f m y` on `distinctSites N E`. -/
theorem contDiffOn_prescribedMassIntercepts {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f)
    {N : ℕ} [NeZero N] {m : Fin N → ℝ} (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1) :
    ContDiffOn ℝ 1 (prescribedMassIntercepts f m) (distinctSites N E) := by
  rw [(isOpen_distinctSites N E).contDiffOn_iff]
  intro y₀ hy₀
  let c₀Sub : weightedZeroMeanSubspace m :=
    ⟨prescribedMassIntercepts f m y₀,
      prescribedMassIntercepts_mem_weightedZeroMeanSubspace hf hm_pos hm_sum hy₀⟩
  have hsol : ∀ i : Fin N, cellMass f c₀Sub.1 y₀ i = m i :=
    cellMass_prescribedMassIntercepts hf hm_pos hm_sum hy₀
  obtain ⟨hcd, hinv⟩ := massBalanceMap_contDiffAt_and_isInvertible hf hm_pos hm_sum hy₀ hsol
  let g : (Fin N → E) → weightedZeroMeanSubspace m := hcd.implicitFunction (by norm_num) hinv
  have hg_cd : ContDiffAt ℝ 1 (fun y ↦ (g y : Fin N → ℝ)) y₀ :=
    (weightedZeroMeanSubspace m).subtypeL.contDiff.contDiffAt.comp y₀
      (hcd.contDiffAt_implicitFunction (by norm_num) hinv)
  have hΦ0 : massBalanceMap f m (y₀, c₀Sub) = 0 :=
    (massBalanceMap_eq_zero_iff hf hm_sum hy₀ c₀Sub).mpr hsol
  have hev_eq : prescribedMassIntercepts f m =ᶠ[𝓝 y₀] (fun y ↦ (g y : Fin N → ℝ)) := by
    filter_upwards [(isOpen_distinctSites N E).mem_nhds hy₀,
      hcd.eventually_apply_implicitFunction (by norm_num) hinv] with y hy hΦg
    rw [hΦ0] at hΦg
    have hg_mass := (massBalanceMap_eq_zero_iff hf hm_sum hy (g y)).mp hΦg
    exact (eq_prescribedMassIntercepts hf hm_pos hm_sum hy (g y).2 hg_mass).symm
  exact hg_cd.congr_of_eventuallyEq hev_eq

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-! ### Non-Vacuity Witnesses and Sharpness Counterexample -/

/-- The standard 1D Gaussian density $f(x) = (2\pi)^{-1/2} \exp(-x^2/2)$ on $\mathbb{R}$. -/
noncomputable def stdGaussianDensity (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2)

/-- Definitional unfolding of `MeasureTheory.stdGaussianDensity`. -/
theorem stdGaussianDensity_def (x : ℝ) :
    stdGaussianDensity x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
  rfl

/-- Positive witness: `stdGaussianDensity` satisfies `IsSubgaussianPositiveDensity`. -/
theorem isSubgaussianPositiveDensity_stdGaussian :
    IsSubgaussianPositiveDensity stdGaussianDensity := by
  rw [isSubgaussianPositiveDensity_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  · intro x
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  · dsimp [stdGaussianDensity]
    rw [integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
    have h2pi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [h2pi]
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))
  · refine ⟨(Real.sqrt (2 * Real.pi))⁻¹, 1 / 2,
      inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)), by norm_num, fun x ↦ ?_⟩
    dsimp [stdGaussianDensity]
    simp only [sq_abs, le_refl]

/-- Negative witness: the identically zero function on $\mathbb{R}$ does not satisfy
`IsSubgaussianPositiveDensity`. -/
theorem not_isSubgaussianPositiveDensity_zero :
    ¬ IsSubgaussianPositiveDensity (fun _ : ℝ ↦ (0 : ℝ)) := fun h ↦
  (lt_irrefl (0 : ℝ)) (h.pos 0)

/-- Non-vacuity witness for `prescribedMassIntercepts`: for the standard 1D Gaussian density with
symmetric sites `y = ![-1, 1]` and equal weights `m = ![1/2, 1/2]`, the unique weighted-zero-mean
intercept vector is `0`. -/
theorem prescribedMassIntercepts_stdGaussian_symm_two :
    prescribedMassIntercepts stdGaussianDensity ![(1 / 2 : ℝ), 1 / 2] ![(-1 : ℝ), 1] = 0 := by
  have hf := isSubgaussianPositiveDensity_stdGaussian
  let m : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
  let y : Fin 2 → ℝ := ![(-1 : ℝ), 1]
  have hm_pos : ∀ i : Fin 2, 0 < m i := fun i ↦ by fin_cases i <;> norm_num [m]
  have hm_sum : ∑ i : Fin 2, m i = 1 := by simp [Fin.sum_univ_two, m]; norm_num
  have hy : y ∈ distinctSites 2 ℝ := by
    rw [mem_distinctSites_iff]
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp [y] at hij; norm_num at hij
    · simp [y] at hij; norm_num at hij
    · rfl
  have hcell_symm : cellMass stdGaussianDensity 0 y 0 = cellMass stdGaussianDensity 0 y 1 := by
    rw [cellMass_def, cellMass_def]
    have heven : ∀ x : ℝ, stdGaussianDensity (-x) = stdGaussianDensity x := fun x ↦ by
      simp [stdGaussianDensity]
    have hmem_neg : ∀ x : ℝ,
        (x ∈ affinePowerCell (0 : Fin 2 → ℝ) y 0 ↔ -x ∈ affinePowerCell (0 : Fin 2 → ℝ) y 1) :=
      fun x ↦ by
        rw [mem_affinePowerCell_iff, mem_affinePowerCell_iff]
        constructor
        · intro hx j
          fin_cases j
          · have := hx 1; simp [y] at this ⊢; linarith
          · exact le_rfl
        · intro hx j
          fin_cases j
          · exact le_rfl
          · have := hx 0; simp [y] at this ⊢; linarith
    rw [← integral_indicator (isClosed_affinePowerCell (0 : Fin 2 → ℝ) y 0).measurableSet,
      ← integral_indicator (isClosed_affinePowerCell (0 : Fin 2 → ℝ) y 1).measurableSet]
    have heq_neg :
        (affinePowerCell (0 : Fin 2 → ℝ) y 0).indicator stdGaussianDensity =
          fun x ↦ (affinePowerCell (0 : Fin 2 → ℝ) y 1).indicator stdGaussianDensity (-x) := by
      funext x
      by_cases hx : x ∈ affinePowerCell (0 : Fin 2 → ℝ) y 0
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hmem_neg x).mp hx), heven]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hmem_neg x).mpr hx)]
    rw [heq_neg, integral_neg_eq_self]
  have hsum1 := sum_cellMass_eq_one hf (0 : Fin 2 → ℝ) hy
  rw [Fin.sum_univ_two] at hsum1
  have hmass : ∀ i : Fin 2, cellMass stdGaussianDensity 0 y i = m i := fun i ↦ by
    fin_cases i
    · dsimp [m]; linarith
    · dsimp [m]; linarith
  exact (eq_prescribedMassIntercepts hf hm_pos hm_sum hy
    (weightedZeroMeanSubspace m).zero_mem hmass).symm

/-- Sharpness counterexample: the distinct-sites hypothesis `y ∈ distinctSites N E` cannot be
omitted from `existsUnique_prescribedMassIntercepts`. With identical sites `y = ![0, 0]` on `ℝ` and
weights `m = ![1/2, 1/2]`, no intercept vector `c : Fin 2 → ℝ` achieves `cellMass = 1/2` for both
cells. -/
theorem not_exists_prescribedMass_of_not_distinctSites :
    ¬ ∃ c : Fin 2 → ℝ,
        cellMass stdGaussianDensity c ![(0 : ℝ), 0] 0 = 1 / 2 ∧
        cellMass stdGaussianDensity c ![(0 : ℝ), 0] 1 = 1 / 2 := by
  rintro ⟨c, h0, h1⟩
  have hf := isSubgaussianPositiveDensity_stdGaussian
  rcases lt_trichotomy (c 0) (c 1) with hlt | heq | hgt
  · have hemp : affinePowerCell c ![(0 : ℝ), 0] 0 = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have := mem_affinePowerCell_iff.mp hx 1
      simp at this
      linarith
    rw [cellMass_def, hemp, setIntegral_empty] at h0
    norm_num at h0
  · have huniv : affinePowerCell c ![(0 : ℝ), 0] 0 = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true, mem_affinePowerCell_iff]
      intro j; fin_cases j <;> simp [heq]
    rw [cellMass_def, huniv, setIntegral_univ, hf.integral_eq_one] at h0
    norm_num at h0
  · have hemp : affinePowerCell c ![(0 : ℝ), 0] 1 = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have := mem_affinePowerCell_iff.mp hx 0
      simp at this
      linarith
    rw [cellMass_def, hemp, setIntegral_empty] at h1
    norm_num at h1

end MeasureTheory
