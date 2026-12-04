/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MaximalDuality.ConvolutionLCA
public import PaperLib.Analysis.MaximalDuality.RadonCommutator
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import PaperLib.Analysis.MaximalDuality.SupremumDuality
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

/-!
# Maximal Estimates for Convolutions with Radon Measures on LCA Groups

This module completes Steps 3–4 and proves the main $L^p$ maximal inequality for sequences of
convolutions with inner regular Borel probability measures on locally compact abelian (LCA) groups
whose Fourier–Stieltjes multipliers obey lacunary low-frequency approximation and high-frequency
decay bounds.

Building on `PaperLib.Analysis.MaximalDuality.RadonCommutator` (Steps 1–2):

1. **Bootstrap inequality (Step 3)**: expanding $(\sum_{k \in \mathbb{I}} T_k f_k)^2$ via
   $C_{k, n}(f, g) = T_k f \, T_n g - T_k(f \, T_n g)$ and combining Jensen's inequality
   $(T_k f_k)^2 \le T_k(f_k^2)$, Hölder's inequality, and the total commutator estimate gives
   $D_{r, \mathbb{I}}^2 \le D_{r/2, \mathbb{I}}(1 + 2 D_{r, \mathbb{I}})
   + 2 L_r D_{r-1, \mathbb{I}}^{(r-1)/r}$.
2. **Uniform vector-valued bound (Step 4)**: dualizing $D_{q, \mathbb{I}}$ via exact $L^p$ supremum
   duality (`PaperLib.Analysis.MaximalDuality.SupremumDuality`) and interpolating between $r'$
   and $\infty$ via off-zero Marcinkiewicz interpolation
   (`PaperLib.Analysis.MaximalDuality.OffZeroMarcinkiewicz`) closes the bootstrap uniformly in
   $\mathbb{I}$ and $\mathbb{G}$ for all $r \in [2, \infty)$.
3. **Maximal inequality**: dualization yields the maximal estimate on $L^p$ for $p \in (1, 2]$,
   monotone convergence exhausts $\mathbb{Z}$, and off-zero Marcinkiewicz interpolation extends
   the estimate to all $p \in (1, \infty]$.

## Main declarations

* `MeasureTheory.radonSumConst_sq_le`: Step 3 bootstrap inequality for `radonSumConst`.
* `MeasureTheory.radonVectorConst`, `MeasureTheory.radonVectorConst_pos`: explicit uniform
  vector-valued constant in $L^r$ ($r \ge 2$).
* `MeasureTheory.eLpNorm_sum_measureConv_le_of_radon`: uniform vector-valued convolution estimate
  on $L^r$ ($r \in [2, \infty)$) for finite index sets $I \subset \mathbb{Z}$.
* `MeasureTheory.eLpNorm_iSup_measureConv_le_of_radon`: maximal estimate
  $\|\sup_{n \in \mathbb{Z}} |f * \mu_n|\|_{L^p(m)} \le C \|f\|_{L^p(m)}$ for all
  $p \in (1, \infty]$.
-/

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

@[expose] public section

section Helpers

private lemma enorm_complex_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ‖(x : ℂ)‖ₑ = ENNReal.ofReal x := by
  rw [eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg hx]
  exact ENNReal.ofReal_eq_coe_nnreal hx |>.symm

private lemma aestronglyMeasurable_sum_fun {ι α β : Type*} [MeasurableSpace α] {m : Measure α}
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι)
    {f : ι → α → β} (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) m) :
    AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, f i x) m := by
  rw [show (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from by ext x; simp]
  exact Finset.aestronglyMeasurable_sum s hf

private lemma aemeasurable_sum_ennreal {ι α : Type*} [MeasurableSpace α] {m : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) m) :
    AEMeasurable (fun x ↦ ∑ i ∈ s, f i x) m := by
  rw [show (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from by ext x; simp]
  exact Finset.aemeasurable_sum s hf

private lemma aemeasurable_iSup_ennreal_countable {ι α : Type*} [Countable ι] [MeasurableSpace α]
    {m : Measure α} {f : ι → α → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) m) :
    AEMeasurable (fun x ↦ ⨆ i, f i x) m := AEMeasurable.iSup hf

end Helpers

/-! ### Section 1: Bootstrap Inequality (Step 3) -/

section BootstrapInequality

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]

/-- **Step 3 bootstrap inequality** (`eq:4`): for every finite `I : Finset ℤ` and `r ≥ 2`,
`D_{r, I}^2 ≤ D_{r/2, I} * (1 + 2 * D_{r, I}) + 2 * L_r * D_{r-1, I}^{(r-1)/r}`. -/
theorem radonSumConst_sq_le
    [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [BorelSpace G]
    [MeasurableSub₂ G]
    {m : Measure G} [SFinite m] [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure m] {μ : ℤ → Measure G}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, (μ n).InnerRegular]
    {s : ℤ → ℝ} {ρ : PontryaginDual (Multiplicative G) → ℝ} {α β lam C₀ Cinf r : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 1 < lam) (hC₀ : 0 < C₀) (hCinf : 0 < Cinf)
    (hs_pos : ∀ n, 0 < s n) (hs_lac : ∀ n, lam * s n ≤ s (n + 1)) (hρ : ∀ χ, 0 ≤ ρ χ)
    (hlow : ∀ n χ, ‖1 - measureFourier (μ n) χ‖ ≤ C₀ * min 1 ((s n * ρ χ) ^ α))
    (hhigh₁ : ∀ n χ, ‖measureFourier (μ n) χ‖ ≤ Cinf)
    (hhigh₂ : ∀ n χ, (s n * ρ χ) ^ β * ‖measureFourier (μ n) χ‖ ≤ Cinf)
    (I : Finset ℤ) (hr : 2 ≤ r) :
    let Lr : ℝ := 2 ^ (1 - 2 / r) * (Real.sqrt (2 * C₀ * Cinf)) ^ (2 / r) /
      (lam ^ (min α β / r) - 1)
    radonSumConst μ m I r ^ (2 : ℝ) ≤
      radonSumConst μ m I (r / 2) * (1 + 2 * radonSumConst μ m I r) +
        2 * ENNReal.ofReal Lr * radonSumConst μ m I (r - 1) ^ ((r - 1) / r) := by
  intro Lr
  have hr_pos : 0 < r := by linarith
  have h2r_ge : 1 ≤ r / 2 := by linarith
  have h2r_pos : 0 < r / 2 := by linarith
  have hr_ge : 1 ≤ r := by linarith
  have hr_ge_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr_ge
  have h2r_ge_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r / 2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h2r_ge
  conv_lhs => rw [radonSumConst_eq_iSup_nonneg I hr_ge]
  have hsup : ∀ (f : ℤ → G → ℝ), (∀ n ∈ I, AEStronglyMeasurable (f n) m) →
      (∀ n ∈ I, ∀ x, 0 ≤ f n x) →
      eLpNorm (fun x ↦ ∑ n ∈ I, ENNReal.ofReal (f n x)) (ENNReal.ofReal r) m ≤ 1 →
      eLpNorm (fun x ↦ ∑ n ∈ I, measureConv (fun y ↦ (f n y : ℂ)) (μ n) x)
        (ENNReal.ofReal r) m ^ (2 : ℝ) ≤
      radonSumConst μ m I (r / 2) * (1 + 2 * radonSumConst μ m I r) +
        2 * ENNReal.ofReal Lr * radonSumConst μ m I (r - 1) ^ ((r - 1) / r) := by
    intro f hfm hf0 hf_le
    have hf_fin : eLpNorm (fun x ↦ ∑ n ∈ I, ENNReal.ofReal (f n x)) (ENNReal.ofReal r) m < ∞ :=
      hf_le.trans_lt ENNReal.one_lt_top
    have hMem : ∀ n ∈ I, MemLp (fun x ↦ (f n x : ℂ)) (ENNReal.ofReal r) m := fun n hn ↦ by
      have hcm := Complex.continuous_ofReal.comp_aestronglyMeasurable (hfm n hn)
      refine (eLpNorm_mono_eNorm hcm fun x ↦ ?_).trans_lt hf_fin
      simpa [eNorm_eq_self, enorm_complex_ofReal_of_nonneg (hf0 n hn x)] using
        Finset.single_le_sum (f := fun k ↦ ENNReal.ofReal (f k x)) (fun _ _ ↦ zero_le) hn
    let F : G → ℂ := fun x ↦ ∑ n ∈ I, measureConv (fun y ↦ (f n y : ℂ)) (μ n) x
    let H : G → ℝ := fun x ↦ ∑ n ∈ I, f n x
    have hF_meas : AEStronglyMeasurable F m :=
      aestronglyMeasurable_sum_fun I fun n hn ↦
        aestronglyMeasurable_measureConv (hMem n hn).aestronglyMeasurable
    have hH_meas : AEStronglyMeasurable H m := aestronglyMeasurable_sum_fun I hfm
    have hH0 : ∀ x, 0 ≤ H x := fun x ↦ Finset.sum_nonneg fun n hn ↦ hf0 n hn x
    have hH_enorm : ∀ x, ‖(H x : ℂ)‖ₑ = ∑ n ∈ I, ENNReal.ofReal (f n x) := fun x ↦ by
      rw [enorm_complex_ofReal_of_nonneg (hH0 x),
        ENNReal.ofReal_sum_of_nonneg fun n hn ↦ hf0 n hn x]
    have hsum_enorm_eq : (fun x ↦ ∑ n ∈ I, ‖(f n x : ℂ)‖ₑ) =
        fun x ↦ ∑ n ∈ I, ENNReal.ofReal (f n x) := by
      ext x; exact Finset.sum_congr rfl fun n hn ↦ enorm_complex_ofReal_of_nonneg (hf0 n hn x)
    have hH_norm : eLpNorm H (ENNReal.ofReal r) m ≤ 1 := by
      have hH_eq : eLpNorm H (ENNReal.ofReal r) m =
          eLpNorm (fun x ↦ ∑ n ∈ I, ENNReal.ofReal (f n x)) (ENNReal.ofReal r) m :=
        eLpNorm_congr_eNorm_ae hH_meas
          (aemeasurable_sum_ennreal I fun n hn ↦
            (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
              (hfm n hn)).aemeasurable).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [eNorm_eq_self, ← hH_enorm x]
            simp [eNorm_eq_nnNorm])
      exact hH_eq.le.trans hf_le
    have hF_norm_le_D : eLpNorm F (ENNReal.ofReal r) m ≤ radonSumConst μ m I r := by
      have hf_c_le : eLpNorm (fun x ↦ ∑ n ∈ I, ‖(f n x : ℂ)‖ₑ) (ENNReal.ofReal r) m ≤ 1 := by
        rwa [hsum_enorm_eq]
      exact le_iSup_of_le (fun n x ↦ (f n x : ℂ))
        (le_iSup_of_le (fun n hn ↦ (hMem n hn).aestronglyMeasurable) (le_iSup_of_le hf_c_le le_rfl))
    have hF_mem : MemLp F (ENNReal.ofReal r) m := by
      refine memLp_iff.mpr ?_
      have hf_c_fin : eLpNorm (fun x ↦ ∑ n ∈ I, ‖(f n x : ℂ)‖ₑ) (ENNReal.ofReal r) m < ∞ := by
        rwa [hsum_enorm_eq]
      exact (eLpNorm_sum_measureConv_le_radonSumConst I hr_ge
        (fun n hn ↦ (hMem n hn).aestronglyMeasurable) hf_c_fin).trans_lt
        (ENNReal.mul_lt_top (radonSumConst_le_card I hr_ge |>.trans_lt (ENNReal.natCast_lt_top _))
          hf_c_fin)
    let b : ℤ → G → ℂ := fun k x ↦
      (f k x : ℂ) ^ 2 + 2 * (f k x : ℂ) * ∑ n ∈ I.filter (k < ·),
        measureConv (fun y ↦ (f n y : ℂ)) (μ n) x
    let comm : ℤ → ℤ → G → ℂ := fun k n x ↦
      measureConv (fun y ↦ (f k y : ℂ)) (μ k) x *
        measureConv (fun y ↦ (f n y : ℂ)) (μ n) x -
      measureConv (fun y ↦ (f k y : ℂ) * measureConv (fun z ↦ (f n z : ℂ)) (μ n) y) (μ k) x
    let E : G → ℂ := fun x ↦ ∑ k ∈ I, ∑ n ∈ I.filter (k < ·), comm k n x
    have hconv_mem : ∀ n ∈ I,
        MemLp (measureConv (fun y ↦ (f n y : ℂ)) (μ n)) (ENNReal.ofReal r) m := fun n hn ↦
      memLp_iff.mpr ((eLpNorm_measureConv_le hr_ge_one).trans_lt (hMem n hn).eLpNorm_lt_top)
    have h2 : (ENNReal.ofReal (r / 2))⁻¹ = (ENNReal.ofReal r)⁻¹ + (ENNReal.ofReal r)⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos h2r_pos, ← ENNReal.ofReal_inv_of_pos hr_pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hr_pos.le) (inv_nonneg.mpr hr_pos.le)]
      exact congrArg ENNReal.ofReal (by field_simp; ring)
    have hHT : ENNReal.HolderTriple (ENNReal.ofReal r) (ENNReal.ofReal r)
        (ENNReal.ofReal (r / 2)) :=
      ⟨h2.symm⟩
    have hMem_sq : ∀ k ∈ I, MemLp (fun x ↦ (f k x : ℂ) ^ 2) (ENNReal.ofReal (r / 2)) m :=
      fun k hk ↦ by simpa [sq] using (hMem k hk).fun_mul (hMem k hk)
    have hMem_prod : ∀ k ∈ I, ∀ n ∈ I, MemLp
        (fun x ↦ (f k x : ℂ) * measureConv (fun z ↦ (f n z : ℂ)) (μ n) x)
        (ENNReal.ofReal (r / 2)) m := fun k hk n hn ↦ (hMem k hk).fun_mul (hconv_mem n hn)
    have hMem_b : ∀ k ∈ I, MemLp (b k) (ENNReal.ofReal (r / 2)) m := fun k hk ↦ by
      have hsum_conv : MemLp (fun x ↦ ∑ n ∈ I.filter (k < ·),
          measureConv (fun z ↦ (f n z : ℂ)) (μ n) x) (ENNReal.ofReal r) m :=
        memLp_finsetSum _ fun n hn ↦ hconv_mem n (Finset.mem_filter.mp hn).1
      exact (hMem_sq k hk).add
        (by simpa [mul_assoc] using ((hMem k hk).const_mul 2).fun_mul hsum_conv)
    have hae_int : ∀ᵐ x ∂m, ∀ k ∈ I,
        Integrable (fun y ↦ ‖(f k (x - y) : ℂ)‖ ^ 2) (μ k) ∧
        Integrable (fun y ↦ (f k (x - y) : ℂ) ^ 2) (μ k) ∧
        (∀ n ∈ I, Integrable (fun y ↦ (f k (x - y) : ℂ) *
          measureConv (fun z ↦ (f n z : ℂ)) (μ n) (x - y)) (μ k)) ∧
        Integrable (fun y ↦ b k (x - y)) (μ k) := by
      refine I.eventually_all.mpr fun k hk ↦ ?_
      have h2_int := ae_integrable_translate_of_memLp (ν := μ k) h2r_ge_one ENNReal.ofReal_ne_top
        (hMem_sq k hk)
      have h1 : ∀ᵐ x ∂m, Integrable (fun y ↦ ‖(f k (x - y) : ℂ)‖ ^ 2) (μ k) :=
        h2_int.mono fun x hx ↦ hx.norm.congr (ae_of_all _ fun y ↦ by simp [sq])
      have h3 : ∀ᵐ x ∂m, ∀ n ∈ I, Integrable (fun y ↦ (f k (x - y) : ℂ) *
          measureConv (fun z ↦ (f n z : ℂ)) (μ n) (x - y)) (μ k) :=
        I.eventually_all.mpr fun n hn ↦
          ae_integrable_translate_of_memLp (ν := μ k) h2r_ge_one ENNReal.ofReal_ne_top
            (hMem_prod k hk n hn)
      have h4 := ae_integrable_translate_of_memLp (ν := μ k) h2r_ge_one ENNReal.ofReal_ne_top
        (hMem_b k hk)
      exact h1.and (h2_int.and (h3.and h4))
    have hconv_r : ∀ n (g : G → ℝ), (∀ y, 0 ≤ g y) → ∀ x,
        measureConv (fun y ↦ (g y : ℂ)) (μ n) x =
          ((∫ y, g (x - y) ∂(μ n) : ℝ) : ℂ) := fun n g _ x ↦ by
      rw [measureConv_apply]; exact integral_ofReal
    have hconv_nonneg : ∀ n (g : G → ℝ), (∀ y, 0 ≤ g y) → ∀ x,
        0 ≤ ∫ y, g (x - y) ∂(μ n) := fun n g hg0 x ↦ integral_nonneg fun y ↦ hg0 (x - y)
    have hF_real : ∀ x, F x = ((∑ k ∈ I, ∫ y, f k (x - y) ∂(μ k) : ℝ) : ℂ) := fun x ↦ by
      simp only [F, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k hk ↦ hconv_r k (f k) (hf0 k hk) x
    have hF_nonneg : ∀ x, 0 ≤ ∑ k ∈ I, ∫ y, f k (x - y) ∂(μ k) := fun x ↦
      Finset.sum_nonneg fun k hk ↦ hconv_nonneg k (f k) (hf0 k hk) x
    have hF_enorm_sq : ∀ x, ‖F x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal ((∑ k ∈ I, ∫ y, f k (x - y) ∂(μ k)) ^ 2) := fun x ↦ by
      rw [hF_real x, enorm_complex_ofReal_of_nonneg (hF_nonneg x),
        ENNReal.ofReal_pow (hF_nonneg x), ENNReal.rpow_two]
    have hpt_sq : ∀ᵐ x ∂m, ‖F x‖ₑ ^ (2 : ℝ) ≤
        ‖∑ k ∈ I, measureConv (b k) (μ k) x‖ₑ + 2 * ‖E x‖ₑ := by
      refine hae_int.mono fun x hx ↦ ?_
      rw [hF_enorm_sq x]
      let T : ℤ → ℝ := fun k ↦ ∫ y, f k (x - y) ∂(μ k)
      have hT0 : ∀ k ∈ I, 0 ≤ T k := fun k hk ↦ hconv_nonneg k (f k) (hf0 k hk) x
      have hT_sq : ∀ k ∈ I, T k ^ 2 ≤ ∫ y, f k (x - y) ^ 2 ∂(μ k) := fun k hk ↦ by
        have hjensen := norm_measureConv_sq_le (f := fun y ↦ (f k y : ℂ)) (ν := μ k) (x := x)
          (hx k hk).1
        have hnorm_T : ‖measureConv (fun y ↦ (f k y : ℂ)) (μ k) x‖ = T k := by
          rw [hconv_r k (f k) (hf0 k hk) x, Complex.norm_real, Real.norm_of_nonneg (hT0 k hk)]
        rw [hnorm_T] at hjensen
        refine hjensen.trans_eq (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
        change ‖(f k (x - y) : ℂ)‖ ^ 2 = f k (x - y) ^ 2
        rw [Complex.norm_real, Real.norm_of_nonneg (hf0 k hk _)]
      have hconv_sq : ∀ k ∈ I, measureConv (fun y ↦ (f k y : ℂ) ^ 2) (μ k) x =
          ((∫ y, f k (x - y) ^ 2 ∂(μ k) : ℝ) : ℂ) := fun k _ ↦ by
        rw [measureConv_apply]
        have hfun : (fun y ↦ (f k (x - y) : ℂ) ^ 2) = fun y ↦ ((f k (x - y) ^ 2 : ℝ) : ℂ) := by
          ext y; simp
        rw [hfun]
        exact integral_ofReal
      have hsum_sq : (∑ k ∈ I, T k) ^ 2 = ∑ k ∈ I, T k ^ 2 +
          2 * ∑ k ∈ I, ∑ n ∈ I.filter (k < ·), T k * T n := by
        have hlhs : (∑ k ∈ I, T k) ^ 2 = ∑ k ∈ I, ∑ n ∈ I, T k * T n := by
          rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        have hdecomp : ∀ k ∈ I, (∑ n ∈ I, T k * T n) =
            T k ^ 2 + ∑ n ∈ I.filter (k < ·), T k * T n +
              ∑ n ∈ I.filter (· < k), T k * T n := fun k hk ↦ by
          have h1 := Finset.sum_filter_add_sum_filter_not I (fun n ↦ n = k) (fun n ↦ T k * T n)
          have h_eq : ∑ n ∈ I.filter (· = k), T k * T n = T k ^ 2 := by
            rw [Finset.filter_eq' I k, ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
              Finset.sum_singleton, sq]
          have h2 := Finset.sum_filter_add_sum_filter_not (I.filter (fun n ↦ ¬ n = k))
            (fun n ↦ k < n) (fun n ↦ T k * T n)
          have hf1 : (I.filter (fun n ↦ ¬ n = k)).filter (k < ·) = I.filter (k < ·) :=
            Finset.ext fun n ↦ by
              simp only [Finset.mem_filter]; constructor
              · rintro ⟨⟨hn, _⟩, hlt⟩; exact ⟨hn, hlt⟩
              · rintro ⟨hn, hlt⟩; exact ⟨⟨hn, hlt.ne'⟩, hlt⟩
          have hf2 : (I.filter (fun n ↦ ¬ n = k)).filter (fun n ↦ ¬ k < n) = I.filter (· < k) :=
            Finset.ext fun n ↦ by
              simp only [Finset.mem_filter, not_lt]; constructor
              · rintro ⟨⟨hn, hne⟩, hle⟩; exact ⟨hn, lt_of_le_of_ne hle hne⟩
              · rintro ⟨hn, hlt⟩; exact ⟨⟨hn, hlt.ne⟩, hlt.le⟩
          rw [h_eq] at h1; rw [hf1, hf2] at h2; linarith
        have hswap : (∑ k ∈ I, ∑ n ∈ I.filter (· < k), T k * T n) =
            ∑ k ∈ I, ∑ n ∈ I.filter (k < ·), T k * T n := by
          simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hkn : n < k <;> simp [hkn, mul_comm]
        rw [hlhs, Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_add_distrib,
          hswap]
        ring
      have hE_eq : (∑ k ∈ I, ∑ n ∈ I.filter (k < ·), ((T k * T n : ℝ) : ℂ)) =
          (∑ k ∈ I, ∑ n ∈ I.filter (k < ·),
            measureConv (fun y ↦ (f k y : ℂ) * measureConv (fun z ↦ (f n z : ℂ)) (μ n) y)
              (μ k) x) + E x := by
        dsimp only [E, comm]
        simp_rw [Finset.sum_sub_distrib]
        have hsum_lhs : (∑ k ∈ I, ∑ n ∈ I.filter (k < ·), ((T k * T n : ℝ) : ℂ)) =
            ∑ k ∈ I, ∑ n ∈ I.filter (k < ·),
              measureConv (fun y ↦ (f k y : ℂ)) (μ k) x *
                measureConv (fun y ↦ (f n y : ℂ)) (μ n) x :=
          Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun n hn ↦ by
            rw [hconv_r k (f k) (hf0 k hk) x,
              hconv_r n (f n) (hf0 n (Finset.mem_filter.mp hn).1) x, Complex.ofReal_mul]
        rw [hsum_lhs]; ring
      have hB_eq : (∑ k ∈ I, measureConv (b k) (μ k) x) =
          (∑ k ∈ I, measureConv (fun y ↦ (f k y : ℂ) ^ 2) (μ k) x) +
          2 * ∑ k ∈ I, ∑ n ∈ I.filter (k < ·),
            measureConv (fun y ↦ (f k y : ℂ) * measureConv (fun z ↦ (f n z : ℂ)) (μ n) y)
              (μ k) x := by
        have hb_term : ∀ k ∈ I, measureConv (b k) (μ k) x =
            measureConv (fun y ↦ (f k y : ℂ) ^ 2) (μ k) x +
            2 * ∑ n ∈ I.filter (k < ·),
              measureConv (fun y ↦ (f k y : ℂ) * measureConv (fun z ↦ (f n z : ℂ)) (μ n) y)
                (μ k) x := fun k hk ↦ by
          obtain ⟨_, hsq, hprod, _⟩ := hx k hk
          have hsum_int : Integrable (fun y ↦ ∑ n ∈ I.filter (k < ·),
              (f k (x - y) : ℂ) * measureConv (fun z ↦ (f n z : ℂ)) (μ n) (x - y)) (μ k) :=
            integrable_finsetSum _ fun n hn ↦ hprod n (Finset.mem_filter.mp hn).1
          rw [measureConv_apply]
          have hfun : (fun y ↦ b k (x - y)) =
              fun y ↦ (f k (x - y) : ℂ) ^ 2 +
                2 * ∑ n ∈ I.filter (k < ·), (f k (x - y) : ℂ) *
                  measureConv (fun z ↦ (f n z : ℂ)) (μ n) (x - y) := by
            ext y; simp [b, Finset.mul_sum, mul_assoc]
          rw [hfun, integral_add hsq (hsum_int.const_mul 2), integral_const_mul,
            integral_finsetSum _ fun n hn ↦ hprod n (Finset.mem_filter.mp hn).1]
          rfl
        rw [Finset.sum_congr rfl hb_term, Finset.sum_add_distrib, Finset.mul_sum]
      have hre_B : (∑ k ∈ I, measureConv (b k) (μ k) x).re =
          (∑ k ∈ I, ∫ y, f k (x - y) ^ 2 ∂(μ k)) +
          2 * (∑ k ∈ I, ∑ n ∈ I.filter (k < ·),
            measureConv (fun y ↦ (f k y : ℂ) * measureConv (fun z ↦ (f n z : ℂ)) (μ n) y)
              (μ k) x).re := by
        rw [hB_eq, Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.re_ofNat,
          Complex.im_ofNat, zero_mul, sub_zero]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hconv_sq k hk, Complex.ofReal_re]
      have hre_E : (∑ k ∈ I, ∑ n ∈ I.filter (k < ·), T k * T n) =
          (∑ k ∈ I, ∑ n ∈ I.filter (k < ·),
            measureConv (fun y ↦ (f k y : ℂ) * measureConv (fun z ↦ (f n z : ℂ)) (μ n) y)
              (μ k) x).re + (E x).re := by
        have h := congrArg Complex.re hE_eq
        rw [Complex.add_re] at h
        simpa only [Complex.re_sum, Complex.ofReal_re] using h
      have hreal_ineq : (∑ k ∈ I, T k) ^ 2 ≤
          ‖∑ k ∈ I, measureConv (b k) (μ k) x‖ + 2 * ‖E x‖ := by
        have hre_b : (∑ k ∈ I, measureConv (b k) (μ k) x).re ≤
            ‖∑ k ∈ I, measureConv (b k) (μ k) x‖ := Complex.re_le_norm _
        have hre_posE : (E x).re ≤ ‖E x‖ := Complex.re_le_norm _
        have hj_sum : ∑ k ∈ I, T k ^ 2 ≤ ∑ k ∈ I, ∫ y, f k (x - y) ^ 2 ∂(μ k) :=
          Finset.sum_le_sum hT_sq
        linarith
      calc ENNReal.ofReal ((∑ k ∈ I, T k) ^ 2)
          ≤ ENNReal.ofReal (‖∑ k ∈ I, measureConv (b k) (μ k) x‖ + 2 * ‖E x‖) :=
            ENNReal.ofReal_le_ofReal hreal_ineq
        _ = ‖∑ k ∈ I, measureConv (b k) (μ k) x‖ₑ + 2 * ‖E x‖ₑ := by
            rw [ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _)),
              ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ofReal_norm, ofReal_norm]
    have hB_meas : AEStronglyMeasurable (fun x ↦ ∑ k ∈ I, measureConv (b k) (μ k) x) m :=
      aestronglyMeasurable_sum_fun I fun k hk ↦
        aestronglyMeasurable_measureConv (hMem_b k hk).aestronglyMeasurable
    have hE_meas : AEStronglyMeasurable E m :=
      aestronglyMeasurable_sum_fun I fun k hk ↦
        aestronglyMeasurable_sum_fun (I.filter (k < ·)) fun n hn ↦
          ((aestronglyMeasurable_measureConv (hMem k hk).aestronglyMeasurable).mul
            (aestronglyMeasurable_measureConv
              (hMem n (Finset.mem_filter.mp hn).1).aestronglyMeasurable)).sub
            (aestronglyMeasurable_measureConv
              (hMem_prod k hk n (Finset.mem_filter.mp hn).1).aestronglyMeasurable)
    have h2enorm : ‖(2 : ℂ)‖ₑ = 2 := by
      rw [eNorm_eq_nnNorm, Complex.nnNorm_ofNat]; rfl
    have hb_sum_bound : eLpNorm (fun x ↦ ∑ k ∈ I, ‖b k x‖ₑ) (ENNReal.ofReal (r / 2)) m ≤
        1 + 2 * radonSumConst μ m I r := by
      have hb_pt : ∀ x, ‖∑ k ∈ I, ‖b k x‖ₑ‖ₑ ≤
          ‖(H x : ℂ)‖ₑ ^ (2 : ℝ) + 2 * ‖(H x : ℂ)‖ₑ * ‖F x‖ₑ := fun x ↦ by
        rw [eNorm_eq_self]
        have hsum_sq_le : ∑ k ∈ I, ENNReal.ofReal (f k x) ^ (2 : ℝ) ≤
            (∑ k ∈ I, ENNReal.ofReal (f k x)) ^ (2 : ℝ) := by
          simp_rw [ENNReal.rpow_two, sq]
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.single_le_sum (f := fun i ↦ ENNReal.ofReal (f k x) * ENNReal.ofReal (f i x))
            (fun _ _ ↦ zero_le) hk
        have hterm : ∀ k ∈ I, ‖b k x‖ₑ ≤ ENNReal.ofReal (f k x) ^ (2 : ℝ) +
            2 * ENNReal.ofReal (f k x) * ‖F x‖ₑ := fun k hk ↦ by
          have hsub_sum : ‖∑ n ∈ I.filter (k < ·),
              measureConv (fun y ↦ (f n y : ℂ)) (μ n) x‖ₑ ≤ ‖F x‖ₑ := by
            calc ‖∑ n ∈ I.filter (k < ·), measureConv (fun y ↦ (f n y : ℂ)) (μ n) x‖ₑ
                ≤ ∑ n ∈ I.filter (k < ·),
                    ‖measureConv (fun y ↦ (f n y : ℂ)) (μ n) x‖ₑ := eNorm_sum_le _ _
              _ ≤ ∑ n ∈ I, ‖measureConv (fun y ↦ (f n y : ℂ)) (μ n) x‖ₑ :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
              _ = ‖F x‖ₑ := by
                  rw [hF_real x, enorm_complex_ofReal_of_nonneg (hF_nonneg x),
                    ENNReal.ofReal_sum_of_nonneg fun n hn ↦ hconv_nonneg n (f n) (hf0 n hn) x]
                  refine Finset.sum_congr rfl fun n hn ↦ ?_
                  rw [hconv_r n (f n) (hf0 n hn) x,
                    enorm_complex_ofReal_of_nonneg (hconv_nonneg n (f n) (hf0 n hn) x)]
          calc ‖b k x‖ₑ
              ≤ ‖(f k x : ℂ) ^ 2‖ₑ + ‖2 * (f k x : ℂ) * ∑ n ∈ I.filter (k < ·),
                  measureConv (fun y ↦ (f n y : ℂ)) (μ n) x‖ₑ := eNorm_add_le _ _
            _ = ENNReal.ofReal (f k x) ^ (2 : ℝ) +
                  2 * ENNReal.ofReal (f k x) *
                    ‖∑ n ∈ I.filter (k < ·), measureConv (fun y ↦ (f n y : ℂ)) (μ n) x‖ₑ := by
                rw [eNorm_pow, eNorm_mul, eNorm_mul, enorm_complex_ofReal_of_nonneg (hf0 k hk x),
                  ENNReal.rpow_two, h2enorm]
            _ ≤ ENNReal.ofReal (f k x) ^ (2 : ℝ) + 2 * ENNReal.ofReal (f k x) * ‖F x‖ₑ := by
                gcongr
        calc ∑ k ∈ I, ‖b k x‖ₑ
            ≤ ∑ k ∈ I, (ENNReal.ofReal (f k x) ^ (2 : ℝ) + 2 * ENNReal.ofReal (f k x) * ‖F x‖ₑ) :=
              Finset.sum_le_sum hterm
          _ = ∑ k ∈ I, ENNReal.ofReal (f k x) ^ (2 : ℝ) +
                2 * (∑ k ∈ I, ENNReal.ofReal (f k x)) * ‖F x‖ₑ := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ (∑ k ∈ I, ENNReal.ofReal (f k x)) ^ (2 : ℝ) +
                2 * (∑ k ∈ I, ENNReal.ofReal (f k x)) * ‖F x‖ₑ := add_le_add hsum_sq_le le_rfl
          _ = ‖(H x : ℂ)‖ₑ ^ (2 : ℝ) + 2 * ‖(H x : ℂ)‖ₑ * ‖F x‖ₑ := by
              rw [hH_enorm x]
      have hb_sum_m : AEStronglyMeasurable (fun x ↦ ∑ k ∈ I, ‖b k x‖ₑ) m :=
        (aemeasurable_sum_ennreal I fun k hk ↦ (hMem_b k hk).aestronglyMeasurable.eNorm)
          |>.aestronglyMeasurable
      have hH_sq_norm : eLpNorm (fun x ↦ ‖(H x : ℂ)‖ₑ ^ (2 : ℝ)) (ENNReal.ofReal (r / 2)) m =
          eLpNorm (fun x ↦ ‖(H x : ℂ)‖ₑ) (ENNReal.ofReal r) m ^ (2 : ℝ) := by
        have hHm : AEStronglyMeasurable (fun x ↦ ‖(H x : ℂ)‖ₑ) m :=
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hH_meas).eNorm.aestronglyMeasurable
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr h2r_pos).ne'
            ENNReal.ofReal_ne_top (hHm.aemeasurable.pow_const 2).aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
            ENNReal.ofReal_ne_top hHm,
          ENNReal.toReal_ofReal h2r_pos.le, ENNReal.toReal_ofReal hr_pos.le, ← ENNReal.rpow_mul,
          show (1 / r) * (2 : ℝ) = 1 / (r / 2) by field_simp]
        congr 1; exact lintegral_congr fun x ↦ by
          simp only [eNorm_eq_self, ← ENNReal.rpow_mul, show (2 : ℝ) * (r / 2) = r by ring]
      have hHF_norm : eLpNorm (fun x ↦ 2 * ‖(H x : ℂ)‖ₑ * ‖F x‖ₑ) (ENNReal.ofReal (r / 2)) m ≤
          2 * eLpNorm H (ENNReal.ofReal r) m * eLpNorm F (ENNReal.ofReal r) m := by
        have hHC_meas : AEStronglyMeasurable (fun x ↦ ((2 : ℂ) * (H x : ℂ))) m :=
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hH_meas).const_mul 2
        have hmul := eLpNorm_smul_le_mul_eLpNorm (μ := m) (p := ENNReal.ofReal r)
          (q := ENNReal.ofReal r) (r := ENNReal.ofReal (r / 2)) hHC_meas hF_meas
        have hleft_m : AEStronglyMeasurable (fun x ↦ 2 * ‖(H x : ℂ)‖ₑ * ‖F x‖ₑ) m :=
          (((Complex.continuous_ofReal.comp_aestronglyMeasurable hH_meas).eNorm.const_mul 2).mul
            hF_meas.eNorm).aestronglyMeasurable
        have hleft : eLpNorm (fun x ↦ 2 * ‖(H x : ℂ)‖ₑ * ‖F x‖ₑ) (ENNReal.ofReal (r / 2)) m =
            eLpNorm (fun x ↦ ((2 : ℂ) * (H x : ℂ)) * F x) (ENNReal.ofReal (r / 2)) m :=
          eLpNorm_congr_eNorm_ae hleft_m (hHC_meas.mul hF_meas) (ae_of_all _ fun x ↦ by
            rw [eNorm_eq_self, eNorm_mul, eNorm_mul, h2enorm])
        calc eLpNorm (fun x ↦ 2 * ‖(H x : ℂ)‖ₑ * ‖F x‖ₑ) (ENNReal.ofReal (r / 2)) m
            = eLpNorm (fun x ↦ ((2 : ℂ) * (H x : ℂ)) * F x) (ENNReal.ofReal (r / 2)) m := hleft
          _ ≤ eLpNorm (fun x ↦ (2 : ℂ) * (H x : ℂ)) (ENNReal.ofReal r) m *
                eLpNorm F (ENNReal.ofReal r) m := hmul
          _ = 2 * eLpNorm H (ENNReal.ofReal r) m * eLpNorm F (ENNReal.ofReal r) m := by
              congr 1
              rw [show (fun x ↦ (2 : ℂ) * (H x : ℂ)) = (2 : ℂ) • (fun x ↦ (H x : ℂ)) from rfl,
                eLpNorm_const_smul, h2enorm]
              congr 1
              exact eLpNorm_congr_eNorm_ae
                (Complex.continuous_ofReal.comp_aestronglyMeasurable hH_meas) hH_meas
                (ae_of_all _ fun x ↦ by simp [eNorm_eq_nnNorm])
      calc eLpNorm (fun x ↦ ∑ k ∈ I, ‖b k x‖ₑ) (ENNReal.ofReal (r / 2)) m
          ≤ eLpNorm (fun x ↦ ‖(H x : ℂ)‖ₑ ^ (2 : ℝ) + 2 * ‖(H x : ℂ)‖ₑ * ‖F x‖ₑ)
              (ENNReal.ofReal (r / 2)) m := eLpNorm_mono_eNorm hb_sum_m hb_pt
        _ ≤ eLpNorm (fun x ↦ ‖(H x : ℂ)‖ₑ ^ (2 : ℝ)) (ENNReal.ofReal (r / 2)) m +
              eLpNorm (fun x ↦ 2 * ‖(H x : ℂ)‖ₑ * ‖F x‖ₑ) (ENNReal.ofReal (r / 2)) m :=
            eLpNorm_add_le h2r_ge_one
        _ ≤ 1 ^ (2 : ℝ) + 2 * 1 * radonSumConst μ m I r := by
            refine add_le_add ?_ (hHF_norm.trans (by gcongr))
            rw [hH_sq_norm]
            exact ENNReal.rpow_le_rpow
              (by simpa [show (fun x ↦ ‖(H x : ℂ)‖ₑ) = fun x ↦ ∑ n ∈ I, ENNReal.ofReal (f n x)
                from funext hH_enorm] using hf_le) zero_le_two
        _ = 1 + 2 * radonSumConst μ m I r := by simp
    have hb_sum_lt : eLpNorm (fun x ↦ ∑ k ∈ I, ‖b k x‖ₑ) (ENNReal.ofReal (r / 2)) m < ∞ :=
      hb_sum_bound.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
        ENNReal.mul_lt_top ENNReal.ofNat_lt_top
          (radonSumConst_le_card I hr_ge |>.trans_lt (ENNReal.natCast_lt_top _))⟩)
    have hB_norm : eLpNorm (fun x ↦ ∑ k ∈ I, measureConv (b k) (μ k) x)
        (ENNReal.ofReal (r / 2)) m ≤
        radonSumConst μ m I (r / 2) * (1 + 2 * radonSumConst μ m I r) :=
      (eLpNorm_sum_measureConv_le_radonSumConst (μ := μ) I h2r_ge
        (fun k hk ↦ (hMem_b k hk).aestronglyMeasurable) hb_sum_lt).trans
        (mul_le_mul_right hb_sum_bound _)
    have hE_norm : eLpNorm (fun x ↦ 2 * ‖E x‖ₑ) (ENNReal.ofReal (r / 2)) m ≤
        2 * ENNReal.ofReal Lr * radonSumConst μ m I (r - 1) ^ ((r - 1) / r) := by
      have hE_2 : eLpNorm (fun x ↦ 2 * ‖E x‖ₑ) (ENNReal.ofReal (r / 2)) m =
          2 * eLpNorm E (ENNReal.ofReal (r / 2)) m := by
        rw [show (fun x ↦ 2 * ‖E x‖ₑ) = fun x ↦ ‖(2 : ℂ) * E x‖ₑ by
            ext x; rw [eNorm_mul, h2enorm],
          eLpNorm_eNorm _ (hE_meas.const_mul 2),
          show (fun x ↦ (2 : ℂ) * E x) = (2 : ℂ) • E from rfl,
          eLpNorm_const_smul, h2enorm]
      rw [hE_2]
      have hcomm_sum := eLpNorm_commutator_sum_le hα hβ hlam hC₀ hCinf hs_pos hs_lac hρ
        hlow hhigh₁ hhigh₂ I hr hfm hf0 hf_fin
      calc 2 * eLpNorm E (ENNReal.ofReal (r / 2)) m
          ≤ 2 * (ENNReal.ofReal Lr * radonSumConst μ m I (r - 1) ^ ((r - 1) / r) *
              eLpNorm (fun x ↦ ∑ k ∈ I, ENNReal.ofReal (f k x)) (ENNReal.ofReal r) m ^ (2 : ℝ)) :=
            mul_le_mul_right hcomm_sum 2
        _ ≤ 2 * (ENNReal.ofReal Lr * radonSumConst μ m I (r - 1) ^ ((r - 1) / r) *
              1 ^ (2 : ℝ)) := by
            gcongr
        _ = 2 * ENNReal.ofReal Lr * radonSumConst μ m I (r - 1) ^ ((r - 1) / r) := by
            simp; ring
    have hF_sq : eLpNorm F (ENNReal.ofReal r) m ^ (2 : ℝ) =
        eLpNorm (fun x ↦ ‖F x‖ₑ ^ (2 : ℝ)) (ENNReal.ofReal (r / 2)) m := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
          ENNReal.ofReal_ne_top hF_meas,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr h2r_pos).ne'
          ENNReal.ofReal_ne_top (hF_meas.eNorm.pow_const 2).aestronglyMeasurable,
        ENNReal.toReal_ofReal hr_pos.le, ENNReal.toReal_ofReal h2r_pos.le, ← ENNReal.rpow_mul,
        show (1 / r) * (2 : ℝ) = 1 / (r / 2) by field_simp]
      congr 1; exact lintegral_congr fun x ↦ by
        simp only [eNorm_eq_self, ← ENNReal.rpow_mul, show (2 : ℝ) * (r / 2) = r by ring]
    let Bfn : G → ℝ≥0∞ := fun x ↦ ‖∑ k ∈ I, measureConv (b k) (μ k) x‖ₑ
    let Efn : G → ℝ≥0∞ := fun x ↦ 2 * ‖E x‖ₑ
    have hstep1 : eLpNorm (fun x ↦ ‖F x‖ₑ ^ (2 : ℝ)) (ENNReal.ofReal (r / 2)) m ≤
        eLpNorm (Bfn + Efn) (ENNReal.ofReal (r / 2)) m :=
      eLpNorm_mono_eNorm_ae (hF_meas.eNorm.pow_const 2).aestronglyMeasurable
        (hpt_sq.mono fun x hx ↦ by simpa [Bfn, Efn, eNorm_eq_self] using hx)
    have hstep2 : eLpNorm (Bfn + Efn) (ENNReal.ofReal (r / 2)) m ≤
        eLpNorm Bfn (ENNReal.ofReal (r / 2)) m + eLpNorm Efn (ENNReal.ofReal (r / 2)) m :=
      eLpNorm_add_le h2r_ge_one
    have hstep3 : eLpNorm Bfn (ENNReal.ofReal (r / 2)) m =
        eLpNorm (fun x ↦ ∑ k ∈ I, measureConv (b k) (μ k) x) (ENNReal.ofReal (r / 2)) m :=
      eLpNorm_eNorm _ hB_meas
    rw [hF_sq]
    exact (hstep1.trans hstep2).trans (by rw [hstep3]; exact add_le_add hB_norm hE_norm)
  rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 1 / 2 by norm_num),
    ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  refine iSup₂_le fun f h1 ↦ iSup₂_le fun h2 h3 ↦ ?_
  rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num),
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  refine (hsup f h1 h2 h3).trans_eq ?_
  rfl

end BootstrapInequality

/-! ### Section 2: Duality, Marcinkiewicz Interpolation, and Uniform Bounds (Step 4) -/

section UniformAndMaximal

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSub₂ G]

private lemma ennreal_holderConjugate_ofReal {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hab : a⁻¹ + b⁻¹ = 1) : (ENNReal.ofReal a).HolderConjugate (ENNReal.ofReal b) := by
  rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos (by linarith),
    ← ENNReal.ofReal_inv_of_pos (by linarith),
    ← ENNReal.ofReal_add (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr (by linarith)),
    hab, ENNReal.ofReal_one]

omit [MeasurableSub₂ G] in
private lemma integral_measureConvLp_mul {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [p.HolderConjugate p'] (hp : p ≠ ∞) (hp' : p' ≠ ∞) (ν m : Measure G)
    [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop] [m.IsAddRightInvariant]
    [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m]
    (f : Lp ℂ p m) (g : Lp ℂ p' m) :
    ∫ x, (measureConvLp hp ν m f) x * g x ∂m =
      ∫ x, f x * (measureConvLp hp' (ν.map Neg.neg) m g) x ∂m := by
  have hnorm_mul : ∀ (u : Lp ℂ p m) (v : Lp ℂ p' m),
      ‖∫ x, u x * v x ∂m‖ ≤ ‖u‖ * ‖v‖ := fun u v ↦ by
    have hmul := eLpNorm_smul_le_mul_eLpNorm (μ := m) (p := p) (q := p') (r := 1)
      (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable v)
    change eLpNorm (fun x ↦ u x * v x) 1 m ≤ _ at hmul
    rw [eLpNorm_one_eq_lintegral_eNorm] at hmul
    · have h1 : ‖∫ x, u x * v x ∂m‖ₑ ≤ eLpNorm (⇑u) p m * eLpNorm (⇑v) p' m :=
        (eNorm_integral_le_lintegral_eNorm _).trans hmul
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) (Lp.eLpNorm_ne_top v)) h1
      simpa [Lp.norm_def, toReal_eNorm] using hto
    · exact (Lp.aestronglyMeasurable u).mul (Lp.aestronglyMeasurable v)
  let pairL : Lp ℂ p m →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x, u x * g x ∂m
      map_add' := fun u v ↦ by
        have hcongr : (fun x ↦ (u + v) x * g x) =ᵐ[m] fun x ↦ u x * g x + v x * g x :=
          (Lp.coeFn_add u v).mono fun x hx ↦ by dsimp only; rw [hx, Pi.add_apply, add_mul]
        rw [integral_congr_ae hcongr]
        exact integral_add ((Lp.memLp u).integrable_mul (Lp.memLp g))
          ((Lp.memLp v).integrable_mul (Lp.memLp g))
      map_smul' := fun c u ↦ by
        have hcongr : (fun x ↦ (c • u) x * g x) =ᵐ[m] fun x ↦ c * (u x * g x) :=
          (Lp.coeFn_smul c u).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_congr_ae hcongr]
        simpa using integral_const_mul c (fun x ↦ u x * g x) }
    ‖g‖ (fun u ↦ (hnorm_mul u g).trans_eq (mul_comm _ _))
  let pairR : Lp ℂ p' m →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ x, f x * v x ∂m
      map_add' := fun u v ↦ by
        have hcongr : (fun x ↦ f x * (u + v) x) =ᵐ[m] fun x ↦ f x * u x + f x * v x :=
          (Lp.coeFn_add u v).mono fun x hx ↦ by dsimp only; rw [hx, Pi.add_apply, mul_add]
        rw [integral_congr_ae hcongr]
        exact integral_add ((Lp.memLp f).integrable_mul (Lp.memLp u))
          ((Lp.memLp f).integrable_mul (Lp.memLp v))
      map_smul' := fun c v ↦ by
        have hcongr : (fun x ↦ f x * (c • v) x) =ᵐ[m] fun x ↦ c * (f x * v x) :=
          (Lp.coeFn_smul c v).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm]
        rw [integral_congr_ae hcongr]
        simpa using integral_const_mul c (fun x ↦ f x * v x) }
    ‖f‖ (fun v ↦ hnorm_mul f v)
  have hint_f : Integrable (fun y : G ↦ m.translateLp p (-y) f) ν :=
    Integrable.of_bound
      ((m.continuous_translateLp hp f).comp continuous_neg).aestronglyMeasurable_of_sigmaFinite
      ‖f‖ (ae_of_all _ fun y ↦ by rw [(m.translateLp p (-y)).norm_map])
  have hint_g : Integrable (fun z : G ↦ m.translateLp p' (-z) g) (ν.map Neg.neg) :=
    Integrable.of_bound
      ((m.continuous_translateLp hp' g).comp continuous_neg).aestronglyMeasurable_of_sigmaFinite
      ‖g‖ (ae_of_all _ fun z ↦ by rw [(m.translateLp p' (-z)).norm_map])
  have hlhs : ∫ x, (measureConvLp hp ν m f) x * g x ∂m =
      ∫ y, pairL (m.translateLp p (-y) f) ∂ν := by
    change pairL (measureConvLp hp ν m f) = _
    rw [measureConvLp_apply, ← pairL.integral_comp_comm hint_f]
  have hrhs : ∫ x, f x * (measureConvLp hp' (ν.map Neg.neg) m g) x ∂m =
      ∫ z, pairR (m.translateLp p' (-z) g) ∂(ν.map Neg.neg) := by
    change pairR (measureConvLp hp' (ν.map Neg.neg) m g) = _
    rw [measureConvLp_apply, ← pairR.integral_comp_comm hint_g]
  rw [hlhs, hrhs]
  have hcont_z : Continuous fun z : G ↦ pairR (m.translateLp p' (-z) g) :=
    pairR.continuous.comp ((m.continuous_translateLp hp' g).comp continuous_neg)
  rw [integral_map continuous_neg.measurable.aemeasurable hcont_z.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change ∫ x, (m.translateLp p (-y) f) x * g x ∂m =
    ∫ x, f x * (m.translateLp p' (- -y) g) x ∂m
  rw [neg_neg]
  calc ∫ x, (m.translateLp p (-y) f) x * g x ∂m
      = ∫ x, f (x - y) * g x ∂m := integral_congr_ae <|
        (m.coeFn_translateLp (-y) f).mono fun x hx ↦ by
          dsimp only; rw [hx, Function.comp_apply, sub_eq_add_neg]
    _ = ∫ x, f x * g (x + y) ∂m := by
        simpa [add_sub_cancel_right] using
          (integral_add_right_eq_self (μ := m) (fun x ↦ f (x - y) * g x) y).symm
    _ = ∫ x, f x * (m.translateLp p' y g) x ∂m := integral_congr_ae <|
        (m.coeFn_translateLp y g).symm.mono fun x hx ↦ by
          dsimp only; rw [← hx, Function.comp_apply]

private lemma radonSumConst_eq_iSup_Lp {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [p.HolderConjugate p'] (hp : p ≠ ∞) (hp' : p' ≠ ∞)
    (μ : ℤ → Measure G) [∀ n, IsProbabilityMeasure (μ n)] [∀ n, (μ n).InnerRegular]
    (m : Measure G) [SigmaFinite m] [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure m] (I : Finset ℤ) :
    radonSumConst μ m I p'.toReal =
      ⨆ (f : Lp ℂ p m) (_ : eLpNorm f p m ≤ 1),
        eLpNorm (fun x ↦ ⨆ n ∈ I, ‖measureConv (⇑f) ((μ n).map Neg.neg) x‖ₑ) p m := by
  have hp'_top : ENNReal.ofReal p'.toReal = p' := ENNReal.ofReal_toReal hp'
  let S : I → (Lp ℂ p m →L[ℂ] Lp ℂ p m) := fun n ↦ measureConvLp hp ((μ n.1).map Neg.neg) m
  let S_adj : I → (Lp ℂ p' m →L[ℂ] Lp ℂ p' m) := fun n ↦ measureConvLp hp' (μ n.1) m
  have hadj : ∀ (n : I) (f : Lp ℂ p m) (g : Lp ℂ p' m),
      ∫ x, (S n f) x * g x ∂m = ∫ x, f x * (S_adj n g) x ∂m := fun n f g ↦ by
    have hmap : ((μ n.1).map Neg.neg).map Neg.neg = μ n.1 := by
      rw [Measure.map_map continuous_neg.measurable continuous_neg.measurable]; simp
    have h := integral_measureConvLp_mul hp hp' ((μ n.1).map Neg.neg) m f g
    simpa only [S, S_adj, hmap] using h
  have hdual := iSup_eLpNorm_iSup_op_eq_iSup_sum_adjoint S S_adj hadj
  have hlhs_eq :
      (⨆ (f : Lp ℂ p m) (_ : eLpNorm f p m ≤ 1),
        eLpNorm (fun x ↦ ⨆ n : I, ‖S n f x‖ₑ) p m) =
      ⨆ (f : Lp ℂ p m) (_ : eLpNorm f p m ≤ 1),
        eLpNorm (fun x ↦ ⨆ n ∈ I, ‖measureConv (⇑f) ((μ n).map Neg.neg) x‖ₑ) p m := by
    congr 1; ext f; congr 1; ext _
    have h_ae : (fun x ↦ ⨆ n : I, ‖S n f x‖ₑ) =ᵐ[m]
        fun x ↦ ⨆ n ∈ I, ‖measureConv (⇑f) ((μ n).map Neg.neg) x‖ₑ := by
      have hae : ∀ n : I, (⇑(S n f) : G → ℂ) =ᵐ[m] measureConv (⇑f) ((μ n.1).map Neg.neg) :=
        fun n ↦ measureConvLp_ae_eq_measureConv (ν := (μ n.1).map Neg.neg) hp f
      filter_upwards [(Finset.univ : Finset I).eventually_all.mpr fun n _ ↦ hae n] with x hx
      rw [iSup_congr fun n ↦ congrArg (‖·‖ₑ) (hx n (Finset.mem_univ n)), iSup_subtype']
    exact eLpNorm_congr_ae h_ae
  have hrhs_eq :
      (⨆ (g : I → Lp ℂ p' m) (_ : eLpNorm (fun x ↦ ∑ n : I, ‖g n x‖ₑ) p' m ≤ 1),
        eLpNorm (fun x ↦ ∑ n : I, S_adj n (g n) x) p' m) =
      radonSumConst μ m I p'.toReal := by
    rw [radonSumConst_def, hp'_top]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun g hg_le ↦ ?_
      let g' : ℤ → G → ℂ := fun n x ↦ if hn : n ∈ I then g ⟨n, hn⟩ x else 0
      have hg'm : ∀ n ∈ I, AEStronglyMeasurable (g' n) m := fun n hn ↦ by
        simp only [g', hn, ↓reduceDIte]; exact Lp.aestronglyMeasurable _
      have hg'_le : eLpNorm (fun x ↦ ∑ n ∈ I, ‖g' n x‖ₑ) p' m ≤ 1 := by
        have hsum : (fun x ↦ ∑ n ∈ I, ‖g' n x‖ₑ) = fun x ↦ ∑ n : I, ‖g n x‖ₑ := by
          ext x; rw [← Finset.sum_coe_sort I (fun n ↦ ‖g' n x‖ₑ)]
          refine Finset.sum_congr rfl fun n _ ↦ ?_; simp [g', n.2]
        rwa [hsum]
      have hconv_ae : (fun x ↦ ∑ n : I, S_adj n (g n) x) =ᵐ[m]
          fun x ↦ ∑ n ∈ I, measureConv (g' n) (μ n) x := by
        have hae : ∀ n : I, (⇑(S_adj n (g n)) : G → ℂ) =ᵐ[m] measureConv (g' n.1) (μ n.1) :=
          fun n ↦ (measureConvLp_ae_eq_measureConv (ν := μ n.1) hp' (g n)).trans
            (measureConv_congr_ae (ae_of_all _ fun x ↦ by simp only [g', n.2, ↓reduceDIte]))
        filter_upwards [(Finset.univ : Finset I).eventually_all.mpr fun n _ ↦ hae n] with x hx
        rw [← Finset.sum_coe_sort I (fun n ↦ measureConv (g' n) (μ n) x)]
        exact Finset.sum_congr rfl fun n hn ↦ hx n hn
      rw [eLpNorm_congr_ae hconv_ae]
      exact le_iSup_of_le g' (le_iSup_of_le hg'm (le_iSup_of_le hg'_le le_rfl))
    · refine iSup₂_le fun f hfm ↦ iSup_le fun hf_le ↦ ?_
      have hf_mem : ∀ n ∈ I, MemLp (f n) p' m := fun n hn ↦
        (memLp_iff).mpr ((eLpNorm_mono_eNorm (hfm n hn) fun x ↦ by
          simpa [eNorm_eq_self] using
            Finset.single_le_sum (f := fun k ↦ ‖f k x‖ₑ) (fun _ _ ↦ zero_le) hn).trans_lt
          (hf_le.trans_lt ENNReal.one_lt_top))
      let g : I → Lp ℂ p' m := fun n ↦ (hf_mem n.1 n.2).toLp (f n.1)
      have hg_le : eLpNorm (fun x ↦ ∑ n : I, ‖g n x‖ₑ) p' m ≤ 1 := by
        have h_ae : (fun x ↦ ∑ n : I, ‖g n x‖ₑ) =ᵐ[m] fun x ↦ ∑ n ∈ I, ‖f n x‖ₑ := by
          filter_upwards [(Finset.univ : Finset I).eventually_all.mpr fun n _ ↦
            (hf_mem n.1 n.2).coeFn_toLp] with x hx
          rw [← Finset.sum_coe_sort I (fun n ↦ ‖f n x‖ₑ)]
          exact Finset.sum_congr rfl fun n hn ↦ congrArg (‖·‖ₑ) (hx n hn)
        rwa [eLpNorm_congr_ae h_ae]
      have hconv_ae : (fun x ↦ ∑ n ∈ I, measureConv (f n) (μ n) x) =ᵐ[m]
          fun x ↦ ∑ n : I, S_adj n (g n) x := by
        have hae : ∀ n : I, measureConv (f n.1) (μ n.1) =ᵐ[m] ⇑(S_adj n (g n)) := fun n ↦
          (measureConv_congr_ae (hf_mem n.1 n.2).coeFn_toLp.symm).trans
            (measureConvLp_ae_eq_measureConv (ν := μ n.1) hp' (g n)).symm
        filter_upwards [(Finset.univ : Finset I).eventually_all.mpr fun n _ ↦ hae n] with x hx
        rw [← Finset.sum_coe_sort I (fun n ↦ measureConv (f n) (μ n) x)]
        exact Finset.sum_congr rfl fun n hn ↦ hx n hn
      rw [eLpNorm_congr_ae hconv_ae]
      exact le_iSup_of_le g (le_iSup_of_le hg_le le_rfl)
  rw [← hlhs_eq, hdual, hrhs_eq]

omit [TopologicalSpace G] [IsTopologicalAddGroup G] [BorelSpace G] in
private lemma eLpNorm_iSup_measureConv_interp {ι : Type*} [Countable ι] [MeasurableAdd G]
    (ν : ι → Measure G) [∀ i, IsProbabilityMeasure (ν i)] (m : Measure G) [SigmaFinite m]
    [m.IsAddRightInvariant] {p₀ p : ℝ≥0∞} (hp₀_ge : 1 ≤ p₀) (hlt : p₀ < p) (hp_top : p ≠ ∞)
    {C₀ : ℝ≥0∞}
    (hstrong : ∀ (g : G → ℂ), MemLp g p₀ m →
      eLpNorm (fun x ↦ ⨆ i, ‖measureConv g (ν i) x‖ₑ) p₀ m ≤ C₀ * eLpNorm g p₀ m)
    {v : G → ℂ} (hv : MemLp v p m) :
    eLpNorm (fun x ↦ ⨆ i, ‖measureConv v (ν i) x‖ₑ) p m ≤
      2 * ENNReal.ofReal ((p.toReal / (p.toReal - p₀.toReal)) ^ (1 / p.toReal)) *
        C₀ ^ (p₀.toReal / p.toReal) * eLpNorm v p m := by
  have hp₀ : 0 < p₀ := zero_lt_one.trans_le hp₀_ge
  have hp₀_top : p₀ ≠ ∞ := (hlt.trans_le le_top).ne
  have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀.ne' hp₀_top
  have hp_zero : p ≠ 0 := (hp₀.trans hlt).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_zero hp_top
  have hp_ge : 1 ≤ p := hp₀_ge.trans hlt.le
  have hlt_r : p₀.toReal < p.toReal := ENNReal.toReal_strict_mono hp_top hlt
  have hsub_r : 0 < p.toReal - p₀.toReal := sub_pos.mpr hlt_r
  set T : (G → ℂ) → G → ℝ≥0∞ := fun g x ↦ ⨆ i, ‖measureConv g (ν i) x‖ₑ
  have hT_meas : ∀ g : G → ℂ, AEStronglyMeasurable g m → AEMeasurable (T g) m := fun g hg ↦
    aemeasurable_iSup_ennreal_countable fun i ↦
      (aestronglyMeasurable_measureConv (ν := ν i) hg).eNorm
  have hinfty : ∀ g : G → ℂ, AEStronglyMeasurable g m →
      T g ≤ᵐ[m] fun _ ↦ eLpNormEssSup g m := fun g hg ↦ by
    have hae_all : ∀ᵐ x ∂m, ∀ i, ‖measureConv g (ν i) x‖ₑ ≤ eLpNormEssSup g m :=
      ae_all_iff.mpr fun i ↦ by
        have hle := eLpNorm_measureConv_le (ν := ν i) (m := m) (f := g) le_top
        rw [eLpNorm_exponent_top (aestronglyMeasurable_measureConv hg),
          eLpNorm_exponent_top hg] at hle
        exact ae_le_eLpNormEssSup.mono fun x hx ↦ hx.trans hle
    exact hae_all.mono fun x hx ↦ iSup_le hx
  set c : ℝ := 1 / 2; set d : ℝ := 1 / 2
  have hc : 0 < c := by norm_num [c]
  have hd : 0 < d := by norm_num [d]
  have hint : ∫⁻ y, T v y ^ p.toReal ∂m ≤
      ENNReal.ofReal (p.toReal * c ^ (p₀.toReal - p.toReal) / (p.toReal - p₀.toReal)) *
        (C₀ ^ p₀.toReal * ENNReal.ofReal (d ^ (-p₀.toReal))) *
        ∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂m := by
    have hmain := TauCeti.lintegral_rpow_le_of_meas_ofReal_lt_le
      (A₀ := C₀ ^ p₀.toReal * ENNReal.ofReal (d ^ (-p₀.toReal))) (A₁ := 0) (p₁ := p.toReal + 1)
      hv.aestronglyMeasurable.eNorm (hT_meas v hv.aestronglyMeasurable)
      hp₀_pos hlt_r (lt_add_one p.toReal) hc fun t ht ↦ ?_
    · simpa only [mul_zero, add_zero] using hmain
    · simp only [zero_mul, add_zero]
      set g := hv.aestronglyMeasurable.mk v
      have hvg : v =ᵐ[m] g := hv.aestronglyMeasurable.ae_eq_mk
      set S : Set G := {x | ENNReal.ofReal (c * t) < ‖g x‖ₑ}
      have hS : MeasurableSet S :=
        measurableSet_lt measurable_const hv.aestronglyMeasurable.stronglyMeasurable_mk.eNorm
      set v₁ : G → ℂ := S.indicator v
      set v₂ : G → ℂ := Sᶜ.indicator v
      have hv₁_meas : AEStronglyMeasurable v₁ m := hv.aestronglyMeasurable.indicator hS
      have hv₂_meas : AEStronglyMeasurable v₂ m := hv.aestronglyMeasurable.indicator hS.compl
      have hv₂_ess : eLpNormEssSup v₂ m ≤ ENNReal.ofReal (c * t) := by
        refine essSup_le_of_ae_le _ (hvg.mono fun x hx ↦ ?_)
        by_cases hxS : x ∈ S
        · simp [v₂, hxS]
        · simp only [v₂, Set.indicator_of_mem (show x ∈ Sᶜ from hxS), hx]
          exact not_lt.mp hxS
      have hv₁_mem_p : MemLp v₁ p m := hv.indicator hS.nullMeasurableSet
      have hS_fin : m S < ∞ := by
        have hct_pos : 0 < ENNReal.ofReal (c * t) := ENNReal.ofReal_pos.mpr (mul_pos hc ht)
        have hct_pow_pos : 0 < ENNReal.ofReal (c * t) ^ p.toReal :=
          ENNReal.rpow_pos hct_pos ENNReal.ofReal_ne_top
        have hct_pow_top : ENNReal.ofReal (c * t) ^ p.toReal ≠ ∞ :=
          (ENNReal.rpow_lt_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top).ne
        have hle := mul_meas_ge_le_pow_eLpNorm (f := v) m hp_zero hp_top
          (ENNReal.ofReal (c * t) ^ p.toReal)
        have hS_sub : S ≤ᵐ[m] {x | ENNReal.ofReal (c * t) ^ p.toReal ≤ ‖v x‖ₑ ^ p.toReal} :=
          hvg.symm.mono fun x hx hxS ↦
            ENNReal.rpow_le_rpow (le_of_lt (by simpa [S, hx] using hxS)) hp_pos.le
        have hmul_le : m S * ENNReal.ofReal (c * t) ^ p.toReal ≤ eLpNorm v p m ^ p.toReal := by
          rw [mul_comm]; exact (mul_le_mul_right (measure_mono_ae hS_sub) _).trans hle
        exact lt_of_le_of_lt
          ((ENNReal.le_div_iff_mul_le (Or.inl hct_pow_pos.ne') (Or.inl hct_pow_top)).mpr hmul_le)
          (ENNReal.div_lt_top
            (ENNReal.rpow_lt_top_of_nonneg hp_pos.le hv.eLpNorm_lt_top.ne).ne hct_pow_pos.ne')
      have hv₁_mem : MemLp v₁ p₀ m := hv₁_mem_p.mono_exponent_of_measure_support_ne_top
        (fun x hx ↦ Set.indicator_of_notMem hx v) hS_fin.ne hlt.le
      have hv₂_mem_p : MemLp v₂ p m := hv.indicator hS.compl.nullMeasurableSet
      have hadd_ae : T v ≤ᵐ[m] T v₁ + T v₂ := by
        have hae_int : ∀ᵐ x ∂m, ∀ i,
            Integrable (fun y ↦ v₁ (x - y)) (ν i) ∧ Integrable (fun y ↦ v₂ (x - y)) (ν i) :=
          ae_all_iff.mpr fun i ↦
            (ae_integrable_translate_of_memLp (ν := ν i) hp_ge hp_top hv₁_mem_p).and
              (ae_integrable_translate_of_memLp (ν := ν i) hp_ge hp_top hv₂_mem_p)
        refine hae_int.mono fun x hx ↦ iSup_le fun i ↦ ?_
        have hsum : v = v₁ + v₂ := (Set.indicator_self_add_compl S v).symm
        rw [hsum, measureConv_add (hx i).1 (hx i).2]
        exact (eNorm_add_le _ _).trans
          (add_le_add (le_iSup (fun j ↦ ‖measureConv v₁ (ν j) x‖ₑ) i)
            (le_iSup (fun j ↦ ‖measureConv v₂ (ν j) x‖ₑ) i))
      have hTg₂ : ∀ᵐ y ∂m, T v₂ y ≤ ENNReal.ofReal (c * t) :=
        (hinfty v₂ hv₂_meas).mono fun _ hy ↦ hy.trans hv₂_ess
      have hincl : {y | ENNReal.ofReal t < T v y} ≤ᵐ[m]
          {y | ENNReal.ofReal (d * t) < T v₁ y} := by
        filter_upwards [hadd_ae, hTg₂] with y hsum hlow hy
        have hconst : ENNReal.ofReal (d * t) + ENNReal.ofReal (c * t) ≤ ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_add (mul_pos hd ht).le (mul_pos hc ht).le]
          exact ENNReal.ofReal_le_ofReal (by dsimp only [c, d]; linarith)
        exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp
          (hconst.trans_lt (hy.trans_le (hsum.trans (add_le_add le_rfl hlow))))
      have hweak : ENNReal.ofReal (d * t) ^ p₀.toReal *
          m {y | ENNReal.ofReal (d * t) < T v₁ y} ≤
          C₀ ^ p₀.toReal * ∫⁻ x, ‖v₁ x‖ₑ ^ p₀.toReal ∂m := by
        calc ENNReal.ofReal (d * t) ^ p₀.toReal * m {y | ENNReal.ofReal (d * t) < T v₁ y}
            ≤ ENNReal.ofReal (d * t) ^ p₀.toReal *
                m {y | ENNReal.ofReal (d * t) ^ p₀.toReal ≤ T v₁ y ^ p₀.toReal} :=
              mul_le_mul_right (measure_mono (s := {y | ENNReal.ofReal (d * t) < T v₁ y})
                fun _ hy ↦ ENNReal.rpow_le_rpow hy.le hp₀_pos.le) _
          _ ≤ ∫⁻ y, T v₁ y ^ p₀.toReal ∂m :=
              mul_meas_ge_le_lintegral₀ ((hT_meas v₁ hv₁_meas).pow_const p₀.toReal) _
          _ = eLpNorm (T v₁) p₀ m ^ p₀.toReal := by
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀.ne' hp₀_top
                (hT_meas v₁ hv₁_meas).aestronglyMeasurable, ← ENNReal.rpow_mul,
                one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one]; simp only [eNorm_eq_self]
          _ ≤ (C₀ * eLpNorm v₁ p₀ m) ^ p₀.toReal := ENNReal.rpow_le_rpow (hstrong v₁ hv₁_mem)
                hp₀_pos.le
          _ = C₀ ^ p₀.toReal * ∫⁻ x, ‖v₁ x‖ₑ ^ p₀.toReal ∂m := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le,
                eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀.ne' hp₀_top hv₁_meas,
                ← ENNReal.rpow_mul, one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one]
      have hSae : ({x | ENNReal.ofReal (c * t) < ‖v x‖ₑ} : Set G) =ᵐ[m] S :=
        hvg.mono fun x hx ↦ by simp [S, hx]
      have hint_v₁ : ∫⁻ x, ‖v₁ x‖ₑ ^ p₀.toReal ∂m =
          ∫⁻ x in {x | ENNReal.ofReal (c * t) < ‖v x‖ₑ}, ‖v x‖ₑ ^ p₀.toReal ∂m := by
        rw [Measure.restrict_congr_set hSae, ← lintegral_indicator hS]
        exact lintegral_congr fun x ↦ by
          by_cases hxS : x ∈ S <;> simp [v₁, hxS, ENNReal.zero_rpow_of_pos hp₀_pos]
      calc m {y | ENNReal.ofReal t < T v y}
          ≤ m {y | ENNReal.ofReal (d * t) < T v₁ y} := measure_mono_ae hincl
        _ ≤ ENNReal.ofReal ((d * t) ^ (-p₀.toReal)) *
              (C₀ ^ p₀.toReal * ∫⁻ x, ‖v₁ x‖ₑ ^ p₀.toReal ∂m) :=
            TauCeti.meas_ofReal_lt_le_of_weak (mul_pos hd ht) hweak
        _ = C₀ ^ p₀.toReal * ENNReal.ofReal (d ^ (-p₀.toReal)) *
              ENNReal.ofReal (t ^ (-p₀.toReal)) *
              ∫⁻ x in {x | ENNReal.ofReal (c * t) < ‖v x‖ₑ}, ‖v x‖ₑ ^ p₀.toReal ∂m := by
            rw [hint_v₁, Real.mul_rpow hd.le ht.le,
              ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]; ring
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_zero hp_top
      (hT_meas v hv.aestronglyMeasurable).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_zero hp_top hv.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  refine (ENNReal.rpow_le_rpow hint (one_div_nonneg.mpr hp_pos.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    show p₀.toReal * (1 / p.toReal) = p₀.toReal / p.toReal by ring]
  congr 1
  have hreal : (p.toReal * c ^ (p₀.toReal - p.toReal) /
      (p.toReal - p₀.toReal) * d ^ (-p₀.toReal)) ^ (1 / p.toReal) =
      2 * (p.toReal / (p.toReal - p₀.toReal)) ^ (1 / p.toReal) := by
    have hcd : p.toReal * c ^ (p₀.toReal - p.toReal) / (p.toReal - p₀.toReal) * d ^ (-p₀.toReal) =
        (2 : ℝ) ^ p.toReal * (p.toReal / (p.toReal - p₀.toReal)) := by
      dsimp only [c, d]
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub,
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg,
        show (2 : ℝ) ^ p.toReal = (2 : ℝ) ^ (p.toReal - p₀.toReal) * (2 : ℝ) ^ p₀.toReal by
          rw [← Real.rpow_add (by norm_num), sub_add_cancel]]
      ring
    rw [hcd, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hnonneg1 : 0 ≤ p.toReal * c ^ (p₀.toReal - p.toReal) / (p.toReal - p₀.toReal) := by
    positivity
  have hnonneg2 : 0 ≤ d ^ (-p₀.toReal) := Real.rpow_nonneg hd.le _
  rw [ENNReal.ofReal_rpow_of_nonneg hnonneg1 (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hnonneg2 (by positivity),
    mul_comm (C₀ ^ _), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hnonneg1 _),
    ← Real.mul_rpow hnonneg1 hnonneg2, hreal, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat]

private lemma radonSumConst_interp_le {μ : ℤ → Measure G}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, (μ n).InnerRegular]
    (m : Measure G) [SigmaFinite m] [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure m] (I : Finset ℤ) {q r : ℝ} (hq : 1 < q) (hqr : q < r) :
    let q' : ℝ := q / (q - 1)
    let r' : ℝ := r / (r - 1)
    radonSumConst μ m I q ≤
      2 * ENNReal.ofReal ((q' / (q' - r')) ^ (1 / q')) * radonSumConst μ m I r ^ (r' / q') := by
  intro q' r'
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hr1 : 0 < r - 1 := sub_pos.mpr (hq.trans hqr)
  have hq'_gt : 1 < q' := by dsimp only [q']; rw [one_lt_div hq1]; linarith
  have hr'_gt : 1 < r' := by dsimp only [r']; rw [one_lt_div hr1]; linarith
  set p₀ : ℝ≥0∞ := ENNReal.ofReal r'
  set p : ℝ≥0∞ := ENNReal.ofReal q'
  set qE : ℝ≥0∞ := ENNReal.ofReal q
  set rE : ℝ≥0∞ := ENNReal.ofReal r
  have hp₀_ge : 1 ≤ p₀ := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr'_gt.le
  have hp_ge : 1 ≤ p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq'_gt.le
  have hq_ge : 1 ≤ qE := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
  have hr_ge : 1 ≤ rE := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hq.trans hqr).le
  have : Fact (1 ≤ p₀) := ⟨hp₀_ge⟩
  have : Fact (1 ≤ p) := ⟨hp_ge⟩
  have : Fact (1 ≤ qE) := ⟨hq_ge⟩
  have : Fact (1 ≤ rE) := ⟨hr_ge⟩
  have hp₀_conj : p₀.HolderConjugate rE :=
    ennreal_holderConjugate_ofReal hr'_gt (hq.trans hqr)
      (by
        dsimp only [r']
        have hr0 : r ≠ 0 := by linarith
        have hr1' : r - 1 ≠ 0 := hr1.ne'
        field_simp; ring)
  have hp_conj : p.HolderConjugate qE :=
    ennreal_holderConjugate_ofReal hq'_gt hq
      (by
        dsimp only [q']
        have hq0 : q ≠ 0 := by linarith
        have hq1' : q - 1 ≠ 0 := hq1.ne'
        field_simp; ring)
  have hlt_r : r' < q' := by dsimp only [r', q']; rw [div_lt_div_iff₀ hr1 hq1]; nlinarith
  have hlt : p₀ < p := ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq'_gt) |>.mpr hlt_r
  have hstrong : ∀ (g : G → ℂ), MemLp g p₀ m →
      eLpNorm (fun x ↦ ⨆ n ∈ I, ‖measureConv g ((μ n).map Neg.neg) x‖ₑ) p₀ m ≤
        radonSumConst μ m I r * eLpNorm g p₀ m := by
    intro g hg
    by_cases hI : I.Nonempty
    · let g_lp : Lp ℂ p₀ m := hg.toLp g
      have h_ae : (fun x ↦ ⨆ n ∈ I, ‖measureConv g ((μ n).map Neg.neg) x‖ₑ) =ᵐ[m]
          fun x ↦ ⨆ n ∈ I, ‖measureConv (⇑g_lp) ((μ n).map Neg.neg) x‖ₑ := by
        have hae : ∀ n ∈ I,
            measureConv g ((μ n).map Neg.neg) =ᵐ[m] measureConv (⇑g_lp) ((μ n).map Neg.neg) :=
          fun n _ ↦ measureConv_congr_ae hg.coeFn_toLp.symm
        filter_upwards [I.eventually_all.mpr hae] with x hx
        exact iSup_congr fun n ↦ iSup_congr fun hn ↦ congrArg (‖·‖ₑ) (hx n hn)
      rw [eLpNorm_congr_ae h_ae]
      have hg_norm_eq : eLpNorm (⇑g_lp) p₀ m = eLpNorm g p₀ m := eLpNorm_congr_ae hg.coeFn_toLp
      rcases eq_or_ne (eLpNorm g p₀ m) 0 with hg0 | hg0
      · have hg_zero : (⇑g_lp : G → ℂ) =ᵐ[m] 0 :=
          (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp₀_ge).ne').mp (hg_norm_eq.trans hg0)
        have hae0 : ∀ n ∈ I, measureConv (⇑g_lp) ((μ n).map Neg.neg) =ᵐ[m] 0 := fun n _ ↦
          (measureConv_congr_ae hg_zero).trans (ae_of_all _ fun _ ↦ measureConv_zero _ _)
        have hsup0 : (fun x ↦ ⨆ n ∈ I, ‖measureConv (⇑g_lp) ((μ n).map Neg.neg) x‖ₑ) =ᵐ[m] 0 :=
          (I.eventually_all.mpr hae0).mono fun x hx ↦
            nonpos_iff_eq_zero.mp (iSup_le fun n ↦ iSup_le fun hn ↦ by
              rw [hx n hn, Pi.zero_apply, eNorm_zero])
        rw [eLpNorm_congr_ae hsup0, eLpNorm_zero]; exact zero_le
      · set c : ℝ := (eLpNorm g p₀ m).toReal
        have hc_pos : 0 < c := ENNReal.toReal_pos hg0 hg.eLpNorm_lt_top.ne
        have hc_eq : ENNReal.ofReal c = eLpNorm g p₀ m := ENNReal.ofReal_toReal hg.eLpNorm_lt_top.ne
        let f_lp : Lp ℂ p₀ m := ((c⁻¹ : ℝ) : ℂ) • g_lp
        have hf_norm : eLpNorm f_lp p₀ m ≤ 1 := by
          rw [eLpNorm_congr_ae (Lp.coeFn_smul _ g_lp), eLpNorm_const_smul,
            enorm_complex_ofReal_of_nonneg (inv_nonneg.mpr hc_pos.le),
            ENNReal.ofReal_inv_of_pos hc_pos, hg_norm_eq, hc_eq,
            ENNReal.inv_mul_cancel hg0 hg.eLpNorm_lt_top.ne]
        have hD := radonSumConst_eq_iSup_Lp ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top μ m I
          (p := p₀) (p' := rE)
        rw [ENNReal.toReal_ofReal (by linarith)] at hD
        have hf_bound : eLpNorm (fun x ↦ ⨆ n ∈ I, ‖measureConv (⇑f_lp) ((μ n).map Neg.neg) x‖ₑ)
            p₀ m ≤ radonSumConst μ m I r := by
          rw [hD]; exact le_iSup_of_le f_lp (le_iSup_of_le hf_norm le_rfl)
        have hscale : (fun x ↦ ⨆ n ∈ I, ‖measureConv (⇑f_lp) ((μ n).map Neg.neg) x‖ₑ) =ᵐ[m]
            fun x ↦ ENNReal.ofReal c⁻¹ * ⨆ n ∈ I, ‖measureConv (⇑g_lp) ((μ n).map Neg.neg) x‖ₑ := by
          have hae : ∀ n ∈ I, measureConv (⇑f_lp) ((μ n).map Neg.neg) =ᵐ[m]
              ((c⁻¹ : ℝ) : ℂ) • measureConv (⇑g_lp) ((μ n).map Neg.neg) := fun n _ ↦
            (measureConv_congr_ae (Lp.coeFn_smul _ g_lp)).trans
              (ae_of_all _ fun x ↦ measureConv_smul _ _ _ _)
          filter_upwards [I.eventually_all.mpr hae] with x hx
          have h1 : (⨆ n ∈ I, ‖measureConv (⇑f_lp) ((μ n).map Neg.neg) x‖ₑ) =
              ⨆ n ∈ I, ENNReal.ofReal c⁻¹ * ‖measureConv (⇑g_lp) ((μ n).map Neg.neg) x‖ₑ :=
            iSup_congr fun n ↦ iSup_congr fun hn ↦ by
              rw [hx n hn, Pi.smul_apply, smul_eq_mul, eNorm_mul,
                enorm_complex_ofReal_of_nonneg (inv_nonneg.mpr hc_pos.le)]
          rw [h1, ENNReal.mul_iSup]
          exact iSup_congr fun n ↦ by by_cases hn : n ∈ I <;> simp [hn]
        rw [eLpNorm_congr_ae hscale] at hf_bound
        have hconst_mul : eLpNorm
            (fun x ↦ ENNReal.ofReal c⁻¹ * ⨆ n ∈ I, ‖measureConv (⇑g_lp) ((μ n).map Neg.neg) x‖ₑ)
            p₀ m =
            ENNReal.ofReal c⁻¹ *
              eLpNorm (fun x ↦ ⨆ n ∈ I, ‖measureConv (⇑g_lp) ((μ n).map Neg.neg) x‖ₑ) p₀ m := by
          have hm1 : AEStronglyMeasurable
              (fun x ↦ ⨆ n ∈ I, ‖measureConv (⇑g_lp) ((μ n).map Neg.neg) x‖ₑ) m :=
            (aemeasurable_iSup_ennreal_countable fun n ↦ by
              by_cases hn : n ∈ I
              · simp only [hn, iSup_pos]
                exact (aestronglyMeasurable_measureConv (Lp.aestronglyMeasurable _)).eNorm
              · simp [hn]).aestronglyMeasurable
          have hr'_pos : 0 < r' := zero_lt_one.trans hr'_gt
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hp₀_ge).ne'
              ENNReal.ofReal_ne_top (hm1.aemeasurable.const_mul _).aestronglyMeasurable,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hp₀_ge).ne'
              ENNReal.ofReal_ne_top hm1,
            ENNReal.toReal_ofReal hr'_pos.le]
          simp only [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hr'_pos.le]
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hr'_pos.le
              ENNReal.ofReal_ne_top).ne,
            ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr'_pos.le), ← ENNReal.rpow_mul,
            mul_one_div_cancel hr'_pos.ne', ENNReal.rpow_one]
        rw [hconst_mul, ENNReal.ofReal_inv_of_pos hc_pos, hc_eq] at hf_bound
        calc eLpNorm (fun x ↦ ⨆ n ∈ I, ‖measureConv (⇑g_lp) ((μ n).map Neg.neg) x‖ₑ) p₀ m
            = eLpNorm g p₀ m * ((eLpNorm g p₀ m)⁻¹ *
                eLpNorm (fun x ↦ ⨆ n ∈ I, ‖measureConv (⇑g_lp) ((μ n).map Neg.neg) x‖ₑ) p₀ m) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hg0 hg.eLpNorm_lt_top.ne, one_mul]
          _ ≤ eLpNorm g p₀ m * radonSumConst μ m I r := mul_le_mul_right hf_bound _
          _ = radonSumConst μ m I r * eLpNorm g p₀ m := mul_comm _ _
    · rw [Finset.not_nonempty_iff_eq_empty] at hI; subst hI; simp
  have hD_q := radonSumConst_eq_iSup_Lp ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top μ m I
    (p := p) (p' := qE)
  rw [ENNReal.toReal_ofReal (by linarith)] at hD_q
  rw [hD_q]
  refine iSup₂_le fun f hf_le ↦ ?_
  let νI : I → Measure G := fun n ↦ (μ n.1).map Neg.neg
  have hI_strong : ∀ (g : G → ℂ), MemLp g p₀ m →
      eLpNorm (fun x ↦ ⨆ n : I, ‖measureConv g (νI n) x‖ₑ) p₀ m ≤
        radonSumConst μ m I r * eLpNorm g p₀ m := fun g hg ↦ by
    simpa [νI, iSup_subtype'] using hstrong g hg
  have hint := eLpNorm_iSup_measureConv_interp νI m hp₀_ge hlt ENNReal.ofReal_ne_top hI_strong
    (Lp.memLp f)
  have hsup_eq : (fun x ↦ ⨆ n ∈ I, ‖measureConv (⇑f) ((μ n).map Neg.neg) x‖ₑ) =
      fun x ↦ ⨆ n : I, ‖measureConv (⇑f) (νI n) x‖ₑ := by
    ext x; simp [νI, iSup_subtype']
  rw [hsup_eq]
  refine hint.trans ?_
  rw [ENNReal.toReal_ofReal (zero_le_one.trans hq'_gt.le),
    ENNReal.toReal_ofReal (zero_le_one.trans hr'_gt.le)]
  exact (mul_le_mul_right hf_le _).trans_eq (mul_one _)

/-- Explicit uniform constant in `L^r` (`r ≥ 2`) for vector-valued and dual maximal estimates. -/
noncomputable def radonVectorConst (r α β lam C₀ Cinf : ℝ) : ℝ≥0 :=
  if r = 2 then
    let L₂ : ℝ := (Real.sqrt (2 * C₀ * Cinf)) / (lam ^ (min α β / 2) - 1)
    ⟨1 + Real.sqrt (2 + 2 * L₂), by positivity⟩
  else
    let q' : ℝ := (r / 2) / (r / 2 - 1)
    let r' : ℝ := r / (r - 1)
    let s' : ℝ := (r - 1) / (r - 2)
    let M₁ : ℝ := 2 * (q' / (q' - r')) ^ (1 / q')
    let M₂ : ℝ := (2 * (s' / (s' - r')) ^ (1 / s')) ^ ((r - 1) / r)
    let Lr : ℝ := 2 ^ (1 - 2 / r) * (Real.sqrt (2 * C₀ * Cinf)) ^ (2 / r) /
      (lam ^ (min α β / r) - 1)
    ⟨max 1 ((3 * M₁ + 2 * Lr * M₂) ^ (r - 1)), by positivity⟩

/-- `radonVectorConst` is strictly positive for all real parameters. -/
theorem radonVectorConst_pos {r α β lam C₀ Cinf : ℝ} :
    0 < radonVectorConst r α β lam C₀ Cinf := by
  rw [← NNReal.coe_pos]
  by_cases h : r = 2
  · simp only [radonVectorConst, h, ↓reduceIte]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  · simp only [radonVectorConst, h, ↓reduceIte]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- **Uniform finite-index vector-valued bound (`eq:3`, Step 4)**: for `r ≥ 2`, there exists a
constant `C(r)` depending only on `(r, α, β, lam, C₀, Cinf)` (and not on `G`, `m`, `μ`, `s`, `ρ`,
or `I`) such that `‖∑ n ∈ I, f n * μ n‖_{L^r} ≤ C(r) ‖∑ n ∈ I, |f n|‖_{L^r}`. -/
theorem eLpNorm_sum_measureConv_le_of_radon
    {α β lam C₀ Cinf r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 1 < lam) (hC₀ : 0 < C₀)
    (hCinf : 0 < Cinf) (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {G : Type*} [AddCommGroup G] [TopologicalSpace G]
      [IsTopologicalAddGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      [MeasurableSub₂ G]
      {m : Measure G} [SigmaFinite m] [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop]
      [IsLocallyFiniteMeasure m] {μ : ℤ → Measure G}
      [∀ n, IsProbabilityMeasure (μ n)] [∀ n, (μ n).InnerRegular]
      {s : ℤ → ℝ} {ρ : PontryaginDual (Multiplicative G) → ℝ},
      (∀ n, 0 < s n) → (∀ n, lam * s n ≤ s (n + 1)) → (∀ χ, 0 ≤ ρ χ) →
      (∀ n χ, ‖1 - measureFourier (μ n) χ‖ ≤ C₀ * min 1 ((s n * ρ χ) ^ α)) →
      (∀ n χ, ‖measureFourier (μ n) χ‖ ≤ Cinf) →
      (∀ n χ, (s n * ρ χ) ^ β * ‖measureFourier (μ n) χ‖ ≤ Cinf) →
      ∀ (I : Finset ℤ) {f : ℤ → G → ℂ}, (∀ n ∈ I, AEStronglyMeasurable (f n) m) →
      eLpNorm (fun x ↦ ∑ n ∈ I, measureConv (f n) (μ n) x) (ENNReal.ofReal r) m ≤
        C * eLpNorm (fun x ↦ ∑ n ∈ I, ‖f n x‖ₑ) (ENNReal.ofReal r) m := by
  refine ⟨radonVectorConst r α β lam C₀ Cinf, radonVectorConst_pos, ?_⟩
  intro G _ _ _ _ _ _ _ m _ _ _ _ μ _ _ s ρ hs_pos hs_lac hρ hlow hhigh₁ hhigh₂ I f hfm
  by_cases hfin : eLpNorm (fun x ↦ ∑ n ∈ I, ‖f n x‖ₑ) (ENNReal.ofReal r) m < ∞
  · suffices hD : radonSumConst μ m I r ≤ (radonVectorConst r α β lam C₀ Cinf : ℝ≥0∞) from
      (eLpNorm_sum_measureConv_le_radonSumConst I (by linarith) hfm hfin).trans
        (mul_le_mul_left hD _)
    have hboot := radonSumConst_sq_le (m := m) hα hβ hlam hC₀ hCinf hs_pos hs_lac hρ
      hlow hhigh₁ hhigh₂ I hr
    have hD_fin : radonSumConst μ m I r ≠ ∞ :=
      (radonSumConst_le_card I (by linarith) |>.trans_lt (ENNReal.natCast_lt_top _)).ne
    set D : ℝ := (radonSumConst μ m I r).toReal
    have hD_nonneg : 0 ≤ D := ENNReal.toReal_nonneg
    have hD_eq : ENNReal.ofReal D = radonSumConst μ m I r := ENNReal.ofReal_toReal hD_fin
    set Lr : ℝ := 2 ^ (1 - 2 / r) * (Real.sqrt (2 * C₀ * Cinf)) ^ (2 / r) /
      (lam ^ (min α β / r) - 1)
    have hLr_pos : 0 < Lr := by
      have hlamκ : 1 < lam ^ (min α β / r) :=
        Real.one_lt_rpow hlam (div_pos (lt_min hα hβ) (by linarith))
      positivity
    rcases hr.eq_or_lt with rfl | hr2
    · have hD1 : radonSumConst μ m I 1 ≤ 1 := radonSumConst_one_le I
      have hsq_le : D ^ 2 ≤ 1 + 2 * D + 2 * Lr := by
        have hboot' : ENNReal.ofReal (D ^ 2) ≤ ENNReal.ofReal (1 + 2 * D + 2 * Lr) := by
          have h1 : radonSumConst μ m I (2 / 2) * (1 + 2 * radonSumConst μ m I 2) ≤
              1 * (1 + 2 * radonSumConst μ m I 2) :=
            mul_le_mul_left (by norm_num; exact hD1) _
          have h2 : 2 * ENNReal.ofReal Lr * radonSumConst μ m I (2 - 1) ^ ((2 - 1 : ℝ) / 2) ≤
              2 * ENNReal.ofReal Lr * 1 := by
            refine mul_le_mul_right ?_ _
            simpa [show (2 - 1 : ℝ) = 1 by ring] using
              ENNReal.rpow_le_rpow hD1 (by norm_num : (0 : ℝ) ≤ (2 - 1 : ℝ) / 2)
          have hle : radonSumConst μ m I 2 ^ (2 : ℝ) ≤
              1 + 2 * radonSumConst μ m I 2 + 2 * ENNReal.ofReal Lr :=
            hboot.trans ((add_le_add h1 h2).trans_eq (by ring))
          rw [← hD_eq, ENNReal.rpow_two, ← ENNReal.ofReal_pow hD_nonneg] at hle
          refine hle.trans_eq ?_
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add zero_le_one (by positivity),
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hboot'
      have hD_le : D ≤ 1 + Real.sqrt (2 + 2 * Lr) := by
        have := Real.le_sqrt_of_sq_le (show (D - 1) ^ 2 ≤ 2 + 2 * Lr by linarith)
        linarith
      have hL2 : Lr = Real.sqrt (2 * C₀ * Cinf) / (lam ^ (min α β / 2) - 1) := by
        dsimp only [Lr]; norm_num
      have hC2 : (radonVectorConst 2 α β lam C₀ Cinf : ℝ≥0∞) =
          ENNReal.ofReal (1 + Real.sqrt (2 + 2 * Lr)) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        congr 1
        simp only [radonVectorConst, ↓reduceIte, hL2]; rfl
      rw [← hD_eq, hC2]
      exact ENNReal.ofReal_le_ofReal hD_le
    · have hne2 : r ≠ 2 := hr2.ne'
      set q' : ℝ := (r / 2) / (r / 2 - 1)
      set r' : ℝ := r / (r - 1)
      set s' : ℝ := (r - 1) / (r - 2)
      set M₁ : ℝ := 2 * (q' / (q' - r')) ^ (1 / q')
      set M₂ : ℝ := (2 * (s' / (s' - r')) ^ (1 / s')) ^ ((r - 1) / r)
      have hr2_gt1 : 1 < r / 2 := by linarith
      have hrm1_gt1 : 1 < r - 1 := by linarith
      have hr_pos : 0 < r := by linarith
      have hrm1_pos : 0 < r - 1 := by linarith
      have hrm2_pos : 0 < r - 2 := by linarith
      have hq'r' : 0 < q' - r' := by
        dsimp only [q', r']
        have h1 : r / 2 - 1 > 0 := by linarith
        rw [sub_pos, div_lt_div_iff₀ hrm1_pos h1]; nlinarith
      have hs'r' : 0 < s' - r' := by
        dsimp only [s', r']
        rw [sub_pos, div_lt_div_iff₀ hrm1_pos hrm2_pos]; nlinarith
      have hM₁_pos : 0 < M₁ := by dsimp only [M₁, q']; positivity
      have hM₂_pos : 0 < M₂ := by dsimp only [M₂, s']; positivity
      have hexp1 : r' / q' = (r - 2) / (r - 1) := by dsimp only [r', q']; field_simp
      have hexp2 : (r' / s') * ((r - 1) / r) = (r - 2) / (r - 1) := by
        dsimp only [r', s']; have := hr_pos.ne'; have := hrm1_pos.ne'; have := hrm2_pos.ne'
        field_simp
      have hinterp1 : radonSumConst μ m I (r / 2) ≤
          ENNReal.ofReal M₁ * radonSumConst μ m I r ^ ((r - 2) / (r - 1)) := by
        have h1 := radonSumConst_interp_le (μ := μ) (r := r) m I hr2_gt1 (by linarith)
        dsimp only at h1
        change radonSumConst μ m I (r / 2) ≤
          2 * ENNReal.ofReal ((q' / (q' - r')) ^ (1 / q')) * radonSumConst μ m I r ^ (r' / q') at h1
        rw [hexp1] at h1
        refine h1.trans_eq ?_
        congr 2; dsimp only [M₁]; rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      have hinterp2 : radonSumConst μ m I (r - 1) ^ ((r - 1) / r) ≤
          ENNReal.ofReal M₂ * radonSumConst μ m I r ^ ((r - 2) / (r - 1)) := by
        have h1 := radonSumConst_interp_le (μ := μ) (r := r) m I hrm1_gt1 (by linarith)
        have h1' : radonSumConst μ m I (r - 1) ≤
            2 * ENNReal.ofReal ((s' / (s' - r')) ^ (1 / s')) *
              radonSumConst μ m I r ^ (r' / s') := by
          simpa only [s', r', show r - 1 - 1 = r - 2 by ring] using h1
        have h2 := ENNReal.rpow_le_rpow h1' (div_nonneg hrm1_pos.le hr_pos.le)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hrm1_pos.le hr_pos.le),
          ← ENNReal.rpow_mul, hexp2] at h2
        refine h2.trans_eq ?_
        congr 1; dsimp only [M₂]
        rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (div_nonneg hrm1_pos.le hr_pos.le)]
      have hD_boot : D ^ 2 ≤ M₁ * D ^ ((r - 2) / (r - 1)) * (1 + 2 * D) +
          2 * Lr * M₂ * D ^ ((r - 2) / (r - 1)) := by
        have hle : radonSumConst μ m I r ^ (2 : ℝ) ≤
            (ENNReal.ofReal M₁ * radonSumConst μ m I r ^ ((r - 2) / (r - 1))) *
              (1 + 2 * radonSumConst μ m I r) +
            2 * ENNReal.ofReal Lr *
              (ENNReal.ofReal M₂ * radonSumConst μ m I r ^ ((r - 2) / (r - 1))) :=
          hboot.trans (add_le_add (mul_le_mul_left hinterp1 _) (mul_le_mul_right hinterp2 _))
        rw [← hD_eq, ENNReal.rpow_two, ← ENNReal.ofReal_pow hD_nonneg,
          ENNReal.ofReal_rpow_of_nonneg hD_nonneg (div_nonneg hrm2_pos.le hrm1_pos.le)] at hle
        have hrhs : (ENNReal.ofReal M₁ * ENNReal.ofReal (D ^ ((r - 2) / (r - 1)))) *
              (1 + 2 * ENNReal.ofReal D) +
            2 * ENNReal.ofReal Lr *
              (ENNReal.ofReal M₂ * ENNReal.ofReal (D ^ ((r - 2) / (r - 1)))) =
            ENNReal.ofReal (M₁ * D ^ ((r - 2) / (r - 1)) * (1 + 2 * D) +
              2 * Lr * M₂ * D ^ ((r - 2) / (r - 1))) := by
          rw [← ENNReal.ofReal_mul hM₁_pos.le, ← ENNReal.ofReal_ofNat (n := 2),
            ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul hM₂_pos.le,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
        rw [hrhs] at hle
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
      have hD_le_real : D ≤ max 1 ((3 * M₁ + 2 * Lr * M₂) ^ (r - 1)) := by
        by_cases hD1 : D ≤ 1
        · exact hD1.trans (le_max_left _ _)
        · push Not at hD1
          have hpow1 : D ^ ((r - 2) / (r - 1)) * (1 + 2 * D) ≤
              3 * D ^ ((2 * r - 3) / (r - 1)) := by
            have h12D : 1 + 2 * D ≤ 3 * D := by linarith
            calc D ^ ((r - 2) / (r - 1)) * (1 + 2 * D)
                ≤ D ^ ((r - 2) / (r - 1)) * (3 * D) :=
                  mul_le_mul_of_nonneg_left h12D (Real.rpow_nonneg hD_nonneg _)
              _ = 3 * (D ^ ((r - 2) / (r - 1)) * D ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
              _ = 3 * D ^ ((2 * r - 3) / (r - 1)) := by
                  rw [← Real.rpow_add (by linarith),
                    show (r - 2) / (r - 1) + 1 = (2 * r - 3) / (r - 1) by field_simp; ring]
          have hpow2 : D ^ ((r - 2) / (r - 1)) ≤ D ^ ((2 * r - 3) / (r - 1)) :=
            Real.rpow_le_rpow_of_exponent_le hD1.le
              (by rw [div_le_div_iff_of_pos_right hrm1_pos]; linarith)
          have hD_lin : D ^ 2 ≤ (3 * M₁ + 2 * Lr * M₂) * D ^ ((2 * r - 3) / (r - 1)) := by
            calc D ^ 2
                ≤ M₁ * (D ^ ((r - 2) / (r - 1)) * (1 + 2 * D)) +
                    2 * Lr * M₂ * D ^ ((r - 2) / (r - 1)) := by linarith
              _ ≤ M₁ * (3 * D ^ ((2 * r - 3) / (r - 1))) +
                    2 * Lr * M₂ * D ^ ((2 * r - 3) / (r - 1)) :=
                  add_le_add (mul_le_mul_of_nonneg_left hpow1 hM₁_pos.le)
                    (mul_le_mul_of_nonneg_left hpow2 (by positivity))
              _ = (3 * M₁ + 2 * Lr * M₂) * D ^ ((2 * r - 3) / (r - 1)) := by ring
          have hD_root : D ^ (1 / (r - 1)) ≤ 3 * M₁ + 2 * Lr * M₂ := by
            have hpow_pos : 0 < D ^ ((2 * r - 3) / (r - 1)) :=
              Real.rpow_pos_of_pos (by linarith) _
            have hmul : D ^ (1 / (r - 1)) * D ^ ((2 * r - 3) / (r - 1)) = D ^ 2 := by
              rw [← Real.rpow_add (by linarith),
                show 1 / (r - 1) + (2 * r - 3) / (r - 1) = (2 : ℝ) by field_simp; ring,
                Real.rpow_two]
            rw [← hmul] at hD_lin
            exact le_of_mul_le_mul_right hD_lin hpow_pos
          have hD_final : D ≤ (3 * M₁ + 2 * Lr * M₂) ^ (r - 1) := by
            calc D = (D ^ (1 / (r - 1))) ^ (r - 1) := by
                  rw [← Real.rpow_mul hD_nonneg, one_div_mul_cancel hrm1_pos.ne', Real.rpow_one]
              _ ≤ (3 * M₁ + 2 * Lr * M₂) ^ (r - 1) :=
                  Real.rpow_le_rpow (Real.rpow_nonneg hD_nonneg _) hD_root hrm1_pos.le
          exact hD_final.trans (le_max_right _ _)
      have hC_eq : (radonVectorConst r α β lam C₀ Cinf : ℝ≥0∞) =
          ENNReal.ofReal (max 1 ((3 * M₁ + 2 * Lr * M₂) ^ (r - 1))) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        congr 1
        simp only [radonVectorConst, hne2, ↓reduceIte]; rfl
      rw [← hD_eq, hC_eq]
      exact ENNReal.ofReal_le_ofReal hD_le_real
  · rw [not_lt, top_le_iff] at hfin
    rw [hfin, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr radonVectorConst_pos.ne')]
    exact le_top

/-- **Maximal estimates for convolutions with Radon measures** (Theorem `thm:main` /
`thm:radon-maximal`): for every `p ∈ (1, ∞]`, there exists a positive constant
`C(p; α, β, lam, C₀, Cinf)` independent of `G`, `m`, `μ`, `s`, and `ρ` such that
`‖⨆ n : ℤ, ‖f * μ n‖ₑ‖_{L^p(m)} ≤ C ‖f‖_{L^p(m)}` for every `m`-measurable function `f`. -/
theorem eLpNorm_iSup_measureConv_le_of_radon.{u}
    {α β lam C₀ Cinf : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 1 < lam) (hC₀ : 0 < C₀)
    (hCinf : 0 < Cinf) {p : ℝ≥0∞} (hp : 1 < p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {G : Type u} [AddCommGroup G] [TopologicalSpace G]
      [IsTopologicalAddGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      [MeasurableSub₂ G]
      {m : Measure G} [SigmaFinite m] [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop]
      [IsLocallyFiniteMeasure m] {μ : ℤ → Measure G}
      [∀ n, IsProbabilityMeasure (μ n)] [∀ n, (μ n).InnerRegular]
      {s : ℤ → ℝ} {ρ : PontryaginDual (Multiplicative G) → ℝ},
      (∀ n, 0 < s n) → (∀ n, lam * s n ≤ s (n + 1)) → (∀ χ, 0 ≤ ρ χ) →
      (∀ n χ, ‖1 - measureFourier (μ n) χ‖ ≤ C₀ * min 1 ((s n * ρ χ) ^ α)) →
      (∀ n χ, ‖measureFourier (μ n) χ‖ ≤ Cinf) →
      (∀ n χ, (s n * ρ χ) ^ β * ‖measureFourier (μ n) χ‖ ≤ Cinf) →
      ∀ {f : G → ℂ}, AEStronglyMeasurable f m →
      eLpNorm (fun x ↦ ⨆ n : ℤ, ‖measureConv f (μ n) x‖ₑ) p m ≤ C * eLpNorm f p m := by
  by_cases hp_top : p = ∞
  · subst hp_top
    refine ⟨1, one_pos, ?_⟩
    intro G _ _ _ _ _ _ _ m _ _ _ _ μ _ _ s ρ _ _ _ _ _ _ f hf
    have hsup_meas : AEStronglyMeasurable (fun x ↦ ⨆ n : ℤ, ‖measureConv f (μ n) x‖ₑ) m :=
      (aemeasurable_iSup_ennreal_countable fun n ↦
        (aestronglyMeasurable_measureConv (ν := μ n) hf).eNorm).aestronglyMeasurable
    rw [ENNReal.coe_one, one_mul, eLpNorm_exponent_top hsup_meas, eLpNorm_exponent_top hf]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hae : ∀ᵐ x ∂m, ∀ n : ℤ, ‖measureConv f (μ n) x‖ₑ ≤ eLpNormEssSup f m :=
      ae_all_iff.mpr fun n ↦ by
        have hle := eLpNorm_measureConv_le (ν := μ n) (m := m) (f := f) le_top
        rw [eLpNorm_exponent_top (aestronglyMeasurable_measureConv hf),
          eLpNorm_exponent_top hf] at hle
        exact ae_le_eLpNormEssSup.mono fun x hx ↦ hx.trans hle
    exact hae.mono fun x hx ↦ by simpa [eNorm_eq_self] using iSup_le hx
  · have hdual_range : ∀ {q : ℝ≥0∞}, 1 < q → q ≤ 2 →
        ∃ C : ℝ≥0, 0 < C ∧ ∀ {G : Type u} [AddCommGroup G] [TopologicalSpace G]
          [IsTopologicalAddGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
          [MeasurableSub₂ G]
          {m : Measure G} [SigmaFinite m] [m.IsAddRightInvariant] [m.InnerRegularCompactLTTop]
          [IsLocallyFiniteMeasure m] {μ : ℤ → Measure G}
          [∀ n, IsProbabilityMeasure (μ n)] [∀ n, (μ n).InnerRegular]
          {s : ℤ → ℝ} {ρ : PontryaginDual (Multiplicative G) → ℝ},
          (∀ n, 0 < s n) → (∀ n, lam * s n ≤ s (n + 1)) → (∀ χ, 0 ≤ ρ χ) →
          (∀ n χ, ‖1 - measureFourier (μ n) χ‖ ≤ C₀ * min 1 ((s n * ρ χ) ^ α)) →
          (∀ n χ, ‖measureFourier (μ n) χ‖ ≤ Cinf) →
          (∀ n χ, (s n * ρ χ) ^ β * ‖measureFourier (μ n) χ‖ ≤ Cinf) →
          ∀ {f : G → ℂ}, AEStronglyMeasurable f m →
          eLpNorm (fun x ↦ ⨆ n : ℤ, ‖measureConv f (μ n) x‖ₑ) q m ≤ C * eLpNorm f q m := by
      intro q hq1 hq2
      have hq_top : q ≠ ∞ := (hq2.trans_lt ENNReal.ofNat_lt_top).ne
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
      have hq_gt : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq1
      set r : ℝ := q.toReal / (q.toReal - 1)
      have hr_ge2 : 2 ≤ r := by
        have hq_le2 : q.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hq2
        dsimp only [r]; rw [le_div_iff₀ (sub_pos.mpr hq_gt)]; linarith
      obtain ⟨C, hC_pos, hC⟩ := eLpNorm_sum_measureConv_le_of_radon hα hβ hlam hC₀ hCinf hr_ge2
      refine ⟨C, hC_pos, ?_⟩
      intro G _ _ _ _ _ _ _ m _ _ _ _ μ _ _ s ρ hs_pos hs_lac hρ hlow hhigh₁ hhigh₂ f hf
      by_cases hf_fin : MemLp f q m
      · set q' : ℝ≥0∞ := ENNReal.ofReal r
        have hq'_ge1 : 1 ≤ q' := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
        have : Fact (1 ≤ q) := ⟨hq1.le⟩
        have : Fact (1 ≤ q') := ⟨hq'_ge1⟩
        have hconj : q.HolderConjugate q' := by
          rw [← ENNReal.ofReal_toReal hq_top]
          exact ennreal_holderConjugate_ofReal hq_gt (by linarith) (by
            dsimp only [r]; have := hq_pos.ne'; have := (sub_pos.mpr hq_gt).ne'; field_simp; ring)
        let μtilde : ℤ → Measure G := fun n ↦ (μ n).map Neg.neg
        have hlow' : ∀ n χ, ‖1 - measureFourier (μtilde n) χ‖ ≤ C₀ * min 1 ((s n * ρ χ) ^ α) :=
          fun n χ ↦ by
            rw [show μtilde n = (μ n).map Neg.neg from rfl, measureFourier_map_neg,
              show (1 : ℂ) - star (measureFourier (μ n) χ) =
                star (1 - measureFourier (μ n) χ) by simp,
              norm_star]
            exact hlow n χ
        have hhigh₁' : ∀ n χ, ‖measureFourier (μtilde n) χ‖ ≤ Cinf := fun n χ ↦ by
          dsimp only [μtilde]; rw [measureFourier_map_neg, norm_star]
          exact hhigh₁ n χ
        have hhigh₂' : ∀ n χ, (s n * ρ χ) ^ β * ‖measureFourier (μtilde n) χ‖ ≤ Cinf :=
          fun n χ ↦ by
            dsimp only [μtilde]; rw [measureFourier_map_neg, norm_star]
            exact hhigh₂ n χ
        let f_lp : Lp ℂ q m := hf_fin.toLp f
        have hfin_bound : ∀ N : ℕ,
            eLpNorm (fun x ↦ ⨆ n ∈ Finset.Icc (-N : ℤ) N, ‖measureConv f (μ n) x‖ₑ) q m ≤
              C * eLpNorm f q m := by
          intro N
          set I : Finset ℤ := Finset.Icc (-N : ℤ) N
          let S : I → (Lp ℂ q m →L[ℂ] Lp ℂ q m) := fun n ↦ measureConvLp hq_top (μ n.1) m
          let S_adj : I → (Lp ℂ q' m →L[ℂ] Lp ℂ q' m) := fun n ↦
            measureConvLp ENNReal.ofReal_ne_top (μtilde n.1) m
          have hadj : ∀ (n : I) (u : Lp ℂ q m) (v : Lp ℂ q' m),
              ∫ x, (S n u) x * v x ∂m = ∫ x, u x * (S_adj n v) x ∂m := fun n u v ↦
            integral_measureConvLp_mul hq_top ENNReal.ofReal_ne_top (μ n.1) m u v
          have hbound : ∀ g : I → Lp ℂ q' m,
              eLpNorm (fun x ↦ ∑ n : I, S_adj n (g n) x) q' m ≤
                (C : ℝ≥0∞) * eLpNorm (fun x ↦ ∑ n : I, ‖g n x‖ₑ) q' m := by
            intro g
            let g' : ℤ → G → ℂ := fun n x ↦ if hn : n ∈ I then g ⟨n, hn⟩ x else 0
            have hg'm : ∀ n ∈ I, AEStronglyMeasurable (g' n) m := fun n hn ↦ by
              simp only [g', hn, ↓reduceDIte]; exact Lp.aestronglyMeasurable _
            have hconv_ae : (fun x ↦ ∑ n : I, S_adj n (g n) x) =ᵐ[m]
                fun x ↦ ∑ n ∈ I, measureConv (g' n) (μtilde n) x := by
              have hae : ∀ n : I, (⇑(S_adj n (g n)) : G → ℂ) =ᵐ[m]
                  measureConv (g' n.1) (μtilde n.1) := fun n ↦
                (measureConvLp_ae_eq_measureConv (ν := μtilde n.1)
                    ENNReal.ofReal_ne_top (g n)).trans
                  (measureConv_congr_ae (ae_of_all _ fun x ↦ by simp [g', n.2]))
              filter_upwards [(Finset.univ : Finset I).eventually_all.mpr fun n _ ↦ hae n]
                with x hx
              rw [← Finset.sum_coe_sort I (fun n ↦ measureConv (g' n) (μtilde n) x)]
              exact Finset.sum_congr rfl fun n hn ↦ hx n hn
            have hsum_eq : (fun x ↦ ∑ n ∈ I, ‖g' n x‖ₑ) = fun x ↦ ∑ n : I, ‖g n x‖ₑ := by
              ext x; rw [← Finset.sum_coe_sort I (fun n ↦ ‖g' n x‖ₑ)]
              exact Finset.sum_congr rfl fun n _ ↦ by simp [g', n.2]
            rw [eLpNorm_congr_ae hconv_ae, ← hsum_eq]
            exact hC hs_pos hs_lac hρ hlow' hhigh₁' hhigh₂' I hg'm
          have hdual := eLpNorm_iSup_op_le_of_sum_adjoint_le S S_adj hadj hbound f_lp
          have hsup_ae : (fun x ↦ ⨆ n ∈ I, ‖measureConv f (μ n) x‖ₑ) =ᵐ[m]
              fun x ↦ ⨆ n : I, ‖S n f_lp x‖ₑ := by
            have hae : ∀ n : I, measureConv f (μ n.1) =ᵐ[m] ⇑(S n f_lp) := fun n ↦
              (measureConv_congr_ae hf_fin.coeFn_toLp.symm).trans
                (measureConvLp_ae_eq_measureConv (ν := μ n.1) hq_top f_lp).symm
            filter_upwards [(Finset.univ : Finset I).eventually_all.mpr fun n _ ↦ hae n]
              with x hx
            rw [iSup_subtype']
            exact iSup_congr fun n ↦ congrArg (‖·‖ₑ) (hx n (Finset.mem_univ n))
          rw [eLpNorm_congr_ae hsup_ae]
          exact hdual.trans_eq (congrArg _ (eLpNorm_congr_ae hf_fin.coeFn_toLp))
        let F : ℕ → G → ℝ≥0∞ := fun N x ↦ ⨆ n ∈ Finset.Icc (-N : ℤ) N, ‖measureConv f (μ n) x‖ₑ
        have hF_meas : ∀ N, AEMeasurable (F N) m := fun N ↦
          aemeasurable_iSup_ennreal_countable fun n ↦ by
            by_cases hn : n ∈ Finset.Icc (-N : ℤ) N
            · simp only [hn, iSup_pos]; exact (aestronglyMeasurable_measureConv hf).eNorm
            · simp [hn]
        have hF_mono : Monotone F := fun M N hMN x ↦
          iSup_le fun n ↦ iSup_le fun hn ↦
            le_iSup_of_le n (le_iSup_of_le (Finset.Icc_subset_Icc (by omega) (by omega) hn) le_rfl)
        have hF_sup : (fun x ↦ ⨆ n : ℤ, ‖measureConv f (μ n) x‖ₑ) = fun x ↦ ⨆ N : ℕ, F N x := by
          ext x
          refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun N ↦ iSup_le fun n ↦ iSup_le fun _ ↦
            le_iSup (fun k ↦ ‖measureConv f (μ k) x‖ₑ) n)
          exact le_iSup_of_le n.natAbs (le_iSup_of_le n (le_iSup_of_le
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) le_rfl))
        have hsup_meas : AEStronglyMeasurable (fun x ↦ ⨆ n : ℤ, ‖measureConv f (μ n) x‖ₑ) m :=
          (aemeasurable_iSup_ennreal_countable fun n ↦
            (aestronglyMeasurable_measureConv (ν := μ n) hf).eNorm).aestronglyMeasurable
        have hF_lint : ∀ N, ∫⁻ x, F N x ^ q.toReal ∂m ≤ (C * eLpNorm f q m) ^ q.toReal := fun N ↦ by
          have hN := ENNReal.rpow_le_rpow (hfin_bound N) hq_pos.le
          rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hq1).ne' hq_top
              (hF_meas N).aestronglyMeasurable,
            ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one,
            show (fun x ↦ ‖F N x‖ₑ ^ q.toReal) = fun x ↦ F N x ^ q.toReal by
              ext x; simp [eNorm_eq_self]] at hN
        have hsup_lint : ∫⁻ x, (⨆ n : ℤ, ‖measureConv f (μ n) x‖ₑ) ^ q.toReal ∂m ≤
            (C * eLpNorm f q m) ^ q.toReal := by
          have hpow_eq : (fun x ↦ (⨆ n : ℤ, ‖measureConv f (μ n) x‖ₑ) ^ q.toReal) =
              fun x ↦ ⨆ N : ℕ, F N x ^ q.toReal := by
            ext x; rw [congrFun hF_sup x]
            exact Monotone.map_iSup_of_continuousAt
              (f := fun a : ℝ≥0∞ ↦ a ^ q.toReal) (g := fun N : ℕ ↦ F N x)
              ENNReal.continuous_rpow_const.continuousAt
              (fun _ _ hab ↦ ENNReal.rpow_le_rpow hab hq_pos.le)
              (ENNReal.zero_rpow_of_pos hq_pos)
          rw [hpow_eq, lintegral_iSup' (fun N ↦ (hF_meas N).pow_const q.toReal)
            (ae_of_all _ fun x _ _ hMN ↦ ENNReal.rpow_le_rpow (hF_mono hMN x) hq_pos.le)]
          exact iSup_le hF_lint
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hq1).ne' hq_top hsup_meas]
        simp only [eNorm_eq_self]
        refine (ENNReal.rpow_le_rpow hsup_lint (one_div_nonneg.mpr hq_pos.le)).trans_eq ?_
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
      · have htop : eLpNorm f q m = ∞ := by
          by_contra hne; exact hf_fin (memLp_iff.mpr (lt_top_iff_ne_top.mpr hne))
        rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hC_pos.ne')]; exact le_top
    by_cases hp2 : p ≤ 2
    · exact hdual_range hp hp2
    · have hp2_lt : 2 < p := not_le.mp hp2
      obtain ⟨C₂, hC₂_pos, hC₂⟩ := hdual_range ENNReal.one_lt_two le_rfl
      set M : ℝ := 2 * (p.toReal / (p.toReal - 2)) ^ (1 / p.toReal) * (C₂ : ℝ) ^ (2 / p.toReal)
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
      have hp_sub : 0 < p.toReal - 2 :=
        sub_pos.mpr (by simpa using ENNReal.toReal_strict_mono hp_top hp2_lt)
      have hM_pos : 0 < M := by positivity
      let C_M : ℝ≥0 := ⟨M, hM_pos.le⟩
      have hC_M_pos : 0 < C_M := NNReal.coe_pos.mp hM_pos
      refine ⟨C_M, hC_M_pos, ?_⟩
      intro G _ _ _ _ _ _ _ m _ _ _ _ μ _ _ s ρ hs_pos hs_lac hρ hlow hhigh₁ hhigh₂ f hf
      by_cases hf_fin : MemLp f p m
      · have hint := eLpNorm_iSup_measureConv_interp μ m one_le_two hp2_lt hp_top
          (C₀ := C₂) (fun g hg ↦ hC₂ hs_pos hs_lac hρ hlow hhigh₁ hhigh₂ hg.aestronglyMeasurable)
          hf_fin
        refine hint.trans_eq ?_
        congr 1
        have hCM_eq : (C_M : ℝ≥0∞) = ENNReal.ofReal M := by
          rw [← ENNReal.ofReal_coe_nnreal]; rfl
        rw [hCM_eq, ENNReal.toReal_ofNat]
        dsimp only [M]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat, ← ENNReal.ofReal_coe_nnreal (p := C₂),
          ← ENNReal.ofReal_rpow_of_nonneg C₂.coe_nonneg (by positivity)]
      · have htop : eLpNorm f p m = ∞ := by
          by_contra hne; exact hf_fin (memLp_iff.mpr (lt_top_iff_ne_top.mpr hne))
        rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hC_M_pos.ne')]; exact le_top

end UniformAndMaximal

end

end MeasureTheory
