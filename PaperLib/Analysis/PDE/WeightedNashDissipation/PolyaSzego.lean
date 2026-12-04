module

public import PaperLib.Analysis.PDE.WeightedNashDissipation.Dissipation
public import PaperLib.Analysis.PDE.WeightedNashDissipation.PiecewiseAffine
public import PaperLib.Analysis.PDE.WeightedNashDissipation.Rearrangement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Weighted Pólya–Szegő, General Weighted Nash Inequality, and Sharpness Witnesses

This module completes the one-dimensional weighted Nash theory by proving:
1. **Weighted Pólya–Szegő and unconditional weighted Nash inequalities**
   (`TauCeti.PDE.weighted_polyaSzego_levelwise`, `TauCeti.PDE.weighted_nash_of_rearrangement`,
   `TauCeti.PDE.weighted_nash_inequality`): for any nonnegative $C^1$ function $\varphi$ with
   $\varphi r, \varphi^2 r, (\varphi')^2 r \in L^1(\mathbb{R})$, proved via compact trapezoidal
   cutoffs, uniform piecewise-affine approximation, and 1D weighted Pólya–Szegő rearrangement,
   $$\int_{\mathbb{R}} \varphi(x)^2 r(x)\,dx
     \le \frac{2}{\theta}\Bigl(\int_{\mathbb{R}} \varphi(x) r(x)\,dx\Bigr)^2
       + 8 C_1 \max(1, \theta^2) \int_{\mathbb{R}} \varphi'(x)^2 r(x)\,dx.$$
2. **Witnesses** (`TauCeti.PDE.logisticWeight`, `TauCeti.PDE.logisticWeight_doubleCumul_le`):
   the explicit logistic weight $r(x) = e^x / (1 + e^x)$ satisfying the cumulative growth
   condition with an explicit constant $C_1$, plus negative sharpness counterexamples showing
   failure when the weight violates the quadratic cumulative bound or when $\rho$ is not a
   supersolution.

## Main declarations

* `TauCeti.PDE.weighted_polyaSzego_levelwise`, `TauCeti.PDE.weighted_nash_of_rearrangement`:
  weighted Pólya–Szegő and rearrangement-based weighted Nash inequalities.
* `TauCeti.PDE.weighted_nash_inequality`: unconditional general 1D weighted Nash inequality for
  nonnegative $C^1$ functions in $L^1(r) \cap L^2(r) \cap H^1(r)$.
* `TauCeti.PDE.logisticWeight`, `TauCeti.PDE.logisticWeight_doubleCumul_le`,
  `TauCeti.PDE.logisticWeight_nash_antitone`: explicit positive weight witness.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped Real BigOperators

/-! ### 1. Piecewise-affine 1D weighted rearrangement and Pólya–Szegő -/

section WeightedPolyaSzego

/-- Level-set preimage containment on a non-flat affine segment. -/
theorem affine_segment_level_recip {a b y₀ y₁ t : ℝ} (hab : a < b)
    (ht : t ∈ Ioo (min y₀ y₁) (max y₀ y₁)) :
    let s : ℝ := (y₁ - y₀) / (b - a)
    a < a + (t - y₀) / s ∧ a + (t - y₀) / s < b := by
  intro s
  have hba : 0 < b - a := sub_pos.mpr hab
  have hne : y₀ ≠ y₁ := by
    intro h
    rw [h, min_self, max_self] at ht
    exact absurd ht.1 ht.2.not_gt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at ht
    have hs_pos : 0 < s := div_pos (sub_pos.mpr hlt) hba
    have h1 : 0 < (t - y₀) / s := div_pos (sub_pos.mpr ht.1) hs_pos
    have h2 : (t - y₀) / s < b - a := by
      have : (t - y₀) / s < (y₁ - y₀) / s :=
        div_lt_div_of_pos_right (sub_lt_sub_right ht.2 y₀) hs_pos
      have hfull : (y₁ - y₀) / s = b - a := by
        dsimp only [s]
        field_simp [hne.symm, hba.ne']
      linarith
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right hgt.le, max_eq_left hgt.le] at ht
    have hs_neg : s < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hgt) hba
    have h1 : 0 < (t - y₀) / s := div_pos_of_neg_of_neg (sub_neg.mpr ht.2) hs_neg
    have h2 : (t - y₀) / s < b - a := by
      have hneg_pos : 0 < -s := neg_pos.mpr hs_neg
      have hnum : y₀ - t < y₀ - y₁ := by linarith [ht.1]
      have : (t - y₀) / s < (y₀ - y₁) / (-s) := by
        rw [show (t - y₀) / s = (y₀ - t) / (-s) by rw [← neg_div_neg_eq, neg_sub]]
        exact div_lt_div_of_pos_right hnum hneg_pos
      have hfull : (y₀ - y₁) / (-s) = b - a := by
        dsimp only [s]
        field_simp [hne.symm, hba.ne']
        ring
      linarith
    exact ⟨by linarith, by linarith⟩

private lemma integrableOn_finset_sum_mem {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    {s : Set ℝ} (hf : ∀ i ∈ S, IntegrableOn (f i) s) :
    IntegrableOn (fun x ↦ ∑ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a S')
    have hS'_int := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hadd : IntegrableOn (fun x ↦ f a x + ∑ i ∈ S', f i x) s := ha_int.add hS'_int
    simpa only [Finset.sum_insert ha] using hadd

private lemma integral_finset_sum_mem {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    {s : Set ℝ} (hf : ∀ i ∈ S, IntegrableOn (f i) s) :
    ∫ x in s, ∑ i ∈ S, f i x = ∑ i ∈ S, ∫ x in s, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a S')
    have hfS' : ∀ i ∈ S', IntegrableOn (f i) s := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hS'_int := integrableOn_finset_sum_mem S' hfS'
    have hadd := integral_add ha_int hS'_int
    have hih := ih hfS'
    simpa [Finset.sum_insert ha, Pi.add_apply] using hadd.trans (congrArg _ hih)

/-- **1D Weighted Pólya–Szegő inequality for finite-branch functions**
(`e.PolyaSzego`): let $r \ge 0$ be monotone increasing. Suppose $\varphi$ and $\psi$ have
non-critical branches $(I_i, x_{\mathrm{inv}}(i, \cdot))$ ($i \in S$ finite) and $y_{\mathrm{inv}}$
on $(0, M)$ satisfying the level-set energy identities, the branch-ordering condition
$y_{\mathrm{inv}}(t) \le x_{\mathrm{inv}}(i, t)$ for at least one active branch at level $t$, and
the differentiated superlevel mass identity
$r(y_{\mathrm{inv}}(t)) / |\psi'(y_{\mathrm{inv}}(t))| =
\sum_{i \in S_t} r(x_i(t)) / |\varphi'(x_i(t))|$.
Then:
$$\int_{\mathbb{R}} \psi'(x)^2 r(x)\,dx \le \int_{\mathbb{R}} \varphi'(x)^2 r(x)\,dx.$$ -/
theorem weighted_polyaSzego_levelwise {ι : Type*} (S : Finset ι)
    {r : ℝ → ℝ} (hr_mono : Monotone r) (hr_nonneg : ∀ x, 0 ≤ r x)
    {M : ℝ} {a b : ι → ℝ} {φ ψ : ℝ → ℝ}
    {x_inv : ι → ℝ → ℝ} {y_inv : ℝ → ℝ}
    {I_t : ι → Set ℝ}
    (hx_deriv_pos : ∀ i ∈ S, ∀ t ∈ I_t i, 0 < |deriv φ (x_inv i t)|)
    (hφ_energy : ∑ i ∈ S, ∫ x in a i..b i, deriv φ x ^ 2 * r x ≤
      ∫ x, deriv φ x ^ 2 * r x)
    (hφ_branch : ∀ i ∈ S,
      ∫ x in a i..b i, deriv φ x ^ 2 * r x =
        ∫ t in Ioo 0 M, (I_t i).indicator (fun s ↦ |deriv φ (x_inv i s)| * r (x_inv i s)) t)
    (hy_deriv_pos : ∀ t ∈ Ioo 0 M, 0 < |deriv ψ (y_inv t)|)
    (hψ_energy : ∫ x, deriv ψ x ^ 2 * r x =
      ∫ t in Ioo 0 M, |deriv ψ (y_inv t)| * r (y_inv t))
    (hy_le : ∀ t ∈ Ioo 0 M, ∃ i ∈ S, t ∈ I_t i ∧ y_inv t ≤ x_inv i t)
    (hmass_deriv : ∀ t ∈ Ioo 0 M,
      r (y_inv t) / |deriv ψ (y_inv t)| =
        ∑ i ∈ S, (I_t i).indicator (fun s ↦ r (x_inv i s) / |deriv φ (x_inv i s)|) t)
    (hψ_level_int : IntegrableOn (fun t ↦ |deriv ψ (y_inv t)| * r (y_inv t)) (Ioo 0 M))
    (hφ_level_int : ∀ i ∈ S,
      IntegrableOn (fun t ↦ (I_t i).indicator (fun s ↦ |deriv φ (x_inv i s)| * r (x_inv i s)) t)
        (Ioo 0 M)) :
    ∫ x, deriv ψ x ^ 2 * r x ≤ ∫ x, deriv φ x ^ 2 * r x := by
  classical
  have hpt : ∀ t ∈ Ioo 0 M,
      |deriv ψ (y_inv t)| * r (y_inv t) ≤
        ∑ i ∈ S, (I_t i).indicator (fun s ↦ |deriv φ (x_inv i s)| * r (x_inv i s)) t := by
    intro t ht
    obtain ⟨i₀, hi₀S, hi₀_mem, hy_le_i₀⟩ := hy_le t ht
    have hψ_pos : 0 < |deriv ψ (y_inv t)| := hy_deriv_pos t ht
    have hry_nn : 0 ≤ r (y_inv t) := hr_nonneg (y_inv t)
    let S_t : Finset ι := S.filter (fun i ↦ t ∈ I_t i)
    have hr_sum_ge : r (y_inv t) ≤ ∑ i ∈ S_t, r (x_inv i t) := by
      have hi₀_St : i₀ ∈ S_t := Finset.mem_filter.mpr ⟨hi₀S, hi₀_mem⟩
      have hsingle : r (y_inv t) ≤ r (x_inv i₀ t) := hr_mono hy_le_i₀
      have hterm : r (x_inv i₀ t) ≤ ∑ i ∈ S_t, r (x_inv i t) :=
        Finset.single_le_sum (fun i _ ↦ hr_nonneg (x_inv i t)) hi₀_St
      exact hsingle.trans hterm
    have hcs := finset_sq_sum_le_sum_mul_sum_div S_t
      (w := fun i ↦ r (x_inv i t))
      (a := fun i ↦ |deriv φ (x_inv i t)|)
      (fun i _ ↦ hr_nonneg _)
      (fun i hi ↦ hx_deriv_pos i (Finset.mem_filter.mp hi).1 t (Finset.mem_filter.mp hi).2)
    have hden_eq : ∑ i ∈ S_t, r (x_inv i t) / |deriv φ (x_inv i t)| =
        r (y_inv t) / |deriv ψ (y_inv t)| := by
      rw [hmass_deriv t ht, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hmem
      · simp [indicator_of_mem hmem]
      · simp [indicator_of_notMem hmem]
    have hnum_eq : ∑ i ∈ S_t, r (x_inv i t) * |deriv φ (x_inv i t)| =
        ∑ i ∈ S, (I_t i).indicator (fun s ↦ |deriv φ (x_inv i s)| * r (x_inv i s)) t := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hmem
      · rw [indicator_of_mem hmem]; ring
      · rw [indicator_of_notMem hmem]
    rw [hden_eq, hnum_eq] at hcs
    have hsq_le : r (y_inv t) ^ 2 ≤ (∑ i ∈ S_t, r (x_inv i t)) ^ 2 := by
      have hnn : 0 ≤ ∑ i ∈ S_t, r (x_inv i t) := Finset.sum_nonneg fun i _ ↦ hr_nonneg (x_inv i t)
      nlinarith
    have hstep : r (y_inv t) ^ 2 ≤
        (∑ i ∈ S, (I_t i).indicator (fun s ↦ |deriv φ (x_inv i s)| * r (x_inv i s)) t) *
          (r (y_inv t) / |deriv ψ (y_inv t)|) := hsq_le.trans hcs
    rcases eq_or_lt_of_le hry_nn with hry_zero | hry_pos
    · rw [← hry_zero, mul_zero]
      exact Finset.sum_nonneg fun i _ ↦ indicator_nonneg
        (fun _ _ ↦ mul_nonneg (abs_nonneg _) (hr_nonneg _)) t
    · have hmul_pos : 0 < r (y_inv t) / |deriv ψ (y_inv t)| := div_pos hry_pos hψ_pos
      have hdiv_le : r (y_inv t) ^ 2 / (r (y_inv t) / |deriv ψ (y_inv t)|) ≤
          ∑ i ∈ S, (I_t i).indicator (fun s ↦ |deriv φ (x_inv i s)| * r (x_inv i s)) t :=
        (div_le_iff₀ hmul_pos).mpr hstep
      have hsimp : r (y_inv t) ^ 2 / (r (y_inv t) / |deriv ψ (y_inv t)|) =
          |deriv ψ (y_inv t)| * r (y_inv t) := by
        field_simp [hry_pos.ne', hψ_pos.ne']
      rwa [hsimp] at hdiv_le
  have hsum_int : IntegrableOn
      (fun t ↦ ∑ i ∈ S, (I_t i).indicator (fun s ↦ |deriv φ (x_inv i s)| * r (x_inv i s)) t)
      (Ioo 0 M) := integrableOn_finset_sum_mem S hφ_level_int
  have hint_le : ∫ t in Ioo 0 M, |deriv ψ (y_inv t)| * r (y_inv t) ≤
      ∫ t in Ioo 0 M,
        ∑ i ∈ S, (I_t i).indicator (fun s ↦ |deriv φ (x_inv i s)| * r (x_inv i s)) t :=
    setIntegral_mono_on hψ_level_int hsum_int measurableSet_Ioo hpt
  have hsum_comm :
      ∫ t in Ioo 0 M,
        ∑ i ∈ S, (I_t i).indicator (fun s ↦ |deriv φ (x_inv i s)| * r (x_inv i s)) t =
      ∑ i ∈ S, ∫ t in Ioo 0 M,
        (I_t i).indicator (fun s ↦ |deriv φ (x_inv i s)| * r (x_inv i s)) t :=
    integral_finset_sum_mem S hφ_level_int
  calc ∫ x, deriv ψ x ^ 2 * r x
      = ∫ t in Ioo 0 M, |deriv ψ (y_inv t)| * r (y_inv t) := hψ_energy
    _ ≤ ∑ i ∈ S, ∫ t in Ioo 0 M,
          (I_t i).indicator (fun s ↦ |deriv φ (x_inv i s)| * r (x_inv i s)) t := by
        linarith [hint_le, hsum_comm]
    _ = ∑ i ∈ S, ∫ x in a i..b i, deriv φ x ^ 2 * r x := by
        refine Finset.sum_congr rfl fun i hi ↦ (hφ_branch i hi).symm
    _ ≤ ∫ x, deriv φ x ^ 2 * r x := hφ_energy

/-- **Weighted Nash inequality for functions admitting a regular decreasing rearrangement**
(`e.Nashish`): whenever $\varphi \ge 0$ admits an antitone $C^1$ equimeasurable rearrangement
$\psi$ satisfying the Pólya–Szegő Dirichlet energy bound
$\int_{\mathbb{R}} (\psi')^2 r \le \int_{\mathbb{R}} (\varphi')^2 r$, the weighted Nash
inequality holds directly for $\varphi$ with the exact same constants $2/\theta$ and
$8 C_1 \max(1, \theta^2)$. -/
theorem weighted_nash_of_rearrangement {r φ ψ : ℝ → ℝ} {r_pos C₁ θ : ℝ}
    (hr_mono : Monotone r) (hrc : Continuous r) (hr_nonneg : ∀ x, 0 ≤ r x)
    (hr_top : Tendsto r atTop (𝓝 r_pos)) (hr_pos_gt : 0 < r_pos)
    (hr_int₀ : IntegrableOn r (Iic 0))
    (hR_int : ∀ x, IntegrableOn (weightCumul r) (Iic x))
    (hC₁ : 0 ≤ C₁)
    (hr_growth : ∀ x, weightDoubleCumul r x ≤ C₁ * max 1 (weightCumul r x ^ 2) * r x)
    (hθ : 0 < θ)
    (hψ_anti : Antitone ψ) (hψ_nonneg : ∀ x, 0 ≤ ψ x)
    (hψ_c1 : ContDiff ℝ 1 ψ)
    (hψ_r_int : Integrable (fun x ↦ ψ x * r x))
    (hψ2_r_int : Integrable (fun x ↦ ψ x ^ 2 * r x))
    (hψ'2_r_int : Integrable (fun x ↦ deriv ψ x ^ 2 * r x))
    (hmass_eq : ∫ x, ψ x * r x = ∫ x, φ x * r x)
    (hl2_eq : ∫ x, ψ x ^ 2 * r x = ∫ x, φ x ^ 2 * r x)
    (hpolya : ∫ x, deriv ψ x ^ 2 * r x ≤ ∫ x, deriv φ x ^ 2 * r x) :
    ∫ x, φ x ^ 2 * r x ≤
      (2 / θ) * (∫ x, φ x * r x) ^ 2 +
        8 * C₁ * max 1 (θ ^ 2) * ∫ x, deriv φ x ^ 2 * r x := by
  have hanti := weighted_nash_antitone hr_mono hrc hr_nonneg hr_top hr_pos_gt hr_int₀ hR_int hC₁
    hr_growth hθ hψ_anti hψ_nonneg hψ_c1 hψ_r_int hψ2_r_int hψ'2_r_int
  rw [hl2_eq, hmass_eq] at hanti
  have hcm : 0 ≤ 8 * C₁ * max 1 (θ ^ 2) := by
    have h1 : (0 : ℝ) ≤ max 1 (θ ^ 2) := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hmul : 8 * C₁ * max 1 (θ ^ 2) * ∫ x, deriv ψ x ^ 2 * r x ≤
      8 * C₁ * max 1 (θ ^ 2) * ∫ x, deriv φ x ^ 2 * r x :=
    mul_le_mul_of_nonneg_left hpolya hcm
  linarith

private def uniformGrid (a b : ℝ) (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  a + (j.val : ℝ) * ((b - a) / (N : ℝ))

private lemma strictMono_uniformGrid {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) :
    StrictMono (uniformGrid a b N) := fun i j hij ↦ by
  unfold uniformGrid
  have hh : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
  nlinarith

private def uniformInterp (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) (z : ℝ) : ℝ :=
  if z ≤ a ∨ b ≤ z then 0
  else
    let h : ℝ := (b - a) / (N : ℝ)
    let k : ℕ := min (N - 1) ⌊(z - a) / h⌋₊
    let x₀ : ℝ := a + (k : ℝ) * h
    let x₁ : ℝ := a + ((k + 1 : ℕ) : ℝ) * h
    f x₀ + ((f x₁ - f x₀) / h) * (z - x₀)

private lemma uniformGrid_sub_a_div {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    (j : Fin (N + 1)) :
    (uniformGrid a b N j - a) / ((b - a) / (N : ℝ)) = (j.val : ℝ) := by
  have hh : (b - a) / (N : ℝ) ≠ 0 :=
    (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)).ne'
  unfold uniformGrid
  rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hh]

private lemma uniformInterp_eq_affine {f : ℝ → ℝ} {a b : ℝ} {N : ℕ}
    (hab : a < b) (hN : 0 < N) (hfa : f a = 0) (hfb : f b = 0)
    (i : Fin N) {z : ℝ} (hz : z ∈ Icc (uniformGrid a b N i.castSucc) (uniformGrid a b N i.succ)) :
    uniformInterp f a b N z =
      f (uniformGrid a b N i.castSucc) +
        ((f (uniformGrid a b N i.succ) - f (uniformGrid a b N i.castSucc)) /
          (uniformGrid a b N i.succ - uniformGrid a b N i.castSucc)) *
        (z - uniformGrid a b N i.castSucc) := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  set h : ℝ := (b - a) / (N : ℝ)
  have hh : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have hstep : uniformGrid a b N i.succ - uniformGrid a b N i.castSucc = h := by
    unfold uniformGrid
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  rw [hstep]
  have hge_a : a ≤ uniformGrid a b N i.castSucc := by
    unfold uniformGrid; nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
  have hle_b : uniformGrid a b N i.succ ≤ b := by
    unfold uniformGrid
    have hle : ((i.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr i.isLt
    have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ (b - a) hN_ne
    simp only [Fin.val_succ]; nlinarith
  rcases eq_or_lt_of_le hz.1 with rfl | hz_gt
  · rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi0 | hi_pos
    · have hx0 : uniformGrid a b N i.castSucc = a := by
        unfold uniformGrid; simp [← hi0]
      rw [hx0, hfa]; unfold uniformInterp; simp only [le_refl, true_or, ↓reduceIte]; ring
    · have hgt_a : a < uniformGrid a b N i.castSucc := by
        unfold uniformGrid; simp only [Fin.val_castSucc]
        have : (0 : ℝ) < (i.val : ℝ) := Nat.cast_pos.mpr hi_pos
        nlinarith
      have hlt_b : uniformGrid a b N i.castSucc < b := by linarith
      have hdiv := uniformGrid_sub_a_div hab hN i.castSucc
      simp only [Fin.val_castSucc] at hdiv
      have hmin : min (N - 1) ⌊(uniformGrid a b N i.castSucc - a) / h⌋₊ = i.val := by
        rw [hdiv, Nat.floor_natCast]; omega
      unfold uniformInterp
      simp only [not_le.mpr hgt_a, not_le.mpr hlt_b, or_self, ↓reduceIte]
      rw [show (b - a) / (N : ℝ) = h from rfl, hmin]
      have hx_eq : a + (i.val : ℝ) * h = uniformGrid a b N i.castSucc := by
        simp [uniformGrid, h]
      rw [hx_eq, sub_self, mul_zero, add_zero]
      ring
  · rcases eq_or_lt_of_le hz.2 with rfl | hz_lt
    · by_cases hlast : i.val + 1 = N
      · have hxb : uniformGrid a b N i.succ = b := by
          unfold uniformGrid; simp only [Fin.val_succ, hlast]
          have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ (b - a) hN_ne
          linarith
        rw [hxb, hfb]; unfold uniformInterp; simp only [le_refl, or_true, ↓reduceIte]
        have hdiff : b - uniformGrid a b N i.castSucc = h := by
          calc b - uniformGrid a b N i.castSucc
              = uniformGrid a b N i.succ - uniformGrid a b N i.castSucc := by nth_rw 1 [← hxb]
            _ = h := hstep
        rw [hdiff, div_mul_cancel₀ _ hh.ne']; ring
      · have hlt_N : i.val + 1 < N := lt_of_le_of_ne i.isLt hlast
        have hgt_a : a < uniformGrid a b N i.succ := hge_a.trans_lt hz_gt
        have hlt_b : uniformGrid a b N i.succ < b := by
          unfold uniformGrid; simp only [Fin.val_succ]
          have hlt' : ((i.val + 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hlt_N
          have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ (b - a) hN_ne
          nlinarith
        have hdiv := uniformGrid_sub_a_div hab hN i.succ
        simp only [Fin.val_succ] at hdiv
        have hmin : min (N - 1) ⌊(uniformGrid a b N i.succ - a) / h⌋₊ = i.val + 1 := by
          rw [hdiv, Nat.floor_natCast]; omega
        unfold uniformInterp
        simp only [not_le.mpr hgt_a, not_le.mpr hlt_b, or_self, ↓reduceIte]
        rw [show (b - a) / (N : ℝ) = h from rfl, hmin]
        have hx_eq : a + ((i.val + 1 : ℕ) : ℝ) * h = uniformGrid a b N i.succ := by
          simp [uniformGrid, h]
        rw [hx_eq, sub_self, mul_zero, add_zero, hstep, div_mul_cancel₀ _ hh.ne']
        ring
    · have hgt_a : a < z := hge_a.trans_lt hz_gt
      have hlt_b : z < b := hz_lt.trans_le hle_b
      have hlo : (i.val : ℝ) ≤ (z - a) / h := by
        rw [le_div_iff₀ hh]; unfold uniformGrid at hz_gt; simp only [Fin.val_castSucc] at hz_gt
        linarith
      have hhi : (z - a) / h < ((i.val + 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hh]; unfold uniformGrid at hz_lt; simp only [Fin.val_succ] at hz_lt
        linarith
      have hfl : ⌊(z - a) / h⌋₊ = i.val := by
        have h1 : i.val ≤ ⌊(z - a) / h⌋₊ := Nat.le_floor hlo
        have h2 : ⌊(z - a) / h⌋₊ < i.val + 1 :=
          (Nat.floor_lt (div_nonneg (sub_nonneg.mpr hgt_a.le) hh.le)).mpr hhi
        omega
      have hmin : min (N - 1) ⌊(z - a) / h⌋₊ = i.val := by rw [hfl]; omega
      unfold uniformInterp
      simp only [not_le.mpr hgt_a, not_le.mpr hlt_b, or_self, ↓reduceIte]
      rw [show (b - a) / (N : ℝ) = h from rfl, hmin]
      have hx0_eq : a + (i.val : ℝ) * h = uniformGrid a b N i.castSucc := by
        simp [uniformGrid, h]
      have hx1_eq : a + ((i.val + 1 : ℕ) : ℝ) * h = uniformGrid a b N i.succ := by
        simp [uniformGrid, h]
      rw [hx0_eq, hx1_eq]

private lemma uniformInterp_at_grid {f : ℝ → ℝ} {a b : ℝ} {N : ℕ}
    (hab : a < b) (hN : 0 < N) (hfa : f a = 0) (hfb : f b = 0) (j : Fin (N + 1)) :
    uniformInterp f a b N (uniformGrid a b N j) = f (uniformGrid a b N j) := by
  by_cases hj : j.val < N
  · let i : Fin N := ⟨j.val, hj⟩
    have hi_eq : uniformGrid a b N i.castSucc = uniformGrid a b N j := rfl
    have hle := (strictMono_uniformGrid hab hN).monotone i.castSucc_le_succ
    have haff := uniformInterp_eq_affine hab hN hfa hfb i ⟨le_rfl, hle⟩
    rw [hi_eq, sub_self, mul_zero, add_zero] at haff
    exact haff
  · have hj_last : j = Fin.last N := by
      have hj_lt := j.isLt
      exact Fin.ext (by simp only [Fin.val_last]; omega)
    have hxb : uniformGrid a b N j = b := by
      rw [hj_last]; unfold uniformGrid; simp only [Fin.val_last]
      have := mul_div_cancel₀ (b - a) (Nat.cast_pos.mpr hN).ne'; linarith
    rw [hxb, hfb]; unfold uniformInterp; simp only [le_refl, or_true, ↓reduceIte]

private lemma continuous_uniformInterp {f : ℝ → ℝ} {a b : ℝ} {N : ℕ}
    (hab : a < b) (hN : 0 < N) (hfa : f a = 0) (hfb : f b = 0) :
    Continuous (uniformInterp f a b N) := by
  set x := uniformGrid a b N
  have hx : StrictMono x := strictMono_uniformGrid hab hN
  have hx0 : x 0 = a := by simp [x, uniformGrid]
  have hxN : x (Fin.last N) = b := by
    simp only [x, uniformGrid, Fin.val_last]
    have := mul_div_cancel₀ (b - a) (Nat.cast_pos.mpr hN).ne'; linarith
  have haff : ∀ i : Fin N, ∀ z ∈ Icc (x i.castSucc) (x i.succ),
      uniformInterp f a b N z = f (x i.castSucc) +
        ((f (x i.succ) - f (x i.castSucc)) / (x i.succ - x i.castSucc)) * (z - x i.castSucc) :=
    fun i _ hz ↦ uniformInterp_eq_affine hab hN hfa hfb i hz
  refine continuous_iff_continuousAt.mpr fun z ↦ continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
  · by_cases hza : z ≤ a
    · have hev : ∀ᶠ y in 𝓝[≤] z, uniformInterp f a b N y = 0 := by
        filter_upwards [self_mem_nhdsWithin] with y (hy : y ≤ z)
        unfold uniformInterp; simp only [hy.trans hza, true_or, ↓reduceIte]
      have hz0 : uniformInterp f a b N z = 0 := by
        unfold uniformInterp; simp only [hza, true_or, ↓reduceIte]
      exact continuousWithinAt_const.congr_of_eventuallyEq hev hz0
    · by_cases hzb : b < z
      · have hev : ∀ᶠ y in 𝓝[≤] z, uniformInterp f a b N y = 0 := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hzb)] with y (hy : b < y)
          unfold uniformInterp; simp only [hy.le, or_true, ↓reduceIte]
        have hz0 : uniformInterp f a b N z = 0 := by
          unfold uniformInterp; simp only [hzb.le, or_true, ↓reduceIte]
        exact continuousWithinAt_const.congr_of_eventuallyEq hev hz0
      · have hgt_a : x 0 < z := hx0.symm ▸ not_le.mp hza
        have hle_b : z ≤ x (Fin.last N) := hxN.symm ▸ not_lt.mp hzb
        have hne : (Finset.univ.filter fun j : Fin (N + 1) ↦ x j < z).Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hgt_a⟩⟩
        set j := (Finset.univ.filter fun j : Fin (N + 1) ↦ x j < z).max' hne
        have hj_lt : x j < z := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
        have hj_last : j < Fin.last N := by
          by_contra hge
          have heq : j = Fin.last N := le_antisymm (Fin.le_last j) (not_lt.mp hge)
          rw [heq] at hj_lt; linarith
        let i : Fin N := ⟨j.val, hj_last⟩
        have hz_le : z ≤ x i.succ := by
          by_contra hgt
          have hle_j : i.succ ≤ j := Finset.le_max'
            (Finset.univ.filter fun k : Fin (N + 1) ↦ x k < z) i.succ
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩)
          exact absurd (Fin.le_def.mp hle_j) (by simp [i])
        have hcont_aff : Continuous (fun y ↦ f (x i.castSucc) +
            ((f (x i.succ) - f (x i.castSucc)) / (x i.succ - x i.castSucc)) * (y - x i.castSucc)) :=
          continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
        refine hcont_aff.continuousWithinAt.congr_of_eventuallyEq ?_ (haff i z ⟨hj_lt.le, hz_le⟩)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hj_lt)] with y hy1 hy2
        exact haff i y ⟨hy2.le, hy1.trans hz_le⟩
  · by_cases hzb : b ≤ z
    · have hev : ∀ᶠ y in 𝓝[≥] z, uniformInterp f a b N y = 0 := by
        filter_upwards [self_mem_nhdsWithin] with y (hy : z ≤ y)
        unfold uniformInterp; simp only [hzb.trans hy, or_true, ↓reduceIte]
      have hz0 : uniformInterp f a b N z = 0 := by
        unfold uniformInterp; simp only [hzb, or_true, ↓reduceIte]
      exact continuousWithinAt_const.congr_of_eventuallyEq hev hz0
    · by_cases hza : z < a
      · have hev : ∀ᶠ y in 𝓝[≥] z, uniformInterp f a b N y = 0 := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hza)] with y (hy : y < a)
          unfold uniformInterp; simp only [hy.le, true_or, ↓reduceIte]
        have hz0 : uniformInterp f a b N z = 0 := by
          unfold uniformInterp; simp only [hza.le, true_or, ↓reduceIte]
        exact continuousWithinAt_const.congr_of_eventuallyEq hev hz0
      · have hge_a : x 0 ≤ z := hx0.symm ▸ not_lt.mp hza
        have hlt_b : z < x (Fin.last N) := hxN.symm ▸ not_le.mp hzb
        have hne : (Finset.univ.filter fun j : Fin (N + 1) ↦ x j ≤ z).Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hge_a⟩⟩
        set j := (Finset.univ.filter fun j : Fin (N + 1) ↦ x j ≤ z).max' hne
        have hj_le : x j ≤ z := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
        have hj_last : j < Fin.last N := by
          by_contra hge
          have heq : j = Fin.last N := le_antisymm (Fin.le_last j) (not_lt.mp hge)
          rw [heq] at hj_le; linarith
        let i : Fin N := ⟨j.val, hj_last⟩
        have hz_lt : z < x i.succ := by
          by_contra hge
          have hle_j : i.succ ≤ j := Finset.le_max'
            (Finset.univ.filter fun k : Fin (N + 1) ↦ x k ≤ z) i.succ
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)
          exact absurd (Fin.le_def.mp hle_j) (by simp [i])
        have hcont_aff : Continuous (fun y ↦ f (x i.castSucc) +
            ((f (x i.succ) - f (x i.castSucc)) / (x i.succ - x i.castSucc)) * (y - x i.castSucc)) :=
          continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
        refine hcont_aff.continuousWithinAt.congr_of_eventuallyEq ?_ (haff i z ⟨hj_le, hz_lt.le⟩)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hz_lt)] with y hy1 hy2
        exact haff i y ⟨hj_le.trans hy1, hy2.le⟩

private lemma uniformInterp_bounds {f : ℝ → ℝ} {a b M₀ M₁ : ℝ} {N : ℕ}
    (hab : a < b) (hN : 0 < N) (hM₀ : 0 ≤ M₀) (hf_nn : ∀ z, 0 ≤ f z) (hf_le : ∀ z, f z ≤ M₀)
    (hf_supp : ∀ z, z ≤ a ∨ b ≤ z → f z = 0)
    (hf_lip : ∀ u v, |f v - f u| ≤ M₁ * |v - u|) :
    (∀ z, 0 ≤ uniformInterp f a b N z ∧ uniformInterp f a b N z ≤ M₀) ∧
    (∀ z, |uniformInterp f a b N z - f z| ≤ 2 * M₁ * ((b - a) / (N : ℝ))) ∧
    (∀ i : Fin N, ∀ z ∈ Ioo (uniformGrid a b N i.castSucc) (uniformGrid a b N i.succ),
      deriv (uniformInterp f a b N) z =
        (f (uniformGrid a b N i.succ) - f (uniformGrid a b N i.castSucc)) /
          (uniformGrid a b N i.succ - uniformGrid a b N i.castSucc)) ∧
    (∀ z ∉ range (uniformGrid a b N), |deriv (uniformInterp f a b N) z| ≤ M₁) := by
  have hfa : f a = 0 := hf_supp a (Or.inl le_rfl)
  have hfb : f b = 0 := hf_supp b (Or.inr le_rfl)
  set x := uniformGrid a b N
  set h : ℝ := (b - a) / (N : ℝ)
  have hh : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have hx : StrictMono x := strictMono_uniformGrid hab hN
  have hx0 : x 0 = a := by simp [x, uniformGrid]
  have hxN : x (Fin.last N) = b := by
    simp only [x, uniformGrid, Fin.val_last]
    have := mul_div_cancel₀ (b - a) (Nat.cast_pos.mpr hN).ne'; linarith
  have hM₁_nn : 0 ≤ M₁ := by
    have h01 := hf_lip 0 1
    simp only [sub_zero, abs_one, mul_one] at h01
    exact (abs_nonneg _).trans h01
  have haff : ∀ i : Fin N, ∀ z ∈ Icc (x i.castSucc) (x i.succ),
      uniformInterp f a b N z = f (x i.castSucc) +
        ((f (x i.succ) - f (x i.castSucc)) / (x i.succ - x i.castSucc)) * (z - x i.castSucc) :=
    fun i _ hz ↦ uniformInterp_eq_affine hab hN hfa hfb i hz
  have hstep : ∀ i : Fin N, x i.succ - x i.castSucc = h := fun i ↦ by
    simp only [x, uniformGrid, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
  have hseg_of_mem : ∀ z, a < z → z < b → ∃ i : Fin N, z ∈ Icc (x i.castSucc) (x i.succ) := by
    intro z hza hzb
    have hne : (Finset.univ.filter fun j : Fin (N + 1) ↦ x j ≤ z).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hx0.symm ▸ hza.le⟩⟩
    set j := (Finset.univ.filter fun j : Fin (N + 1) ↦ x j ≤ z).max' hne
    have hj_le : x j ≤ z := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    have hj_lt : j < Fin.last N := by
      by_contra hge
      have heq : j = Fin.last N := le_antisymm (Fin.le_last j) (not_lt.mp hge)
      rw [heq, hxN] at hj_le; linarith
    refine ⟨⟨j.val, hj_lt⟩, hj_le, ?_⟩
    by_contra hgt
    have hle_j : (⟨j.val, hj_lt⟩ : Fin N).succ ≤ j := Finset.le_max'
      (Finset.univ.filter fun k : Fin (N + 1) ↦ x k ≤ z) (⟨j.val, hj_lt⟩ : Fin N).succ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_le.mp hgt).le⟩)
    exact absurd (Fin.le_def.mp hle_j) (by simp)
  have hderiv_seg : ∀ i : Fin N, ∀ z ∈ Ioo (x i.castSucc) (x i.succ),
      deriv (uniformInterp f a b N) z =
        (f (x i.succ) - f (x i.castSucc)) / (x i.succ - x i.castSucc) := by
    intro i z hz
    have hev : ∀ᶠ y in 𝓝 z, uniformInterp f a b N y = f (x i.castSucc) +
        ((f (x i.succ) - f (x i.castSucc)) / (x i.succ - x i.castSucc)) * (y - x i.castSucc) := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy using haff i y ⟨hy.1.le, hy.2.le⟩
    have hd : HasDerivAt (fun y ↦ f (x i.castSucc) +
        ((f (x i.succ) - f (x i.castSucc)) / (x i.succ - x i.castSucc)) * (y - x i.castSucc))
        ((f (x i.succ) - f (x i.castSucc)) / (x i.succ - x i.castSucc)) z :=
      ((((hasDerivAt_id z).sub_const _).const_mul _).const_add _).congr_deriv (by ring)
    exact (hd.congr_of_eventuallyEq hev).deriv
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, hderiv_seg, fun z hzx ↦ ?_⟩
  · by_cases hI : a < z ∧ z < b
    · obtain ⟨i, hi⟩ := hseg_of_mem z hI.1 hI.2
      rw [haff i z hi]
      have hθ0 : 0 ≤ (z - x i.castSucc) / h := div_nonneg (sub_nonneg.mpr hi.1) hh.le
      have hθ1 : (z - x i.castSucc) / h ≤ 1 :=
        (div_le_one hh).mpr (by rw [← hstep i]; linarith [hi.2])
      have hlin : f (x i.castSucc) + ((f (x i.succ) - f (x i.castSucc)) /
          (x i.succ - x i.castSucc)) * (z - x i.castSucc) =
          (1 - (z - x i.castSucc) / h) * f (x i.castSucc) +
            ((z - x i.castSucc) / h) * f (x i.succ) := by
        rw [hstep i]; field_simp [hh.ne']; ring
      rw [hlin]
      exact ⟨by nlinarith [hf_nn (x i.castSucc), hf_nn (x i.succ)],
        by nlinarith [hf_le (x i.castSucc), hf_le (x i.succ)]⟩
    · rw [not_and_or, not_lt, not_lt] at hI
      unfold uniformInterp; simp only [hI, ↓reduceIte]; exact ⟨le_rfl, hM₀⟩
  · by_cases hI : a < z ∧ z < b
    · obtain ⟨i, hi⟩ := hseg_of_mem z hI.1 hI.2
      rw [haff i z hi]
      have hdz : |z - x i.castSucc| ≤ h := by
        rw [abs_of_nonneg (sub_nonneg.mpr hi.1), ← hstep i]; linarith [hi.2]
      have hslope : |(f (x i.succ) - f (x i.castSucc)) / (x i.succ - x i.castSucc)| ≤ M₁ := by
        rw [abs_div, hstep i, abs_of_pos hh, div_le_iff₀ hh]
        have := hf_lip (x i.castSucc) (x i.succ)
        rwa [abs_of_pos (by linarith [hstep i] : 0 < x i.succ - x i.castSucc), hstep i] at this
      have htri := abs_add_le
        (((f (x i.succ) - f (x i.castSucc)) / (x i.succ - x i.castSucc)) * (z - x i.castSucc))
        (f (x i.castSucc) - f z)
      have heq : f (x i.castSucc) +
          ((f (x i.succ) - f (x i.castSucc)) / (x i.succ - x i.castSucc)) * (z - x i.castSucc) -
          f z =
          ((f (x i.succ) - f (x i.castSucc)) / (x i.succ - x i.castSucc)) * (z - x i.castSucc) +
          (f (x i.castSucc) - f z) := by ring
      rw [heq]
      have h1 : |((f (x i.succ) - f (x i.castSucc)) / (x i.succ - x i.castSucc)) *
          (z - x i.castSucc)| ≤ M₁ * h := by
        rw [abs_mul]; exact mul_le_mul hslope hdz (abs_nonneg _) hM₁_nn
      have h2 : |f (x i.castSucc) - f z| ≤ M₁ * h := by
        have hdz' : |x i.castSucc - z| ≤ h := by rwa [abs_sub_comm]
        exact (hf_lip z (x i.castSucc)).trans (mul_le_mul_of_nonneg_left hdz' hM₁_nn)
      linarith
    · rw [not_and_or, not_lt, not_lt] at hI
      unfold uniformInterp; simp only [hI, ↓reduceIte]
      rw [hf_supp z hI, sub_zero, abs_zero]; positivity
  · by_cases hI : a < z ∧ z < b
    · obtain ⟨i, hi⟩ := hseg_of_mem z hI.1 hI.2
      have hz_oo : z ∈ Ioo (x i.castSucc) (x i.succ) :=
        ⟨lt_of_le_of_ne hi.1 fun h ↦ hzx ⟨i.castSucc, h⟩,
         lt_of_le_of_ne hi.2 fun h ↦ hzx ⟨i.succ, h.symm⟩⟩
      rw [hderiv_seg i z hz_oo, abs_div, hstep i, abs_of_pos hh, div_le_iff₀ hh]
      have := hf_lip (x i.castSucc) (x i.succ)
      rwa [abs_of_pos (by linarith [hstep i] : 0 < x i.succ - x i.castSucc), hstep i] at this
    · rw [not_and_or, not_lt, not_lt] at hI
      have h0_ev : ∀ᶠ y in 𝓝 z, uniformInterp f a b N y = 0 := by
        rcases hI with hle | hge
        · have hlt : z < a := lt_of_le_of_ne hle fun h ↦ hzx ⟨0, hx0.trans h.symm⟩
          filter_upwards [Iio_mem_nhds hlt] with y hy
          unfold uniformInterp; simp only [hy.le, true_or, ↓reduceIte]
        · have hgt : b < z := lt_of_le_of_ne hge fun h ↦ hzx ⟨Fin.last N, hxN.trans h⟩
          filter_upwards [Ioi_mem_nhds hgt] with y hy
          unfold uniformInterp; simp only [hy.le, or_true, ↓reduceIte]
      rw [((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq h0_ev).deriv, abs_zero]
      exact hM₁_nn

private lemma uniformInterp_tendsto_deriv_ae {f : ℝ → ℝ} {a b M₀ M₁ : ℝ}
    (hab : a < b) (hM₀ : 0 ≤ M₀) (hf_cont : Continuous f) (hf_nn : ∀ z, 0 ≤ f z)
    (hf_supp : ∀ z, z ≤ a ∨ b ≤ z → f z = 0) (hf_le : ∀ z, f z ≤ M₀)
    (hf_lip : ∀ u v, |f v - f u| ≤ M₁ * |v - u|) (E : Finset ℝ)
    (hf_c1_off : ∀ z ∈ Ioo a b \ (E : Set ℝ), ∃ δ > 0,
      (∀ y ∈ Ioo (z - δ) (z + δ), DifferentiableAt ℝ f y) ∧ ContinuousAt (deriv f) z) :
    ∀ᵐ z, Tendsto (fun n ↦ deriv (uniformInterp f a b (n + 1)) z) atTop (𝓝 (deriv f z)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hh_lim : Tendsto (fun n : ℕ ↦ (b - a) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [div_eq_mul_inv] using hinv.const_mul (b - a)
  let bad : Set ℝ := (E : Set ℝ) ∪ {a, b} ∪ ⋃ (n : ℕ), range (uniformGrid a b (n + 1))
  have hbad_null : volume bad = 0 :=
    (((E.finite_toSet.union (Set.toFinite _)).countable).union
      (Set.countable_iUnion fun n ↦ (Set.finite_range _).countable)).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hbad_null] with z hzbad
  have hzE : z ∉ (E : Set ℝ) := fun h ↦ hzbad (Or.inl (Or.inl h))
  have hzab : z ≠ a ∧ z ≠ b := ⟨fun h ↦ hzbad (Or.inl (Or.inr (Or.inl h))),
    fun h ↦ hzbad (Or.inl (Or.inr (Or.inr h)))⟩
  have hzg : ∀ n, z ∉ range (uniformGrid a b (n + 1)) := fun n h ↦
    hzbad (Or.inr (mem_iUnion.mpr ⟨n, h⟩))
  by_cases hI : a < z ∧ z < b
  · obtain ⟨δ, hδ, hdiff_δ, hcont_d⟩ := hf_c1_off z ⟨hI, hzE⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hcont_d ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hh_lim) (min δ η) (lt_min hδ hη)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hh_lt : (b - a) / ((n + 1 : ℕ) : ℝ) < min δ η := by
      have := hN₀ n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos (div_pos hba (Nat.cast_pos.mpr (Nat.succ_pos n)))]
        at this
    set x := uniformGrid a b (n + 1)
    have hx0 : x 0 = a := by simp [x, uniformGrid]
    have hxN : x (Fin.last (n + 1)) = b := by
      simp only [x, uniformGrid, Fin.val_last]
      have := mul_div_cancel₀ (b - a) (Nat.cast_pos.mpr (Nat.succ_pos n)).ne'; linarith
    have hne : (Finset.univ.filter fun j : Fin (n + 2) ↦ x j ≤ z).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hx0.symm ▸ hI.1.le⟩⟩
    set j := (Finset.univ.filter fun j : Fin (n + 2) ↦ x j ≤ z).max' hne
    have hj_le : x j ≤ z := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    have hj_lt : j < Fin.last (n + 1) := by
      by_contra hge
      have heq : j = Fin.last (n + 1) := le_antisymm (Fin.le_last j) (not_lt.mp hge)
      rw [heq, hxN] at hj_le; linarith
    let i : Fin (n + 1) := ⟨j.val, hj_lt⟩
    have hi_le : z ≤ x i.succ := by
      by_contra hgt
      have hle_j : i.succ ≤ j := Finset.le_max'
        (Finset.univ.filter fun k : Fin (n + 2) ↦ x k ≤ z) i.succ
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_le.mp hgt).le⟩)
      exact absurd (Fin.le_def.mp hle_j) (by simp [i])
    have hz_oo : z ∈ Ioo (x i.castSucc) (x i.succ) :=
      ⟨lt_of_le_of_ne hj_le fun h ↦ hzg n ⟨i.castSucc, h⟩,
       lt_of_le_of_ne hi_le fun h ↦ hzg n ⟨i.succ, h.symm⟩⟩
    have hstep : x i.succ - x i.castSucc = (b - a) / ((n + 1 : ℕ) : ℝ) := by
      simp only [x, uniformGrid, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
    have hsub_δ : Ioo (x i.castSucc) (x i.succ) ⊆ Ioo (z - δ) (z + δ) := fun y hy ↦
      ⟨by linarith [hy.1, hz_oo.2, hstep, min_le_left δ η],
       by linarith [hy.2, hz_oo.1, hstep, min_le_left δ η]⟩
    obtain ⟨ξ, hξ_oo, hξ_eq⟩ := exists_deriv_eq_slope f
      (strictMono_uniformGrid hab (Nat.succ_pos n) i.castSucc_lt_succ) hf_cont.continuousOn
      fun y hy ↦ (hdiff_δ y (hsub_δ hy)).differentiableWithinAt
    have hd_eq : deriv (uniformInterp f a b (n + 1)) z = deriv f ξ := by
      rw [(uniformInterp_bounds hab (Nat.succ_pos n) hM₀ hf_nn hf_le hf_supp hf_lip).2.2.1 i z
        hz_oo, hξ_eq]
    rw [hd_eq]
    refine hη_ball ?_
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hξ_oo.1, hz_oo.2, hstep, min_le_right δ η],
      by linarith [hξ_oo.2, hz_oo.1, hstep, min_le_right δ η]⟩
  · rw [not_and_or, not_lt, not_lt] at hI
    have hlt_or : z < a ∨ b < z := by
      rcases hI with h | h
      · exact Or.inl (lt_of_le_of_ne h hzab.1)
      · exact Or.inr (lt_of_le_of_ne h hzab.2.symm)
    have hf'0 : deriv f z = 0 := by
      have hev : ∀ᶠ y in 𝓝 z, f y = 0 := by
        rcases hlt_or with h | h
        · filter_upwards [Iio_mem_nhds h] with y hy using hf_supp y (Or.inl hy.le)
        · filter_upwards [Ioi_mem_nhds h] with y hy using hf_supp y (Or.inr hy.le)
      exact ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev).deriv
    have hg'0 : ∀ n, deriv (uniformInterp f a b (n + 1)) z = 0 := fun n ↦ by
      have hev : ∀ᶠ y in 𝓝 z, uniformInterp f a b (n + 1) y = 0 := by
        rcases hlt_or with h | h
        · filter_upwards [Iio_mem_nhds h] with y hy
          unfold uniformInterp; simp only [hy.le, true_or, ↓reduceIte]
        · filter_upwards [Ioi_mem_nhds h] with y hy
          unfold uniformInterp; simp only [hy.le, or_true, ↓reduceIte]
      exact ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev).deriv
    simp_rw [hg'0, hf'0]; exact tendsto_const_nhds

private lemma weighted_nash_of_lipschitz_piecewiseC1 {r f : ℝ → ℝ} {r_pos C₁ θ a b M₀ M₁ : ℝ}
    (hr_mono : Monotone r) (hrc : Continuous r) (hr_nonneg : ∀ x, 0 ≤ r x)
    (hr_top : Tendsto r atTop (𝓝 r_pos)) (hr_pos_gt : 0 < r_pos)
    (hr_int₀ : IntegrableOn r (Iic 0))
    (hR_int : ∀ x, IntegrableOn (weightCumul r) (Iic x))
    (hC₁ : 0 ≤ C₁)
    (hr_growth : ∀ x, weightDoubleCumul r x ≤ C₁ * max 1 (weightCumul r x ^ 2) * r x)
    (hθ : 0 < θ) (hab : a < b) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hf_cont : Continuous f) (hf_nn : ∀ z, 0 ≤ f z)
    (hf_supp : ∀ z, z ≤ a ∨ b ≤ z → f z = 0)
    (hf_le : ∀ z, f z ≤ M₀) (hf_lip : ∀ u v, |f v - f u| ≤ M₁ * |v - u|)
    (E : Finset ℝ)
    (hf_c1_off : ∀ z ∈ Ioo a b \ (E : Set ℝ), ∃ δ > 0,
      (∀ y ∈ Ioo (z - δ) (z + δ), DifferentiableAt ℝ f y) ∧ ContinuousAt (deriv f) z) :
    ∫ z, f z ^ 2 * r z ≤
      (2 / θ) * (∫ z, f z * r z) ^ 2 +
        8 * C₁ * max 1 (θ ^ 2) * ∫ z, deriv f z ^ 2 * r z := by
  have hfa : f a = 0 := hf_supp a (Or.inl le_rfl)
  have hfb : f b = 0 := hf_supp b (Or.inr le_rfl)
  let g : ℕ → ℝ → ℝ := fun n ↦ uniformInterp f a b (n + 1)
  have hstep : ∀ n, ∫ z, g n z ^ 2 * r z ≤
      (2 / θ) * (∫ z, g n z * r z) ^ 2 +
        8 * C₁ * max 1 (θ ^ 2) * ∫ z, deriv (g n) z ^ 2 * r z := fun n ↦ by
    have hx := strictMono_uniformGrid hab (Nat.succ_pos n)
    have hx0 : uniformGrid a b (n + 1) 0 = a := by simp [uniformGrid]
    have hxN : uniformGrid a b (n + 1) (Fin.last (n + 1)) = b := by
      simp only [uniformGrid, Fin.val_last]
      have := mul_div_cancel₀ (b - a) (Nat.cast_pos.mpr (Nat.succ_pos n)).ne'; linarith
    exact weighted_nash_piecewiseAffine hx hr_mono hrc hr_nonneg hr_top hr_pos_gt hr_int₀ hR_int
      hC₁ hr_growth hθ (continuous_uniformInterp hab (Nat.succ_pos n) hfa hfb)
      (fun z ↦ (uniformInterp_bounds hab (Nat.succ_pos n) hM₀ hf_nn hf_le hf_supp
        hf_lip).1 z |>.1)
      (fun z hz ↦ by
        rw [hx0, hxN] at hz; unfold g uniformInterp; simp only [hz, ↓reduceIte])
      (fun i z hz ↦ by
        dsimp only [g]
        rw [uniformInterp_eq_affine hab (Nat.succ_pos n) hfa hfb i hz,
          uniformInterp_at_grid hab (Nat.succ_pos n) hfa hfb i.castSucc,
          uniformInterp_at_grid hab (Nat.succ_pos n) hfa hfb i.succ])
  have hba : 0 < b - a := sub_pos.mpr hab
  have hh_lim : Tendsto (fun n : ℕ ↦ (b - a) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [div_eq_mul_inv] using hinv.const_mul (b - a)
  let bad : Set ℝ := ⋃ (n : ℕ), range (uniformGrid a b (n + 1))
  have hbad_null : volume bad = 0 :=
    (Set.countable_iUnion fun n ↦ (Set.finite_range _).countable).measure_zero volume
  have hbd_r : Integrable ((Icc a b).indicator r) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hrc.continuousOn.integrableOn_Icc
  have hgn_lim : ∀ z, Tendsto (fun n ↦ g n z) atTop (𝓝 (f z)) := fun z ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_cases hI : a < z ∧ z < b
    · have hmul : Tendsto (fun n : ℕ ↦ 2 * M₁ * ((b - a) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
        simpa using hh_lim.const_mul (2 * M₁)
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hmul) ε hε
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hdist := (uniformInterp_bounds hab (Nat.succ_pos n) hM₀ hf_nn hf_le hf_supp
        hf_lip).2.1 z
      have hlt := hN₀ n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      rw [Real.dist_eq]; exact hdist.trans_lt hlt
    · rw [not_and_or, not_lt, not_lt] at hI
      refine ⟨0, fun n _ ↦ ?_⟩
      have h0 : g n z = 0 := by unfold g uniformInterp; simp only [hI, ↓reduceIte]
      rw [h0, hf_supp z hI, dist_self]; exact hε
  have hg'_lim : ∀ᵐ z, Tendsto (fun n ↦ deriv (g n) z) atTop (𝓝 (deriv f z)) :=
    uniformInterp_tendsto_deriv_ae hab hM₀ hf_cont hf_nn hf_supp hf_le hf_lip E hf_c1_off
  have hg_zero_out : ∀ n z, z ∉ Icc a b → uniformInterp f a b (n + 1) z = 0 := fun n z hz ↦ by
    rw [mem_Icc, not_and_or, not_le, not_le] at hz
    unfold uniformInterp
    have hdisj : z ≤ a ∨ b ≤ z := by rcases hz with h | h <;> [left; right] <;> linarith
    simp only [hdisj, ↓reduceIte]
  have htend_l1 : Tendsto (fun n ↦ ∫ z, g n z * r z) atTop (𝓝 (∫ z, f z * r z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ M₀ * (Icc a b).indicator r z)
      (fun n ↦ ((continuous_uniformInterp hab (Nat.succ_pos n) hfa hfb).mul
        hrc).measurable.aestronglyMeasurable)
      (hbd_r.const_mul M₀) (fun n ↦ Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall fun z ↦ (hgn_lim z).mul tendsto_const_nhds)
    have hgb := (uniformInterp_bounds hab (Nat.succ_pos n) hM₀ hf_nn hf_le hf_supp hf_lip).1 z
    rw [Real.norm_of_nonneg (mul_nonneg hgb.1 (hr_nonneg z))]
    by_cases hz : z ∈ Icc a b
    · rw [indicator_of_mem hz]; exact mul_le_mul_of_nonneg_right hgb.2 (hr_nonneg z)
    · rw [indicator_of_notMem hz, mul_zero, hg_zero_out n z hz, zero_mul]
  have htend_l2 : Tendsto (fun n ↦ ∫ z, g n z ^ 2 * r z) atTop (𝓝 (∫ z, f z ^ 2 * r z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ M₀ ^ 2 * (Icc a b).indicator r z)
      (fun n ↦ (((continuous_uniformInterp hab (Nat.succ_pos n) hfa hfb).pow 2).mul
        hrc).measurable.aestronglyMeasurable)
      (hbd_r.const_mul (M₀ ^ 2)) (fun n ↦ Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall fun z ↦ ((hgn_lim z).pow 2).mul tendsto_const_nhds)
    have hgb := (uniformInterp_bounds hab (Nat.succ_pos n) hM₀ hf_nn hf_le hf_supp hf_lip).1 z
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hr_nonneg z))]
    by_cases hz : z ∈ Icc a b
    · rw [indicator_of_mem hz]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hgb.1, hgb.2]) (hr_nonneg z)
    · rw [indicator_of_notMem hz, mul_zero]
      change uniformInterp f a b (n + 1) z ^ 2 * r z ≤ 0
      rw [hg_zero_out n z hz, zero_pow two_ne_zero, zero_mul]
  have htend_h1 : Tendsto (fun n ↦ ∫ z, deriv (g n) z ^ 2 * r z) atTop
      (𝓝 (∫ z, deriv f z ^ 2 * r z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ M₁ ^ 2 * (Icc a b).indicator r z)
      (fun n ↦ (((measurable_deriv (g n)).pow_const 2).mul hrc.measurable).aestronglyMeasurable)
      (hbd_r.const_mul (M₁ ^ 2)) (fun n ↦ ?_)
      (hg'_lim.mono fun z hz ↦ (hz.pow 2).mul tendsto_const_nhds)
    filter_upwards [compl_mem_ae_iff.mpr hbad_null] with z hzbad
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hr_nonneg z))]
    by_cases hz : z ∈ Icc a b
    · rw [indicator_of_mem hz]
      have hd := (uniformInterp_bounds hab (Nat.succ_pos n) hM₀ hf_nn hf_le hf_supp
        hf_lip).2.2.2 z fun h ↦ hzbad (mem_iUnion.mpr ⟨n, h⟩)
      have hsq : deriv (g n) z ^ 2 ≤ M₁ ^ 2 := by
        rw [← sq_abs (deriv (g n) z)]
        exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      exact mul_le_mul_of_nonneg_right hsq (hr_nonneg z)
    · rw [indicator_of_notMem hz, mul_zero]
      rw [mem_Icc, not_and_or, not_le, not_le] at hz
      have h0_ev : ∀ᶠ y in 𝓝 z, g n y = 0 := by
        rcases hz with h | h
        · filter_upwards [Iio_mem_nhds h] with y hy
          unfold g uniformInterp; simp only [hy.le, true_or, ↓reduceIte]
        · filter_upwards [Ioi_mem_nhds h] with y hy
          unfold g uniformInterp; simp only [hy.le, or_true, ↓reduceIte]
      rw [((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq h0_ev).deriv]; norm_num
  exact le_of_tendsto_of_tendsto htend_l2
    (((htend_l1.pow 2).const_mul (2 / θ)).add (htend_h1.const_mul (8 * C₁ * max 1 (θ ^ 2))))
    (Eventually.of_forall hstep)

private def trapCutoff (R : ℕ) (z : ℝ) : ℝ :=
  max 0 (min 1 (min (z + ((R : ℝ) + 2)) (((R : ℝ) + 2) - z)))

private lemma trapCutoff_props (R : ℕ) :
    Continuous (trapCutoff R) ∧
    (∀ z, 0 ≤ trapCutoff R z ∧ trapCutoff R z ≤ 1) ∧
    (∀ z, z ≤ -((R : ℝ) + 2) ∨ (R : ℝ) + 2 ≤ z → trapCutoff R z = 0) ∧
    (∀ z ∈ Ioo (-((R : ℝ) + 1)) ((R : ℝ) + 1), trapCutoff R z = 1) ∧
    (∀ u v, |trapCutoff R v - trapCutoff R u| ≤ |v - u|) ∧
    (∀ z ∉ ({-((R : ℝ) + 2), -((R : ℝ) + 1), (R : ℝ) + 1, (R : ℝ) + 2} : Finset ℝ),
      ∃ c : ℝ, |c| ≤ 1 ∧ ∃ δ > 0, ∀ y ∈ Ioo (z - δ) (z + δ),
        HasDerivAt (trapCutoff R) c y ∧ deriv (trapCutoff R) y = c) := by
  have hcont : Continuous (trapCutoff R) :=
    continuous_const.max (continuous_const.min
      ((continuous_id.add continuous_const).min (continuous_const.sub continuous_id)))
  have hbnd : ∀ z, 0 ≤ trapCutoff R z ∧ trapCutoff R z ≤ 1 := fun z ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hsupp : ∀ z, z ≤ -((R : ℝ) + 2) ∨ (R : ℝ) + 2 ≤ z → trapCutoff R z = 0 := fun z hz ↦ by
    unfold trapCutoff
    have hle : min (z + ((R : ℝ) + 2)) (((R : ℝ) + 2) - z) ≤ 0 := by
      rcases hz with h | h
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
    exact max_eq_left ((min_le_right _ _).trans hle)
  have hone : ∀ z ∈ Ioo (-((R : ℝ) + 1)) ((R : ℝ) + 1), trapCutoff R z = 1 := fun z hz ↦ by
    unfold trapCutoff
    have h1 : 1 ≤ min (z + ((R : ℝ) + 2)) (((R : ℝ) + 2) - z) :=
      le_min (by linarith [hz.1]) (by linarith [hz.2])
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have hlip : ∀ u v, |trapCutoff R v - trapCutoff R u| ≤ |v - u| := fun u v ↦ by
    unfold trapCutoff
    have h1 := (abs_max_sub_max_le_max (0 : ℝ)
      (min 1 (min (v + ((R : ℝ) + 2)) (((R : ℝ) + 2) - v)))
      0 (min 1 (min (u + ((R : ℝ) + 2)) (((R : ℝ) + 2) - u)))).trans
      (max_le (by simp) le_rfl)
    have h2 := (abs_min_sub_min_le_max (1 : ℝ) (min (v + ((R : ℝ) + 2)) (((R : ℝ) + 2) - v))
      1 (min (u + ((R : ℝ) + 2)) (((R : ℝ) + 2) - u))).trans
      (max_le (by simp) le_rfl)
    have h3 := abs_min_sub_min_le_max (v + ((R : ℝ) + 2)) (((R : ℝ) + 2) - v)
      (u + ((R : ℝ) + 2)) (((R : ℝ) + 2) - u)
    have h4 : |v + ((R : ℝ) + 2) - (u + ((R : ℝ) + 2))| = |v - u| := by ring_nf
    have h5 : |((R : ℝ) + 2) - v - (((R : ℝ) + 2) - u)| = |v - u| := by
      rw [show ((R : ℝ) + 2) - v - (((R : ℝ) + 2) - u) = -(v - u) by ring, abs_neg]
    rw [h4, h5, max_self] at h3
    exact (h1.trans h2).trans h3
  refine ⟨hcont, hbnd, hsupp, hone, hlip, fun z hz ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  obtain ⟨hne1, hne2, hne3, hne4⟩ := hz
  have hR : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  by_cases h1 : z < -((R : ℝ) + 2)
  · refine ⟨0, by norm_num, -((R : ℝ) + 2) - z, by linarith, fun y hy ↦ ?_⟩
    have hev : ∀ᶠ w in 𝓝 y, trapCutoff R w = 0 := by
      filter_upwards [Iio_mem_nhds (by linarith [hy.2] : y < -((R : ℝ) + 2))] with w hw
      exact hsupp w (Or.inl hw.le)
    have hd := (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
    exact ⟨hd, hd.deriv⟩
  · by_cases h2 : z < -((R : ℝ) + 1)
    · have hgt1 : -((R : ℝ) + 2) < z := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hne1)
      refine ⟨1, by norm_num, min (z - (-((R : ℝ) + 2))) (-((R : ℝ) + 1) - z),
        lt_min (by linarith) (by linarith), fun y hy ↦ ?_⟩
      have hy1 : -((R : ℝ) + 2) < y := by
        linarith [hy.1, min_le_left (z - (-((R : ℝ) + 2))) (-((R : ℝ) + 1) - z)]
      have hy2 : y < -((R : ℝ) + 1) := by
        linarith [hy.2, min_le_right (z - (-((R : ℝ) + 2))) (-((R : ℝ) + 1) - z)]
      have hev : ∀ᶠ w in 𝓝 y, trapCutoff R w = w + ((R : ℝ) + 2) := by
        filter_upwards [Ioo_mem_nhds hy1 hy2] with w hw
        unfold trapCutoff
        rw [min_eq_left (by linarith [hw.2] : w + ((R : ℝ) + 2) ≤ ((R : ℝ) + 2) - w),
          min_eq_right (by linarith [hw.2] : w + ((R : ℝ) + 2) ≤ 1),
          max_eq_right (by linarith [hw.1] : 0 ≤ w + ((R : ℝ) + 2))]
      have hd := ((hasDerivAt_id y).add_const ((R : ℝ) + 2)).congr_of_eventuallyEq hev
      exact ⟨hd, hd.deriv⟩
    · by_cases h3 : z < (R : ℝ) + 1
      · have hgt2 : -((R : ℝ) + 1) < z := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hne2)
        refine ⟨0, by norm_num, min (z - (-((R : ℝ) + 1))) (((R : ℝ) + 1) - z),
          lt_min (by linarith) (by linarith), fun y hy ↦ ?_⟩
        have hy1 : -((R : ℝ) + 1) < y := by
          linarith [hy.1, min_le_left (z - (-((R : ℝ) + 1))) (((R : ℝ) + 1) - z)]
        have hy2 : y < (R : ℝ) + 1 := by
          linarith [hy.2, min_le_right (z - (-((R : ℝ) + 1))) (((R : ℝ) + 1) - z)]
        have hev : ∀ᶠ w in 𝓝 y, trapCutoff R w = 1 := by
          filter_upwards [Ioo_mem_nhds hy1 hy2] with w hw using hone w hw
        have hd := (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq hev
        exact ⟨hd, hd.deriv⟩
      · by_cases h4 : z < (R : ℝ) + 2
        · have hgt3 : (R : ℝ) + 1 < z := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm hne3)
          refine ⟨-1, by norm_num, min (z - ((R : ℝ) + 1)) (((R : ℝ) + 2) - z),
            lt_min (by linarith) (by linarith), fun y hy ↦ ?_⟩
          have hy1 : (R : ℝ) + 1 < y := by
            linarith [hy.1, min_le_left (z - ((R : ℝ) + 1)) (((R : ℝ) + 2) - z)]
          have hy2 : y < (R : ℝ) + 2 := by
            linarith [hy.2, min_le_right (z - ((R : ℝ) + 1)) (((R : ℝ) + 2) - z)]
          have hev : ∀ᶠ w in 𝓝 y, trapCutoff R w = ((R : ℝ) + 2) - w := by
            filter_upwards [Ioo_mem_nhds hy1 hy2] with w hw
            unfold trapCutoff
            rw [min_eq_right (by linarith [hw.1] : ((R : ℝ) + 2) - w ≤ w + ((R : ℝ) + 2)),
              min_eq_right (by linarith [hw.1] : ((R : ℝ) + 2) - w ≤ 1),
              max_eq_right (by linarith [hw.2] : 0 ≤ ((R : ℝ) + 2) - w)]
          have hd := ((hasDerivAt_id y).const_sub ((R : ℝ) + 2)).congr_of_eventuallyEq hev
          exact ⟨hd, hd.deriv⟩
        · have hgt4 : (R : ℝ) + 2 < z := lt_of_le_of_ne (not_lt.mp h4) (Ne.symm hne4)
          refine ⟨0, by norm_num, z - ((R : ℝ) + 2), by linarith, fun y hy ↦ ?_⟩
          have hev : ∀ᶠ w in 𝓝 y, trapCutoff R w = 0 := by
            filter_upwards [Ioi_mem_nhds (by linarith [hy.1] : (R : ℝ) + 2 < y)] with w hw
            exact hsupp w (Or.inr hw.le)
          have hd := (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
          exact ⟨hd, hd.deriv⟩

private lemma weighted_nash_trapCutoff {r φ : ℝ → ℝ} {r_pos C₁ θ : ℝ}
    (hr_mono : Monotone r) (hrc : Continuous r) (hr_nonneg : ∀ x, 0 ≤ r x)
    (hr_top : Tendsto r atTop (𝓝 r_pos)) (hr_pos_gt : 0 < r_pos)
    (hr_int₀ : IntegrableOn r (Iic 0))
    (hR_int : ∀ x, IntegrableOn (weightCumul r) (Iic x))
    (hC₁ : 0 ≤ C₁)
    (hr_growth : ∀ x, weightDoubleCumul r x ≤ C₁ * max 1 (weightCumul r x ^ 2) * r x)
    (hθ : 0 < θ)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_c1 : ContDiff ℝ 1 φ) (R : ℕ) :
    ∫ z, (trapCutoff R z * φ z) ^ 2 * r z ≤
      (2 / θ) * (∫ z, (trapCutoff R z * φ z) * r z) ^ 2 +
        8 * C₁ * max 1 (θ ^ 2) * ∫ z, deriv (fun y ↦ trapCutoff R y * φ y) z ^ 2 * r z := by
  have hφ_cont : Continuous φ := hφ_c1.continuous
  have hφ_diff : ∀ x, DifferentiableAt ℝ φ x := fun x ↦
    (hφ_c1.differentiable one_ne_zero).differentiableAt
  have hφ'_cont : Continuous (deriv φ) := hφ_c1.continuous_deriv le_rfl
  obtain ⟨hχ_cont, hχ_bnd, hχ_supp, _, hχ_lip, hχ_diff⟩ := trapCutoff_props R
  set a : ℝ := -((R : ℝ) + 2)
  set b : ℝ := (R : ℝ) + 2
  have hab : a < b := by dsimp only [a, b]; linarith [Nat.cast_nonneg (α := ℝ) R]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image (f := φ) hφ_cont.continuousOn
  obtain ⟨M₀', hM₀'⟩ := isCompact_Icc.bddAbove_image (f := fun z ↦ |deriv φ z|)
    hφ'_cont.abs.continuousOn
  set C₀ : ℝ := max M₀ 0
  set C₀' : ℝ := max M₀' 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hC₀' : 0 ≤ C₀' := le_max_right _ _
  have hφ_bd : ∀ z ∈ Icc a b, φ z ≤ C₀ := fun z hz ↦ (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  have hφ'_bd : ∀ z ∈ Icc a b, |deriv φ z| ≤ C₀' := fun z hz ↦
    (hM₀' ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  let f : ℝ → ℝ := fun z ↦ trapCutoff R z * φ z
  have hf_supp : ∀ z, z ≤ a ∨ b ≤ z → f z = 0 := fun z hz ↦ by
    simp only [f, hχ_supp z hz, zero_mul]
  have hf_le : ∀ z, f z ≤ C₀ := fun z ↦ by
    by_cases hz : z ∈ Icc a b
    · exact (mul_le_of_le_one_left (hφ_nonneg z) (hχ_bnd z).2).trans (hφ_bd z hz)
    · rw [mem_Icc, not_and_or, not_le, not_le] at hz
      rw [hf_supp z (by rcases hz with h | h <;> [left; right] <;> linarith)]; exact hC₀
  have hf_lip : ∀ u v, |f v - f u| ≤ (C₀ + C₀') * |v - u| := by
    have hlip_le : ∀ u v, u ≤ v → |f v - f u| ≤ (C₀ + C₀') * (v - u) := fun u v huv ↦ by
      rcases eq_or_lt_of_le huv with rfl | hlt
      · simp
      · by_cases hvu : v ≤ a ∨ b ≤ u
        · have hfu : f u = 0 := hf_supp u (by rcases hvu with h | h <;> [left; right] <;> linarith)
          have hfv : f v = 0 := hf_supp v (by rcases hvu with h | h <;> [left; right] <;> linarith)
          rw [hfu, hfv, sub_self, abs_zero]; positivity
        · rw [not_or, not_le, not_le] at hvu
          set u' : ℝ := max a u
          set v' : ℝ := min b v
          have hu'v' : u' ≤ v' := le_min (max_le hab.le hvu.2.le) (max_le hvu.1.le huv)
          have hfu' : f u' = f u := by
            by_cases hu : u ≤ a
            · rw [show u' = a from max_eq_left hu,
                hf_supp a (Or.inl le_rfl), hf_supp u (Or.inl hu)]
            · rw [show u' = u from max_eq_right (not_le.mp hu).le]
          have hfv' : f v' = f v := by
            by_cases hv : b ≤ v
            · rw [show v' = b from min_eq_left hv,
                hf_supp b (Or.inr le_rfl), hf_supp v (Or.inr hv)]
            · rw [show v' = v from min_eq_right (not_le.mp hv).le]
          have hdiff_le : v' - u' ≤ v - u := by
            linarith [min_le_right b v, le_max_right a u]
          rw [← hfu', ← hfv']
          have hdecomp : f v' - f u' =
              (trapCutoff R v' - trapCutoff R u') * φ v' + trapCutoff R u' * (φ v' - φ u') := by
            dsimp only [f]; ring
          rw [hdecomp]
          have h1 : |(trapCutoff R v' - trapCutoff R u') * φ v'| ≤ C₀ * (v' - u') := by
            rw [abs_mul, abs_of_nonneg (hφ_nonneg v')]
            calc |trapCutoff R v' - trapCutoff R u'| * φ v'
                ≤ |v' - u'| * C₀ := mul_le_mul (hχ_lip u' v')
                  (hφ_bd v' ⟨(le_max_left a u).trans hu'v', min_le_left b v⟩) (hφ_nonneg v')
                  (abs_nonneg _)
              _ = C₀ * (v' - u') := by rw [abs_of_nonneg (sub_nonneg.mpr hu'v'), mul_comm]
          have h2 : |trapCutoff R u' * (φ v' - φ u')| ≤ C₀' * (v' - u') := by
            rw [abs_mul, abs_of_nonneg (hχ_bnd u').1]
            have hφ_diff_le : |φ v' - φ u'| ≤ C₀' * (v' - u') := by
              rcases eq_or_lt_of_le hu'v' with heq | hlt'
              · simp [heq]
              · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope φ hlt' hφ_cont.continuousOn
                  fun y _ ↦ (hφ_diff y).differentiableWithinAt
                have hξ_mem : ξ ∈ Icc a b :=
                  ⟨(le_max_left a u).trans hξ.1.le, hξ.2.le.trans (min_le_left b v)⟩
                have heq' : φ v' - φ u' = deriv φ ξ * (v' - u') := by
                  rw [hξ_eq, div_mul_cancel₀ _ (sub_pos.mpr hlt').ne']
                rw [heq', abs_mul, abs_of_pos (sub_pos.mpr hlt')]
                exact mul_le_mul_of_nonneg_right (hφ'_bd ξ hξ_mem) (sub_pos.mpr hlt').le
            calc trapCutoff R u' * |φ v' - φ u'|
                ≤ 1 * (C₀' * (v' - u')) :=
                  mul_le_mul (hχ_bnd u').2 hφ_diff_le (abs_nonneg _) zero_le_one
              _ = C₀' * (v' - u') := one_mul _
          calc |(trapCutoff R v' - trapCutoff R u') * φ v' + trapCutoff R u' * (φ v' - φ u')|
              ≤ |(trapCutoff R v' - trapCutoff R u') * φ v'| +
                  |trapCutoff R u' * (φ v' - φ u')| := abs_add_le _ _
            _ ≤ (C₀ + C₀') * (v' - u') := by linarith
            _ ≤ (C₀ + C₀') * (v - u) := mul_le_mul_of_nonneg_left hdiff_le (add_nonneg hC₀ hC₀')
    intro u v
    rcases le_total u v with huv | hvu
    · rw [abs_of_nonneg (sub_nonneg.mpr huv)]; exact hlip_le u v huv
    · rw [abs_sub_comm (f v), abs_sub_comm v u, abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact hlip_le v u hvu
  refine weighted_nash_of_lipschitz_piecewiseC1 hr_mono hrc hr_nonneg hr_top hr_pos_gt hr_int₀
    hR_int hC₁ hr_growth hθ hab hC₀ (add_nonneg hC₀ hC₀') (hχ_cont.mul hφ_cont)
    (fun z ↦ mul_nonneg (hχ_bnd z).1 (hφ_nonneg z)) hf_supp hf_le hf_lip
    ({-((R : ℝ) + 2), -((R : ℝ) + 1), (R : ℝ) + 1, (R : ℝ) + 2} : Finset ℝ) fun z ⟨_, hzE⟩ ↦ ?_
  obtain ⟨c, _, δ, hδ, hχd⟩ := hχ_diff z hzE
  refine ⟨δ, hδ, fun y hy ↦ ((hχd y hy).1.differentiableAt).mul (hφ_diff y), ?_⟩
  have hev : ∀ᶠ y in 𝓝 z, deriv f y = c * φ y + trapCutoff R y * deriv φ y := by
    filter_upwards [Ioo_mem_nhds (by linarith : z - δ < z) (by linarith : z < z + δ)] with y hy
    exact ((hχd y hy).1.mul (hφ_diff y).hasDerivAt).deriv
  have hc : ContinuousAt (fun y ↦ c * φ y + trapCutoff R y * deriv φ y) z :=
    (continuous_const.mul hφ_cont |>.add (hχ_cont.mul hφ'_cont)).continuousAt
  exact hc.congr (EventuallyEq.symm hev)

/-- **General 1D weighted Nash inequality (`lem-may2508`)**:
if $r \ge 0$ satisfies the structural monotonicity, asymptotic, and quadratic cumulative-growth
hypotheses $\overline{\overline{r}}(x) \le C_1 \max(1, \overline{r}(x)^2) r(x)$, and if
$\varphi \ge 0$ is any $C^1$ function with $\varphi r, \varphi^2 r, (\varphi')^2 r \in
L^1(\mathbb{R})$, then
$$\int_{\mathbb{R}} \varphi(x)^2 r(x)\,dx
  \le \frac{2}{\theta} \Bigl(\int_{\mathbb{R}} \varphi(x) r(x)\,dx\Bigr)^2
    + 8 C_1 \max(1, \theta^2) \int_{\mathbb{R}} \varphi'(x)^2 r(x)\,dx.$$ -/
theorem weighted_nash_inequality {r φ : ℝ → ℝ} {r_pos C₁ θ : ℝ}
    (hr_mono : Monotone r) (hrc : Continuous r) (hr_nonneg : ∀ x, 0 ≤ r x)
    (hr_top : Tendsto r atTop (𝓝 r_pos)) (hr_pos_gt : 0 < r_pos)
    (hr_int₀ : IntegrableOn r (Iic 0))
    (hR_int : ∀ x, IntegrableOn (weightCumul r) (Iic x))
    (hC₁ : 0 ≤ C₁)
    (hr_growth : ∀ x, weightDoubleCumul r x ≤ C₁ * max 1 (weightCumul r x ^ 2) * r x)
    (hθ : 0 < θ)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_c1 : ContDiff ℝ 1 φ)
    (hφ_r_int : Integrable (fun x ↦ φ x * r x))
    (hφ2_r_int : Integrable (fun x ↦ φ x ^ 2 * r x))
    (hφ'2_r_int : Integrable (fun x ↦ deriv φ x ^ 2 * r x)) :
    ∫ x, φ x ^ 2 * r x ≤
      (2 / θ) * (∫ x, φ x * r x) ^ 2 +
        8 * C₁ * max 1 (θ ^ 2) * ∫ x, deriv φ x ^ 2 * r x := by
  have hφ_cont : Continuous φ := hφ_c1.continuous
  have hφ_diff : ∀ x, DifferentiableAt ℝ φ x := fun x ↦
    (hφ_c1.differentiable one_ne_zero).differentiableAt
  let f : ℕ → ℝ → ℝ := fun R z ↦ trapCutoff R z * φ z
  have hstep : ∀ R : ℕ, ∫ z, f R z ^ 2 * r z ≤
      (2 / θ) * (∫ z, f R z * r z) ^ 2 +
        8 * C₁ * max 1 (θ ^ 2) * ∫ z, deriv (f R) z ^ 2 * r z := fun R ↦
    weighted_nash_trapCutoff hr_mono hrc hr_nonneg hr_top hr_pos_gt hr_int₀ hR_int hC₁ hr_growth
      hθ hφ_nonneg hφ_c1 R
  have htend_l1 : Tendsto (fun R ↦ ∫ z, f R z * r z) atTop (𝓝 (∫ z, φ z * r z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ φ z * r z)
      (fun R ↦ (((trapCutoff_props R).1.mul hφ_cont).mul hrc).measurable.aestronglyMeasurable)
      hφ_r_int (fun R ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · have hχ := (trapCutoff_props R).2.1 z
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hχ.1 (hφ_nonneg z)) (hr_nonneg z))]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hφ_nonneg z) hχ.2) (hr_nonneg z)
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt |z|
      filter_upwards [eventually_ge_atTop N₀] with R hR
      have hz_mem : z ∈ Ioo (-((R : ℝ) + 1)) ((R : ℝ) + 1) := by
        have hlt : |z| < (R : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hR)
        rw [abs_lt] at hlt; exact ⟨by linarith, by linarith⟩
      simp [f, (trapCutoff_props R).2.2.2.1 z hz_mem]
  have htend_l2 : Tendsto (fun R ↦ ∫ z, f R z ^ 2 * r z) atTop (𝓝 (∫ z, φ z ^ 2 * r z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ φ z ^ 2 * r z)
      (fun R ↦ ((((trapCutoff_props R).1.mul hφ_cont).pow 2).mul
        hrc).measurable.aestronglyMeasurable)
      hφ2_r_int (fun R ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · have hχ := (trapCutoff_props R).2.1 z
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hr_nonneg z))]
      have hsq : f R z ^ 2 ≤ φ z ^ 2 := by
        dsimp only [f]
        have hle : trapCutoff R z * φ z ≤ φ z := mul_le_of_le_one_left (hφ_nonneg z) hχ.2
        nlinarith [mul_nonneg hχ.1 (hφ_nonneg z)]
      exact mul_le_mul_of_nonneg_right hsq (hr_nonneg z)
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt |z|
      filter_upwards [eventually_ge_atTop N₀] with R hR
      have hz_mem : z ∈ Ioo (-((R : ℝ) + 1)) ((R : ℝ) + 1) := by
        have hlt : |z| < (R : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hR)
        rw [abs_lt] at hlt; exact ⟨by linarith, by linarith⟩
      simp [f, (trapCutoff_props R).2.2.2.1 z hz_mem]
  have htend_h1 : Tendsto (fun R ↦ ∫ z, deriv (f R) z ^ 2 * r z) atTop
      (𝓝 (∫ z, deriv φ z ^ 2 * r z)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ 2 * (φ z ^ 2 * r z) + 2 * (deriv φ z ^ 2 * r z))
      (fun R ↦ (((measurable_deriv (f R)).pow_const 2).mul hrc.measurable).aestronglyMeasurable)
      ((hφ2_r_int.const_mul 2).add (hφ'2_r_int.const_mul 2)) (fun R ↦ ?_)
      (Eventually.of_forall fun z ↦ ?_)
    · let E : Finset ℝ := {-((R : ℝ) + 2), -((R : ℝ) + 1), (R : ℝ) + 1, (R : ℝ) + 2}
      filter_upwards [compl_mem_ae_iff.mpr (E.finite_toSet.measure_zero volume)] with z hz
      obtain ⟨c, hc, δ, hδ, hχd⟩ := (trapCutoff_props R).2.2.2.2.2 z hz
      have hd : deriv (f R) z = c * φ z + trapCutoff R z * deriv φ z :=
        ((hχd z ⟨by linarith, by linarith⟩).1.mul (hφ_diff z).hasDerivAt).deriv
      have hχ := (trapCutoff_props R).2.1 z
      have hc2 : c ^ 2 ≤ 1 := by rw [← sq_abs c]; exact pow_le_one₀ (abs_nonneg _) hc
      have hχ2 : trapCutoff R z ^ 2 ≤ 1 := by nlinarith
      have hsq : deriv (f R) z ^ 2 ≤ 2 * φ z ^ 2 + 2 * deriv φ z ^ 2 := by
        rw [hd]
        have h1 : (c * φ z + trapCutoff R z * deriv φ z) ^ 2 ≤
            2 * (c * φ z) ^ 2 + 2 * (trapCutoff R z * deriv φ z) ^ 2 := by
          nlinarith [sq_nonneg (c * φ z - trapCutoff R z * deriv φ z)]
        have h2 : (c * φ z) ^ 2 ≤ φ z ^ 2 := by
          rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hc2
        have h3 : (trapCutoff R z * deriv φ z) ^ 2 ≤ deriv φ z ^ 2 := by
          rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hχ2
        linarith
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hr_nonneg z))]
      nlinarith [hr_nonneg z]
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt |z|
      filter_upwards [eventually_ge_atTop N₀] with R hR
      have hz_mem : z ∈ Ioo (-((R : ℝ) + 1)) ((R : ℝ) + 1) := by
        have hlt : |z| < (R : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hR)
        rw [abs_lt] at hlt; exact ⟨by linarith, by linarith⟩
      have hev : ∀ᶠ y in 𝓝 z, f R y = φ y := by
        filter_upwards [Ioo_mem_nhds hz_mem.1 hz_mem.2] with y hy
        simp [f, (trapCutoff_props R).2.2.2.1 y hy]
      rw [EventuallyEq.deriv_eq hev]
  exact le_of_tendsto_of_tendsto htend_l2
    (((htend_l1.pow 2).const_mul (2 / θ)).add (htend_h1.const_mul (8 * C₁ * max 1 (θ ^ 2))))
    (Eventually.of_forall hstep)

end WeightedPolyaSzego

/-! ### 2. Positive logistic weight witness and negative sharpness witnesses -/

section WeightedNashWitnesses

/-- The canonical logistic weight $r(x) = e^x / (1 + e^x)$ on $\mathbb{R}$, which interpolates
smoothly between $e^x$ as $x \to -\infty$ and $1$ as $x \to +\infty$. -/
def logisticWeight (x : ℝ) : ℝ :=
  Real.exp x / (1 + Real.exp x)

/-- Definitional expansion of `TauCeti.PDE.logisticWeight`. -/
theorem logisticWeight_def :
    logisticWeight = fun x ↦ Real.exp x / (1 + Real.exp x) := rfl

/-- Pointwise evaluation of `TauCeti.PDE.logisticWeight`. -/
@[simp, grind =]
theorem logisticWeight_apply (x : ℝ) :
    logisticWeight x = Real.exp x / (1 + Real.exp x) := rfl

/-- Positivity of `TauCeti.PDE.logisticWeight`. -/
theorem logisticWeight_pos (x : ℝ) : 0 < logisticWeight x := by
  rw [logisticWeight_apply]
  positivity

/-- Nonnegativity of `TauCeti.PDE.logisticWeight`. -/
theorem logisticWeight_nonneg (x : ℝ) : 0 ≤ logisticWeight x :=
  (logisticWeight_pos x).le

/-- Upper bound `logisticWeight x < 1`. -/
theorem logisticWeight_lt_one (x : ℝ) : logisticWeight x < 1 := by
  rw [logisticWeight_apply, div_lt_one (by positivity)]
  linarith

/-- Continuity of `TauCeti.PDE.logisticWeight`. -/
theorem continuous_logisticWeight : Continuous logisticWeight := by
  rw [logisticWeight_def]
  exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun x ↦ by positivity

/-- Monotonicity of `TauCeti.PDE.logisticWeight`. -/
theorem monotone_logisticWeight : Monotone logisticWeight := by
  intro x y hxy
  rw [logisticWeight_apply, logisticWeight_apply]
  have hx : 0 < 1 + Real.exp x := by positivity
  have hy : 0 < 1 + Real.exp y := by positivity
  rw [div_le_div_iff₀ hx hy]
  have hex : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
  linarith

/-- Asymptotic limit $\lim_{x \to +\infty} r(x) = 1$. -/
theorem tendsto_logisticWeight_atTop : Tendsto logisticWeight atTop (𝓝 1) := by
  have heq : logisticWeight = fun x ↦ (Real.exp (-x) + 1)⁻¹ := by
    ext x
    rw [logisticWeight_apply, Real.exp_neg]
    have hpos : 0 < Real.exp x := Real.exp_pos x
    field_simp [hpos.ne']
  rw [heq]
  have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hden : Tendsto (fun x : ℝ ↦ Real.exp (-x) + 1) atTop (𝓝 (0 + 1)) :=
    h1.add tendsto_const_nhds
  simpa using hden.inv₀ (by norm_num)

/-- Integrability of `logisticWeight` on $(-\infty, x]$ for every $x \in \mathbb{R}$. -/
theorem integrableOn_logisticWeight_Iic (x : ℝ) : IntegrableOn logisticWeight (Iic x) := by
  have hbd : ∀ y ∈ Iic x, ‖logisticWeight y‖ ≤ Real.exp y := by
    intro y _
    rw [Real.norm_of_nonneg (logisticWeight_nonneg y), logisticWeight_apply]
    exact div_le_self (Real.exp_pos y).le (by linarith [Real.exp_pos y])
  exact (integrableOn_exp_Iic x).mono' continuous_logisticWeight.measurable.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall hbd))

/-- Exact formula for the first cumulative primitive of `logisticWeight`:
$\overline{r}(x) = \log(1 + e^x)$. -/
theorem weightCumul_logisticWeight (x : ℝ) :
    weightCumul logisticWeight x = Real.log (1 + Real.exp x) := by
  rw [weightCumul_apply]
  have hderiv : ∀ y ∈ Iic x,
      HasDerivAt (fun z ↦ Real.log (1 + Real.exp z)) (logisticWeight y) y := by
    intro y _
    have hpos : (1 + Real.exp y) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun z ↦ 1 + Real.exp z) (Real.exp y) y := by
      simpa using (Real.hasDerivAt_exp y).const_add 1
    simpa [logisticWeight_apply, div_eq_mul_inv, mul_comm] using h1.log hpos
  have hbot : Tendsto (fun z ↦ Real.log (1 + Real.exp z)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ ↦ 1 + Real.exp z) atBot (𝓝 1) := by
      simpa using tendsto_const_nhds.add Real.tendsto_exp_atBot
    have h2 : Tendsto (fun z ↦ Real.log (1 + Real.exp z)) atBot (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    simpa only [Real.log_one] using h2
  have hftc :=
    integral_Iic_of_hasDerivAt_of_tendsto' hderiv (integrableOn_logisticWeight_Iic x) hbot
  simpa only [sub_zero] using hftc

/-- Integrability of `weightCumul logisticWeight` on $(-\infty, x]$ for every $x \in
\mathbb{R}$. -/
theorem integrableOn_weightCumul_logisticWeight_Iic (x : ℝ) :
    IntegrableOn (weightCumul logisticWeight) (Iic x) := by
  have hbd : ∀ y ∈ Iic x, ‖weightCumul logisticWeight y‖ ≤ Real.exp y := by
    intro y _
    rw [Real.norm_of_nonneg (weightCumul_nonneg logisticWeight_nonneg y),
      weightCumul_logisticWeight y]
    exact le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
  have hcont : Continuous (weightCumul logisticWeight) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_weightCumul continuous_logisticWeight
        integrableOn_logisticWeight_Iic y).continuousAt
  exact (integrableOn_exp_Iic x).mono' hcont.measurable.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall hbd))

/-- **Explicit cumulative growth bound for `logisticWeight` (`21may2543` (ii))**:
$$\overline{\overline{r}}(x) \le 6 \max(1, \overline{r}(x)^2)\, r(x)
  \qquad \forall x \in \mathbb{R}.$$ -/
theorem logisticWeight_doubleCumul_le (x : ℝ) :
    weightDoubleCumul logisticWeight x ≤
      6 * max 1 (weightCumul logisticWeight x ^ 2) * logisticWeight x := by
  rcases le_or_gt x 0 with hx_le | hx_gt
  · have hr_ge : Real.exp x / 2 ≤ logisticWeight x := by
      rw [logisticWeight_apply]
      have hex : 1 + Real.exp x ≤ 2 := by linarith [Real.exp_le_one_iff.mpr hx_le]
      exact div_le_div_of_nonneg_left (Real.exp_pos x).le (by positivity) hex
    have hR2_le : weightDoubleCumul logisticWeight x ≤ Real.exp x := by
      rw [weightDoubleCumul_apply]
      have hpt : ∀ y ∈ Iic x, weightCumul logisticWeight y ≤ Real.exp y := fun y _ ↦ by
        rw [weightCumul_logisticWeight]
        exact le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
      calc ∫ y in Iic x, weightCumul logisticWeight y
          ≤ ∫ y in Iic x, Real.exp y :=
            setIntegral_mono_on (integrableOn_weightCumul_logisticWeight_Iic x)
              (integrableOn_exp_Iic x) measurableSet_Iic hpt
        _ = Real.exp x := integral_exp_Iic x
    have hmax_ge : (1 : ℝ) ≤ max 1 (weightCumul logisticWeight x ^ 2) := le_max_left _ _
    calc weightDoubleCumul logisticWeight x
        ≤ Real.exp x := hR2_le
      _ = 2 * (Real.exp x / 2) := by ring
      _ ≤ 2 * logisticWeight x := by linarith
      _ ≤ 6 * 1 * logisticWeight x := by nlinarith [logisticWeight_nonneg x]
      _ ≤ 6 * max 1 (weightCumul logisticWeight x ^ 2) * logisticWeight x := by
          gcongr
          exact logisticWeight_nonneg x
  · have hr_ge : (1 / 2 : ℝ) ≤ logisticWeight x := by
      have hex : 1 ≤ Real.exp x := Real.one_le_exp hx_gt.le
      rw [logisticWeight_apply, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hR1_ge : max (Real.log 2) x ≤ weightCumul logisticWeight x := by
      rw [weightCumul_logisticWeight]
      refine max_le ?_ ?_
      · exact Real.log_le_log (by norm_num) (by linarith [Real.one_le_exp hx_gt.le])
      · calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
          _ ≤ Real.log (1 + Real.exp x) := Real.log_le_log (Real.exp_pos x) (by linarith)
    have hR2_zero : weightDoubleCumul logisticWeight 0 ≤ 1 := by
      rw [weightDoubleCumul_apply]
      have hpt : ∀ y ∈ Iic (0 : ℝ), weightCumul logisticWeight y ≤ Real.exp y := fun y _ ↦ by
        rw [weightCumul_logisticWeight]
        exact le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
      calc ∫ y in Iic (0 : ℝ), weightCumul logisticWeight y
          ≤ ∫ y in Iic (0 : ℝ), Real.exp y :=
            setIntegral_mono_on (integrableOn_weightCumul_logisticWeight_Iic 0)
              (integrableOn_exp_Iic 0) measurableSet_Iic hpt
        _ = 1 := integral_exp_Iic_zero
    have hR2_split : weightDoubleCumul logisticWeight x =
        weightDoubleCumul logisticWeight 0 + ∫ y in (0 : ℝ)..x, weightCumul logisticWeight y := by
      rw [weightDoubleCumul_apply, weightDoubleCumul_apply,
        ← intervalIntegral.integral_Iic_sub_Iic
          (integrableOn_weightCumul_logisticWeight_Iic 0)
          (integrableOn_weightCumul_logisticWeight_Iic x)]
      ring
    have hR1_ub : ∀ y ∈ uIcc (0 : ℝ) x, weightCumul logisticWeight y ≤ 1 + y := by
      intro y hy
      rw [uIcc_of_le hx_gt.le] at hy
      rw [weightCumul_logisticWeight]
      have h1 : 1 + Real.exp y ≤ Real.exp (1 + y) := by
        have h2 : 1 ≤ Real.exp y := Real.one_le_exp hy.1
        calc 1 + Real.exp y ≤ Real.exp y + Real.exp y := by linarith
          _ = 2 * Real.exp y := by ring
          _ ≤ Real.exp 1 * Real.exp y := by
              have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              exact mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos y).le
          _ = Real.exp (1 + y) := (Real.exp_add 1 y).symm
      calc Real.log (1 + Real.exp y) ≤ Real.log (Real.exp (1 + y)) :=
            Real.log_le_log (by positivity) h1
        _ = 1 + y := Real.log_exp (1 + y)
    have hint_ub : ∫ y in (0 : ℝ)..x, weightCumul logisticWeight y ≤ x + x ^ 2 / 2 := by
      have hRc : Continuous (weightCumul logisticWeight) :=
        continuous_iff_continuousAt.mpr fun y ↦
          (hasDerivAt_weightCumul continuous_logisticWeight
            integrableOn_logisticWeight_Iic y).continuousAt
      have hint1 : IntervalIntegrable (weightCumul logisticWeight) volume 0 x :=
        hRc.intervalIntegrable 0 x
      have hint2 : IntervalIntegrable (fun y : ℝ ↦ 1 + y) volume 0 x :=
        (continuous_const.add continuous_id).intervalIntegrable 0 x
      have hmono := intervalIntegral.integral_mono_on hx_gt.le hint1 hint2 fun y hy ↦
        hR1_ub y (by rw [uIcc_of_le hx_gt.le]; exact hy)
      have hcalc : ∫ y in (0 : ℝ)..x, (1 + y) = x + x ^ 2 / 2 := by
        have hadd := intervalIntegral.integral_add
          (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)) (a := 0) (b := x))
          (continuous_id.intervalIntegrable 0 x)
        have h1 : (∫ _ in (0 : ℝ)..x, (1 : ℝ)) = x := by simp
        have h2 : (∫ y in (0 : ℝ)..x, y) = x ^ 2 / 2 := by simp
        simpa [id, h1, h2] using hadd
      linarith
    have hR2_ub : weightDoubleCumul logisticWeight x ≤ 1 + x + x ^ 2 / 2 := by linarith
    have hx_le_R1 : x ≤ weightCumul logisticWeight x := le_trans (le_max_right _ _) hR1_ge
    have hpoly : 1 + x + x ^ 2 / 2 ≤ 3 * max 1 (x ^ 2) := by
      rcases le_or_gt x 1 with hx1 | hx1
      · have h1 : 1 + x + x ^ 2 / 2 ≤ 3 := by nlinarith
        exact h1.trans (by nlinarith [le_max_left (1 : ℝ) (x ^ 2)])
      · have h1 : 1 + x + x ^ 2 / 2 ≤ 3 * x ^ 2 := by nlinarith
        exact h1.trans (by nlinarith [le_max_right (1 : ℝ) (x ^ 2)])
    have hmax_mono : max 1 (x ^ 2) ≤ max 1 (weightCumul logisticWeight x ^ 2) :=
      max_le_max_left 1 (by nlinarith [hx_gt.le, hx_le_R1])
    calc weightDoubleCumul logisticWeight x
        ≤ 3 * max 1 (x ^ 2) := hR2_ub.trans hpoly
      _ ≤ 3 * max 1 (weightCumul logisticWeight x ^ 2) := by linarith
      _ = 6 * max 1 (weightCumul logisticWeight x ^ 2) * (1 / 2) := by ring
      _ ≤ 6 * max 1 (weightCumul logisticWeight x ^ 2) * logisticWeight x := by
          gcongr

/-- **Positive witness for the weighted Nash inequality**: instantiates `weighted_nash_antitone`
on the logistic weight $r(x) = e^x / (1 + e^x)$ with $C_1 = 6$, yielding an explicit valid
weighted Nash bound for any antitone $C^1$ nonnegative function $\varphi$. -/
theorem logisticWeight_nash_antitone {φ : ℝ → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hφ_anti : Antitone φ) (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_c1 : ContDiff ℝ 1 φ)
    (hφ_r_int : Integrable (fun x ↦ φ x * logisticWeight x))
    (hφ2_r_int : Integrable (fun x ↦ φ x ^ 2 * logisticWeight x))
    (hφ'2_r_int : Integrable (fun x ↦ deriv φ x ^ 2 * logisticWeight x)) :
    ∫ x, φ x ^ 2 * logisticWeight x ≤
      (2 / θ) * (∫ x, φ x * logisticWeight x) ^ 2 +
        48 * max 1 (θ ^ 2) * ∫ x, deriv φ x ^ 2 * logisticWeight x := by
  have h := weighted_nash_antitone monotone_logisticWeight continuous_logisticWeight
    logisticWeight_nonneg tendsto_logisticWeight_atTop zero_lt_one
    (integrableOn_logisticWeight_Iic 0) integrableOn_weightCumul_logisticWeight_Iic
    (by norm_num : (0 : ℝ) ≤ 6) logisticWeight_doubleCumul_le hθ hφ_anti hφ_nonneg hφ_c1
    hφ_r_int hφ2_r_int hφ'2_r_int
  linarith

/-- **Negative sharpness witness (failure of cumulative growth condition `(ii)`)**:
for a monotone increasing integrable-on-left weight with polynomial left tail $(1 - x)^{-4}$ for
$x \le 0$, its double primitive behaves as $\frac{1}{6}(1 - x)^{-2}$, which exceeds
$C_1 \max(1, \overline{r}(x)^2) r(x)$ for large negative $x$ regardless of $C_1 \ge 0$. -/
theorem polyTailWeight_violates_doubleCumul_growth (C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    ∃ x ≤ (0 : ℝ),
      (1 / 6 : ℝ) * (1 - x) ^ (-2 : ℤ) >
        C₁ * max 1 (((1 / 3 : ℝ) * (1 - x) ^ (-3 : ℤ)) ^ 2) * (1 - x) ^ (-4 : ℤ) := by
  refine ⟨-(6 * C₁ + 1), by linarith, ?_⟩
  set N : ℝ := 1 - (-(6 * C₁ + 1))
  have hN_gt : 1 < N := by dsimp only [N]; linarith
  have hN_sq : 6 * C₁ < N ^ 2 := by
    have hN_eq : N = 6 * C₁ + 2 := by dsimp only [N]; ring
    rw [hN_eq]
    nlinarith
  have hR1_le_one : ((1 / 3 : ℝ) * N ^ (-3 : ℤ)) ^ 2 ≤ 1 := by
    have hinv : N ^ (-3 : ℤ) ≤ 1 := by
      rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_le_one_iff₀]
      right
      exact one_le_pow₀ hN_gt.le
    have hinv_nn : 0 ≤ N ^ (-3 : ℤ) := by positivity
    nlinarith
  rw [max_eq_left hR1_le_one, mul_one]
  have hN4_pos : 0 < N ^ 4 := by positivity
  rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, show (-4 : ℤ) = -(4 : ℕ) by rfl,
    zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, gt_iff_lt]
  have h1 : C₁ * (N ^ 4)⁻¹ < (1 / 6 : ℝ) * (N ^ 2)⁻¹ := by
    have hmul : C₁ < (1 / 6 : ℝ) * N ^ 2 := by linarith
    have h2 : C₁ * (N ^ 4)⁻¹ < ((1 / 6 : ℝ) * N ^ 2) * (N ^ 4)⁻¹ :=
      mul_lt_mul_of_pos_right hmul (inv_pos.mpr hN4_pos)
    have h3 : ((1 / 6 : ℝ) * N ^ 2) * (N ^ 4)⁻¹ = (1 / 6 : ℝ) * (N ^ 2)⁻¹ := by
      field_simp [hN_gt.ne']
    linarith
  exact h1

/-- **Negative sharpness witness (non-supersolution failure in dissipation)**:
when $\rho$ is a subsolution rather than a supersolution ($\partial_t \rho - \partial_{xx}\rho +
\partial_x(v\rho) < 0$), the pointwise relative-entropy production term in
`deriv_sq_div_sub_rhoWeightedDiffOp` can be strictly positive. Specifically, for $v = 0$,
$q(t, x) = 1$, and $\rho(t, x) = e^{-t}$, $\partial_t ((q/\rho)^2) - \mathcal{D}_\rho((q/\rho)^2)
= 2 e^{2t} > 0$. -/
theorem non_supersolution_dissipation_counterexample (t x : ℝ) :
    let ρ : ℝ → ℝ → ℝ := fun s _ ↦ Real.exp (-s)
    let v : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let q : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    0 < deriv (fun s ↦ (q s x / ρ s x) ^ 2) t -
      rhoWeightedDiffOp ρ v (fun s y ↦ (q s y / ρ s y) ^ 2) t x := by
  intro ρ v q
  have hD : rhoWeightedDiffOp ρ v (fun s y ↦ (q s y / ρ s y) ^ 2) t x = 0 :=
    rhoWeightedDiffOp_const_space ρ v (fun s ↦ (1 / Real.exp (-s)) ^ 2) t x
  have hfn : (fun s ↦ (q s x / ρ s x) ^ 2) = fun s ↦ Real.exp (2 * s) := by
    ext s
    dsimp only [q, ρ]
    rw [one_div, Real.exp_neg, inv_inv, ← Real.exp_nat_mul]
    ring_nf
  have hderiv : deriv (fun s ↦ (q s x / ρ s x) ^ 2) t = 2 * Real.exp (2 * t) := by
    rw [hfn]
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (Real.exp (2 * t) * 2) t :=
      (Real.hasDerivAt_exp (2 * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))
    rw [hd.deriv]
    ring
  rw [hD, hderiv, sub_zero]
  positivity

end WeightedNashWitnesses

end TauCeti.PDE
