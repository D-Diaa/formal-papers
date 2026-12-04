module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Distributional Solutions of the 1D Filtration Equation

Distributional formulation (`d.ent`) of the 1D filtration equation `u_t - (Ψ(u))_{xx} = 0` on
`ℝ × (0, T]` for continuous nonlinearities `Ψ : ℝ → ℝ` and initial data `u₀ : ℝ → ℝ`, together
with horizon monotonicity, initial-trace recovery (`u(·, 0) = u₀` a.e.), classical-to-distributional
verification (`r.smooth`), and positive/negative witnesses.

## Main declarations

- `PorousMedium.IsSmoothCompactInitTest1D`: space-time smooth test functions on `ℝ × [0, T)`.
- `PorousMedium.IsDistributionalFiltrationSol1D`: distributional solutions in
  `C([0, T]; L¹(ℝ)) ∩ L^∞(ℝ × [0, T])`.
- `PorousMedium.isDistributionalFiltrationSol1D_sub_const_iff`: invariance under shifting `Ψ` by a
  constant.
- `PorousMedium.IsDistributionalFiltrationSol1D.mono_horizon`: restriction to smaller time horizons.
- `PorousMedium.IsDistributionalFiltrationSol1D.integral_terminal_sub_init`: integrated-to-`T`
  distributional identity for `C^∞` spatially compactly supported test functions.
- `PorousMedium.IsDistributionalFiltrationSol1D.sub_integral_terminal`: cancellation of initial data
  for the difference of two distributional solutions with the same initial datum.
- `PorousMedium.IsDistributionalFiltrationSol1D.ae_eq_init`: recovery of `u(·, 0) = u₀` a.e.
- `PorousMedium.isDistributionalFiltrationSol1D_of_classical`: classical `C^{2,1}` solutions are
  distributional solutions (`r.smooth`).
- `PorousMedium.ae_eq_zero_of_forall_integral_mul_contDiff_compact`,
  `PorousMedium.tendsto_setIntegral_abs_comp_sub`,
  `PorousMedium.continuousOn_integral_mul_compact`: reusable compact-test `L¹`/`L^∞` continuity and
  duality helpers.
- Positive and negative witnesses for `IsSmoothCompactInitTest1D` and
  `IsDistributionalFiltrationSol1D`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set intervalIntegral
open scoped ContDiff Convolution ENNReal NNReal Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Test Functions and Distributional Solution Predicate -/

section DistributionalDef

/-- Admissible test function `φ ∈ C_c^∞(ℝ × [0, T))`: `C^∞` on `ℝ × ℝ`, vanishing outside a
compact spatial strip `[-R, R]` and on `[T - δ, ∞)` for some `R, δ > 0`. -/
def IsSmoothCompactInitTest1D (φ : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry φ) ∧
    (∃ R > 0, ∀ x t, R ≤ |x| → φ x t = 0) ∧
    (∃ δ > 0, ∀ x t, T - δ ≤ t → φ x t = 0)

@[simp, grind =]
theorem isSmoothCompactInitTest1D_iff {φ : ℝ → ℝ → ℝ} {T : ℝ} :
    IsSmoothCompactInitTest1D φ T ↔
      ContDiff ℝ ∞ (Function.uncurry φ) ∧
        (∃ R > 0, ∀ x t, R ≤ |x| → φ x t = 0) ∧
        (∃ δ > 0, ∀ x t, T - δ ≤ t → φ x t = 0) := Iff.rfl

theorem isSmoothCompactInitTest1D_zero (T : ℝ) :
    IsSmoothCompactInitTest1D (fun _ _ ↦ 0) T :=
  ⟨contDiff_const, ⟨1, zero_lt_one, fun _ _ _ ↦ rfl⟩, ⟨1, zero_lt_one, fun _ _ _ ↦ rfl⟩⟩

theorem IsSmoothCompactInitTest1D.add {φ ψ : ℝ → ℝ → ℝ} {T : ℝ}
    (hφ : IsSmoothCompactInitTest1D φ T) (hψ : IsSmoothCompactInitTest1D ψ T) :
    IsSmoothCompactInitTest1D (fun x t ↦ φ x t + ψ x t) T := by
  rcases hφ with ⟨hcd1, ⟨R₁, hR₁, hsp1⟩, ⟨δ₁, hδ₁, htm1⟩⟩
  rcases hψ with ⟨hcd2, ⟨R₂, hR₂, hsp2⟩, ⟨δ₂, hδ₂, htm2⟩⟩
  refine ⟨hcd1.add hcd2, ⟨max R₁ R₂, lt_max_of_lt_left hR₁, fun x t hx ↦ ?_⟩,
    ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x t ht ↦ ?_⟩⟩
  · change φ x t + ψ x t = 0
    rw [hsp1 x t ((le_max_left R₁ R₂).trans hx), hsp2 x t ((le_max_right R₁ R₂).trans hx),
      add_zero]
  · change φ x t + ψ x t = 0
    rw [htm1 x t (by linarith [min_le_left δ₁ δ₂]), htm2 x t (by linarith [min_le_right δ₁ δ₂]),
      add_zero]

theorem IsSmoothCompactInitTest1D.smul {φ : ℝ → ℝ → ℝ} {T : ℝ} (c : ℝ)
    (hφ : IsSmoothCompactInitTest1D φ T) :
    IsSmoothCompactInitTest1D (fun x t ↦ c * φ x t) T := by
  rcases hφ with ⟨hcd, ⟨R, hR, hsp⟩, ⟨δ, hδ, htm⟩⟩
  refine ⟨contDiff_const.mul hcd, ⟨R, hR, fun x t hx ↦ ?_⟩, ⟨δ, hδ, fun x t ht ↦ ?_⟩⟩
  · change c * φ x t = 0; rw [hsp x t hx, mul_zero]
  · change c * φ x t = 0; rw [htm x t ht, mul_zero]

theorem IsSmoothCompactInitTest1D.sub {φ ψ : ℝ → ℝ → ℝ} {T : ℝ}
    (hφ : IsSmoothCompactInitTest1D φ T) (hψ : IsSmoothCompactInitTest1D ψ T) :
    IsSmoothCompactInitTest1D (fun x t ↦ φ x t - ψ x t) T := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hφ.add (hψ.smul (-1))

/-- Product `x t ↦ h x * g t` of `C_c^∞(ℝ)` spatial and `C_c^∞((-∞, T))` temporal functions is an
admissible test function in `IsSmoothCompactInitTest1D`. -/
theorem isSmoothCompactInitTest1D_mul {h g : ℝ → ℝ} {T R δ : ℝ}
    (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g) (hR : 0 < R) (hδ : 0 < δ)
    (hh_supp : ∀ x, R ≤ |x| → h x = 0) (hg_supp : ∀ t, T - δ ≤ t → g t = 0) :
    IsSmoothCompactInitTest1D (fun x t ↦ h x * g t) T :=
  ⟨(hh.comp contDiff_fst).mul (hg.comp contDiff_snd),
    ⟨R, hR, fun x t hx ↦ by change h x * g t = 0; rw [hh_supp x hx, zero_mul]⟩,
    ⟨δ, hδ, fun x t ht ↦ by change h x * g t = 0; rw [hg_supp t ht, mul_zero]⟩⟩

/-- Distributional solution `u ∈ C([0, T]; L¹(ℝ)) ∩ L^∞(ℝ × [0, T])` of the 1D filtration equation
`u_t - (Ψ(u))_{xx} = 0` on `ℝ × (0, T]` with initial datum `u₀`. -/
def IsDistributionalFiltrationSol1D (Ψ : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, Integrable (fun x ↦ u x t)) ∧
    (∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦ ∫ x, |u x t - u x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0)) ∧
    (∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ᵐ x, |u x t| ≤ M) ∧
    ∀ φ : ℝ → ℝ → ℝ, IsSmoothCompactInitTest1D φ T →
      (∫ t in (0 : ℝ)..T, ∫ x : ℝ,
          (u x t * deriv (fun s ↦ φ x s) t +
            Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x)) +
        ∫ x : ℝ, u₀ x * φ x 0 = 0

@[simp, grind =]
theorem isDistributionalFiltrationSol1D_iff {Ψ : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T : ℝ} :
    IsDistributionalFiltrationSol1D Ψ u₀ u T ↔
      (∀ t ∈ Icc 0 T, Integrable (fun x ↦ u x t)) ∧
        (∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦ ∫ x, |u x t - u x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0)) ∧
        (∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ᵐ x, |u x t| ≤ M) ∧
        ∀ φ : ℝ → ℝ → ℝ, IsSmoothCompactInitTest1D φ T →
          (∫ t in (0 : ℝ)..T, ∫ x : ℝ,
              (u x t * deriv (fun s ↦ φ x s) t +
                Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x)) +
            ∫ x : ℝ, u₀ x * φ x 0 = 0 := Iff.rfl

private lemma contDiff_deriv_of_contDiff_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) :=
  contDiff_infty.2 fun n ↦
    (contDiff_succ_iff_deriv.1 (contDiff_infty.1 hf (n + 1))).2.2

private lemma deriv_eq_zero_of_compact {f : ℝ → ℝ} {R : ℝ}
    (hsupp : ∀ x, R ≤ |x| → f x = 0) {x : ℝ} (hx : R < |x|) : deriv f x = 0 := by
  have hnhds : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    exact hsupp y hy.le
  simpa [deriv_const] using hnhds.deriv_eq

private lemma abs_ge_of_not_mem_Icc {x R : ℝ} (hx : x ∉ Icc (-R) R) : R ≤ |x| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · exact le_trans (by linarith) (neg_le_abs x)
  · exact le_trans (by linarith) (le_abs_self x)

private lemma hasCompactSupport_of_supp {f : ℝ → ℝ} (R : ℝ)
    (hsupp : ∀ x, R ≤ |x| → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    fun x hx ↦ by_contra fun hnot ↦ Function.mem_support.1 hx (hsupp x (abs_ge_of_not_mem_Icc hnot))

private lemma hasCompactSupport_deriv_of_compact {f : ℝ → ℝ} (R : ℝ)
    (hsupp : ∀ x, R ≤ |x| → f x = 0) : HasCompactSupport (deriv f) :=
  hasCompactSupport_of_supp (R + 1)
    (fun _ hx ↦ deriv_eq_zero_of_compact (R := R) hsupp (by linarith))

private lemma integral_eq_intervalIntegral_of_supp {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x, R ≤ |x| → f x = 0) :
    ∫ x : ℝ, f x = ∫ x in (-R)..R, f x := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Icc]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Icc (-R) R
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    exact hsupp x (abs_ge_of_not_mem_Icc hx)

private lemma integral_deriv_eq_zero_of_compact {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ x, R ≤ |x| → f x = 0) :
    ∫ x : ℝ, deriv f x = 0 := by
  have hc : Continuous (deriv f) := (contDiff_deriv_of_contDiff_infty hf).continuous
  rw [integral_eq_intervalIntegral_of_supp (by positivity : 0 < R + 1)
      (fun _ hx ↦ deriv_eq_zero_of_compact (R := R) hsupp (by linarith)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hf.differentiable (by simp) x).hasDerivAt) (hc.intervalIntegrable _ _),
    hsupp (R + 1) (by rw [abs_of_pos (by linarith)]; linarith),
    hsupp (-(R + 1)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith), sub_self]

private lemma integrable_mul_compact_of_integrable {u g : ℝ → ℝ}
    (hu : Integrable u) (hg : Continuous g) (R : ℝ)
    (hg_supp : ∀ x, R ≤ |x| → g x = 0) : Integrable (fun x ↦ u x * g x) := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support (hasCompactSupport_of_supp R hg_supp)
  refine (hu.norm.const_mul C).mono' (hu.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC x) (abs_nonneg _)

private lemma exists_abs_bound_on_Icc {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ) (M : ℝ) :
    ∃ C ≥ 0, ∀ r, |r| ≤ M → |Ψ r| ≤ C := by
  by_cases hM0 : 0 ≤ M
  · obtain ⟨x₀, _, hx₀⟩ := (isCompact_Icc (a := -M) (b := M)).exists_isMaxOn
      ⟨0, by simp [hM0]⟩ hΨ.continuousOn.abs
    exact ⟨max |Ψ x₀| 0, le_max_right _ _, fun r hr ↦
      (hx₀ (abs_le.1 hr)).trans (le_max_left _ _)⟩
  · exact ⟨0, le_rfl, fun r hr ↦ by linarith [abs_nonneg r]⟩

private lemma integrable_comp_mul_compact_of_ae_bdd {u g Ψ : ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) {M : ℝ} (hu_bdd : ∀ᵐ x, |u x| ≤ M)
    (hΨ : Continuous Ψ) (hg : Continuous g) (R : ℝ)
    (hg_supp : ∀ x, R ≤ |x| → g x = 0) : Integrable (fun x ↦ Ψ (u x) * g x) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_bound_on_Icc hΨ M
  have hg_int : Integrable g :=
    hg.integrable_of_hasCompactSupport (hasCompactSupport_of_supp R hg_supp)
  refine (hg_int.norm.const_mul C).mono'
    ((hΨ.comp_aestronglyMeasurable hu_meas).mul hg.aestronglyMeasurable) ?_
  filter_upwards [hu_bdd] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC (u x) hx) le_rfl (abs_nonneg _) hC0

private lemma continuous_dt_of_contDiff {φ : ℝ → ℝ → ℝ} (hcd : ContDiff ℝ ∞ (Function.uncurry φ)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ p.1 s) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ p.1 s) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry φ) p (0, 1) := by
    ext p
    have hlin : HasDerivAt (fun s : ℝ ↦ (p.1, s)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact ((hcd.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hlin).deriv
  rw [heq]
  exact (hcd.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma continuous_dxx_of_contDiff {φ : ℝ → ℝ → ℝ} (hcd : ContDiff ℝ ∞ (Function.uncurry φ)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ φ y p.2)) p.1) := by
  have hf1 : ∀ x t, deriv (fun y ↦ φ y t) x = fderiv ℝ (Function.uncurry φ) (x, t) (1, 0) :=
    fun x t ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
      exact ((hcd.differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt x hlin).deriv
  set g : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (Function.uncurry φ) p (1, 0)
  have hgcd : ContDiff ℝ ∞ g := (hcd.fderiv_right (by simp)).clm_apply contDiff_const
  have heq : (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ φ y p.2)) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ g p (1, 0) := by
    ext p
    rw [show (deriv (fun y ↦ φ y p.2)) = fun y ↦ g (y, p.2) from
      funext fun y ↦ hf1 y p.2]
    have hlin : HasDerivAt (fun y : ℝ ↦ (y, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hgcd.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hlin).deriv
  rw [heq]
  exact (hgcd.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Shifting a nonlinearity `Ψ` by a constant `c` does not change `IsDistributionalFiltrationSol1D`
for `0 ≤ T`, because `∫ ∂_{xx} φ(x, t) dx = 0` for every admissible test function `φ`. -/
theorem isDistributionalFiltrationSol1D_sub_const_iff {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (c : ℝ) {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) :
    IsDistributionalFiltrationSol1D (fun r ↦ Ψ r - c) u₀ u T ↔
      IsDistributionalFiltrationSol1D Ψ u₀ u T := by
  refine and_congr_right fun hu_int ↦ and_congr_right fun _ ↦
    and_congr_right fun ⟨M, hu_bdd⟩ ↦ forall₂_congr fun φ hφ ↦ ?_
  rcases hφ with ⟨hcd, ⟨R, hR, hsupp⟩, -⟩
  have hdd_supp : ∀ x t, R + 2 ≤ |x| → deriv (deriv (fun y ↦ φ y t)) x = 0 := fun x t hx ↦
    deriv_eq_zero_of_compact (R := R + 1)
      (fun y hy ↦ deriv_eq_zero_of_compact (R := R) (fun z hz ↦ hsupp z t hz) (by linarith))
      (by linarith)
  have hint_eq : ∀ t ∈ Icc 0 T,
      ∫ x : ℝ, (u x t * deriv (fun s ↦ φ x s) t +
          (Ψ (u x t) - c) * deriv (deriv (fun y ↦ φ y t)) x) =
        ∫ x : ℝ, (u x t * deriv (fun s ↦ φ x s) t +
          Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x) := fun t ht ↦ by
    have hct : ContDiff ℝ ∞ (fun y ↦ φ y t) := hcd.comp (contDiff_id.prodMk contDiff_const)
    have hdd_cont : Continuous (deriv (deriv (fun y ↦ φ y t))) :=
      (contDiff_deriv_of_contDiff_infty (contDiff_deriv_of_contDiff_infty hct)).continuous
    have hdd_int : Integrable (fun x ↦ c * deriv (deriv (fun y ↦ φ y t)) x) :=
      (continuous_const.mul hdd_cont).integrable_of_hasCompactSupport
        ((hasCompactSupport_deriv_of_compact (R + 1)
          (fun y hy ↦ deriv_eq_zero_of_compact (R := R) (fun z hz ↦ hsupp z t hz)
            (by linarith))).comp_left (mul_zero c))
    have h1 : Integrable (fun x ↦ u x t * deriv (fun s ↦ φ x s) t) :=
      integrable_mul_compact_of_integrable (hu_int t ht)
        ((continuous_dt_of_contDiff hcd).comp (continuous_id.prodMk continuous_const))
        (R + 1) (fun x hx ↦ by
          have hnhds : (fun s ↦ φ x s) =ᶠ[𝓝 t] 0 :=
            Eventually.of_forall fun s ↦ hsupp x s (by linarith)
          simpa [deriv_const] using hnhds.deriv_eq)
    have h2 : Integrable (fun x ↦ Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x) :=
      integrable_comp_mul_compact_of_ae_bdd (hu_int t ht).aestronglyMeasurable (hu_bdd t ht)
        hΨ hdd_cont (R + 2) (fun x hx ↦ hdd_supp x t hx)
    have heq_fn : (fun x ↦ u x t * deriv (fun s ↦ φ x s) t +
          (Ψ (u x t) - c) * deriv (deriv (fun y ↦ φ y t)) x) =
        fun x ↦ (u x t * deriv (fun s ↦ φ x s) t +
          Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x) -
          c * deriv (deriv (fun y ↦ φ y t)) x := by ext x; ring
    rw [heq_fn, integral_sub (f := fun x ↦ u x t * deriv (fun s ↦ φ x s) t +
          Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x) (h1.add h2) hdd_int,
      MeasureTheory.integral_const_mul,
      integral_deriv_eq_zero_of_compact (contDiff_deriv_of_contDiff_infty hct)
        (by positivity : 0 < R + 1)
        (fun x hx ↦ deriv_eq_zero_of_compact (R := R) (fun y hy ↦ hsupp y t hy) (by linarith)),
      mul_zero, sub_zero]
  rw [intervalIntegral.integral_congr fun t ht ↦ hint_eq t (uIcc_of_le hT ▸ ht)]

private lemma integrableOn_Icc_of_ae_norm_le {f : ℝ → ℝ} {R B : ℝ}
    (hf : AEStronglyMeasurable f volume) (hB : ∀ᵐ x, |f x| ≤ B) :
    IntegrableOn f (Icc (-R) R) :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := B)).mono' hf.restrict
    (ae_restrict_of_ae (hB.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx))

/-- If `v i → w` in `L¹([-R, R])` with uniform a.e. `L^∞` bound `M`, and `Ψ` is continuous, then
`Ψ ∘ v i → Ψ ∘ w` in `L¹([-R, R])`. -/
theorem tendsto_setIntegral_abs_comp_sub {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ) {M R : ℝ}
    (hR : 0 < R) {ι : Type*} {l : Filter ι} {v : ι → ℝ → ℝ} {w : ℝ → ℝ}
    (hv_meas : ∀ᶠ i in l, AEStronglyMeasurable (v i) volume)
    (hw_meas : AEStronglyMeasurable w volume)
    (hv_bdd : ∀ᶠ i in l, ∀ᵐ x, |v i x| ≤ M) (hw_bdd : ∀ᵐ x, |w x| ≤ M)
    (htend : Tendsto (fun i ↦ ∫ x in Icc (-R) R, |v i x - w x|) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x in Icc (-R) R, |Ψ (v i x) - Ψ (w x)|) l (𝓝 0) := by
  by_cases hM0 : M < 0
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun i ↦ ?_)
    have hfalse : ∀ᵐ x, False := hw_bdd.mono fun x hx ↦ by linarith [abs_nonneg (w x)]
    have hzero : ∫ x in Icc (-R) R, |Ψ (v i x) - Ψ (w x)| = 0 := by
      rw [MeasureTheory.integral_congr_ae (ae_restrict_of_ae (hfalse.mono fun _ h ↦ h.elim)),
        integral_zero]
    exact hzero.symm
  push Not at hM0
  obtain ⟨C, hC0, hC⟩ := exists_abs_bound_on_Icc hΨ M
  have huc : UniformContinuousOn Ψ (Icc (-M) M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hΨ.continuousOn
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (4 * R)) (by positivity)
  have hL1 : ∀ᶠ i in l, ∫ x in Icc (-R) R, |v i x - w x| < ε * δ / (4 * C + 4) :=
    (Metric.tendsto_nhds.1 htend (ε * δ / (4 * C + 4)) (by positivity)).mono fun i hi ↦ by
      have hnn : 0 ≤ ∫ x in Icc (-R) R, |v i x - w x| := setIntegral_nonneg measurableSet_Icc
        fun _ _ ↦ abs_nonneg _
      simpa [Real.dist_eq, abs_of_nonneg hnn] using hi
  filter_upwards [hv_meas, hv_bdd, hL1] with i hvm hvb hi
  have hint_diff : IntegrableOn (fun x ↦ |v i x - w x|) (Icc (-R) R) :=
    integrableOn_Icc_of_ae_norm_le (continuous_abs.comp_aestronglyMeasurable (hvm.sub hw_meas))
      (by
        filter_upwards [hvb, hw_bdd] with x h1 h2
        simpa using (abs_sub _ _).trans (add_le_add h1 h2))
  have hint_comp : IntegrableOn (fun x ↦ |Ψ (v i x) - Ψ (w x)|) (Icc (-R) R) :=
    integrableOn_Icc_of_ae_norm_le
      (continuous_abs.comp_aestronglyMeasurable
        ((hΨ.comp_aestronglyMeasurable hvm).sub (hΨ.comp_aestronglyMeasurable hw_meas)))
      (by
        filter_upwards [hvb, hw_bdd] with x h1 h2
        simpa using (abs_sub _ _).trans (add_le_add (hC _ h1) (hC _ h2)))
  have hdom : (fun x ↦ |Ψ (v i x) - Ψ (w x)|) ≤ᵐ[volume.restrict (Icc (-R) R)]
      fun x ↦ ε / (4 * R) + ((2 * C + 2) / δ) * |v i x - w x| := by
    filter_upwards [ae_restrict_of_ae hvb, ae_restrict_of_ae hw_bdd] with x h1 h2
    by_cases hlt : |v i x - w x| < δ
    · have hpt := (hδ_uc (v i x) (abs_le.1 h1) (w x) (abs_le.1 h2)
        (by simpa [Real.dist_eq] using hlt)).le
      have : 0 ≤ ((2 * C + 2) / δ) * |v i x - w x| := by positivity
      linarith [show |Ψ (v i x) - Ψ (w x)| ≤ ε / (4 * R) from by simpa [Real.dist_eq] using hpt]
    · push Not at hlt
      have hbig : |Ψ (v i x) - Ψ (w x)| ≤ 2 * C + 2 :=
        (abs_sub _ _).trans (by linarith [hC _ h1, hC _ h2])
      have hmul : 1 ≤ |v i x - w x| / δ := (one_le_div hδ).2 hlt
      have h1' : (2 * C + 2) ≤ ((2 * C + 2) / δ) * |v i x - w x| := by
        calc 2 * C + 2 = (2 * C + 2) * 1 := (mul_one _).symm
          _ ≤ (2 * C + 2) * (|v i x - w x| / δ) := mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = ((2 * C + 2) / δ) * |v i x - w x| := by ring
      linarith [show 0 ≤ ε / (4 * R) by positivity]
  have hconst : IntegrableOn (fun _ : ℝ ↦ ε / (4 * R)) (Icc (-R) R) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hscaled := hint_diff.const_mul ((2 * C + 2) / δ)
  have hle : ∫ x in Icc (-R) R, |Ψ (v i x) - Ψ (w x)| ≤
      (2 * R) * (ε / (4 * R)) + ((2 * C + 2) / δ) * ∫ x in Icc (-R) R, |v i x - w x| := by
    calc ∫ x in Icc (-R) R, |Ψ (v i x) - Ψ (w x)|
        ≤ ∫ x in Icc (-R) R, (ε / (4 * R) + ((2 * C + 2) / δ) * |v i x - w x|) :=
          MeasureTheory.integral_mono_ae hint_comp (hconst.add hscaled) hdom
      _ = (∫ _ in Icc (-R) R, ε / (4 * R)) +
            ((2 * C + 2) / δ) * ∫ x in Icc (-R) R, |v i x - w x| := by
          rw [integral_add hconst hscaled, MeasureTheory.integral_const_mul]
      _ = (2 * R) * (ε / (4 * R)) + ((2 * C + 2) / δ) * ∫ x in Icc (-R) R, |v i x - w x| := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
          ring_nf
  have h1 : (2 * R) * (ε / (4 * R)) = ε / 2 := by field_simp; ring
  have h2 : ((2 * C + 2) / δ) * ∫ x in Icc (-R) R, |v i x - w x| < ε / 2 := by
    calc ((2 * C + 2) / δ) * ∫ x in Icc (-R) R, |v i x - w x|
        < ((2 * C + 2) / δ) * (ε * δ / (4 * C + 4)) := mul_lt_mul_of_pos_left hi (by positivity)
      _ = ε / 2 := by field_simp [show 4 * C + 4 ≠ 0 by positivity]; ring
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
  linarith

private lemma tendsto_integral_mul_compact_of_tendsto {R : ℝ} (hR : 0 < R)
    {ι : Type*} {l : Filter ι} {v : ι → ℝ → ℝ} {w : ℝ → ℝ} {g : ι → ℝ → ℝ} {g₀ : ℝ → ℝ}
    (hv_int : ∀ᶠ i in l, IntegrableOn (v i) (Icc (-R) R)) (hw_int : IntegrableOn w (Icc (-R) R))
    (hg_cont : ∀ᶠ i in l, Continuous (g i)) (hg₀_cont : Continuous g₀)
    (hg_supp : ∀ᶠ i in l, ∀ x, R ≤ |x| → g i x = 0) (hg₀_supp : ∀ x, R ≤ |x| → g₀ x = 0)
    (hg_bdd : ∃ C ≥ 0, ∀ᶠ i in l, ∀ x ∈ Icc (-R) R, |g i x| ≤ C)
    (hv_tend : Tendsto (fun i ↦ ∫ x in Icc (-R) R, |v i x - w x|) l (𝓝 0))
    (hg_tend : TendstoUniformlyOn g g₀ l (Icc (-R) R)) :
    Tendsto (fun i ↦ ∫ x, (v i x * g i x - w x * g₀ x)) l (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := hg_bdd
  have hg_unif : Tendsto (fun i ↦ sSup ((fun x ↦ |g i x - g₀ x|) '' Icc (-R) R)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hg_tend (ε / 2) (by positivity)] with i hi
    have hle : sSup ((fun x ↦ |g i x - g₀ x|) '' Icc (-R) R) ≤ ε / 2 :=
      csSup_le ⟨|g i 0 - g₀ 0|, Set.mem_image_of_mem _ ⟨by linarith, by linarith⟩⟩
        fun _ ⟨x, hx, hy⟩ ↦ hy ▸ (by simpa [Real.dist_eq, abs_sub_comm] using (hi x hx).le)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))]
    linarith
  have hzero : Tendsto (fun i ↦ C * (∫ x in Icc (-R) R, |v i x - w x|) +
      (∫ x in Icc (-R) R, |w x|) * sSup ((fun x ↦ |g i x - g₀ x|) '' Icc (-R) R)) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul hv_tend).add (tendsto_const_nhds.mul hg_unif))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [hv_int, hg_cont, hg_supp, hC] with i hvi hgi hgis hCi
  have hint_prod : ∀ {f₁ g₁ : ℝ → ℝ}, IntegrableOn f₁ (Icc (-R) R) →
      Continuous g₁ → (∀ x, R ≤ |x| → g₁ x = 0) → Integrable (fun x ↦ f₁ x * g₁ x) := by
    intro f₁ g₁ hf₁ hg₁ hg₁s
    obtain ⟨B, hB⟩ := hg₁.bounded_above_of_compact_support (hasCompactSupport_of_supp R hg₁s)
    have h1 : IntegrableOn (fun x ↦ f₁ x * g₁ x) (Icc (-R) R) :=
      (hf₁.norm.const_mul B).mono' (hf₁.aestronglyMeasurable.mul hg₁.aestronglyMeasurable.restrict)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm B]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hB x) (abs_nonneg _))
    have h2 : IntegrableOn (fun x ↦ f₁ x * g₁ x) (Icc (-R) R)ᶜ :=
      (integrableOn_zero (μ := volume) (s := (Icc (-R) R)ᶜ)).congr_fun
        (fun x hx ↦ by simp [hg₁s x (abs_ge_of_not_mem_Icc (by simpa using hx))])
        measurableSet_Icc.compl
    rw [← integrableOn_univ, ← Set.union_compl_self (Icc (-R) R)]
    exact h1.union h2
  have hint_sub : Integrable (fun x ↦ v i x * g i x - w x * g₀ x) :=
    (hint_prod hvi hgi hgis).sub (hint_prod hw_int hg₀_cont hg₀_supp)
  have heq_set : ∫ x, |v i x * g i x - w x * g₀ x| =
      ∫ x in Icc (-R) R, |v i x * g i x - w x * g₀ x| := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc (-R) R
    · rw [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hgis x (abs_ge_of_not_mem_Icc hx),
        hg₀_supp x (abs_ge_of_not_mem_Icc hx)]
  set S := sSup ((fun x ↦ |g i x - g₀ x|) '' Icc (-R) R)
  have hS_nn : 0 ≤ S := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  have hdom : ∀ x ∈ Icc (-R) R, |v i x * g i x - w x * g₀ x| ≤
      C * |v i x - w x| + |w x| * S := fun x hx ↦ by
    have h2 : |g i x - g₀ x| ≤ S := le_csSup
      (isCompact_Icc.image (hgi.sub hg₀_cont).abs).bddAbove (Set.mem_image_of_mem _ hx)
    calc |v i x * g i x - w x * g₀ x|
        = |(v i x - w x) * g i x + w x * (g i x - g₀ x)| := by congr 1; ring
      _ ≤ |(v i x - w x) * g i x| + |w x * (g i x - g₀ x)| := abs_add_le _ _
      _ = |v i x - w x| * |g i x| + |w x| * |g i x - g₀ x| := by rw [abs_mul, abs_mul]
      _ ≤ C * |v i x - w x| + |w x| * S := by
            rw [mul_comm C]
            gcongr
            exact hCi x hx
  have hCvw : IntegrableOn (fun x ↦ C * |v i x - w x|) (Icc (-R) R) volume :=
    ((hvi.sub hw_int).abs.const_mul C).congr (Eventually.of_forall fun _ ↦ rfl)
  have hwS : IntegrableOn (fun x ↦ |w x| * S) (Icc (-R) R) volume :=
    hw_int.abs.mul_const S
  calc ‖(∫ x, (v i x * g i x - w x * g₀ x)) - 0‖
      = |∫ x, (v i x * g i x - w x * g₀ x)| := by rw [sub_zero, Real.norm_eq_abs]
    _ ≤ ∫ x, |v i x * g i x - w x * g₀ x| := by
          simpa [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm (fun x ↦ v i x * g i x - w x * g₀ x)
    _ = ∫ x in Icc (-R) R, |v i x * g i x - w x * g₀ x| := heq_set
    _ ≤ ∫ x in Icc (-R) R, (C * |v i x - w x| + |w x| * S) :=
          setIntegral_mono_on hint_sub.abs.integrableOn (hCvw.add hwS) measurableSet_Icc hdom
    _ = C * (∫ x in Icc (-R) R, |v i x - w x|) + (∫ x in Icc (-R) R, |w x|) * S := by
          rw [integral_add hCvw hwS, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_mul_const]

/-- Continuity on `[0, T]` of `t ↦ ∫ x, v x t * G (x, t)` for `L¹([-R, R])`-continuous `v` and
continuous `G` supported in `|x| < R`. -/
theorem continuousOn_integral_mul_compact {R T : ℝ} (hR : 0 < R)
    {v : ℝ → ℝ → ℝ} (hv_int : ∀ t ∈ Icc 0 T, IntegrableOn (fun x ↦ v x t) (Icc (-R) R))
    (hv_tend : ∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦ ∫ x in Icc (-R) R, |v x t - v x t₀|)
      (𝓝[Icc 0 T] t₀) (𝓝 0))
    {G : ℝ × ℝ → ℝ} (hG : Continuous G) (hG_supp : ∀ x t, R ≤ |x| → G (x, t) = 0) :
    ContinuousOn (fun t ↦ ∫ x : ℝ, v x t * G (x, t)) (Icc 0 T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R) |>.prod (isCompact_Icc (a := 0) (b := T)))
    |>.exists_bound_of_continuousOn hG.continuousOn
  have huc := (isCompact_Icc (a := -R) (b := R) |>.prod (isCompact_Icc (a := 0) (b := T)))
    |>.uniformContinuousOn_of_continuous hG.continuousOn
  intro t₀ ht₀
  have hG_unif : TendstoUniformlyOn (fun t x ↦ G (x, t)) (fun x ↦ G (x, t₀))
      (𝓝[Icc 0 T] t₀) (Icc (-R) R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hδ),
      (self_mem_nhdsWithin : Icc 0 T ∈ 𝓝[Icc 0 T] t₀)] with t ht ht_mem x hx
    rw [dist_comm]
    exact hδ_uc (x, t) ⟨hx, ht_mem⟩ (x, t₀) ⟨hx, ht₀⟩ (by simpa [Prod.dist_eq] using ht)
  have hint_prod : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ v x t * G (x, t)) := fun t ht ↦ by
    obtain ⟨B, hB⟩ :=
      (hG.comp (continuous_id.prodMk continuous_const)).bounded_above_of_compact_support
        (hasCompactSupport_of_supp R fun x hx ↦ hG_supp x t hx)
    have h1 : IntegrableOn (fun x ↦ v x t * G (x, t)) (Icc (-R) R) :=
      ((hv_int t ht).norm.const_mul B).mono' ((hv_int t ht).aestronglyMeasurable.mul
        (hG.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.restrict)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm B]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hB x) (abs_nonneg _))
    have h2 : IntegrableOn (fun x ↦ v x t * G (x, t)) (Icc (-R) R)ᶜ :=
      (integrableOn_zero (μ := volume) (s := (Icc (-R) R)ᶜ)).congr_fun
        (fun x hx ↦ by simp [hG_supp x t (abs_ge_of_not_mem_Icc (by simpa using hx))])
        measurableSet_Icc.compl
    rw [← integrableOn_univ, ← Set.union_compl_self (Icc (-R) R)]
    exact h1.union h2
  change Tendsto (fun t ↦ ∫ x : ℝ, v x t * G (x, t)) (𝓝[Icc 0 T] t₀)
    (𝓝 (∫ x : ℝ, v x t₀ * G (x, t₀)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm := (tendsto_integral_mul_compact_of_tendsto hR
    (Filter.Eventually.mono (self_mem_nhdsWithin : Icc 0 T ∈ 𝓝[Icc 0 T] t₀) fun t ht ↦ hv_int t ht)
    (hv_int t₀ ht₀)
    (Eventually.of_forall fun t ↦ hG.comp (continuous_id.prodMk continuous_const))
    (hG.comp (continuous_id.prodMk continuous_const))
    (Eventually.of_forall fun t x hx ↦ hG_supp x t hx) (fun x hx ↦ hG_supp x t₀ hx)
    ⟨max C 0, le_max_right _ _,
      Filter.Eventually.mono (self_mem_nhdsWithin : Icc 0 T ∈ 𝓝[Icc 0 T] t₀)
        fun t ht x hx ↦ (hC (x, t) ⟨hx, ht⟩).trans (le_max_left _ _)⟩
    (hv_tend t₀ ht₀) hG_unif).norm
  simp only [norm_zero] at hnorm
  refine hnorm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp only [Function.comp_apply, id_eq]
  rw [← integral_sub (hint_prod t ht) (hint_prod t₀ ht₀)]

private lemma deriv_eq_zero_of_eventuallyEq_const {f : ℝ → ℝ} {c x : ℝ}
    (h : f =ᶠ[𝓝 x] fun _ ↦ c) : deriv f x = 0 := by
  simpa [deriv_const] using h.deriv_eq

private lemma tendsto_setIntegral_abs_sub_Icc {u : ℝ → ℝ → ℝ} {T R : ℝ}
    (hu_int : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ u x t))
    (hu_cont : ∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦ ∫ x, |u x t - u x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0)) :
    ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t ↦ ∫ x in Icc (-R) R, |u x t - u x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0) :=
  fun t₀ ht₀ ↦ squeeze_zero'
    (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
    (Filter.Eventually.mono (self_mem_nhdsWithin : Icc 0 T ∈ 𝓝[Icc 0 T] t₀) fun t ht ↦
      setIntegral_le_integral ((hu_int t ht).sub (hu_int t₀ ht₀)).abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _))
    (hu_cont t₀ ht₀)

private lemma continuousOn_distributional_time_integrand {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hu_int : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ u x t))
    (hu_cont : ∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦ ∫ x, |u x t - u x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0))
    {M : ℝ} (hu_bdd : ∀ t ∈ Icc 0 T, ∀ᵐ x, |u x t| ≤ M)
    {φ : ℝ → ℝ → ℝ} (hcd : ContDiff ℝ ∞ (Function.uncurry φ))
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ x t, R ≤ |x| → φ x t = 0) :
    ContinuousOn (fun t ↦ ∫ x : ℝ,
        (u x t * deriv (fun s ↦ φ x s) t + Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x))
      (Icc 0 T) := by
  have hdt_cont := continuous_dt_of_contDiff hcd
  have hdd_cont := continuous_dxx_of_contDiff hcd
  have hdt_supp : ∀ x t, R + 2 ≤ |x| → deriv (fun s ↦ φ x s) t = 0 := fun x t hx ↦ by
    have hnhds : (fun s ↦ φ x s) =ᶠ[𝓝 t] 0 := Eventually.of_forall fun s ↦ hsupp x s (by linarith)
    simpa [deriv_const] using hnhds.deriv_eq
  have hdd_supp : ∀ x t, R + 2 ≤ |x| → deriv (deriv (fun y ↦ φ y t)) x = 0 := fun x t hx ↦
    deriv_eq_zero_of_compact (R := R + 1)
      (fun y hy ↦ deriv_eq_zero_of_compact (R := R) (fun z hz ↦ hsupp z t hz) (by linarith))
      (by linarith)
  obtain ⟨CΨ, _, hCΨ⟩ := exists_abs_bound_on_Icc hΨ M
  have hu_tend_loc := tendsto_setIntegral_abs_sub_Icc (R := R + 2) hu_int hu_cont
  have hc1 := continuousOn_integral_mul_compact (by positivity : 0 < R + 2)
    (fun t ht ↦ (hu_int t ht).integrableOn) hu_tend_loc hdt_cont hdt_supp
  have hc2 := continuousOn_integral_mul_compact (by positivity : 0 < R + 2)
    (fun t ht ↦ integrableOn_Icc_of_ae_norm_le
      (hΨ.comp_aestronglyMeasurable (hu_int t ht).aestronglyMeasurable)
      ((hu_bdd t ht).mono fun x hx ↦ hCΨ (u x t) hx))
    (fun t₀ ht₀ ↦ tendsto_setIntegral_abs_comp_sub hΨ (by positivity : 0 < R + 2)
      (Filter.Eventually.mono (self_mem_nhdsWithin : Icc 0 T ∈ 𝓝[Icc 0 T] t₀)
        fun t ht ↦ (hu_int t ht).aestronglyMeasurable)
      (hu_int t₀ ht₀).aestronglyMeasurable
      (Filter.Eventually.mono (self_mem_nhdsWithin : Icc 0 T ∈ 𝓝[Icc 0 T] t₀)
        fun t ht ↦ hu_bdd t ht)
      (hu_bdd t₀ ht₀) (hu_tend_loc t₀ ht₀))
    hdd_cont hdd_supp
  change ContinuousOn (fun t ↦ ∫ x : ℝ, u x t * deriv (fun s ↦ φ x s) t) (Icc 0 T) at hc1
  change ContinuousOn (fun t ↦ ∫ x : ℝ, Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x)
    (Icc 0 T) at hc2
  refine (hc1.add hc2).congr fun t ht ↦ ?_
  dsimp only [Pi.add_apply]
  have hdt_x : Continuous (fun x ↦ deriv (fun s ↦ φ x s) t) :=
    hdt_cont.comp (continuous_id.prodMk continuous_const)
  have hdd_x : Continuous (fun x ↦ deriv (deriv (fun y ↦ φ y t)) x) :=
    hdd_cont.comp (continuous_id.prodMk continuous_const)
  rw [integral_add
    (integrable_mul_compact_of_integrable (hu_int t ht) hdt_x (R + 2)
      (fun x hx ↦ hdt_supp x t hx))
    (integrable_comp_mul_compact_of_ae_bdd (hu_int t ht).aestronglyMeasurable (hu_bdd t ht)
      hΨ hdd_x (R + 2) (fun x hx ↦ hdd_supp x t hx))]

/-- Restricting a distributional solution on `[0, T]` to a smaller time horizon `[0, T']`
(`0 ≤ T' ≤ T`) yields a distributional solution on `[0, T']`. -/
theorem IsDistributionalFiltrationSol1D.mono_horizon {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T' T : ℝ} (hT' : 0 ≤ T') (hle : T' ≤ T)
    (hsol : IsDistributionalFiltrationSol1D Ψ u₀ u T) :
    IsDistributionalFiltrationSol1D Ψ u₀ u T' := by
  rcases hsol with ⟨hu_int, hu_cont, ⟨M, hu_bdd⟩, heq⟩
  refine ⟨fun t ht ↦ hu_int t ⟨ht.1, ht.2.trans hle⟩,
    fun t₀ ht₀ ↦ (hu_cont t₀ ⟨ht₀.1, ht₀.2.trans hle⟩).mono_left
      (nhdsWithin_mono t₀ (Icc_subset_Icc_right hle)),
    ⟨M, fun t ht ↦ hu_bdd t ⟨ht.1, ht.2.trans hle⟩⟩, fun φ ⟨hcd, ⟨R, hR, hsupp⟩, ⟨δ, hδ, htm⟩⟩ ↦ ?_⟩
  have hφT : IsSmoothCompactInitTest1D φ T :=
    ⟨hcd, ⟨R, hR, hsupp⟩, ⟨δ, hδ, fun x t ht ↦ htm x t (by linarith)⟩⟩
  have hcont := continuousOn_distributional_time_integrand hΨ hu_int hu_cont hu_bdd hcd hR hsupp
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((hcont.mono (Icc_subset_Icc_right hle)).intervalIntegrable_of_Icc (μ := volume) hT')
    ((hcont.mono (Icc_subset_Icc_left hT')).intervalIntegrable_of_Icc (μ := volume) hle)
  have hzero : ∫ t in T'..T, ∫ x : ℝ, (u x t * deriv (fun s ↦ φ x s) t +
      Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x) = 0 := by
    rw [intervalIntegral.integral_of_le hle]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hgt : T' - δ < t := by linarith [ht.1]
    have hdt0 : ∀ x, deriv (fun s ↦ φ x s) t = 0 := fun x ↦ by
      have hnhds : (fun s ↦ φ x s) =ᶠ[𝓝 t] 0 := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs; exact htm x s hs.le
      simpa [deriv_const] using hnhds.deriv_eq
    have hdd0 : ∀ x, deriv (deriv (fun y ↦ φ y t)) x = 0 := fun x ↦ by
      have h0 : (fun y ↦ φ y t) = 0 := funext fun y ↦ htm y t hgt.le; simp [h0]
    simp [hdt0, hdd0]
  rw [hzero, add_zero] at hadd
  rw [hadd]; exact heq φ hφT

/-- Du Bois–Reymond / mollification lemma on `ℝ`: an integrable function orthogonal to every
compactly supported `C^∞` test function vanishes almost everywhere. -/
theorem ae_eq_zero_of_forall_integral_mul_contDiff_compact {w : ℝ → ℝ} (hw : Integrable w)
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → (∃ R > 0, ∀ x, R ≤ |x| → g x = 0) →
      ∫ x : ℝ, w x * g x = 0) : w =ᵐ[volume] 0 := by
  have hzero_on : ∀ n : ℕ, ∫ x in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), |w x| = 0 := fun n ↦ by
    set R : ℝ := (n : ℝ) + 1
    set w₀ : ℝ → ℝ := hw.aestronglyMeasurable.mk w
    have hw₀ : w =ᵐ[volume] w₀ := hw.aestronglyMeasurable.ae_eq_mk
    set sgn₀ : ℝ → ℝ := Set.indicator (Icc (-R) R) (fun x ↦ if 0 ≤ w₀ x then 1 else -1)
    have hsgn₀_meas : Measurable sgn₀ :=
      Measurable.indicator (Measurable.ite (measurableSet_le measurable_zero
        hw.aestronglyMeasurable.stronglyMeasurable_mk.measurable) measurable_const measurable_const)
        measurableSet_Icc
    have hsgn₀_bdd : ∀ x, |sgn₀ x| ≤ 1 := fun x ↦ by
      by_cases hx : x ∈ Icc (-R) R
      · by_cases hw' : 0 ≤ w₀ x <;> simp [sgn₀, hx, hw']
      · simp [sgn₀, hx]
    have hsgn₀_int : Integrable sgn₀ := by
      have h1 : IntegrableOn sgn₀ (Icc (-R) R) :=
        integrableOn_Icc_of_ae_norm_le hsgn₀_meas.aestronglyMeasurable
          (Eventually.of_forall hsgn₀_bdd)
      have h2 : IntegrableOn sgn₀ (Icc (-R) R)ᶜ :=
        (integrableOn_zero (μ := volume) (s := (Icc (-R) R)ᶜ)).congr_fun
          (fun x hx ↦ by
            have hnot : x ∉ Icc (-R) R := hx
            simp [sgn₀, hnot])
          measurableSet_Icc.compl
      rw [← integrableOn_univ, ← Set.union_compl_self (Icc (-R) R)]
      exact h1.union h2
    set ρ : ℕ → ContDiffBump (0 : ℝ) := fun k ↦ ContDiffBump.shrinking zero_lt_one k
    set g : ℕ → ℝ → ℝ := fun k ↦ (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] sgn₀
    have hg_cd : ∀ k, ContDiff ℝ ∞ (g k) := fun k ↦
      (ρ k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (ρ k).contDiff_normed hsgn₀_int.locallyIntegrable
    have hg_supp : ∀ k x, R + 2 ≤ |x| → g k x = 0 := fun k x hx ↦ by
      by_contra hne
      rcases Set.mem_add.1 (ContDiffBump.tsupport_normed_convolution_subset
        (μ := volume) (g := sgn₀) (ρ k) (subset_closure hne)) with ⟨y, hy, z, hz, hyz⟩
      have hy_le : |y| ≤ 1 := by
        have hy' : |y| ≤ (ρ k).rOut := by
          simpa [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hy
        refine hy'.trans ?_
        rw [show (ρ k).rOut = 1 / ((k : ℝ) + 1) from ContDiffBump.rOut_shrinking zero_lt_one k]
        exact div_le_self zero_le_one (by linarith)
      have hsub_supp : tsupport sgn₀ ⊆ Icc (-R) R :=
        isClosed_Icc.closure_subset_iff.2 Set.support_indicator_subset
      have hz_le : |z| ≤ R := abs_le.2 (hsub_supp hz)
      linarith [show |x| ≤ |y| + |z| by rw [← hyz]; exact abs_add_le y z]
    have hg_ae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one)
      (Eventually.of_forall fun k ↦ by
        rw [ContDiffBump.rOut_shrinking_eq_two_mul_rIn zero_lt_one k]) hsgn₀_int.locallyIntegrable
    have hdom : ∀ k, ∀ᵐ x, ‖w x * g k x‖ ≤ |w x| := fun k ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hle1 : |g k x| ≤ 1 := by
        simpa only [Real.norm_eq_abs] using ContDiffBump.norm_normed_convolution_le (μ := volume)
          (ρ k) (g := sgn₀) (M := 1) (fun y ↦ by simpa only [Real.norm_eq_abs] using hsgn₀_bdd y) x
      exact mul_le_of_le_one_right (abs_nonneg _) hle1
    have htend : Tendsto (fun k ↦ ∫ x, w x * g k x) atTop (𝓝 (∫ x, w x * sgn₀ x)) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ |w x|)
        (fun k ↦ hw.aestronglyMeasurable.mul (hg_cd k).continuous.aestronglyMeasurable)
        hw.abs hdom (by filter_upwards [hg_ae] with x hx; exact tendsto_const_nhds.mul hx)
    have hzero_int : ∫ x, w x * sgn₀ x = 0 := tendsto_nhds_unique htend
      (tendsto_const_nhds.congr fun k ↦ (h (g k) (hg_cd k) ⟨R + 2, by positivity, hg_supp k⟩).symm)
    have heq_abs :
        (fun x ↦ w x * sgn₀ x) =ᵐ[volume] Set.indicator (Icc (-R) R) (fun x ↦ |w x|) := by
      filter_upwards [hw₀] with x hx
      by_cases hxR : x ∈ Icc (-R) R
      · simp only [sgn₀, Set.indicator_of_mem hxR]; rw [hx]
        split_ifs with h0
        · rw [mul_one, abs_of_nonneg h0]
        · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h0)]
      · simp [sgn₀, hxR]
    rwa [MeasureTheory.integral_congr_ae heq_abs,
      MeasureTheory.integral_indicator measurableSet_Icc] at hzero_int
  have hae_on : ∀ n : ℕ, ∀ᵐ x, x ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) → w x = 0 := fun n ↦
    (ae_restrict_iff' measurableSet_Icc).1 (((setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hw.abs.integrableOn).1 (hzero_on n)).mono
      fun _ hx ↦ abs_eq_zero.1 hx)
  filter_upwards [ae_all_iff.2 hae_on] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  exact hx n (abs_le.1 (by linarith))

private lemma abs_integral_mul_cutoff_deriv_add_le {F : ℝ → ℝ} {a b L η : ℝ} (hab : a < b)
    (hF : ContinuousOn F (Icc a b)) (hbd : ∀ t ∈ Icc a b, |F t - L| ≤ η) :
    |(∫ t in a..b, F t * deriv (fun t ↦ Real.smoothTransition ((b - t) / (b - a))) t) + L| ≤ η := by
  set g : ℝ → ℝ := fun t ↦ Real.smoothTransition ((b - t) / (b - a))
  have hg_cd : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const (b - a))
  have hg_d : Continuous (deriv g) := (contDiff_deriv_of_contDiff_infty hg_cd).continuous
  have hg_nonpos : ∀ t, deriv g t ≤ 0 := fun t ↦ le_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.1 ((hg_cd.differentiable (by simp) t).hasDerivAt)).mono_left
      (nhdsWithin_mono t (s := Ioi t) (t := ({t} : Set ℝ)ᶜ) fun _ hy ↦ ne_of_gt hy))
    (eventually_nhdsWithin_of_forall fun s (hs : t < s) ↦ by
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hab).le))) (sub_nonneg.2 hs.le))
  have hftc : ∫ t in a..b, deriv g t = -1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hg_cd.differentiable (by simp) t).hasDerivAt) (hg_d.intervalIntegrable a b)]
    simp [g, (sub_pos.2 hab).ne']
  have hi1 : IntervalIntegrable (fun t ↦ F t * deriv g t) volume a b :=
    (hF.mul hg_d.continuousOn).intervalIntegrable_of_Icc hab.le
  have hi2 : IntervalIntegrable (fun t ↦ L * deriv g t) volume a b :=
    (hg_d.intervalIntegrable a b).const_mul L
  rw [show (∫ t in a..b, F t * deriv g t) + L = ∫ t in a..b, (F t - L) * deriv g t from by
    simp_rw [sub_mul]; rw [intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, hftc]; ring]
  refine (intervalIntegral.abs_integral_le_integral_abs hab.le).trans ?_
  rw [← show ∫ t in a..b, η * (-deriv g t) = η from by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hftc, neg_neg, mul_one]]
  refine intervalIntegral.integral_mono_on hab.le ((hi1.sub hi2).congr (fun _ _ ↦ by ring) |>.abs)
    ((hg_d.intervalIntegrable a b).neg.const_mul η) fun t ht ↦ ?_
  rw [abs_mul, abs_of_nonpos (hg_nonpos t)]
  exact mul_le_mul_of_nonneg_right (hbd t ht) (neg_nonneg.2 (hg_nonpos t))

private lemma distributional_mul_time_cutoff_eq {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T R δ : ℝ} (hT : 0 ≤ T) (hR : 0 < R) (hδ : 0 < δ)
    (hsol : IsDistributionalFiltrationSol1D Ψ u₀ u T)
    {ψ : ℝ → ℝ → ℝ} (hcd : ContDiff ℝ ∞ (Function.uncurry ψ))
    (hsupp : ∀ x t, R ≤ |x| → ψ x t = 0)
    {g : ℝ → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : ∀ t, T - δ ≤ t → g t = 0) :
    (∫ t in (0 : ℝ)..T,
        ((∫ x : ℝ, u x t * deriv (fun s ↦ ψ x s) t +
            Ψ (u x t) * deriv (deriv (fun y ↦ ψ y t)) x) * g t +
          (∫ x : ℝ, u x t * ψ x t) * deriv g t)) +
      ∫ x : ℝ, u₀ x * (ψ x 0 * g 0) = 0 := by
  rcases hsol with ⟨hu_int, _, ⟨M, hu_bdd⟩, heq⟩
  have hdt_cont := continuous_dt_of_contDiff hcd
  have hdd_cont := continuous_dxx_of_contDiff hcd
  have hdt_supp : ∀ x t, R + 2 ≤ |x| → deriv (fun s ↦ ψ x s) t = 0 := fun x t hx ↦
    deriv_eq_zero_of_eventuallyEq_const (Eventually.of_forall fun s ↦ hsupp x s (by linarith))
  have hdd_supp : ∀ x t, R + 2 ≤ |x| → deriv (deriv (fun y ↦ ψ y t)) x = 0 := fun x t hx ↦
    deriv_eq_zero_of_compact (R := R + 1)
      (fun y hy ↦ deriv_eq_zero_of_compact (R := R) (fun z hz ↦ hsupp z t hz) (by linarith))
      (by linarith)
  have hφ : IsSmoothCompactInitTest1D (fun x t ↦ ψ x t * g t) T :=
    ⟨hcd.mul (hg_cd.comp contDiff_snd), ⟨R, hR, fun x t hx ↦ by simp [hsupp x t hx]⟩,
      ⟨δ, hδ, fun x t ht ↦ by simp [hg_supp t ht]⟩⟩
  have hsplit : ∀ t ∈ Icc 0 T,
      (∫ x : ℝ, u x t * deriv (fun s ↦ ψ x s * g s) t +
        Ψ (u x t) * deriv (deriv (fun y ↦ ψ y t * g t)) x) =
      (∫ x : ℝ, u x t * deriv (fun s ↦ ψ x s) t +
        Ψ (u x t) * deriv (deriv (fun y ↦ ψ y t)) x) * g t +
      (∫ x : ℝ, u x t * ψ x t) * deriv g t := fun t ht ↦ by
    have hd_s : ∀ x, deriv (fun s ↦ ψ x s * g s) t =
        deriv (fun s ↦ ψ x s) t * g t + ψ x t * deriv g t := fun x ↦
      (((hcd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt.mul
        ((hg_cd.differentiable (by simp) t).hasDerivAt)).deriv
    have hd_xx : ∀ x, deriv (deriv (fun y ↦ ψ y t * g t)) x =
        deriv (deriv (fun y ↦ ψ y t)) x * g t := fun x ↦ by
      have hct : ContDiff ℝ ∞ (fun y ↦ ψ y t) := hcd.comp (contDiff_id.prodMk contDiff_const)
      change deriv (fun y ↦ deriv (fun z ↦ ψ z t * g t) y) x = _
      rw [show (fun y ↦ deriv (fun z ↦ ψ z t * g t) y) = fun y ↦ deriv (fun z ↦ ψ z t) y * g t from
        funext fun y ↦ ((hct.differentiable (by simp) y).hasDerivAt.mul_const (g t)).deriv]
      exact (((contDiff_deriv_of_contDiff_infty hct).differentiable (by simp)
        x).hasDerivAt.mul_const (g t)).deriv
    have h1 : Integrable (fun x ↦ u x t * deriv (fun s ↦ ψ x s) t) :=
      integrable_mul_compact_of_integrable (hu_int t ht)
        (hdt_cont.comp (continuous_id.prodMk continuous_const)) (R + 2)
        (fun x hx ↦ hdt_supp x t hx)
    have h2 : Integrable (fun x ↦ Ψ (u x t) * deriv (deriv (fun y ↦ ψ y t)) x) :=
      integrable_comp_mul_compact_of_ae_bdd (hu_int t ht).aestronglyMeasurable (hu_bdd t ht)
        hΨ (hdd_cont.comp (continuous_id.prodMk continuous_const)) (R + 2)
        (fun x hx ↦ hdd_supp x t hx)
    have h3 : Integrable (fun x ↦ u x t * ψ x t) :=
      integrable_mul_compact_of_integrable (hu_int t ht)
        (hcd.continuous.comp (continuous_id.prodMk continuous_const)) R
        (fun x hx ↦ hsupp x t hx)
    have h12 : Integrable (fun x ↦ (u x t * deriv (fun s ↦ ψ x s) t +
        Ψ (u x t) * deriv (deriv (fun y ↦ ψ y t)) x) * g t) := (h1.add h2).mul_const (g t)
    have hpt : (fun x : ℝ ↦ u x t * deriv (fun s ↦ ψ x s * g s) t +
          Ψ (u x t) * deriv (deriv (fun y ↦ ψ y t * g t)) x) =
        fun x ↦ (u x t * deriv (fun s ↦ ψ x s) t + Ψ (u x t) * deriv (deriv (fun y ↦ ψ y t)) x) *
          g t + (u x t * ψ x t) * deriv g t := funext fun x ↦ by rw [hd_s x, hd_xx x]; ring
    rw [hpt, integral_add h12 (h3.mul_const (deriv g t)),
      MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const]
  have hmain := heq (fun x t ↦ ψ x t * g t) hφ
  rwa [intervalIntegral.integral_congr fun t ht ↦ hsplit t (uIcc_of_le hT ▸ ht)] at hmain

/-- Any distributional solution `u` on `[0, T]` (`0 < T`) satisfies the integrated-to-`T`
identity against any `ψ ∈ C^∞(ℝ × ℝ)` with compact spatial support. -/
theorem IsDistributionalFiltrationSol1D.integral_terminal_sub_init {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hsol : IsDistributionalFiltrationSol1D Ψ u₀ u T)
    {ψ : ℝ → ℝ → ℝ} (hcd : ContDiff ℝ ∞ (Function.uncurry ψ))
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ x t, R ≤ |x| → ψ x t = 0) :
    ∫ t in (0 : ℝ)..T, ∫ x : ℝ, (u x t * deriv (fun s ↦ ψ x s) t +
        Ψ (u x t) * deriv (deriv (fun y ↦ ψ y t)) x) =
      (∫ x : ℝ, u x T * ψ x T) - ∫ x : ℝ, u₀ x * ψ x 0 := by
  rcases hsol with ⟨hu_int, hu_cont, ⟨M, hu_bdd⟩, heq⟩
  have hsol' : IsDistributionalFiltrationSol1D Ψ u₀ u T := ⟨hu_int, hu_cont, ⟨M, hu_bdd⟩, heq⟩
  have hu_tend_loc := tendsto_setIntegral_abs_sub_Icc (R := R) hu_int hu_cont
  have hF0 : ContinuousOn (fun t ↦ ∫ x : ℝ, u x t * ψ x t) (Icc 0 T) :=
    continuousOn_integral_mul_compact hR (fun t ht ↦ (hu_int t ht).integrableOn)
      hu_tend_loc hcd.continuous hsupp
  have hFψ := continuousOn_distributional_time_integrand hΨ hu_int hu_cont hu_bdd hcd hR hsupp
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hFψ
  set Fψ : ℝ → ℝ := fun t ↦ ∫ x : ℝ,
    (u x t * deriv (fun s ↦ ψ x s) t + Ψ (u x t) * deriv (deriv (fun y ↦ ψ y t)) x)
  set F0 : ℝ → ℝ := fun t ↦ ∫ x : ℝ, u x t * ψ x t
  suffices hle : |(∫ t in (0 : ℝ)..T, Fψ t) - (F0 T - ∫ x : ℝ, u₀ x * ψ x 0)| ≤ 0 from
    sub_eq_zero.1 (abs_nonpos_iff.1 hle)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  obtain ⟨δ₀, hδ₀, hδ₀_uc⟩ := Metric.continuousWithinAt_iff.1 (hF0 T ⟨hT.le, le_rfl⟩)
    (ε / 3) (by positivity)
  set δ : ℝ := min (T / 2) (min (δ₀ / 2) (ε / (3 * (max C 0 + 1))))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδT : δ < T := (min_le_left _ _).trans_lt (half_lt_self hT)
  set a : ℝ := T - δ; set b : ℝ := T - δ / 2
  have ha0 : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hbT : b < T := by dsimp [b]; linarith
  let g : ℝ → ℝ := fun t ↦ Real.smoothTransition ((b - t) / (b - a))
  have hg_cd : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const (b - a))
  have hg_one : ∀ t ≤ a, g t = 1 := fun t ht ↦ Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.2 hab)).2 (by dsimp [a, b] at *; linarith))
  have hg_0 : g 0 = 1 := hg_one 0 ha0.le
  have hg_supp : ∀ t, T - (δ / 2) ≤ t → g t = 0 := fun t ht ↦
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by dsimp [b]; linarith) (sub_pos.2 hab).le)
  have hcut := distributional_mul_time_cutoff_eq hΨ hT.le hR (by positivity : 0 < δ / 2) hsol'
    hcd hsupp hg_cd hg_supp
  have hci : ContinuousOn (fun t ↦ Fψ t * g t + F0 t * deriv g t) (Icc 0 T) :=
    (hFψ.mul hg_cd.continuous.continuousOn).add
      (hF0.mul (contDiff_deriv_of_contDiff_infty hg_cd).continuous.continuousOn)
  have h_left : ∫ t in (0 : ℝ)..a, (Fψ t * g t + F0 t * deriv g t) = ∫ t in (0 : ℝ)..a, Fψ t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le ha0.le] at ht
    have hdg : deriv g t = 0 := by
      rcases ht.2.eq_or_lt with rfl | hlt
      · exact tendsto_nhds_unique ((contDiff_deriv_of_contDiff_infty
          hg_cd).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall (s := Iio a) fun s hs ↦
            (deriv_eq_zero_of_eventuallyEq_const
              (mem_of_superset (Iio_mem_nhds hs) fun r (hr : r < a) ↦ hg_one r hr.le)).symm))
      · exact deriv_eq_zero_of_eventuallyEq_const
          (mem_of_superset (Iio_mem_nhds hlt) fun s (hs : s < a) ↦ hg_one s hs.le)
    rw [hg_one t ht.2, hdg, mul_one, mul_zero, add_zero]
  have h_right : ∫ t in b..T, (Fψ t * g t + F0 t * deriv g t) = 0 := by
    rw [intervalIntegral.integral_of_le hbT.le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hdg : deriv g t = 0 := deriv_eq_zero_of_eventuallyEq_const
      (mem_of_superset (Ioi_mem_nhds ht.1) fun s (hs : b < s) ↦
        hg_supp s (by dsimp [b] at hs; linarith))
    rw [hg_supp t (by dsimp [b] at ht; linarith [ht.1]), hdg, mul_zero, mul_zero, add_zero]
  have h_split := intervalIntegral.integral_add_adjacent_intervals
    ((hci.mono (Icc_subset_Icc_right (hab.le.trans hbT.le))).intervalIntegrable_of_Icc
      (μ := volume) ha0.le)
    ((hci.mono (Icc_subset_Icc_left ha0.le)).intervalIntegrable_of_Icc (μ := volume)
      (hab.le.trans hbT.le))
  have h_split2 := intervalIntegral.integral_add_adjacent_intervals
    ((hci.mono (Icc_subset_Icc ha0.le hbT.le)).intervalIntegrable_of_Icc (μ := volume) hab.le)
    ((hci.mono (Icc_subset_Icc_left (ha0.le.trans hab.le))).intervalIntegrable_of_Icc
      (μ := volume) hbT.le)
  rw [h_right, add_zero] at h_split2; rw [h_left, ← h_split2] at h_split
  have hi1 : IntervalIntegrable (fun t ↦ Fψ t * g t) volume a b :=
    ((hFψ.mono (Icc_subset_Icc ha0.le hbT.le)).mul
      hg_cd.continuous.continuousOn).intervalIntegrable_of_Icc hab.le
  have hi2 : IntervalIntegrable (fun t ↦ F0 t * deriv g t) volume a b :=
    ((hF0.mono (Icc_subset_Icc ha0.le hbT.le)).mul
      (contDiff_deriv_of_contDiff_infty hg_cd).continuous.continuousOn).intervalIntegrable_of_Icc
      hab.le
  rw [← h_split, intervalIntegral.integral_add hi1 hi2] at hcut
  have h_all : ∫ t in (0 : ℝ)..T, Fψ t = (∫ t in (0 : ℝ)..a, Fψ t) + ∫ t in a..T, Fψ t :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hFψ.mono (Icc_subset_Icc_right (hab.le.trans hbT.le))).intervalIntegrable_of_Icc ha0.le)
      ((hFψ.mono (Icc_subset_Icc_left ha0.le)).intervalIntegrable_of_Icc
        (hab.le.trans hbT.le))).symm
  have h_id : (∫ t in (0 : ℝ)..T, Fψ t) - (F0 T - ∫ x : ℝ, u₀ x * ψ x 0) =
      (∫ t in a..T, Fψ t) - (∫ t in a..b, Fψ t * g t) -
        ((∫ t in a..b, F0 t * deriv g t) + F0 T) := by
    simp only [hg_0, mul_one] at hcut; linarith
  have hδ_bd : (max C 0 + 1) * δ ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
      (by positivity)).trans_eq (by field_simp [show (max C 0 + 1 : ℝ) ≠ 0 by positivity])
  have hbound : ∀ {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc 0 T) (w : ℝ → ℝ)
      (hw : ∀ t, w t ∈ Icc (0 : ℝ) 1), |∫ t in c..d, Fψ t * w t| ≤ (max C 0 + 1) * (d - c) := by
    intro c d hcd hsub w hw; rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := max C 0 + 1)
      fun t ht ↦ ?_).trans (by rw [abs_of_nonneg (sub_nonneg.2 hcd)])
    have ht' := hsub ((uIcc_of_le hcd).symm ▸ uIoc_subset_uIcc ht)
    have hFt : |Fψ t| ≤ max C 0 + 1 :=
      ((by simpa [Real.norm_eq_abs] using hC t ht' : |Fψ t| ≤ C).trans (le_max_left C 0)).trans
        (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw t).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw t).2).trans hFt
  have hbA : |∫ t in a..T, Fψ t| ≤ ε / 3 := by
    simpa only [mul_one] using (hbound (hab.le.trans hbT.le) (Icc_subset_Icc_left ha0.le)
      (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)).trans
      (by rw [show T - a = δ from by dsimp [a]; ring]; exact hδ_bd)
  have hbB : |∫ t in a..b, Fψ t * g t| ≤ ε / 3 :=
    (hbound hab.le (Icc_subset_Icc ha0.le hbT.le) g
      fun _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩).trans (by
      rw [show b - a = δ / 2 from by dsimp [a, b]; ring]
      exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hδ_bd)
  have hbC : |(∫ t in a..b, F0 t * deriv g t) + F0 T| ≤ ε / 3 :=
    abs_integral_mul_cutoff_deriv_add_le hab (hF0.mono (Icc_subset_Icc ha0.le hbT.le))
      fun t ht ↦ (hδ₀_uc ⟨ha0.le.trans ht.1, ht.2.trans hbT.le⟩ (by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2, hbT.le]), neg_sub]
        have : T - t ≤ δ := by dsimp [a] at ht; linarith [ht.1]
        exact this.trans_lt ((min_le_right _ _).trans_lt
          ((min_le_left _ _).trans_lt (half_lt_self hδ₀))))).le
  rw [h_id]; exact (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans (by linarith))

/-- Subtracting the integrated-to-`T` distributional identities of two solutions with the same
initial datum cancels the initial-data integral. -/
theorem IsDistributionalFiltrationSol1D.sub_integral_terminal {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    {u₀ : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hsol₁ : IsDistributionalFiltrationSol1D Ψ u₀ u₁ T)
    (hsol₂ : IsDistributionalFiltrationSol1D Ψ u₀ u₂ T)
    {ψ : ℝ → ℝ → ℝ} (hcd : ContDiff ℝ ∞ (Function.uncurry ψ))
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ x t, R ≤ |x| → ψ x t = 0) :
    ∫ t in (0 : ℝ)..T, ∫ x : ℝ, ((u₁ x t - u₂ x t) * deriv (fun s ↦ ψ x s) t +
        (Ψ (u₁ x t) - Ψ (u₂ x t)) * deriv (deriv (fun y ↦ ψ y t)) x) =
      ∫ x : ℝ, (u₁ x T - u₂ x T) * ψ x T := by
  have hi1 := hsol₁.integral_terminal_sub_init hΨ hT hcd hR hsupp
  have hi2 := hsol₂.integral_terminal_sub_init hΨ hT hcd hR hsupp
  rcases hsol₁ with ⟨hu1_int, hu1_cont, ⟨M₁, hu1_bdd⟩, -⟩
  rcases hsol₂ with ⟨hu2_int, hu2_cont, ⟨M₂, hu2_bdd⟩, -⟩
  have hF1 := (continuousOn_distributional_time_integrand hΨ hu1_int hu1_cont hu1_bdd hcd hR hsupp)
    |>.intervalIntegrable_of_Icc (μ := volume) hT.le
  have hF2 := (continuousOn_distributional_time_integrand hΨ hu2_int hu2_cont hu2_bdd hcd hR hsupp)
    |>.intervalIntegrable_of_Icc (μ := volume) hT.le
  have hdt_cont := continuous_dt_of_contDiff hcd
  have hdd_cont := continuous_dxx_of_contDiff hcd
  have hdt_supp : ∀ x t, R + 2 ≤ |x| → deriv (fun s ↦ ψ x s) t = 0 := fun x t hx ↦
    deriv_eq_zero_of_eventuallyEq_const (Eventually.of_forall fun s ↦ hsupp x s (by linarith))
  have hdd_supp : ∀ x t, R + 2 ≤ |x| → deriv (deriv (fun y ↦ ψ y t)) x = 0 := fun x t hx ↦
    deriv_eq_zero_of_compact (R := R + 1)
      (fun y hy ↦ deriv_eq_zero_of_compact (R := R) (fun z hz ↦ hsupp z t hz) (by linarith))
      (by linarith)
  have hT_mem : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hT1 : Integrable (fun x ↦ u₁ x T * ψ x T) :=
    integrable_mul_compact_of_integrable (hu1_int T hT_mem)
      (hcd.continuous.comp (continuous_id.prodMk continuous_const)) R (fun x hx ↦ hsupp x T hx)
  have hT2 : Integrable (fun x ↦ u₂ x T * ψ x T) :=
    integrable_mul_compact_of_integrable (hu2_int T hT_mem)
      (hcd.continuous.comp (continuous_id.prodMk continuous_const)) R (fun x hx ↦ hsupp x T hx)
  have hsub_x : ∀ t ∈ Icc 0 T,
      (∫ x : ℝ, (u₁ x t * deriv (fun s ↦ ψ x s) t +
          Ψ (u₁ x t) * deriv (deriv (fun y ↦ ψ y t)) x)) -
        (∫ x : ℝ, (u₂ x t * deriv (fun s ↦ ψ x s) t +
          Ψ (u₂ x t) * deriv (deriv (fun y ↦ ψ y t)) x)) =
        ∫ x : ℝ, ((u₁ x t - u₂ x t) * deriv (fun s ↦ ψ x s) t +
          (Ψ (u₁ x t) - Ψ (u₂ x t)) * deriv (deriv (fun y ↦ ψ y t)) x) := fun t ht ↦ by
    have h1a := integrable_mul_compact_of_integrable (hu1_int t ht)
      (hdt_cont.comp (continuous_id.prodMk continuous_const)) (R + 2)
      (fun x hx ↦ hdt_supp x t hx)
    have h1b := integrable_comp_mul_compact_of_ae_bdd (hu1_int t ht).aestronglyMeasurable
      (hu1_bdd t ht) hΨ (hdd_cont.comp (continuous_id.prodMk continuous_const))
      (R + 2) (fun x hx ↦ hdd_supp x t hx)
    have h2a := integrable_mul_compact_of_integrable (hu2_int t ht)
      (hdt_cont.comp (continuous_id.prodMk continuous_const)) (R + 2)
      (fun x hx ↦ hdt_supp x t hx)
    have h2b := integrable_comp_mul_compact_of_ae_bdd (hu2_int t ht).aestronglyMeasurable
      (hu2_bdd t ht) hΨ (hdd_cont.comp (continuous_id.prodMk continuous_const))
      (R + 2) (fun x hx ↦ hdd_supp x t hx)
    dsimp only [Function.comp_apply, id_eq] at h1a h1b h2a h2b
    have hsub_12 := integral_sub (h1a.add h1b) (h2a.add h2b)
    dsimp only [Pi.add_apply] at hsub_12
    rw [← hsub_12]
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [← intervalIntegral.integral_congr fun t ht ↦ hsub_x t (uIcc_of_le hT.le ▸ ht),
    intervalIntegral.integral_sub hF1 hF2, hi1, hi2, sub_sub_sub_cancel_right,
    ← integral_sub hT1 hT2]
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

/-- Any distributional solution `u` on `[0, T]` (`0 < T`) with continuous nonlinearity `Ψ` and
integrable initial datum `u₀` satisfies `u(·, 0) = u₀` almost everywhere. -/
theorem IsDistributionalFiltrationSol1D.ae_eq_init {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀) {u : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hsol : IsDistributionalFiltrationSol1D Ψ u₀ u T) : ∀ᵐ x, u x 0 = u₀ x := by
  rcases hsol with ⟨hu_int, hu_cont, ⟨M, hu_bdd⟩, heq⟩
  have hsol' : IsDistributionalFiltrationSol1D Ψ u₀ u T := ⟨hu_int, hu_cont, ⟨M, hu_bdd⟩, heq⟩
  refine (ae_eq_zero_of_forall_integral_mul_contDiff_compact ((hu_int 0 ⟨le_rfl, hT.le⟩).sub hu₀)
    fun h hh ⟨R, hR, hh_supp⟩ ↦ ?_).mono fun _ hx ↦ sub_eq_zero.1 hx
  have hcd_ψ : ContDiff ℝ ∞ (Function.uncurry fun x (_ : ℝ) ↦ h x) := hh.comp contDiff_fst
  have hu_tend_loc := tendsto_setIntegral_abs_sub_Icc (R := R) hu_int hu_cont
  have hF0 := continuousOn_integral_mul_compact hR (fun t ht ↦ (hu_int t ht).integrableOn)
    hu_tend_loc (hh.continuous.comp continuous_fst) (fun x _ hx ↦ hh_supp x hx)
  have hFψ := continuousOn_distributional_time_integrand hΨ hu_int hu_cont hu_bdd hcd_ψ hR
    (fun x _ hx ↦ hh_supp x hx)
  have hnhds_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 := nhdsWithin_le_iff.2
    (mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, hT, fun _ hx ↦ ⟨hx.2.le, hx.1.le⟩⟩)
  have hev_Ioo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 T :=
    mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, hT, fun _ h ↦ ⟨h.2, h.1⟩⟩
  have htendL : Tendsto (fun s ↦ ∫ t in (0 : ℝ)..s, ∫ x : ℝ,
      (u x t * deriv (fun _ : ℝ ↦ h x) t + Ψ (u x t) * deriv (deriv h) x)) (𝓝[>] 0) (𝓝 0) := by
    have hc0 := ((uIcc_of_le hT.le ▸ intervalIntegral.continuousOn_primitive_interval'
      (hFψ.intervalIntegrable_of_Icc (μ := volume) hT.le) left_mem_uIcc)
      0 ⟨le_rfl, hT.le⟩).tendsto
    simpa using hc0.mono_left hnhds_le
  have htendR : Tendsto (fun s ↦ (∫ x : ℝ, u x s * h x) - ∫ x : ℝ, u₀ x * h x) (𝓝[>] 0)
      (𝓝 ((∫ x : ℝ, u x 0 * h x) - ∫ x : ℝ, u₀ x * h x)) :=
    ((hF0 0 ⟨le_rfl, hT.le⟩).tendsto.mono_left hnhds_le).sub tendsto_const_nhds
  have heq_s : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∫ t in (0 : ℝ)..s, ∫ x : ℝ,
        (u x t * deriv (fun _ : ℝ ↦ h x) t + Ψ (u x t) * deriv (deriv h) x)) =
      (∫ x : ℝ, u x s * h x) - ∫ x : ℝ, u₀ x * h x :=
    hev_Ioo.mono fun s hs ↦ (hsol'.mono_horizon hΨ hs.1.le hs.2.le).integral_terminal_sub_init
      hΨ hs.1 hcd_ψ hR (fun x _ hx ↦ hh_supp x hx)
  have hsub0 : (∫ x : ℝ, u x 0 * h x) - ∫ x : ℝ, u₀ x * h x = 0 :=
    tendsto_nhds_unique (htendR.congr' (heq_s.mono fun _ hs ↦ hs.symm)) htendL
  simpa [sub_mul, integral_sub
    (integrable_mul_compact_of_integrable (hu_int 0 ⟨le_rfl, hT.le⟩) hh.continuous R hh_supp)
    (integrable_mul_compact_of_integrable hu₀ hh.continuous R hh_supp)] using hsub0

/-- Classical solutions `u ∈ C^{2,1}(ℝ × (0, T]) ∩ C([0, T]; L¹(ℝ)) ∩ L^∞(ℝ × [0, T])` of
`u_t - (Ψ(u))_{xx} = 0` with `u(·, 0) = u₀` a.e. are distributional solutions (`r.smooth`). -/
theorem isDistributionalFiltrationSol1D_of_classical {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_int : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ u x t))
    (hu_cont : ∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦ ∫ x, |u x t - u x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0))
    (hu_bdd : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ᵐ x, |u x t| ≤ M)
    (hu_init : ∀ᵐ x, u x 0 = u₀ x)
    {u_t p_x : ℝ → ℝ → ℝ}
    (hu_t_cont : ContinuousOn (Function.uncurry u_t) (univ ×ˢ Ioc 0 T))
    (hdt : ∀ x, ∀ t ∈ Ioc 0 T, HasDerivAt (fun s ↦ u x s) (u_t x t) t)
    (hdx1 : ∀ t ∈ Ioc 0 T, ∀ x, HasDerivAt (fun y ↦ Ψ (u y t)) (p_x x t) x)
    (hdx2 : ∀ t ∈ Ioc 0 T, ∀ x, HasDerivAt (fun y ↦ p_x y t) (u_t x t) x) :
    IsDistributionalFiltrationSol1D Ψ u₀ u T := by
  obtain ⟨M, hu_bdd'⟩ := hu_bdd
  refine ⟨hu_int, hu_cont, ⟨M, hu_bdd'⟩, fun φ ⟨hcd, ⟨R, hR, hsupp⟩, ⟨δ, hδ, htm⟩⟩ ↦ ?_⟩
  have hcont := continuousOn_distributional_time_integrand hΨ hu_int hu_cont hu_bdd' hcd hR hsupp
  set K : ℝ := R + 2
  have hK : 0 < K := by positivity
  have hdt_cont := continuous_dt_of_contDiff hcd
  have hdd_cont := continuous_dxx_of_contDiff hcd
  have hdt_supp : ∀ x t, K ≤ |x| → deriv (fun s ↦ φ x s) t = 0 := fun x t hx ↦ by
    have hnhds : (fun s ↦ φ x s) =ᶠ[𝓝 t] 0 := Eventually.of_forall fun s ↦ hsupp x s (by linarith)
    simpa [deriv_const] using hnhds.deriv_eq
  have hdd_supp : ∀ x t, K ≤ |x| → deriv (deriv (fun y ↦ φ y t)) x = 0 := fun x t hx ↦
    deriv_eq_zero_of_compact (R := R + 1)
      (fun y hy ↦ deriv_eq_zero_of_compact (R := R) (fun z hz ↦ hsupp z t hz) (by linarith))
      (by linarith)
  have h_eps : ∀ ε ∈ Ioo 0 T,
      ∫ t in ε..T, ∫ x : ℝ, (u x t * deriv (fun s ↦ φ x s) t +
        Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x) =
      -(∫ x : ℝ, u x ε * φ x ε) := fun ε ⟨hε0, hεT⟩ ↦ by
    have hibp_x : ∀ t ∈ Icc ε T, ∫ x : ℝ, Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x =
        ∫ x : ℝ, u_t x t * φ x t := fun t ht ↦ by
      have ht_mem : t ∈ Ioc 0 T := ⟨hε0.trans_le ht.1, ht.2⟩
      rw [integral_eq_intervalIntegral_of_supp hK (fun x hx ↦ by rw [hdd_supp x t hx, mul_zero]),
        integral_eq_intervalIntegral_of_supp hK
          (fun x hx ↦ by rw [hsupp x t (by linarith), mul_zero])]
      have hct : ContDiff ℝ ∞ (fun y ↦ φ y t) := hcd.comp (contDiff_id.prodMk contDiff_const)
      have hp_cont : Continuous (fun y ↦ p_x y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hdx2 t ht_mem y).continuousAt
      have hut_cont : Continuous (fun y ↦ u_t y t) :=
        hu_t_cont.comp_continuous (continuous_id.prodMk continuous_const)
          fun y ↦ ⟨mem_univ y, ht_mem⟩
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun x _ ↦ hdx1 t ht_mem x)
        (fun x _ ↦ ((contDiff_deriv_of_contDiff_infty hct).differentiable (by simp) x).hasDerivAt)
        (hp_cont.intervalIntegrable (-K) K)
        ((contDiff_deriv_of_contDiff_infty
          (contDiff_deriv_of_contDiff_infty hct)).continuous.intervalIntegrable _ _)
      have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun x _ ↦ hdx2 t ht_mem x)
        (fun x _ ↦ (hct.differentiable (by simp) x).hasDerivAt)
        (hut_cont.intervalIntegrable (-K) K)
        ((contDiff_deriv_of_contDiff_infty hct).continuous.intervalIntegrable _ _)
      have hφ_bd : φ K t = 0 ∧ φ (-K) t = 0 :=
        ⟨hsupp K t (by rw [abs_of_pos hK]; linarith),
         hsupp (-K) t (by rw [abs_neg, abs_of_pos hK]; linarith)⟩
      have hφ'_bd : deriv (fun y ↦ φ y t) K = 0 ∧ deriv (fun y ↦ φ y t) (-K) = 0 :=
        ⟨deriv_eq_zero_of_compact (R := R) (fun z hz ↦ hsupp z t hz)
            (by rw [abs_of_pos hK]; linarith),
         deriv_eq_zero_of_compact (R := R) (fun z hz ↦ hsupp z t hz)
            (by rw [abs_neg, abs_of_pos hK]; linarith)⟩
      rw [hφ'_bd.1, hφ'_bd.2, mul_zero, mul_zero, sub_self, zero_sub] at h1
      rw [hφ_bd.1, hφ_bd.2, mul_zero, mul_zero, sub_self, zero_sub] at h2
      linarith
    have hsub_x : ∀ t ∈ Icc ε T,
        ∫ x : ℝ, (u x t * deriv (fun s ↦ φ x s) t +
          Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x) =
        (∫ x in (-K)..K, u x t * deriv (fun s ↦ φ x s) t) +
          ∫ x in (-K)..K, u_t x t * φ x t := fun t ht ↦ by
      have htT : t ∈ Icc 0 T := ⟨hε0.le.trans ht.1, ht.2⟩
      have h1_int : Integrable (fun x ↦ u x t * deriv (fun s ↦ φ x s) t) :=
        integrable_mul_compact_of_integrable (hu_int t htT)
          (hdt_cont.comp (continuous_id.prodMk continuous_const)) K (fun x hx ↦ hdt_supp x t hx)
      have h2_int : Integrable (fun x ↦ Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x) :=
        integrable_comp_mul_compact_of_ae_bdd (hu_int t htT).aestronglyMeasurable
          (hu_bdd' t htT) hΨ (hdd_cont.comp (continuous_id.prodMk continuous_const)) K
          (fun x hx ↦ hdd_supp x t hx)
      rw [integral_add h1_int h2_int, hibp_x t ht,
        integral_eq_intervalIntegral_of_supp hK (fun x hx ↦ by rw [hdt_supp x t hx, mul_zero]),
        integral_eq_intervalIntegral_of_supp hK
          (fun x hx ↦ by rw [hsupp x t (by linarith), mul_zero])]
    rw [intervalIntegral.integral_congr fun t ht ↦ hsub_x t (uIcc_of_le hεT.le ▸ ht)]
    have hut_sub : ContinuousOn (fun p : ℝ × ℝ ↦ u_t p.1 p.2) (Icc (-K) K ×ˢ Icc ε T) :=
      hu_t_cont.mono fun p hp ↦ ⟨mem_univ p.1, hε0.trans_le hp.2.1, hp.2.2⟩
    have hu_ftc : ∀ x, ∀ t ∈ Icc ε T, u x t = u x ε + ∫ s in ε..t, u_t x s := fun x t ht ↦ by
      have hint_s : IntervalIntegrable (fun s ↦ u_t x s) volume ε t :=
        ((hu_t_cont.comp (continuousOn_const.prodMk continuousOn_id) (s := Icc ε t)
          fun s hs ↦ ⟨mem_univ x, hε0.trans_le hs.1, hs.2.trans ht.2⟩)).intervalIntegrable_of_Icc
          ht.1
      have hftc_s := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
        have hs' : s ∈ Icc ε t := by rwa [uIcc_of_le ht.1] at hs
        exact hdt x s ⟨hε0.trans_le hs'.1, hs'.2.trans ht.2⟩) hint_s
      linarith
    have hint_J : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in ε..p.2, u_t p.1 s)
        (Icc (-K) K ×ˢ Icc ε T) := by
      obtain ⟨But, hBut⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hut_sub
      have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hut_sub
      rw [Metric.continuousOn_iff]
      intro p₀ hp₀ η hη
      obtain ⟨δu, hδu, hδu_uc⟩ := Metric.uniformContinuousOn_iff.1 huc
        (η / (2 * (T - ε + 1))) (by positivity)
      refine ⟨min δu (η / (2 * (max But 0 + 1))), by positivity, fun p hp hdist ↦ ?_⟩
      have h1 : |p.1 - p₀.1| < δu :=
        (le_max_left _ _ |>.trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hdist)).trans_le
          (min_le_left _ _)
      have h2 : |p.2 - p₀.2| < η / (2 * (max But 0 + 1)) :=
        (le_max_right _ _ |>.trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hdist)).trans_le
          (min_le_right _ _)
      have hint_p : ∀ q ∈ Icc (-K) K ×ˢ Icc ε T,
          IntervalIntegrable (fun s ↦ u_t q.1 s) volume ε q.2 := fun q hq ↦
        ((hut_sub.comp (continuousOn_const.prodMk continuousOn_id) (s := Icc ε q.2)
          fun s hs ↦ ⟨hq.1, hs.1, hs.2.trans hq.2.2⟩)).intervalIntegrable_of_Icc hq.2.1
      have h_p_p0 : IntervalIntegrable (fun s ↦ u_t p.1 s) volume ε p₀.2 :=
        hint_p (p.1, p₀.2) ⟨hp.1, hp₀.2⟩
      have h_sub_s : IntervalIntegrable (fun s ↦ u_t p.1 s - u_t p₀.1 s) volume ε p₀.2 :=
        h_p_p0.sub (hint_p p₀ hp₀)
      have h_tail : IntervalIntegrable (fun s ↦ u_t p.1 s) volume p₀.2 p.2 :=
        (hut_sub.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦
          ⟨hp.1, (uIcc_subset_Icc hp₀.2 hp.2 hs).1, (uIcc_subset_Icc hp₀.2 hp.2 hs).2⟩)
          |>.intervalIntegrable
      have hsplit := intervalIntegral.integral_add_adjacent_intervals h_p_p0 h_tail
      have hd1 : |∫ s in ε..p₀.2, (u_t p.1 s - u_t p₀.1 s)| ≤
          (T - ε) * (η / (2 * (T - ε + 1))) := by
        refine (intervalIntegral.abs_integral_le_integral_abs hp₀.2.1).trans ?_
        calc ∫ s in ε..p₀.2, |u_t p.1 s - u_t p₀.1 s|
            ≤ ∫ _ in ε..p₀.2, η / (2 * (T - ε + 1)) :=
              intervalIntegral.integral_mono_on hp₀.2.1 h_sub_s.abs intervalIntegrable_const
                fun s hs ↦ (hδu_uc (p.1, s) ⟨hp.1, hs.1, hs.2.trans hp₀.2.2⟩ (p₀.1, s)
                  ⟨hp₀.1, hs.1, hs.2.trans hp₀.2.2⟩
                  (by simpa [Prod.dist_eq, Real.dist_eq] using h1)).le
          _ = (p₀.2 - ε) * (η / (2 * (T - ε + 1))) := by simp [mul_div_assoc]
          _ ≤ (T - ε) * (η / (2 * (T - ε + 1))) := mul_le_mul_of_nonneg_right
              (by linarith [hp₀.2.2]) (by positivity)
      have hd2 : |∫ s in p₀.2..p.2, u_t p.1 s| ≤ (max But 0 + 1) * |p.2 - p₀.2| := by
        simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun s ↦ u_t p.1 s) (C := max But 0 + 1) fun s hs ↦ by
            have hs_mem : s ∈ Icc ε T := uIcc_subset_Icc hp₀.2 hp.2 (uIoc_subset_uIcc hs)
            exact (hBut (p.1, s) ⟨hp.1, hs_mem⟩).trans (by linarith [le_max_left But 0])
      have hdiff_eq : (∫ s in ε..p.2, u_t p.1 s) - (∫ s in ε..p₀.2, u_t p₀.1 s) =
          (∫ s in ε..p₀.2, (u_t p.1 s - u_t p₀.1 s)) + ∫ s in p₀.2..p.2, u_t p.1 s := by
        rw [intervalIntegral.integral_sub h_p_p0 (hint_p p₀ hp₀)]
        linarith
      have h2' : (max But 0 + 1) * |p.2 - p₀.2| < η / 2 := by
        calc (max But 0 + 1) * |p.2 - p₀.2|
            < (max But 0 + 1) * (η / (2 * (max But 0 + 1))) :=
              mul_lt_mul_of_pos_left h2 (by positivity)
          _ = η / 2 := by field_simp [show max But 0 + 1 ≠ 0 by positivity]
      have h1' : (T - ε) * (η / (2 * (T - ε + 1))) < η / 2 := by
        calc (T - ε) * (η / (2 * (T - ε + 1))) = ((T - ε) / (2 * (T - ε + 1))) * η := by ring
          _ < (1 / 2) * η := mul_lt_mul_of_pos_right (by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith) hη
          _ = η / 2 := by ring
      rw [Real.dist_eq, hdiff_eq]; exact (abs_add_le _ _).trans_lt (by linarith)
    have hprod_u : IntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2 * deriv (fun s ↦ φ p.1 s) p.2)
        (Ioc (-K) K ×ˢ Ioc ε T) := by
      have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ u p.1 ε * deriv (fun s ↦ φ p.1 s) p.2)
          (Ioc (-K) K ×ˢ Ioc ε T) := by
        obtain ⟨B₁, hB₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (hdt_cont.continuousOn (s := Icc (-K) K ×ˢ Icc ε T))
        have hint_p1 : IntegrableOn (fun p : ℝ × ℝ ↦ |u p.1 ε| * (max B₁ 0 + 1))
            (Ioc (-K) K ×ˢ Ioc ε T) := by
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact ((hu_int ε ⟨hε0.le, hεT.le⟩).abs.integrableOn).mul_prod
            (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := max B₁ 0 + 1))
        refine hint_p1.mono'
          (((hu_int ε ⟨hε0.le, hεT.le⟩).aestronglyMeasurable.comp_fst.restrict).mul
            (hdt_cont.aestronglyMeasurable.restrict)) ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        rw [Real.norm_eq_abs, abs_mul]
        have hder : |deriv (fun s ↦ φ p.1 s) p.2| ≤ B₁ := by
          simpa [Real.norm_eq_abs] using
            hB₁ p (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self hp)
        exact mul_le_mul_of_nonneg_left (hder.trans (by linarith [le_max_left B₁ 0]))
          (abs_nonneg _)
      have h2 : IntegrableOn
          (fun p : ℝ × ℝ ↦ (∫ s in ε..p.2, u_t p.1 s) * deriv (fun s ↦ φ p.1 s) p.2)
          (Ioc (-K) K ×ˢ Ioc ε T) :=
        ((hint_J.mul hdt_cont.continuousOn).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      refine (h1.add h2).congr_fun (fun p hp ↦ ?_) (measurableSet_Ioc.prod measurableSet_Ioc)
      change u p.1 ε * deriv (fun s ↦ φ p.1 s) p.2 +
        (∫ s in ε..p.2, u_t p.1 s) * deriv (fun s ↦ φ p.1 s) p.2 =
        u p.1 p.2 * deriv (fun s ↦ φ p.1 s) p.2
      rw [← add_mul, ← hu_ftc p.1 p.2 (Ioc_subset_Icc_self hp.2)]
    have hprod_ut : IntegrableOn (fun p : ℝ × ℝ ↦ u_t p.1 p.2 * φ p.1 p.2)
        (Ioc (-K) K ×ˢ Ioc ε T) :=
      ((hut_sub.mul hcd.continuous.continuousOn).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have h_fub : ∀ f : ℝ → ℝ → ℝ, IntegrableOn (Function.uncurry f) (Ioc (-K) K ×ˢ Ioc ε T) →
        ((∫ t in ε..T, ∫ x in (-K)..K, f x t) = ∫ x in (-K)..K, ∫ t in ε..T, f x t) ∧
          IntervalIntegrable (fun t ↦ ∫ x in (-K)..K, f x t) volume ε T ∧
          IntervalIntegrable (fun x ↦ ∫ t in ε..T, f x t) volume (-K) K := fun f hf ↦ by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf
      refine ⟨?_, ?_, ?_⟩
      · simp_rw [intervalIntegral.integral_of_le hεT.le,
          intervalIntegral.integral_of_le (by linarith : -K ≤ K)]
        exact (MeasureTheory.integral_integral_swap hf).symm
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hεT.le]
        simp_rw [intervalIntegral.integral_of_le (by linarith : -K ≤ K)]
        exact hf.integral_prod_right
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        simp_rw [intervalIntegral.integral_of_le hεT.le]
        exact hf.integral_prod_left
    obtain ⟨hswap1, hi_sum1, hi_swap1⟩ := h_fub (fun x t ↦ u x t * deriv (fun s ↦ φ x s) t) hprod_u
    obtain ⟨hswap2, hi_sum2, hi_swap2⟩ := h_fub (fun x t ↦ u_t x t * φ x t) hprod_ut
    have hibp_t : ∀ x ∈ Icc (-K) K,
        (∫ t in ε..T, u x t * deriv (fun s ↦ φ x s) t) + (∫ t in ε..T, u_t x t * φ x t) =
        -(u x ε * φ x ε) := fun x _ ↦ by
      have hct_x : ContDiff ℝ ∞ (fun s ↦ φ x s) := hcd.comp (contDiff_const.prodMk contDiff_id)
      have hut_x : ContinuousOn (fun t ↦ u_t x t) (Icc ε T) :=
        hu_t_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun t ht ↦ ⟨mem_univ x, hε0.trans_le ht.1, ht.2⟩
      have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun t ht ↦ hdt x t ⟨hε0.trans_le (uIcc_of_le hεT.le ▸ ht).1,
          (uIcc_of_le hεT.le ▸ ht).2⟩)
        (fun t _ ↦ (hct_x.differentiable (by simp) t).hasDerivAt)
        (hut_x.intervalIntegrable_of_Icc hεT.le)
        ((contDiff_deriv_of_contDiff_infty hct_x).continuous.intervalIntegrable _ _)
      rw [htm x T (by linarith), mul_zero, zero_sub] at h_ibp
      linarith
    rw [intervalIntegral.integral_add hi_sum1 hi_sum2, hswap1, hswap2,
      ← intervalIntegral.integral_add hi_swap1 hi_swap2]
    calc ∫ x in (-K)..K, ((∫ t in ε..T, u x t * deriv (fun s ↦ φ x s) t) +
          ∫ t in ε..T, u_t x t * φ x t)
        = ∫ x in (-K)..K, -(u x ε * φ x ε) :=
          intervalIntegral.integral_congr
            fun x hx ↦ hibp_t x (by rwa [uIcc_of_le (by linarith)] at hx)
      _ = -(∫ x in (-K)..K, u x ε * φ x ε) := intervalIntegral.integral_neg
      _ = -(∫ x : ℝ, u x ε * φ x ε) := by
          rw [← integral_eq_intervalIntegral_of_supp hK
            (fun x hx ↦ by rw [hsupp x ε (by linarith), mul_zero])]
  have htend_L : Tendsto (fun ε ↦ ∫ t in ε..T, ∫ x : ℝ, (u x t * deriv (fun s ↦ φ x s) t +
      Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x)) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..T, ∫ x : ℝ, (u x t * deriv (fun s ↦ φ x s) t +
        Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x))) := by
    have hint_F : IntervalIntegrable (fun t ↦ ∫ x : ℝ, (u x t * deriv (fun s ↦ φ x s) t +
        Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x)) volume 0 T :=
      hcont.intervalIntegrable_of_Icc (μ := volume) hT.le
    have htend0 : Tendsto (fun ε ↦ ∫ t in (0 : ℝ)..ε, ∫ x : ℝ, (u x t * deriv (fun s ↦ φ x s) t +
        Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x)) (𝓝[>] 0) (𝓝 0) := by
      have hc0 := ((intervalIntegral.continuousOn_primitive_interval' hint_F left_mem_uIcc) 0
        left_mem_uIcc).tendsto
      have hle_uIcc : 𝓝[>] (0 : ℝ) ≤ 𝓝[uIcc 0 T] 0 :=
        nhdsWithin_le_iff.2 (mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, hT, fun _ hx ↦
          uIcc_of_le hT.le ▸ ⟨hx.2.le, hx.1.le⟩⟩)
      simpa using hc0.mono_left hle_uIcc
    have hev_Ioo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 T :=
      mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, hT, fun _ h ↦ ⟨h.2, h.1⟩⟩
    have hsub_tend := (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..T, ∫ x : ℝ,
        (u x t * deriv (fun s ↦ φ x s) t +
          Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x))).sub htend0
    rw [sub_zero] at hsub_tend
    refine hsub_tend.congr' (hev_Ioo.mono fun ε hε ↦ ?_)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_F.mono_set (uIcc_subset_uIcc_left (show ε ∈ uIcc 0 T from
        uIcc_of_le hT.le ▸ ⟨hε.1.le, hε.2.le⟩)))
      (hint_F.mono_set (uIcc_subset_uIcc_right (show ε ∈ uIcc 0 T from
        uIcc_of_le hT.le ▸ ⟨hε.1.le, hε.2.le⟩)))
    linarith
  have htend_R : Tendsto (fun ε ↦ -(∫ x : ℝ, u x ε * φ x ε)) (𝓝[>] 0)
      (𝓝 (-(∫ x : ℝ, u₀ x * φ x 0))) := by
    have hcu := continuousOn_integral_mul_compact hK
      (fun t ht ↦ (hu_int t ht).integrableOn)
      (fun t₀ ht₀ ↦ squeeze_zero'
        (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
        (Filter.Eventually.mono (self_mem_nhdsWithin : Icc 0 T ∈ 𝓝[Icc 0 T] t₀) fun t ht ↦
          setIntegral_le_integral ((hu_int t ht).sub (hu_int t₀ ht₀)).abs
            (Eventually.of_forall fun _ ↦ abs_nonneg _))
        (hu_cont t₀ ht₀))
      hcd.continuous (fun x t hx ↦ hsupp x t (by linarith))
    have hlim0 : ∫ x : ℝ, u x 0 * φ x 0 = ∫ x : ℝ, u₀ x * φ x 0 :=
      MeasureTheory.integral_congr_ae (hu_init.mono fun x hx ↦ by simp [hx])
    rw [← hlim0]
    have hnhds_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 := by
      refine nhdsWithin_le_iff.2
        (mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, hT, fun x hx ↦ ⟨hx.2.le, hx.1.le⟩⟩)
    exact ((hcu 0 ⟨le_rfl, hT.le⟩).tendsto.mono_left hnhds_le).neg
  have hev_Ioo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 T :=
    mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, hT, fun _ h ↦ ⟨h.2, h.1⟩⟩
  have hlim_eq : Tendsto (fun ε ↦ ∫ t in ε..T, ∫ x : ℝ, (u x t * deriv (fun s ↦ φ x s) t +
      Ψ (u x t) * deriv (deriv (fun y ↦ φ y t)) x)) (𝓝[>] 0)
      (𝓝 (-(∫ x : ℝ, u₀ x * φ x 0))) :=
    htend_R.congr' (hev_Ioo.mono fun ε hε ↦ (h_eps ε hε).symm)
  linarith [tendsto_nhds_unique htend_L hlim_eq]

end DistributionalDef

/-! ### 2. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness for `IsSmoothCompactInitTest1D`: nontrivial smooth compactly supported
space-time test function on `ℝ × [0, 2)`. -/
theorem exists_nontrivial_isSmoothCompactInitTest1D :
    ∃ φ : ℝ → ℝ → ℝ, IsSmoothCompactInitTest1D φ 2 ∧ φ 0 0 = 1 := by
  refine ⟨fun x t ↦ Real.smoothTransition (1 - x ^ 2) * Real.smoothTransition (1 - t), ?_, ?_⟩
  · refine isSmoothCompactInitTest1D_mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
      zero_lt_one zero_lt_one ?_ ?_
    · intro x hx
      refine Real.smoothTransition.zero_of_nonpos ?_
      nlinarith [sq_abs x]
    · intro t ht
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · simp

/-- Negative witness for `IsSmoothCompactInitTest1D`: constant `1` is not compactly supported. -/
theorem not_isSmoothCompactInitTest1D_const_one :
    ¬ IsSmoothCompactInitTest1D (fun _ _ ↦ (1 : ℝ)) 1 := by
  rintro ⟨-, ⟨R, -, hsupp⟩, -⟩
  have h := hsupp R 0 (le_abs_self R)
  norm_num at h

/-- Positive witness for `IsDistributionalFiltrationSol1D`: for `Ψ = 0`, any stationary smooth
compactly supported profile `u(x, t) = u₀(x)` is a nontrivial distributional solution. -/
theorem isDistributionalFiltrationSol1D_zero_nonlinearity_witness :
    ∃ u₀ : ℝ → ℝ,
      IsDistributionalFiltrationSol1D (fun _ ↦ 0) u₀ (fun x _ ↦ u₀ x) 1 ∧ u₀ 0 = 1 := by
  let u₀ : ℝ → ℝ := fun x ↦ Real.smoothTransition (1 - x ^ 2)
  refine ⟨u₀, isDistributionalFiltrationSol1D_of_classical continuous_const zero_lt_one
    (fun _ _ ↦ ?_) (fun _ _ ↦ by simpa using tendsto_const_nhds)
    ⟨1, fun _ _ ↦ Eventually.of_forall fun x ↦ ?_⟩
    (Eventually.of_forall fun _ ↦ rfl) (u_t := fun _ _ ↦ 0) (p_x := fun _ _ ↦ 0)
    continuousOn_const (fun _ _ _ ↦ hasDerivAt_const _ _)
    (fun _ _ _ ↦ hasDerivAt_const _ _) (fun _ _ _ ↦ hasDerivAt_const _ _), ?_⟩
  · exact ((Real.smoothTransition.contDiff (n := 1)).comp
        (contDiff_const.sub (contDiff_id.pow 2)))
      |>.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_of_supp 1 fun x hx ↦
        Real.smoothTransition.zero_of_nonpos (by dsimp; nlinarith [sq_abs x]))
  · dsimp only [u₀]
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · simp [u₀]

/-- Negative witness for `IsDistributionalFiltrationSol1D`: for the heat nonlinearity `Ψ = id`, a
nontrivial stationary bump satisfies the initial condition and `L¹`-continuity but violates the
distributional heat identity. -/
theorem not_isDistributionalFiltrationSol1D_stationary_bump :
    ∃ u₀ : ℝ → ℝ, u₀ 0 = 1 ∧ Integrable u₀ ∧
      ¬ IsDistributionalFiltrationSol1D id u₀ (fun x _ ↦ u₀ x) 2 := by
  let u₀ : ℝ → ℝ := fun x ↦ Real.smoothTransition (1 - x ^ 2)
  have hu0_int : Integrable u₀ :=
    ((Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.sub (contDiff_id.pow 2)))
      |>.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_of_supp 1 fun x hx ↦
        Real.smoothTransition.zero_of_nonpos (by dsimp; nlinarith [sq_abs x]))
  refine ⟨u₀, by simp [u₀], hu0_int, fun hsol ↦ ?_⟩
  let h : ℝ → ℝ := fun x ↦ x ^ 2 * Real.smoothTransition (4 - x ^ 2)
  let g : ℝ → ℝ := fun t ↦ Real.smoothTransition (1 - t)
  have hh_cd : ContDiff ℝ ∞ h :=
    (contDiff_id.pow 2).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))
  have hg_cd : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hh_supp : ∀ x, 2 ≤ |x| → h x = 0 := fun x hx ↦ by
    have h0 : Real.smoothTransition (4 - x ^ 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x])
    simp [h, h0]
  have hg_supp : ∀ t, 2 - 1 ≤ t → g t = 0 := fun t ht ↦
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hφ : IsSmoothCompactInitTest1D (fun x t ↦ h x * g t) 2 :=
    isSmoothCompactInitTest1D_mul hh_cd hg_cd zero_lt_two zero_lt_one hh_supp hg_supp
  have heq := hsol.2.2.2 (fun x t ↦ h x * g t) hφ
  have hdd_on : ∀ x ∈ Icc (-1 : ℝ) 1, deriv (deriv h) x = 2 := fun x hx ↦ by
    have hnhds : h =ᶠ[𝓝 x] fun y ↦ y ^ 2 := by
      have hx2 : x ^ 2 < 3 := by nlinarith [hx.1, hx.2]
      filter_upwards [(isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds hx2] with y hy
      have h1 : 1 ≤ 4 - y ^ 2 := by linarith [show y ^ 2 < 3 from hy]
      simp [h, Real.smoothTransition.one_of_one_le h1]
    have hderiv1 : deriv h =ᶠ[𝓝 x] fun y ↦ 2 * y := by
      filter_upwards [hnhds.deriv] with y hy
      rw [hy]
      simp
    rw [hderiv1.deriv_eq]
    simp
  have hsplit : ∀ t ∈ Icc (0 : ℝ) 2,
      (∫ x : ℝ, (u₀ x * deriv (fun s ↦ h x * g s) t +
        u₀ x * deriv (deriv (fun y ↦ h y * g t)) x)) =
        (∫ x : ℝ, u₀ x * h x) * deriv g t + (∫ x : ℝ, u₀ x * deriv (deriv h) x) * g t := by
    intro t _
    have h1 : ∀ x, deriv (fun s ↦ h x * g s) t = h x * deriv g t := fun x ↦
      ((hg_cd.differentiable (by simp) t).hasDerivAt.const_mul (h x)).deriv
    have h2 : ∀ x, deriv (deriv (fun y ↦ h y * g t)) x = deriv (deriv h) x * g t := fun x ↦ by
      rw [show deriv (fun z ↦ h z * g t) = fun y ↦ deriv h y * g t from
        funext fun y ↦ ((hh_cd.differentiable (by simp) y).hasDerivAt.mul_const (g t)).deriv]
      exact ((contDiff_deriv_of_contDiff_infty hh_cd).differentiable (by simp) x).hasDerivAt
        |>.mul_const (g t) |>.deriv
    simp_rw [h1, h2]
    have hi1 : Integrable (fun x ↦ u₀ x * h x) :=
      integrable_mul_compact_of_integrable hu0_int hh_cd.continuous 2 hh_supp
    have hi2 : Integrable (fun x ↦ u₀ x * deriv (deriv h) x) :=
      integrable_mul_compact_of_integrable hu0_int
        (contDiff_deriv_of_contDiff_infty (contDiff_deriv_of_contDiff_infty hh_cd)).continuous
        4 (fun x hx ↦
          deriv_eq_zero_of_compact (R := 3)
            (fun y hy ↦ deriv_eq_zero_of_compact (R := 2) hh_supp (by linarith)) (by linarith))
    rw [integral_add ((hi1.mul_const _).congr (Eventually.of_forall fun _ ↦ by ring_nf))
      ((hi2.mul_const _).congr (Eventually.of_forall fun _ ↦ by ring_nf))]
    simp_rw [← mul_assoc, MeasureTheory.integral_mul_const]
  dsimp only [id_eq] at heq
  rw [intervalIntegral.integral_congr
      fun t ht ↦ hsplit t (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2) ▸ ht)] at heq
  have hi_t1 : IntervalIntegrable (fun t ↦ (∫ x : ℝ, u₀ x * h x) * deriv g t) volume 0 2 :=
    ((contDiff_deriv_of_contDiff_infty hg_cd).continuous.intervalIntegrable 0 2).const_mul _
  have hi_t2 : IntervalIntegrable (fun t ↦ (∫ x : ℝ, u₀ x * deriv (deriv h) x) * g t) volume 0 2 :=
    (hg_cd.continuous.intervalIntegrable 0 2).const_mul _
  have hftc : ∫ t in (0 : ℝ)..2, deriv g t = -1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hg_cd.differentiable (by simp) t).hasDerivAt)
      ((contDiff_deriv_of_contDiff_infty hg_cd).continuous.intervalIntegrable 0 2)]
    simp [g]
  rw [intervalIntegral.integral_add hi_t1 hi_t2, intervalIntegral.integral_const_mul, hftc,
    intervalIntegral.integral_const_mul] at heq
  have hg0 : g 0 = 1 := by simp [g]
  have h_init : ∫ x : ℝ, u₀ x * (h x * g 0) = ∫ x : ℝ, u₀ x * h x := by simp [hg0]
  rw [h_init] at heq
  have heq' : (∫ x : ℝ, u₀ x * deriv (deriv h) x) * ∫ t in (0 : ℝ)..2, g t = 0 := by linarith
  have hpos_x : 0 < ∫ x : ℝ, u₀ x * deriv (deriv h) x := by
    have hsupp_u : ∀ x, 1 ≤ |x| → u₀ x * deriv (deriv h) x = 0 := fun x hx ↦ by
      have h0 : u₀ x = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x])
      simp [h0]
    rw [integral_eq_intervalIntegral_of_supp zero_lt_one hsupp_u,
      intervalIntegral.integral_of_le (by norm_num)]
    have hcongr : Set.EqOn (fun x ↦ u₀ x * deriv (deriv h) x) (fun x ↦ 2 * u₀ x) (Ioc (-1) 1) :=
      fun x hx ↦ by dsimp only; rw [hdd_on x (Ioc_subset_Icc_self hx), mul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul]
    have hcont_u : Continuous u₀ :=
      ((Real.smoothTransition.contDiff (n := 1)).comp
        (contDiff_const.sub (contDiff_id.pow 2))).continuous
    have hpos_u : 0 < ∫ x in (-1 : ℝ)..1, u₀ x := by
      refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) hcont_u.continuousOn
        (fun x _ ↦ Real.smoothTransition.nonneg _) ⟨0, ⟨by norm_num, by norm_num⟩, by simp [u₀]⟩
    linarith
  have hpos_t : 0 < ∫ t in (0 : ℝ)..2, g t :=
    intervalIntegral.integral_pos (by norm_num) hg_cd.continuous.continuousOn
      (fun t _ ↦ Real.smoothTransition.nonneg _) ⟨0, ⟨by norm_num, by norm_num⟩, by simp [g]⟩
  nlinarith

end Witnesses

end PorousMedium
