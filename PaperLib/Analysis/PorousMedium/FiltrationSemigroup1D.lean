module

public import PaperLib.Analysis.PorousMedium.CrandallLiggett
public import PaperLib.Analysis.PorousMedium.FiltrationDistributional1D
public import PaperLib.Analysis.PorousMedium.FiltrationResolvent1D
public import PaperLib.Analysis.PorousMedium.FiltrationUniqueness1D
public import PaperLib.Analysis.PorousMedium.ZkbOneDim

import PaperLib.Analysis.PorousMedium.BddResolvent1D
import PaperLib.Analysis.PorousMedium.FiltrationElliptic1D
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 1D Filtration Semigroup, Bénilan–Crandall Stability, and ZKB Uniqueness

Global `L¹(ℝ)` semigroup `filtrationSemigroup1D` for `u_t - (Ψ(u))_{xx} = 0` generated via the
Crandall–Liggett exponential formula from `filtrationResolvent1D Ψ`, identification with
distributional solutions `IsDistributionalFiltrationSol1D`, Bénilan–Crandall
continuous-dependence stability (`t.bc2`), distributional existence and uniqueness for the 1D ZKB
(Barenblatt) profile (`l.barenblatt`), and positive/negative witnesses.

## Main declarations

- `PorousMedium.filtrationSemigroup1D`, `PorousMedium.filtrationSemigroup1D_def`,
  `PorousMedium.filtrationSemigroup1D_zero`, `PorousMedium.filtrationSemigroup1D_of_nonpos`,
  `PorousMedium.filtrationSemigroup1D_norm_sub_le`, `PorousMedium.filtrationSemigroup1D_add`,
  `PorousMedium.continuousOn_filtrationSemigroup1D`, `PorousMedium.filtrationSemigroup1D_mono`,
  `PorousMedium.filtrationSemigroup1D_ae_abs_le`,
  `PorousMedium.filtrationSemigroup1D_integral_eq`,
  `PorousMedium.filtrationSemigroup1D_isDistributionalFiltrationSol1D`.
- `PorousMedium.filtration_benilan_crandall_1D`,
  `PorousMedium.tendsto_sSup_filtration_benilan_crandall_1D`: Bénilan–Crandall stability
  (`t.bc2`).
- `PorousMedium.zkbProfile_isDistributionalFiltrationSol1D`,
  `PorousMedium.zkbProfile_distributional_uniqueness`: ZKB (Barenblatt) distributional existence
  and uniqueness (`l.barenblatt`).
- Positive and negative witnesses for semigroup stability and hypothesis sharpness.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set intervalIntegral
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Crandall–Liggett Filtration Semigroup and Distributional PDE Identification -/

section Semigroup

/-- The `L¹(ℝ)` Crandall–Liggett contraction semigroup for `u_t - (Ψ(u))_{xx} = 0`, defined
from `filtrationResolvent1D Ψ`. -/
def filtrationSemigroup1D (Ψ : ℝ → ℝ) (t : ℝ) (f₀ : Lp ℝ 1 (volume : Measure ℝ)) :
    Lp ℝ 1 (volume : Measure ℝ) :=
  crandallLiggettSemigroup (filtrationResolvent1D Ψ) t f₀

theorem filtrationSemigroup1D_def (Ψ : ℝ → ℝ) (t : ℝ)
    (f₀ : Lp ℝ 1 (volume : Measure ℝ)) :
    filtrationSemigroup1D Ψ t f₀ =
      crandallLiggettSemigroup (filtrationResolvent1D Ψ) t f₀ := rfl

@[simp]
theorem filtrationSemigroup1D_zero (Ψ : ℝ → ℝ) (f₀ : Lp ℝ 1 (volume : Measure ℝ)) :
    filtrationSemigroup1D Ψ 0 f₀ = f₀ := by
  rw [filtrationSemigroup1D_def, crandallLiggettSemigroup_zero]

theorem filtrationSemigroup1D_of_nonpos (Ψ : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0)
    (f₀ : Lp ℝ 1 (volume : Measure ℝ)) :
    filtrationSemigroup1D Ψ t f₀ = f₀ := by
  rw [filtrationSemigroup1D_def, crandallLiggettSemigroup_of_nonpos _ ht]

theorem filtrationSemigroup1D_norm_sub_le {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ)
    (hΨm : Monotone Ψ) (t : ℝ) (f₁ f₂ : Lp ℝ 1 (volume : Measure ℝ)) :
    ‖filtrationSemigroup1D Ψ t f₁ - filtrationSemigroup1D Ψ t f₂‖ ≤
      ‖f₁ - f₂‖ := by
  rw [filtrationSemigroup1D_def, filtrationSemigroup1D_def]
  have hcl := closure_accretiveDomain_filtrationResolvent1D hΨc hΨm
  exact (isAccretiveResolvent_filtrationResolvent1D hΨc hΨm).norm_crandallLiggettSemigroup_sub_le
    (hcl ▸ mem_univ f₁) (hcl ▸ mem_univ f₂) t

theorem filtrationSemigroup1D_add {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f₀ : Lp ℝ 1 (volume : Measure ℝ)) :
    filtrationSemigroup1D Ψ (s + t) f₀ =
      filtrationSemigroup1D Ψ s (filtrationSemigroup1D Ψ t f₀) := by
  rw [filtrationSemigroup1D_def, filtrationSemigroup1D_def, filtrationSemigroup1D_def]
  exact (isAccretiveResolvent_filtrationResolvent1D hΨc hΨm).crandallLiggettSemigroup_add
    (closure_accretiveDomain_filtrationResolvent1D hΨc hΨm ▸ mem_univ f₀) hs ht

theorem continuousOn_filtrationSemigroup1D {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ)
    (hΨm : Monotone Ψ) (f₀ : Lp ℝ 1 (volume : Measure ℝ)) :
    ContinuousOn (fun t ↦ filtrationSemigroup1D Ψ t f₀) (Ici 0) := by
  simpa only [filtrationSemigroup1D_def] using
    (isAccretiveResolvent_filtrationResolvent1D hΨc hΨm).continuousOn_crandallLiggettSemigroup
      (closure_accretiveDomain_filtrationResolvent1D hΨc hΨm ▸ mem_univ f₀)

private lemma filtrationResolvent1D_ae_abs_le {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ)
    (hΨm : Monotone Ψ) {lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    {f : Lp ℝ 1 (volume : Measure ℝ)} (hf : ∀ᵐ x, |(f : ℝ → ℝ) x| ≤ M) :
    ∀ᵐ x, |(filtrationResolvent1D Ψ lam f : ℝ → ℝ) x| ≤ M := by
  have hb := bddResolvent_eq_of_sol hΨc hΨm hM hlam hf
    (filtrationResolvent1D_pde hΨc hΨm hlam ⟨M, hf⟩)
  filter_upwards [(bddResolvent_spec hΨc hΨm hM hlam f hf).2.1] with x hx
  rw [← hb]; exact hx

private lemma filtrationResolvent1D_iter_ae_abs_le {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ)
    (hΨm : Monotone Ψ) {lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    {f : Lp ℝ 1 (volume : Measure ℝ)} (hf : ∀ᵐ x, |(f : ℝ → ℝ) x| ≤ M) (k : ℕ) :
    ∀ᵐ x, |((filtrationResolvent1D Ψ lam)^[k] f : ℝ → ℝ) x| ≤ M := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact filtrationResolvent1D_ae_abs_le hΨc hΨm hlam hM ih

/-- Uniform `L^∞` bound preservation for `filtrationSemigroup1D`. -/
theorem filtrationSemigroup1D_ae_abs_le {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ)
    (hΨm : Monotone Ψ) {M : ℝ} (hM : 0 ≤ M) (t : ℝ) {f₀ : Lp ℝ 1 (volume : Measure ℝ)}
    (hf₀ : ∀ᵐ x, |(f₀ : ℝ → ℝ) x| ≤ M) :
    ∀ᵐ x, |(filtrationSemigroup1D Ψ t f₀ : ℝ → ℝ) x| ≤ M := by
  have happrox : ∀ n : ℕ, ∀ᵐ x,
      |((crandallLiggettApprox (filtrationResolvent1D Ψ) t n f₀ :
        Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) x| ≤ M := fun n ↦ by
    by_cases h : t ≤ 0 ∨ n = 0
    · rcases h with ht | rfl
      · simpa [crandallLiggettApprox_of_nonpos _ ht] using hf₀
      · simpa [crandallLiggettApprox_zero_step] using hf₀
    · push Not at h
      rw [crandallLiggettApprox_of_pos _ h.1 h.2]
      exact filtrationResolvent1D_iter_ae_abs_le hΨc hΨm
        (div_pos h.1 (Nat.cast_pos.2 (Nat.pos_of_ne_zero h.2))) hM hf₀ n
  have htend := tendsto_Lp_one_iff_integral_abs.1
    ((isAccretiveResolvent_filtrationResolvent1D hΨc hΨm).tendsto_crandallLiggettApprox
      (closure_accretiveDomain_filtrationResolvent1D hΨc hΨm ▸ mem_univ f₀) t)
  have hInt : ∀ n, Integrable ((crandallLiggettApprox (filtrationResolvent1D Ψ) t n f₀ :
      Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) :=
    fun _ ↦ memLp_one_iff_integrable.1 (Lp.memLp _)
  have hS := memLp_one_iff_integrable.1 (Lp.memLp (filtrationSemigroup1D Ψ t f₀))
  exact ((ae_le_of_tendsto_L1 hInt hS aestronglyMeasurable_const htend
    fun n ↦ (happrox n).mono fun _ hx ↦ (abs_le.1 hx).1).and
    (ae_ge_of_tendsto_L1 hInt hS aestronglyMeasurable_const htend
      fun n ↦ (happrox n).mono fun _ hx ↦ (abs_le.1 hx).2)).mono
    fun _ ⟨h1, h2⟩ ↦ abs_le.2 ⟨h1, h2⟩

/-- Order preservation (`f₁ ≤ᵐ f₂ → S(t) f₁ ≤ᵐ S(t) f₂`) for
`filtrationSemigroup1D`. -/
theorem filtrationSemigroup1D_mono {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    (t : ℝ) {f₁ f₂ : Lp ℝ 1 (volume : Measure ℝ)}
    (hle : (f₁ : ℝ → ℝ) ≤ᵐ[volume] f₂) :
    (filtrationSemigroup1D Ψ t f₁ : ℝ → ℝ) ≤ᵐ[volume]
      filtrationSemigroup1D Ψ t f₂ := by
  by_cases ht : t ≤ 0
  · simpa only [filtrationSemigroup1D_of_nonpos _ ht] using hle
  · push Not at ht
    have hiter : ∀ (lam : ℝ) (k : ℕ), 0 < lam →
        ((filtrationResolvent1D Ψ lam)^[k] f₁ : ℝ → ℝ) ≤ᵐ[volume]
          (filtrationResolvent1D Ψ lam)^[k] f₂ := fun lam k hlam ↦ by
      induction k with
      | zero => exact hle
      | succ k ih =>
        simpa only [Function.iterate_succ_apply'] using filtrationResolvent1D_mono hΨc hΨm hlam ih
    have happ : ∀ n : ℕ,
        ((crandallLiggettApprox (filtrationResolvent1D Ψ) t n f₁ :
          Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) ≤ᵐ[volume]
          ((crandallLiggettApprox (filtrationResolvent1D Ψ) t n f₂ :
            Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) := fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simpa [crandallLiggettApprox_zero_step] using hle
      · simp_rw [crandallLiggettApprox_of_pos _ ht hn]
        exact hiter _ n (div_pos ht (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)))
    have htend := tendsto_Lp_one_iff_integral_abs.1
      (((isAccretiveResolvent_filtrationResolvent1D hΨc hΨm).tendsto_crandallLiggettApprox
          (closure_accretiveDomain_filtrationResolvent1D hΨc hΨm ▸ mem_univ f₂) t).sub
        ((isAccretiveResolvent_filtrationResolvent1D hΨc hΨm).tendsto_crandallLiggettApprox
          (closure_accretiveDomain_filtrationResolvent1D hΨc hΨm ▸ mem_univ f₁) t))
    have hge := ae_le_of_tendsto_L1 (fun n ↦ memLp_one_iff_integrable.1 (Lp.memLp _))
      (memLp_one_iff_integrable.1 (Lp.memLp _)) aestronglyMeasurable_const htend fun n ↦ by
        filter_upwards [Lp.coeFn_sub (crandallLiggettApprox (filtrationResolvent1D Ψ) t n f₂)
          (crandallLiggettApprox (filtrationResolvent1D Ψ) t n f₁), happ n] with x hsub hm
        rw [hsub, Pi.sub_apply]; exact sub_nonneg.2 hm
    rw [← filtrationSemigroup1D_def, ← filtrationSemigroup1D_def] at hge
    filter_upwards [hge, Lp.coeFn_sub (filtrationSemigroup1D Ψ t f₂)
      (filtrationSemigroup1D Ψ t f₁)] with x hx hsub
    rw [hsub, Pi.sub_apply] at hx; change (0 : ℝ) ≤ _ at hx; linarith

/-- Nonnegativity preservation (`0 ≤ᵐ f₀ → 0 ≤ᵐ S(t) f₀`) for
`filtrationSemigroup1D`. -/
theorem filtrationSemigroup1D_nonneg_of_nonneg {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ)
    (hΨm : Monotone Ψ) (t : ℝ) {f₀ : Lp ℝ 1 (volume : Measure ℝ)}
    (hf₀ : ∀ᵐ x, 0 ≤ (f₀ : ℝ → ℝ) x) :
    ∀ᵐ x, 0 ≤ (filtrationSemigroup1D Ψ t f₀ : ℝ → ℝ) x := by
  have h0 := Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)
  have hS0 := filtrationSemigroup1D_ae_abs_le hΨc hΨm le_rfl t (f₀ := 0)
    (h0.mono fun _ hx ↦ by rw [hx, Pi.zero_apply, abs_zero])
  have hle := filtrationSemigroup1D_mono hΨc hΨm t (f₁ := 0) (f₂ := f₀)
    (h0.and hf₀ |>.mono fun _ ⟨e, h⟩ ↦ by rw [e]; exact h)
  filter_upwards [hS0, hle] with x hs0 hm; linarith [(abs_le.1 hs0).1]

private lemma tendsto_integral_of_tendsto_Lp1 {ι : Type*} {l : Filter ι}
    {fs : ι → Lp ℝ 1 (volume : Measure ℝ)} {f : Lp ℝ 1 (volume : Measure ℝ)}
    (h : Tendsto fs l (𝓝 f)) :
    Tendsto (fun i ↦ ∫ x : ℝ, (fs i : ℝ → ℝ) x) l
      (𝓝 (∫ x : ℝ, (f : ℝ → ℝ) x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(Metric.tendsto_nhds.1 h) ε hε] with i hi
  rw [dist_eq_norm] at hi; rw [Real.dist_eq]
  have h1 := memLp_one_iff_integrable.1 (Lp.memLp (fs i))
  have h2 := memLp_one_iff_integrable.1 (Lp.memLp f)
  calc |(∫ x : ℝ, (fs i : ℝ → ℝ) x) - ∫ x : ℝ, (f : ℝ → ℝ) x|
      = ‖∫ x : ℝ, ((fs i : ℝ → ℝ) - (f : ℝ → ℝ)) x‖ := by
        rw [← integral_sub h1 h2, Real.norm_eq_abs]; rfl
    _ ≤ ∫ x : ℝ, ‖((fs i : ℝ → ℝ) - (f : ℝ → ℝ)) x‖ :=
        MeasureTheory.norm_integral_le_integral_norm (μ := (volume : Measure ℝ)) _
    _ = ‖fs i - f‖ := by
        rw [L1.norm_eq_integral_norm]
        exact integral_congr_ae ((Lp.coeFn_sub (fs i) f).mono fun x hx ↦ by
          dsimp only; rw [hx])
    _ < ε := hi

private lemma tendsto_integral_mul_smoothCutoff {g : ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun n : ℕ ↦ ∫ x : ℝ, g x * smoothCutoff ((n : ℝ) + 1) x)
      atTop (𝓝 (∫ x : ℝ, g x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ |g x|) (fun n ↦
    hg.aestronglyMeasurable.mul
      ((contDiff_smoothCutoff ((n : ℝ) + 1)).continuous.aestronglyMeasurable))
    hg.abs (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (smoothCutoff_nonneg _ _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (smoothCutoff_le_one _ _)
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : |x| ≤ (n : ℝ) + 1 := by linarith [show (N : ℝ) ≤ n from by exact_mod_cast hn]
    rw [smoothCutoff_eq_one_of_abs_le (by positivity) hle, mul_one]

private lemma filtrationResolvent1D_integral_eq {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ)
    (hΨm : Monotone Ψ) {lam : ℝ} (hlam : 0 < lam) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    ∫ x : ℝ, (filtrationResolvent1D Ψ lam f : ℝ → ℝ) x =
      ∫ x : ℝ, (f : ℝ → ℝ) x := by
  have hbdd_case : ∀ g : Lp ℝ 1 (volume : Measure ℝ),
      (∃ M, ∀ᵐ x, |(g : ℝ → ℝ) x| ≤ M) →
      ∫ x : ℝ, (filtrationResolvent1D Ψ lam g : ℝ → ℝ) x =
        ∫ x : ℝ, (g : ℝ → ℝ) x := by
    intro g hg_bdd
    set w := filtrationResolvent1D Ψ lam g
    rcases filtrationResolvent1D_pde hΨc hΨm hlam hg_bdd with
      ⟨hw_int, ⟨Mw, hw_bdd⟩, hw_pde⟩
    obtain ⟨Cw₀, hCw₀_nn, hCw₀⟩ := exists_abs_bound_on_Icc hΨc (max Mw 0)
    obtain ⟨_, C₂, _, hC₂, hsc_der⟩ := exists_bound_deriv_smoothCutoff
    have hw_bdd' : ∀ᵐ x, |(w : ℝ → ℝ) x| ≤ max Mw 0 :=
      hw_bdd.mono fun _ hx ↦ hx.trans (le_max_left _ _)
    have hdd_supp : ∀ {R : ℝ}, 0 < R → ∀ x, 2 * R + 2 ≤ |x| →
        deriv (deriv (smoothCutoff R)) x = 0 := fun {R} hR x hx ↦
      deriv_eq_zero_of_abs_ge (R := 2 * R + 1)
        (fun y hy ↦ deriv_eq_zero_of_abs_ge (R := 2 * R)
          (fun z hz ↦ smoothCutoff_eq_zero_of_two_mul_le hR hz) (by linarith)) (by linarith)
    have h2 : ∀ n : ℕ, Integrable (fun x ↦ Ψ ((w : ℝ → ℝ) x) *
        deriv (deriv (smoothCutoff ((n : ℝ) + 1))) x) := fun n ↦
      integrable_ae_bdd_mul_compact (hΨc.comp_aestronglyMeasurable hw_int.aestronglyMeasurable)
        (hw_bdd'.mono fun x hx ↦ hCw₀ _ hx)
        ((contDiff_deriv_of_contDiff_infty (contDiff_smoothCutoff _)).continuous_deriv (by simp))
        (hdd_supp (by positivity))
    have hIpsi : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, Ψ ((w : ℝ → ℝ) x) *
        deriv (deriv (smoothCutoff ((n : ℝ) + 1))) x) atTop (𝓝 0) := by
      have h1t : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_)
        (by simpa using tendsto_const_nhds.mul ((h1t.const_mul 4).add ((h1t.pow 2).const_mul 4)) :
          Tendsto (fun n : ℕ ↦ (Cw₀ * C₂) *
            (4 * ((n : ℝ) + 1)⁻¹ + 4 * (((n : ℝ) + 1) ^ 2)⁻¹)) atTop (𝓝 0))
      set R : ℝ := (n : ℝ) + 1; have hR : 0 < R := by positivity
      let rhs : ℝ → ℝ :=
        (Icc (-(2 * R + 2)) (2 * R + 2)).indicator (fun _ ↦ Cw₀ * (C₂ / R ^ 2))
      have hae :
          (fun x ↦ |Ψ ((w : ℝ → ℝ) x) * deriv (deriv (smoothCutoff R)) x|) ≤ᵐ[volume]
            rhs := by
        filter_upwards [hw_bdd'] with x hx
        dsimp only [rhs]
        by_cases hxR : x ∈ Icc (-(2 * R + 2)) (2 * R + 2)
        · rw [abs_mul, Set.indicator_of_mem hxR]
          exact mul_le_mul (hCw₀ _ hx) ((hsc_der R hR).2 x) (abs_nonneg _) hCw₀_nn
        · rw [Set.indicator_of_notMem hxR]
          rw [mem_Icc, not_and_or, not_le, not_le] at hxR
          have hRx : 2 * R + 2 ≤ |x| := hxR.elim
            (fun h ↦ le_trans (by linarith) (neg_le_abs x))
            (fun h ↦ le_trans (by linarith) (le_abs_self x))
          rw [hdd_supp hR x hRx, mul_zero, abs_zero]
      refine ((MeasureTheory.norm_integral_le_integral_norm
        (μ := (volume : Measure ℝ)) _).trans (integral_mono_ae (h2 n).abs
        ((integrable_indicator_iff measurableSet_Icc).2
          (integrableOn_const (hs := measure_Icc_lt_top.ne))) hae)).trans_eq ?_
      rw [MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith)]
      have hne : R ≠ 0 := by positivity
      field_simp; ring
    have heq : ∀ n : ℕ, (∫ x : ℝ, (w : ℝ → ℝ) x * smoothCutoff ((n : ℝ) + 1) x) -
        lam * ∫ x : ℝ,
          Ψ ((w : ℝ → ℝ) x) * deriv (deriv (smoothCutoff ((n : ℝ) + 1))) x =
        ∫ x : ℝ, (g : ℝ → ℝ) x * smoothCutoff ((n : ℝ) + 1) x := fun n ↦ by
      set R : ℝ := (n : ℝ) + 1; have hR : 0 < R := by positivity
      have h1 := integrable_mul_compact_of_integrable (R := 2 * R) hw_int
        (contDiff_smoothCutoff R).continuous (fun x hx ↦ smoothCutoff_eq_zero_of_two_mul_le hR hx)
      have hp := hw_pde (smoothCutoff R) (contDiff_smoothCutoff R)
        ⟨2 * R, by positivity, fun x hx ↦ smoothCutoff_eq_zero_of_two_mul_le hR hx⟩
      rw [show (fun x ↦ (w : ℝ → ℝ) x * smoothCutoff R x -
          lam * Ψ (w x) * deriv (deriv (smoothCutoff R)) x) = fun x ↦
          w x * smoothCutoff R x - lam * (Ψ (w x) * deriv (deriv (smoothCutoff R)) x) from
          funext fun _ ↦ by ring,
        integral_sub h1 ((h2 n).const_mul lam), MeasureTheory.integral_const_mul] at hp
      exact hp
    have hlim := ((tendsto_integral_mul_smoothCutoff hw_int).sub (hIpsi.const_mul lam)).congr heq
    simp only [mul_zero, sub_zero] at hlim
    exact tendsto_nhds_unique hlim (tendsto_integral_mul_smoothCutoff
      (memLp_one_iff_integrable.1 (Lp.memLp g)))
  have hf_int := memLp_one_iff_integrable.1 (Lp.memLp f)
  let gm : ℝ → ℝ := hf_int.aestronglyMeasurable.mk (f : ℝ → ℝ)
  have hgm_ae : gm =ᵐ[volume] (f : ℝ → ℝ) := hf_int.aestronglyMeasurable.ae_eq_mk.symm
  have hgm_int : Integrable gm := hf_int.congr hgm_ae.symm
  have hs_meas : ∀ N : ℕ, MeasurableSet {x : ℝ | |gm x| ≤ (N : ℝ)} := fun N ↦
    measurableSet_le
      (continuous_abs.measurable.comp hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
      measurable_const
  let fn : ℕ → Lp ℝ 1 (volume : Measure ℝ) := fun N ↦
    (memLp_one_iff_integrable.2 (hgm_int.indicator (hs_meas N))).toLp
      ({x : ℝ | |gm x| ≤ (N : ℝ)}.indicator gm)
  have hae : ∀ᵐ x, ∀ N : ℕ,
      (fn N : ℝ → ℝ) x = {x | |gm x| ≤ (N : ℝ)}.indicator gm x :=
    ae_all_iff.2 fun N ↦ (memLp_one_iff_integrable.2 (hgm_int.indicator (hs_meas N))).coeFn_toLp
  have hfn_bdd : ∀ N : ℕ, ∃ M, ∀ᵐ x, |(fn N : ℝ → ℝ) x| ≤ M := fun N ↦
    ⟨(N : ℝ), by
      filter_upwards [hae] with x hx; rw [hx N]
      by_cases h : |gm x| ≤ (N : ℝ)
      · rwa [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, abs_zero]; exact Nat.cast_nonneg N⟩
  have hfn_tend : Tendsto fn atTop (𝓝 f) := by
    rw [tendsto_Lp_one_iff_integral_abs, ← MeasureTheory.integral_zero ℝ ℝ]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 * |gm x|) (fun N ↦
      continuous_abs.comp_aestronglyMeasurable
        ((memLp_one_iff_integrable.1 (Lp.memLp (fn N))).sub hf_int).aestronglyMeasurable)
      (hgm_int.abs.const_mul 2) (fun N ↦ hae.and hgm_ae |>.mono fun x ⟨hx1, hx2⟩ ↦ by
        rw [Real.norm_eq_abs, abs_abs, hx1 N, ← hx2]
        by_cases h : |gm x| ≤ (N : ℝ)
        · rw [Set.indicator_of_mem h, sub_self, abs_zero]; positivity
        · rw [Set.indicator_of_notMem h, zero_sub, abs_neg]; linarith [abs_nonneg (gm x)])
      (hae.and hgm_ae |>.mono fun x ⟨hx1, hx2⟩ ↦ tendsto_const_nhds.congr' <| by
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt |gm x|
        filter_upwards [eventually_ge_atTop N₀] with N hN
        rw [hx1 N, ← hx2, Set.indicator_of_mem (hN₀.le.trans (Nat.cast_le.2 hN)),
          sub_self, abs_zero])
  have hJ_cont : Continuous (filtrationResolvent1D Ψ lam) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      simpa [dist_eq_norm] using filtrationResolvent1D_norm_sub_le hΨc hΨm hlam x y).continuous
  exact tendsto_nhds_unique
    ((tendsto_integral_of_tendsto_Lp1 (hJ_cont.continuousAt.tendsto.comp hfn_tend)).congr
      fun N ↦ hbdd_case (fn N) (hfn_bdd N))
    (tendsto_integral_of_tendsto_Lp1 hfn_tend)

/-- Mass conservation
`∫ x, (filtrationSemigroup1D Ψ t f₀ : ℝ → ℝ) x = ∫ x, (f₀ : ℝ → ℝ) x`. -/
theorem filtrationSemigroup1D_integral_eq {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ)
    (hΨm : Monotone Ψ) (t : ℝ) (f₀ : Lp ℝ 1 (volume : Measure ℝ)) :
    ∫ x : ℝ, (filtrationSemigroup1D Ψ t f₀ : ℝ → ℝ) x =
      ∫ x : ℝ, (f₀ : ℝ → ℝ) x := by
  by_cases ht : t ≤ 0
  · rw [filtrationSemigroup1D_of_nonpos _ ht]
  · push Not at ht
    have happ : ∀ n : ℕ, ∫ x : ℝ,
        ((crandallLiggettApprox (filtrationResolvent1D Ψ) t n f₀ :
          Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) x =
        ∫ x : ℝ, (f₀ : ℝ → ℝ) x := fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp [crandallLiggettApprox_zero_step]
      · rw [crandallLiggettApprox_of_pos _ ht hn]
        have hiter : ∀ m : ℕ,
            ∫ x : ℝ, ((filtrationResolvent1D Ψ (t / n))^[m] f₀ : ℝ → ℝ) x =
            ∫ x : ℝ, (f₀ : ℝ → ℝ) x := fun m ↦ by
          induction m with
          | zero => rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply',
              filtrationResolvent1D_integral_eq hΨc hΨm (by positivity), ih]
        exact hiter n
    have htend := tendsto_integral_of_tendsto_Lp1
      ((isAccretiveResolvent_filtrationResolvent1D hΨc hΨm).tendsto_crandallLiggettApprox
        (closure_accretiveDomain_filtrationResolvent1D hΨc hΨm ▸ mem_univ f₀) t)
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun n ↦ (happ n).symm)

private lemma tendsto_setIntegral_abs_sub_of_tendsto_integral {R T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_int : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ u x t))
    (hu_cont : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t ↦ ∫ x, |u x t - u x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) :
    Tendsto (fun t ↦ ∫ x in Icc (-R) R, |u x t - u x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0) :=
  squeeze_zero'
    (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
    (Filter.Eventually.mono (self_mem_nhdsWithin : Icc 0 T ∈ 𝓝[Icc 0 T] t₀) fun t ht ↦
      setIntegral_le_integral ((hu_int t ht).sub (hu_int t₀ ht₀)).abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _))
    (hu_cont t₀ ht₀)

private lemma continuous_dt_of_contDiff_sg {φ : ℝ → ℝ → ℝ}
    (hcd : ContDiff ℝ ∞ (Function.uncurry φ)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ p.1 s) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ p.1 s) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry φ) p (0, 1) := by
    ext p
    have hlin : HasDerivAt (fun s : ℝ ↦ (p.1, s)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact ((hcd.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hlin).deriv
  rw [heq]
  exact (hcd.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma continuous_dxx_of_contDiff_sg {φ : ℝ → ℝ → ℝ}
    (hcd : ContDiff ℝ ∞ (Function.uncurry φ)) :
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

private lemma integral_mul_sub_of_dt {w : ℝ → ℝ} (hw : Integrable w)
    {φ : ℝ → ℝ → ℝ} (hcd : ContDiff ℝ ∞ (Function.uncurry φ))
    {R a b : ℝ} (hab : a ≤ b) (hsupp : ∀ x t, R ≤ |x| → φ x t = 0) :
    ∫ t in a..b, ∫ x : ℝ, w x * deriv (fun s ↦ φ x s) t =
      ∫ x : ℝ, w x * (φ x b - φ x a) := by
  let dtφ : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun s ↦ φ x s) t
  have hdt_cont : Continuous (Function.uncurry dtφ) := continuous_dt_of_contDiff_sg hcd
  have hdt_supp : ∀ x t, R + 1 ≤ |x| → dtφ x t = 0 := fun x t hx ↦ by
    have h0 : (fun s ↦ φ x s) = fun _ ↦ 0 := funext fun s ↦ hsupp x s (by linarith)
    simp [dtφ, h0]
  obtain ⟨Bdt, hBdt⟩ := (isCompact_Icc (a := -(R + 1)) (b := R + 1) |>.prod
    (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn hdt_cont.continuousOn
  have hdt_bd : ∀ x t, t ∈ Icc a b → |dtφ x t| ≤ max Bdt 0 := fun x t ht ↦ by
    by_cases hx : |x| ≤ R + 1
    · exact (Real.norm_eq_abs _ ▸ hBdt (x, t) ⟨abs_le.1 hx, ht⟩).trans (le_max_left _ _)
    · rw [hdt_supp x t (not_le.1 hx).le, abs_zero]; exact le_max_right _ _
  have hint_prod : Integrable (Function.uncurry fun t x ↦ w x * dtφ x t)
      ((volume.restrict (Ioc a b)).prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ (max Bdt 0) * |w p.2|)
        ((volume.restrict (Ioc a b)).prod volume) :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mul_prod hw.abs
    refine hdom.mono' ((hw.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
        ((hdt_cont.comp (continuous_snd.prodMk continuous_fst)).aestronglyMeasurable)) ?_
    have hmem : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod volume),
        p ∈ Ioc a b ×ˢ univ := by
      rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)
    filter_upwards [hmem] with p hp
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, mul_comm (max Bdt 0)]
    exact mul_le_mul_of_nonneg_left (hdt_bd p.2 p.1 (Ioc_subset_Icc_self hp.1)) (abs_nonneg _)
  rw [intervalIntegral.integral_of_le hab]
  refine (MeasureTheory.integral_integral_swap (f := fun t x ↦ w x * dtφ x t) hint_prod).trans
    (MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  dsimp only
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]
  congr 1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ ((hcd.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) s).hasDerivAt)
    ((hdt_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)

private lemma uniform_approx_step_tendsto {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ)
    (hΨm : Monotone Ψ) {T : ℝ} (hT : 0 < T) (f₀ : Lp ℝ 1 (volume : Measure ℝ)) :
    ∀ η > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ k < N,
      ∀ t ∈ Icc ((k : ℝ) * (T / N)) (((k : ℝ) + 1) * (T / N)),
        ‖filtrationSemigroup1D Ψ t f₀ -
          (filtrationResolvent1D Ψ (T / N))^[k + 1] f₀‖ < η := by
  intro η hη
  have hcl := closure_accretiveDomain_filtrationResolvent1D hΨc hΨm
  have hJ := isAccretiveResolvent_filtrationResolvent1D hΨc hΨm
  obtain ⟨g, ⟨L, hL⟩, hg_dist⟩ :=
    Metric.mem_closure_iff.1 (hcl ▸ mem_univ f₀) (η / 3) (by positivity)
  have hL0 : 0 ≤ L := hL.nonneg
  have hg_norm : ‖f₀ - g‖ < η / 3 := by simpa [dist_eq_norm] using hg_dist
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * T ^ 2 + 1) * (L + 1) ^ 2 / (η / 3) ^ 2)
  refine ⟨max M 1, le_max_right _ _, fun N hN k hk t ht ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN1
  set h : ℝ := T / N; have hh : 0 < h := div_pos hT hNpos
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg k) hh.le).trans ht.1
  have h1 : ‖filtrationSemigroup1D Ψ t f₀ - filtrationSemigroup1D Ψ t g‖ < η / 3 :=
    (filtrationSemigroup1D_norm_sub_le hΨc hΨm t f₀ g).trans_lt hg_norm
  have h3 : ‖(filtrationResolvent1D Ψ h)^[k + 1] g -
      (filtrationResolvent1D Ψ h)^[k + 1] f₀‖ < η / 3 := by
    rw [norm_sub_rev]; exact (hJ.norm_iter_sub_le hh (k + 1) f₀ g).trans_lt hg_norm
  have hk1_h_le : ((k + 1 : ℕ) : ℝ) * h ≤ T :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le).trans_eq
      (mul_div_cancel₀ T hNpos.ne')
  have hrad :
      (t - ((k + 1 : ℕ) : ℝ) * h) ^ 2 + ((k + 1 : ℕ) : ℝ) * h ^ 2 ≤ h ^ 2 + T * h := by
    have hdt_abs : |t - ((k + 1 : ℕ) : ℝ) * h| ≤ h := by
      rw [abs_le]; push_cast; constructor <;> linarith [ht.1, ht.2]
    have hsq : (t - ((k + 1 : ℕ) : ℝ) * h) ^ 2 ≤ h ^ 2 := by
      nlinarith [abs_nonneg (t - ((k + 1 : ℕ) : ℝ) * h), sq_abs (t - ((k + 1 : ℕ) : ℝ) * h)]
    have hmul : ((k + 1 : ℕ) : ℝ) * h ^ 2 ≤ T * h :=
      (show ((k + 1 : ℕ) : ℝ) * h ^ 2 = (((k + 1 : ℕ) : ℝ) * h) * h by ring).symm ▸
        mul_le_mul_of_nonneg_right hk1_h_le hh.le
    linarith
  have hbound_sq : (L + 1) ^ 2 * (h ^ 2 + T * h) < (η / 3) ^ 2 := by
    have hh_le_T : h ≤ T := div_le_self hT.le (by exact_mod_cast hN1)
    have hsum : h ^ 2 + T * h ≤ 2 * T ^ 2 / N := by
      have hsq : h ^ 2 ≤ T * h := sq h ▸ mul_le_mul_of_nonneg_right hh_le_T hh.le
      linarith [show T * h = T ^ 2 / N by simp only [h]; ring,
        show 2 * T ^ 2 / (N : ℝ) = T ^ 2 / N + T ^ 2 / N by ring]
    have h1' : (2 * T ^ 2 + 1) * (L + 1) ^ 2 < (N : ℝ) * (η / 3) ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos (by positivity : 0 < η / 3))).1
        (lt_of_lt_of_le hM (Nat.cast_le.2 ((le_max_left _ _).trans hN)))
    have h2T : (L + 1) ^ 2 * (2 * T ^ 2 / N) < (η / 3) ^ 2 := by
      rw [show (L + 1) ^ 2 * (2 * T ^ 2 / (N : ℝ)) = 2 * T ^ 2 * (L + 1) ^ 2 / N by ring,
        div_lt_iff₀ hNpos]
      nlinarith [sq_nonneg (L + 1)]
    exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_lt h2T
  have h2 :
      ‖filtrationSemigroup1D Ψ t g - (filtrationResolvent1D Ψ h)^[k + 1] g‖ < η / 3 := by
    rw [filtrationSemigroup1D_def]
    refine (hJ.norm_crandallLiggettSemigroup_sub_iter_le hL ht0 hh (k + 1)).trans_lt ?_
    have hle1 : L * Real.sqrt ((t - ((k + 1 : ℕ) : ℝ) * h) ^ 2 +
          ((k + 1 : ℕ) : ℝ) * h ^ 2) ≤ (L + 1) * Real.sqrt (h ^ 2 + T * h) :=
      mul_le_mul (by linarith) (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by positivity)
    refine hle1.trans_lt ?_
    rw [← Real.sqrt_sq (by positivity : 0 ≤ η / 3),
      ← Real.sqrt_sq (by positivity : 0 ≤ L + 1), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_lt_sqrt (by positivity) hbound_sq
  have htri1 := norm_sub_le_norm_sub_add_norm_sub (filtrationSemigroup1D Ψ t f₀)
    (filtrationSemigroup1D Ψ t g) ((filtrationResolvent1D Ψ h)^[k + 1] f₀)
  have htri2 := norm_sub_le_norm_sub_add_norm_sub (filtrationSemigroup1D Ψ t g)
    ((filtrationResolvent1D Ψ h)^[k + 1] g) ((filtrationResolvent1D Ψ h)^[k + 1] f₀)
  linarith

/-- **PDE Identification**: for any continuous nondecreasing `Ψ : ℝ → ℝ`, `T > 0`, and
`u₀ ∈ L¹(ℝ) ∩ L^∞(ℝ)`, the Crandall–Liggett semigroup representative
`(x, t) ↦ (filtrationSemigroup1D Ψ t (toLp u₀) : ℝ → ℝ) x`
is a distributional solution (`IsDistributionalFiltrationSol1D Ψ u₀ _ T`) of
`u_t - (Ψ(u))_{xx} = 0` on `ℝ × (0, T]`. -/
theorem filtrationSemigroup1D_isDistributionalFiltrationSol1D {Ψ : ℝ → ℝ}
    (hΨc : Continuous Ψ) (hΨm : Monotone Ψ) {T : ℝ} (hT : 0 < T) {u₀ : ℝ → ℝ}
    (hu₀ : Integrable u₀) (hu₀_bdd : ∃ M : ℝ, ∀ᵐ x, |u₀ x| ≤ M) :
    let f₀ : Lp ℝ 1 (volume : Measure ℝ) := (memLp_one_iff_integrable.2 hu₀).toLp u₀
    IsDistributionalFiltrationSol1D Ψ u₀
      (fun x t ↦ (filtrationSemigroup1D Ψ t f₀ : ℝ → ℝ) x) T := by
  intro f₀
  set u : ℝ → ℝ → ℝ := fun x t ↦ (filtrationSemigroup1D Ψ t f₀ : ℝ → ℝ) x
  obtain ⟨M₀, hM₀⟩ := hu₀_bdd
  set M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hf₀_ae : (f₀ : ℝ → ℝ) =ᵐ[volume] u₀ :=
    (memLp_one_iff_integrable.2 hu₀).coeFn_toLp
  have hf₀_bdd : ∀ᵐ x, |(f₀ : ℝ → ℝ) x| ≤ M := by
    filter_upwards [hf₀_ae, hM₀] with x h1 h2
    rw [h1]; exact h2.trans (le_max_left _ _)
  have hu_int : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ u x t) := fun t _ ↦
    memLp_one_iff_integrable.1 (Lp.memLp (filtrationSemigroup1D Ψ t f₀))
  have hu_cont : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t ↦ ∫ x, |u x t - u x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0) :=
    fun t₀ ht₀ ↦ by
    have hc := (continuousOn_filtrationSemigroup1D hΨc hΨm f₀ t₀ ht₀.1).tendsto.mono_left
      (nhdsWithin_mono t₀ (show Icc 0 T ⊆ Ici 0 from fun _ ht ↦ ht.1))
    rw [show (fun t ↦ ∫ x, |u x t - u x t₀|) =
        fun t ↦ ‖filtrationSemigroup1D Ψ t f₀ - filtrationSemigroup1D Ψ t₀ f₀‖ from
      funext fun t ↦ by
        rw [L1.norm_eq_integral_norm]
        exact integral_congr_ae ((Lp.coeFn_sub _ _).mono fun x hx ↦ by
          dsimp only; rw [Real.norm_eq_abs, hx, Pi.sub_apply])]
    exact tendsto_iff_norm_sub_tendsto_zero.1 hc
  have hu_bdd : ∀ t ∈ Icc 0 T, ∀ᵐ x, |u x t| ≤ M := fun t _ ↦
    filtrationSemigroup1D_ae_abs_le hΨc hΨm hM t hf₀_bdd
  refine ⟨hu_int, hu_cont, ⟨M, hu_bdd⟩, ?_⟩
  intro φ ⟨hcd, ⟨R, hR, hsupp⟩, ⟨δ, hδ, htm⟩⟩
  have hφT : ∀ x, φ x T = 0 := fun x ↦ htm x T (by linarith)
  set R' : ℝ := R + 2; have hR' : 0 < R' := by positivity
  let dtφ : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun s ↦ φ x s) t
  let dxxφ : ℝ → ℝ → ℝ := fun x t ↦ deriv (deriv (fun y ↦ φ y t)) x
  have hdt_cont : Continuous (fun p : ℝ × ℝ ↦ dtφ p.1 p.2) :=
    continuous_dt_of_contDiff_sg hcd
  have hdd_cont : Continuous (fun p : ℝ × ℝ ↦ dxxφ p.1 p.2) :=
    continuous_dxx_of_contDiff_sg hcd
  have hdt_supp : ∀ x t, R' ≤ |x| → dtφ x t = 0 := fun x t hx ↦ by
    have h0 : (fun s ↦ φ x s) = fun _ ↦ 0 := funext fun s ↦ hsupp x s (by linarith)
    simp [dtφ, h0]
  have hdd_supp : ∀ x t, R' ≤ |x| → dxxφ x t = 0 := fun x t hx ↦
    deriv_eq_zero_of_abs_ge (R := R + 1)
      (fun y hy ↦ deriv_eq_zero_of_abs_ge (R := R) (fun z hz ↦ hsupp z t hz) (by linarith))
      (by linarith)
  have hK : IsCompact (Icc (-R') R' ×ˢ Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Bdt₀, hBdt₀⟩ := hK.exists_bound_of_continuousOn hdt_cont.continuousOn
  obtain ⟨Bdd₀, hBdd₀⟩ := hK.exists_bound_of_continuousOn hdd_cont.continuousOn
  set Bdt : ℝ := max Bdt₀ 0; set Bdd : ℝ := max Bdd₀ 0
  have hBdt : ∀ x, ∀ t ∈ Icc 0 T, |dtφ x t| ≤ Bdt := fun x t ht ↦ by
    by_cases hx : |x| ≤ R'
    · exact (Real.norm_eq_abs _ ▸ hBdt₀ (x, t) ⟨abs_le.1 hx, ht⟩).trans (le_max_left _ _)
    · rw [hdt_supp x t (not_le.1 hx).le, abs_zero]; exact le_max_right _ _
  have hBdd : ∀ x, ∀ t ∈ Icc 0 T, |dxxφ x t| ≤ Bdd := fun x t ht ↦ by
    by_cases hx : |x| ≤ R'
    · exact (Real.norm_eq_abs _ ▸ hBdd₀ (x, t) ⟨abs_le.1 hx, ht⟩).trans (le_max_left _ _)
    · rw [hdd_supp x t (not_le.1 hx).le, abs_zero]; exact le_max_right _ _
  obtain ⟨CΨ₀, hCΨ₀_nn, hCΨ₀⟩ := exists_abs_bound_on_Icc hΨc M
  let F : ℝ → ℝ := fun t ↦ ∫ x : ℝ, (u x t * dtφ x t + Ψ (u x t) * dxxφ x t)
  have hF_cont : ContinuousOn F (Icc 0 T) := by
    have h1 := continuousOn_integral_mul_compact hR' (fun t ht ↦ (hu_int t ht).integrableOn)
      (fun _ ht₀ ↦ tendsto_setIntegral_abs_sub_of_tendsto_integral hu_int hu_cont ht₀)
      hdt_cont hdt_supp
    have h2 := continuousOn_integral_mul_compact hR'
      (fun t ht ↦ (integrableOn_const (C := CΨ₀) (hs := measure_Icc_lt_top.ne)).mono'
        (hΨc.comp_aestronglyMeasurable (hu_int t ht).aestronglyMeasurable).restrict
        (ae_restrict_of_ae ((hu_bdd t ht).mono fun x hx ↦ by
          simpa [Real.norm_eq_abs] using hCΨ₀ _ hx)))
      (fun t₀ ht₀ ↦ tendsto_setIntegral_abs_sub_of_tendsto_integral hu_int hu_cont ht₀ |>
        tendsto_setIntegral_abs_comp_sub hΨc hR'
          (Filter.Eventually.mono (self_mem_nhdsWithin : Icc 0 T ∈ 𝓝[Icc 0 T] t₀)
            fun t ht ↦ (hu_int t ht).aestronglyMeasurable)
          (hu_int t₀ ht₀).aestronglyMeasurable
          (Filter.Eventually.mono (self_mem_nhdsWithin : Icc 0 T ∈ 𝓝[Icc 0 T] t₀)
            fun t ht ↦ hu_bdd t ht)
          (hu_bdd t₀ ht₀))
      hdd_cont hdd_supp
    refine (h1.add h2).congr fun t ht ↦ ?_
    dsimp only [Pi.add_apply, F]
    exact integral_add
      (integrable_mul_compact_of_integrable (R := R') (hu_int t ht)
        (hdt_cont.comp (continuous_id.prodMk continuous_const)) (fun x hx ↦ hdt_supp x t hx))
      (integrable_ae_bdd_mul_compact
        (hΨc.comp_aestronglyMeasurable (hu_int t ht).aestronglyMeasurable)
        ((hu_bdd t ht).mono fun x hx ↦ hCΨ₀ _ hx)
        (hdd_cont.comp (continuous_id.prodMk continuous_const)) (fun x hx ↦ hdd_supp x t hx))
  rw [← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
  rw [zero_add]
  set epsPsi : ℝ := ε / (3 * (T * (Bdd + 1) * (2 * R') + 1))
  set epsPhi : ℝ := ε / (3 * (T * (CΨ₀ + 1) * (2 * R') + 1))
  obtain ⟨δΨ, hδΨ, hδΨ_uc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hΨc.continuousOn :
      UniformContinuousOn Ψ (Icc (-M) M)) epsPsi (by positivity)
  obtain ⟨δφ, hδφ, hδφ_uc⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hdd_cont.continuousOn :
      UniformContinuousOn (fun p : ℝ × ℝ ↦ dxxφ p.1 p.2) (Icc (-R') R' ×ˢ Icc 0 T))
    epsPhi (by positivity)
  set η : ℝ := min (ε / (6 * (T * (Bdt + 1) + 1)))
    (ε * δΨ / (6 * (T * (Bdd + 1) * (2 * CΨ₀ + 2) + 1)))
  have hη : 0 < η := by positivity
  obtain ⟨N₀, hN₀, hN_unif⟩ := uniform_approx_step_tendsto hΨc hΨm hT f₀ η hη
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (T / δφ)
  set N : ℕ := max N₀ (N₁ + 1)
  have hN_ge : N₀ ≤ N := le_max_left _ _; have hN1_pos : 1 ≤ N := hN₀.trans hN_ge
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN1_pos
  set h : ℝ := T / N; have hh : 0 < h := div_pos hT hNpos
  have hh_lt : h < δφ := (div_lt_iff₀ hNpos).2 ((div_lt_iff₀ hδφ).1
    (lt_of_lt_of_le (lt_trans hN₁ (by norm_cast; omega))
      (Nat.cast_le.2 (le_max_right _ _))) |>.trans_eq (mul_comm _ _))
  let tk : ℕ → ℝ := fun k ↦ (k : ℝ) * h
  let w : ℕ → Lp ℝ 1 (volume : Measure ℝ) := fun k ↦ (filtrationResolvent1D Ψ h)^[k] f₀
  let G : ℕ → ℝ := fun k ↦
    (∫ t in (tk k)..(tk (k + 1)), ∫ x : ℝ, (w (k + 1) : ℝ → ℝ) x * dtφ x t) +
      ∫ t in (tk k)..(tk (k + 1)), ∫ x : ℝ, Ψ ((w (k + 1) : ℝ → ℝ) x) * dxxφ x (tk k)
  have hw_bdd : ∀ k, ∀ᵐ x, |(w k : ℝ → ℝ) x| ≤ M := fun k ↦
    filtrationResolvent1D_iter_ae_abs_le hΨc hΨm hh hM hf₀_bdd k
  have htk_mem : ∀ k ≤ N, tk k ∈ Icc 0 T := fun k hk ↦ ⟨by positivity, by
    calc (k : ℝ) * (T / N) ≤ (N : ℝ) * (T / N) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hh.le
      _ = T := mul_div_cancel₀ T hNpos.ne'⟩
  have hdisc_step : ∀ k < N,
      G k = (∫ x : ℝ, (w (k + 1) : ℝ → ℝ) x * φ x (tk (k + 1))) -
        ∫ x : ℝ, (w k : ℝ → ℝ) x * φ x (tk k) := fun k _ ↦ by
    have htk_le : tk k ≤ tk (k + 1) := by dsimp [tk]; push_cast; linarith
    have hpde := (filtrationResolvent1D_pde hΨc hΨm hh ⟨M, hw_bdd k⟩).2.2
      (fun x ↦ φ x (tk k)) (hcd.comp (contDiff_id.prodMk contDiff_const))
      ⟨R', hR', fun x hx ↦ hsupp x (tk k) (by linarith)⟩
    rw [← Function.iterate_succ_apply' (filtrationResolvent1D Ψ h) k f₀] at hpde
    have hw1_int : Integrable (fun x ↦ (w (k + 1) : ℝ → ℝ) x) :=
      memLp_one_iff_integrable.1 (Lp.memLp (w (k + 1)))
    have hint_phi : ∀ s, Integrable (fun x ↦ (w (k + 1) : ℝ → ℝ) x * φ x s) := fun s ↦
      integrable_mul_compact_of_integrable (R := R') hw1_int
        (hcd.continuous.comp (continuous_id.prodMk continuous_const))
        (fun x hx ↦ hsupp x s (by linarith))
    have hpde2 : Integrable (fun x ↦ Ψ ((w (k + 1) : ℝ → ℝ) x) * dxxφ x (tk k)) :=
      integrable_ae_bdd_mul_compact
        (hΨc.comp_aestronglyMeasurable hw1_int.aestronglyMeasurable)
        ((hw_bdd (k + 1)).mono fun x hx ↦ hCΨ₀ _ hx)
        (hdd_cont.comp (continuous_id.prodMk continuous_const))
        (fun x hx ↦ hdd_supp x (tk k) hx)
    have hpde_rw : (∫ x : ℝ, (w (k + 1) : ℝ → ℝ) x * φ x (tk k)) -
        h * ∫ x : ℝ, Ψ ((w (k + 1) : ℝ → ℝ) x) * dxxφ x (tk k) =
        ∫ x : ℝ, (w k : ℝ → ℝ) x * φ x (tk k) := by
      rw [show (fun x : ℝ ↦ (w (k + 1) : ℝ → ℝ) x * φ x (tk k) -
            h * Ψ ((w (k + 1) : ℝ → ℝ) x) * deriv (deriv fun y ↦ φ y (tk k)) x) =
          fun x ↦ (w (k + 1) : ℝ → ℝ) x * φ x (tk k) -
            h * (Ψ ((w (k + 1) : ℝ → ℝ) x) * dxxφ x (tk k)) from funext fun _ ↦ by ring,
        integral_sub (hint_phi _) (hpde2.const_mul h), MeasureTheory.integral_const_mul] at hpde
      exact hpde
    have hdt_step := integral_mul_sub_of_dt hw1_int hcd htk_le hsupp
    have hsub_x : ∫ x : ℝ, (w (k + 1) : ℝ → ℝ) x * (φ x (tk (k + 1)) - φ x (tk k)) =
        (∫ x : ℝ, (w (k + 1) : ℝ → ℝ) x * φ x (tk (k + 1))) -
          ∫ x : ℝ, (w (k + 1) : ℝ → ℝ) x * φ x (tk k) := by
      rw [← integral_sub (hint_phi _) (hint_phi _)]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hconst_t : ∫ t in (tk k)..(tk (k + 1)), ∫ x : ℝ,
        Ψ ((w (k + 1) : ℝ → ℝ) x) * dxxφ x (tk k) =
        h * ∫ x : ℝ, Ψ ((w (k + 1) : ℝ → ℝ) x) * dxxφ x (tk k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show tk (k + 1) - tk k = h from by dsimp [tk]; push_cast; ring]
    dsimp only [G, dtφ]; linarith
  have hdisc_sum : (∑ k ∈ Finset.range N, G k) + ∫ x : ℝ, u₀ x * φ x 0 = 0 := by
    have hsum := Finset.sum_congr rfl fun k hk ↦ hdisc_step k (Finset.mem_range.1 hk)
    rw [Finset.sum_range_sub (fun k ↦ ∫ x : ℝ, (w k : ℝ → ℝ) x * φ x (tk k)) N] at hsum
    have htkN : tk N = T := by dsimp [tk, h]; exact mul_div_cancel₀ T hNpos.ne'
    have hT0 : ∫ x : ℝ, (w N : ℝ → ℝ) x * φ x (tk N) = 0 := by rw [htkN]; simp [hφT]
    have h0_eq :
        ∫ x : ℝ, (w 0 : ℝ → ℝ) x * φ x (tk 0) = ∫ x : ℝ, u₀ x * φ x 0 := by
      rw [show tk 0 = 0 by simp [tk]]
      exact MeasureTheory.integral_congr_ae (hf₀_ae.mono fun x hx ↦ by simp [w, hx])
    rw [hsum, hT0, h0_eq]; ring
  have hcont_split : ∫ t in (0 : ℝ)..T, F t =
      ∑ k ∈ Finset.range N, ∫ t in (tk k)..(tk (k + 1)), F t := by
    rw [← show tk 0 = 0 by simp [tk],
      ← show tk N = T by dsimp [tk, h]; exact mul_div_cancel₀ T hNpos.ne']
    refine (intervalIntegral.sum_integral_adjacent_intervals (a := tk) fun k hk ↦ ?_).symm
    refine (hF_cont.mono (Icc_subset_Icc (htk_mem k (Nat.le_of_lt hk)).1
      (htk_mem (k + 1) hk).2)).intervalIntegrable_of_Icc ?_
    dsimp [tk]; push_cast; linarith
  have hdiff_eq : (∫ t in (0 : ℝ)..T, F t) + ∫ x : ℝ, u₀ x * φ x 0 =
      ∑ k ∈ Finset.range N, ((∫ t in (tk k)..(tk (k + 1)), F t) - G k) := by
    rw [hcont_split, Finset.sum_sub_distrib]; linarith
  change |(∫ t in (0 : ℝ)..T, F t) + ∫ x : ℝ, u₀ x * φ x 0| ≤ ε
  rw [hdiff_eq]
  set stepErr : ℝ := Bdt * η + Bdd * (2 * R' * epsPsi + (2 * CΨ₀ + 2) / δΨ * η) +
    2 * R' * CΨ₀ * epsPhi
  have hstep_bd : ∀ k < N, |(∫ t in (tk k)..(tk (k + 1)), F t) - G k| ≤ h * stepErr :=
    fun k hk ↦ by
      have htk_le : tk k ≤ tk (k + 1) := by dsimp [tk]; push_cast; linarith
      have hw1_int : Integrable (fun x ↦ (w (k + 1) : ℝ → ℝ) x) :=
        memLp_one_iff_integrable.1 (Lp.memLp (w (k + 1)))
      have hI_cont : IntervalIntegrable F volume (tk k) (tk (k + 1)) :=
        (hF_cont.mono (Icc_subset_Icc (htk_mem k hk.le).1 (htk_mem (k + 1) hk).2))
          |>.intervalIntegrable_of_Icc htk_le
      have hI_w1 : IntervalIntegrable (fun t ↦ ∫ x : ℝ,
          (w (k + 1) : ℝ → ℝ) x * dtφ x t) volume (tk k) (tk (k + 1)) := by
        have hc := continuousOn_integral_mul_compact hR' (fun _ _ ↦ hw1_int.integrableOn)
          (fun _ _ ↦ by simpa using tendsto_const_nhds) hdt_cont hdt_supp (T := T)
        exact (hc.mono (Icc_subset_Icc (htk_mem k hk.le).1 (htk_mem (k + 1) hk).2))
          |>.intervalIntegrable_of_Icc htk_le
      have hI_w2 : IntervalIntegrable (fun _ : ℝ ↦ ∫ x : ℝ,
          Ψ ((w (k + 1) : ℝ → ℝ) x) * dxxφ x (tk k))
          volume (tk k) (tk (k + 1)) := intervalIntegrable_const
      dsimp only [G]
      rw [← intervalIntegral.integral_add hI_w1 hI_w2,
        ← intervalIntegral.integral_sub hI_cont (hI_w1.add hI_w2)]
      refine (intervalIntegral.abs_integral_le_integral_abs htk_le).trans ?_
      have hpt_bd : ∀ t ∈ Icc (tk k) (tk (k + 1)),
          |F t - ((∫ x : ℝ, (w (k + 1) : ℝ → ℝ) x * dtφ x t) +
            ∫ x : ℝ, Ψ ((w (k + 1) : ℝ → ℝ) x) * dxxφ x (tk k))| ≤
            stepErr := fun t ht ↦ by
        have htT : t ∈ Icc 0 T :=
          ⟨(htk_mem k hk.le).1.trans ht.1, ht.2.trans (htk_mem (k + 1) hk).2⟩
        have htkT : tk k ∈ Icc 0 T := htk_mem k hk.le
        have hint_dt : ∀ {v : ℝ → ℝ}, Integrable v →
            Integrable (fun x ↦ v x * dtφ x t) :=
          fun hv ↦ integrable_mul_compact_of_integrable (R := R') hv
            (hdt_cont.comp (continuous_id.prodMk continuous_const)) (fun x hx ↦ hdt_supp x t hx)
        have hint_dxx : ∀ {v : ℝ → ℝ}, Integrable v → (∀ᵐ x, |v x| ≤ M) → ∀ s,
            Integrable (fun x ↦ Ψ (v x) * dxxφ x s) := fun hv hvb s ↦
          integrable_ae_bdd_mul_compact (hΨc.comp_aestronglyMeasurable hv.aestronglyMeasurable)
            (hvb.mono fun x hx ↦ hCΨ₀ _ hx)
            (hdd_cont.comp (continuous_id.prodMk continuous_const)) (fun x hx ↦ hdd_supp x s hx)
        have h1a := hint_dt (hu_int t htT); have h2a := hint_dt hw1_int
        have h1b := hint_dxx (hu_int t htT) (hu_bdd t htT) t
        have h2b := hint_dxx hw1_int (hw_bdd (k + 1)) (tk k)
        have h3 := hint_dxx (hu_int t htT) (hu_bdd t htT) (tk k)
        set I₁ : ℝ := ∫ x : ℝ, (u x t - (w (k + 1) : ℝ → ℝ) x) * dtφ x t
        set I₂ : ℝ :=
          ∫ x : ℝ, (Ψ (u x t) - Ψ ((w (k + 1) : ℝ → ℝ) x)) * dxxφ x (tk k)
        set I₃ : ℝ := ∫ x : ℝ, Ψ (u x t) * (dxxφ x t - dxxφ x (tk k))
        have hsplit_eq : F t - ((∫ x : ℝ, (w (k + 1) : ℝ → ℝ) x * dtφ x t) +
              ∫ x : ℝ, Ψ ((w (k + 1) : ℝ → ℝ) x) * dxxφ x (tk k)) =
            I₁ + I₂ + I₃ := by
          dsimp only [F]
          have hs1 : (∫ x, u x t * dtφ x t) -
              (∫ x, (w (k + 1) : ℝ → ℝ) x * dtφ x t) = I₁ :=
            (integral_sub h1a h2a).symm.trans (MeasureTheory.integral_congr_ae
              (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring))
          have hs2 : (∫ x, Ψ (u x t) * dxxφ x (tk k)) -
              (∫ x, Ψ ((w (k + 1) : ℝ → ℝ) x) * dxxφ x (tk k)) = I₂ :=
            (integral_sub h3 h2b).symm.trans (MeasureTheory.integral_congr_ae
              (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring))
          have hs3 : (∫ x, Ψ (u x t) * dxxφ x t) -
              (∫ x, Ψ (u x t) * dxxφ x (tk k)) = I₃ :=
            (integral_sub h1b h3).symm.trans (MeasureTheory.integral_congr_ae
              (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring))
          linarith [integral_add h1a h1b]
        have h_unif_k : ∫ x : ℝ, |u x t - (w (k + 1) : ℝ → ℝ) x| < η := by
          have hlt := hN_unif N hN_ge k hk t (by simpa [tk, h] using ht)
          rw [L1.norm_eq_integral_norm] at hlt
          refine (MeasureTheory.integral_congr_ae ?_).trans_lt hlt
          filter_upwards [Lp.coeFn_sub (filtrationSemigroup1D Ψ t f₀)
            ((filtrationResolvent1D Ψ (T / N))^[k + 1] f₀)] with x hx
          dsimp only [u, w, h]; rw [hx, Pi.sub_apply, Real.norm_eq_abs]
        have hint_diff : Integrable (fun x ↦ (u x t - (w (k + 1) : ℝ → ℝ) x) * dtφ x t) :=
          (h1a.sub h2a).congr (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
        have hT1 : |I₁| ≤ Bdt * η := by
          have hnorm := MeasureTheory.norm_integral_le_integral_norm (μ := volume)
            (fun x ↦ (u x t - (w (k + 1) : ℝ → ℝ) x) * dtφ x t)
          rw [Real.norm_eq_abs] at hnorm
          have hmono := MeasureTheory.integral_mono hint_diff.abs
            (((hu_int t htT).sub hw1_int).abs.const_mul Bdt)
            fun x ↦ by
              rw [abs_mul, mul_comm Bdt]
              exact mul_le_mul_of_nonneg_left (hBdt x t htT) (abs_nonneg _)
          rw [MeasureTheory.integral_const_mul] at hmono
          exact hnorm.trans (hmono.trans (mul_le_mul_of_nonneg_left h_unif_k.le (by positivity)))
        have hint_psi : Integrable (fun x ↦
            (Ψ (u x t) - Ψ ((w (k + 1) : ℝ → ℝ) x)) * dxxφ x (tk k)) :=
          (h3.sub h2b).congr (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
        have hT2 : |I₂| ≤ Bdd * (2 * R' * epsPsi + (2 * CΨ₀ + 2) / δΨ * η) := by
          have hnorm := MeasureTheory.norm_integral_le_integral_norm (μ := volume)
            (fun x ↦ (Ψ (u x t) - Ψ ((w (k + 1) : ℝ → ℝ) x)) * dxxφ x (tk k))
          simp_rw [Real.norm_eq_abs] at hnorm
          let rhs : ℝ → ℝ := fun x ↦ Bdd * ((Icc (-R') R').indicator (fun _ ↦ epsPsi) x +
            ((2 * CΨ₀ + 2) / δΨ) * |u x t - (w (k + 1) : ℝ → ℝ) x|)
          have hI_ind : Integrable ((Icc (-R') R').indicator (fun _ : ℝ ↦ epsPsi)) :=
            (integrable_indicator_iff measurableSet_Icc).2
              (integrableOn_const (hs := measure_Icc_lt_top.ne))
          have hI_rhs : Integrable rhs :=
            (hI_ind.add (((hu_int t htT).sub hw1_int).abs.const_mul
              ((2 * CΨ₀ + 2) / δΨ))).const_mul Bdd
          have hae_le : (fun x ↦ |(Ψ (u x t) - Ψ ((w (k + 1) : ℝ → ℝ) x)) *
                dxxφ x (tk k)|) ≤ᵐ[volume] rhs := by
            filter_upwards [hu_bdd t htT, hw_bdd (k + 1)] with x hx1 hx2
            dsimp only [rhs]
            by_cases hxR : x ∈ Icc (-R') R'
            · rw [abs_mul, Set.indicator_of_mem hxR]
              have hpsi_le : |Ψ (u x t) - Ψ ((w (k + 1) : ℝ → ℝ) x)| ≤
                  epsPsi + ((2 * CΨ₀ + 2) / δΨ) * |u x t - (w (k + 1) : ℝ → ℝ) x| := by
                by_cases hlt : |u x t - (w (k + 1) : ℝ → ℝ) x| < δΨ
                · have huc := (hδΨ_uc (u x t) (abs_le.1 hx1) ((w (k + 1) : ℝ → ℝ) x)
                    (abs_le.1 hx2) (by simpa [Real.dist_eq] using hlt)).le
                  have hnn : 0 ≤
                      ((2 * CΨ₀ + 2) / δΨ) * |u x t - (w (k + 1) : ℝ → ℝ) x| := by
                    positivity
                  linarith [show |Ψ (u x t) - Ψ ((w (k + 1) : ℝ → ℝ) x)| ≤ epsPsi from by
                    simpa [Real.dist_eq] using huc]
                · push Not at hlt
                  have hbig : |Ψ (u x t) - Ψ ((w (k + 1) : ℝ → ℝ) x)| ≤ 2 * CΨ₀ + 2 :=
                    (abs_sub _ _).trans (by linarith [hCΨ₀ _ hx1, hCΨ₀ _ hx2])
                  have h2' : 2 * CΨ₀ + 2 ≤ ((2 * CΨ₀ + 2) / δΨ) *
                      |u x t - (w (k + 1) : ℝ → ℝ) x| := by
                    calc 2 * CΨ₀ + 2 = (2 * CΨ₀ + 2) * 1 := (mul_one _).symm
                      _ ≤ (2 * CΨ₀ + 2) * (|u x t - (w (k + 1) : ℝ → ℝ) x| / δΨ) :=
                          mul_le_mul_of_nonneg_left ((one_le_div hδΨ).2 hlt) (by positivity)
                      _ = ((2 * CΨ₀ + 2) / δΨ) *
                            |u x t - (w (k + 1) : ℝ → ℝ) x| := by ring
                  linarith [show 0 ≤ epsPsi by positivity]
              calc |Ψ (u x t) - Ψ ((w (k + 1) : ℝ → ℝ) x)| * |dxxφ x (tk k)|
                  ≤ (epsPsi + ((2 * CΨ₀ + 2) / δΨ) *
                      |u x t - (w (k + 1) : ℝ → ℝ) x|) * Bdd :=
                    mul_le_mul hpsi_le (hBdd x (tk k) htkT) (abs_nonneg _) (by positivity)
                _ = Bdd * (epsPsi + ((2 * CΨ₀ + 2) / δΨ) *
                      |u x t - (w (k + 1) : ℝ → ℝ) x|) := by ring
            · rw [Set.indicator_of_notMem hxR]
              rw [mem_Icc, not_and_or, not_le, not_le] at hxR
              have hRx : R' ≤ |x| := hxR.elim
                (fun h ↦ le_trans (by linarith) (neg_le_abs x))
                (fun h ↦ le_trans (by linarith) (le_abs_self x))
              rw [hdd_supp x (tk k) hRx, mul_zero, abs_zero, zero_add]; positivity
          have hint_le := integral_mono_ae hint_psi.abs hI_rhs hae_le
          have hrhs_eq : ∫ x : ℝ, rhs x = Bdd * (2 * R' * epsPsi +
              ((2 * CΨ₀ + 2) / δΨ) * ∫ x : ℝ, |u x t - (w (k + 1) : ℝ → ℝ) x|) := by
            have hI_abs : Integrable (fun x ↦
                ((2 * CΨ₀ + 2) / δΨ) * |u x t - (w (k + 1) : ℝ → ℝ) x|) :=
              ((hu_int t htT).sub hw1_int).abs.const_mul _
            dsimp only [rhs]
            rw [MeasureTheory.integral_const_mul, integral_add hI_ind hI_abs,
              MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              Real.volume_real_Icc_of_le (by linarith), MeasureTheory.integral_const_mul]
            congr 1; ring
          rw [hrhs_eq] at hint_le
          exact hnorm.trans (hint_le.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left h_unif_k.le (by positivity))) (by positivity)))
        have hint_phi : Integrable (fun x ↦ Ψ (u x t) * (dxxφ x t - dxxφ x (tk k))) :=
          (h1b.sub h3).congr (Eventually.of_forall fun x ↦ (mul_sub _ _ _).symm)
        have hT3 : |I₃| ≤ 2 * R' * CΨ₀ * epsPhi := by
          have hnorm := MeasureTheory.norm_integral_le_integral_norm (μ := volume)
            (fun x ↦ Ψ (u x t) * (dxxφ x t - dxxφ x (tk k)))
          rw [Real.norm_eq_abs] at hnorm
          let rhs : ℝ → ℝ := (Icc (-R') R').indicator (fun _ ↦ CΨ₀ * epsPhi)
          have hI_rhs : Integrable rhs := (integrable_indicator_iff measurableSet_Icc).2
            (integrableOn_const (hs := measure_Icc_lt_top.ne))
          have hae_le :
              (fun x ↦ |Ψ (u x t) * (dxxφ x t - dxxφ x (tk k))|) ≤ᵐ[volume] rhs := by
            filter_upwards [hu_bdd t htT] with x hx1
            dsimp only [rhs]
            by_cases hxR : x ∈ Icc (-R') R'
            · rw [abs_mul, Set.indicator_of_mem hxR]
              have h1 : |t - tk k| ≤ h := by
                rw [abs_le]; constructor <;> linarith [ht.1, ht.2, show tk (k + 1) - tk k = h from
                  by dsimp [tk]; push_cast; ring]
              have hdist : dist (x, t) (x, tk k) < δφ := by
                rw [Prod.dist_eq, max_eq_right (by simp), Real.dist_eq]
                exact h1.trans_lt hh_lt
              exact mul_le_mul (hCΨ₀ _ hx1) (by simpa [Real.dist_eq] using
                (hδφ_uc (x, t) ⟨hxR, htT⟩ (x, tk k) ⟨hxR, htkT⟩ hdist).le)
                (abs_nonneg _) hCΨ₀_nn
            · rw [Set.indicator_of_notMem hxR]
              rw [mem_Icc, not_and_or, not_le, not_le] at hxR
              have hRx : R' ≤ |x| := hxR.elim
                (fun h ↦ le_trans (by linarith) (neg_le_abs x))
                (fun h ↦ le_trans (by linarith) (le_abs_self x))
              rw [hdd_supp x t hRx, hdd_supp x (tk k) hRx, sub_self, mul_zero, abs_zero]
          refine hnorm.trans ((integral_mono_ae hint_phi.abs hI_rhs hae_le).trans_eq ?_)
          dsimp only [rhs]
          rw [MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by linarith)]
          ring
        rw [hsplit_eq]
        calc |I₁ + I₂ + I₃| ≤ |I₁ + I₂| + |I₃| := abs_add_le _ _
          _ ≤ (|I₁| + |I₂|) + |I₃| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ Bdt * η + Bdd * (2 * R' * epsPsi + (2 * CΨ₀ + 2) / δΨ * η) +
                2 * R' * CΨ₀ * epsPhi := by linarith
      have hint_step := intervalIntegral.integral_mono_on htk_le
        (hI_cont.sub (hI_w1.add hI_w2)).abs intervalIntegrable_const (fun t ht ↦ hpt_bd t ht)
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show tk (k + 1) - tk k = h from by dsimp [tk]; push_cast; ring] at hint_step
      exact hint_step
  have hsum_le : |∑ k ∈ Finset.range N, ((∫ t in (tk k)..(tk (k + 1)), F t) - G k)| ≤
      T * stepErr := by
    calc |∑ k ∈ Finset.range N, ((∫ t in (tk k)..(tk (k + 1)), F t) - G k)|
        ≤ ∑ k ∈ Finset.range N, |(∫ t in (tk k)..(tk (k + 1)), F t) - G k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range N, h * stepErr :=
          Finset.sum_le_sum fun k hk ↦ hstep_bd k (Finset.mem_range.1 hk)
      _ = T * stepErr := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
          congr 1; exact mul_div_cancel₀ T hNpos.ne'
  have hT_err : T * stepErr < ε := by
    have hmul_div_lt : ∀ {a b c : ℝ}, a < b → 0 < b → 0 < c → a * (c / b) < c :=
      fun {a b c} hab hb hc ↦ (mul_lt_mul_of_pos_right hab (div_pos hc hb)).trans_eq
        (mul_div_cancel₀ c hb.ne')
    have h1 : T * (Bdt * η) < ε / 6 := by
      have hle : T * (Bdt * η) ≤ (T * Bdt) * ((ε / 6) / (T * (Bdt + 1) + 1)) :=
        calc T * (Bdt * η) = (T * Bdt) * η := by ring
          _ ≤ (T * Bdt) * (ε / (6 * (T * (Bdt + 1) + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
          _ = (T * Bdt) * ((ε / 6) / (T * (Bdt + 1) + 1)) := by rw [div_div]
      exact hle.trans_lt (hmul_div_lt (by nlinarith [hT]) (by positivity) (by positivity))
    have h2 : T * (Bdd * (2 * R' * epsPsi)) < ε / 3 := by
      rw [show T * (Bdd * (2 * R' * epsPsi)) =
          (T * Bdd * (2 * R')) * ((ε / 3) / (T * (Bdd + 1) * (2 * R') + 1)) by
        dsimp only [epsPsi]; rw [div_div]; ring]
      exact hmul_div_lt (by nlinarith [hT, hR']) (by positivity) (by positivity)
    have h3 : T * (Bdd * ((2 * CΨ₀ + 2) / δΨ * η)) < ε / 6 := by
      have hle : T * (Bdd * ((2 * CΨ₀ + 2) / δΨ * η)) ≤
          (T * Bdd * (2 * CΨ₀ + 2)) * ((ε / 6) / (T * (Bdd + 1) * (2 * CΨ₀ + 2) + 1)) :=
        calc T * (Bdd * ((2 * CΨ₀ + 2) / δΨ * η))
            = (T * Bdd * (2 * CΨ₀ + 2) / δΨ) * η := by ring
          _ ≤ (T * Bdd * (2 * CΨ₀ + 2) / δΨ) *
              (ε * δΨ / (6 * (T * (Bdd + 1) * (2 * CΨ₀ + 2) + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = (T * Bdd * (2 * CΨ₀ + 2)) *
              ((ε / 6) / (T * (Bdd + 1) * (2 * CΨ₀ + 2) + 1)) := by
              field_simp [hδΨ.ne']
      exact hle.trans_lt (hmul_div_lt (by nlinarith [hT]) (by positivity) (by positivity))
    have h4 : T * (2 * R' * CΨ₀ * epsPhi) < ε / 3 := by
      rw [show T * (2 * R' * CΨ₀ * epsPhi) =
          (T * CΨ₀ * (2 * R')) * ((ε / 3) / (T * (CΨ₀ + 1) * (2 * R') + 1)) by
        dsimp only [epsPhi]; rw [div_div]; ring]
      exact hmul_div_lt (by nlinarith [hT, hR']) (by positivity) (by positivity)
    linarith [show T * stepErr = T * (Bdt * η) + T * (Bdd * (2 * R' * epsPsi)) +
      T * (Bdd * ((2 * CΨ₀ + 2) / δΨ * η)) + T * (2 * R' * CΨ₀ * epsPhi) by
      dsimp only [stepErr]; ring]
  exact hsum_le.trans hT_err.le

end Semigroup

/-! ### 2. Bénilan–Crandall Stability (`t.bc2`) -/

section BenilanCrandall

/-- Any bounded distributional solution of `u_t - (Ψ(u))_{xx} = 0` on `[0, T]` equals the
Crandall–Liggett semigroup solution `filtrationSemigroup1D` almost everywhere at every
`t ∈ [0, T]`. -/
theorem isDistributionalFiltrationSol1D_eq_filtrationSemigroup1D {Ψ : ℝ → ℝ}
    (hΨc : Continuous Ψ) (hΨm : Monotone Ψ) {T : ℝ} (hT : 0 < T)
    {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀) {u : ℝ → ℝ → ℝ}
    (hsol : IsDistributionalFiltrationSol1D Ψ u₀ u T) :
    let f₀ : Lp ℝ 1 (volume : Measure ℝ) := (memLp_one_iff_integrable.2 hu₀).toLp u₀
    ∀ t ∈ Icc 0 T, ∀ᵐ x, u x t = (filtrationSemigroup1D Ψ t f₀ : ℝ → ℝ) x := by
  intro f₀
  have hinit : ∀ᵐ x, u x 0 = u₀ x := hsol.ae_eq_init hΨc hu₀ hT
  obtain ⟨M, hM⟩ := hsol.2.2.1
  have hu₀_bdd : ∃ M₀ : ℝ, ∀ᵐ x, |u₀ x| ≤ M₀ := ⟨M, by
    filter_upwards [hinit, hM 0 ⟨le_rfl, hT.le⟩] with x hx1 hx2
    rw [← hx1]; exact hx2⟩
  have hsemi := filtrationSemigroup1D_isDistributionalFiltrationSol1D hΨc hΨm hT hu₀ hu₀_bdd
  exact filtration_distributional_uniqueness_1D hΨc hΨm hT hsol hsemi

/-- **Bénilan–Crandall Stability (`t.bc2`)**: if `Ψs n, Ψ_inf : ℝ → ℝ` are continuous and
nondecreasing with `Ψs n r → Ψ_inf r` pointwise, `u₀s n → u₀_inf` in `L¹(ℝ)`, and
`us n`, `u_inf` are distributional solutions on `[0, T]` (`T > 0`) for `(Ψs n, u₀s n)` and
`(Ψ_inf, u₀_inf)` respectively, then `us n` converges to `u_inf` uniformly on `[0, T]` in
`L¹(ℝ)`. -/
theorem filtration_benilan_crandall_1D {Ψs : ℕ → ℝ → ℝ} {Ψ_inf : ℝ → ℝ}
    (hΨs_c : ∀ n, Continuous (Ψs n)) (hΨs_m : ∀ n, Monotone (Ψs n))
    (hΨc : Continuous Ψ_inf) (hΨm : Monotone Ψ_inf)
    (hΨ_tend : ∀ r, Tendsto (fun n ↦ Ψs n r) atTop (𝓝 (Ψ_inf r)))
    {u₀s : ℕ → ℝ → ℝ} {u₀_inf : ℝ → ℝ}
    (hu₀s_int : ∀ n, Integrable (u₀s n)) (hu₀_inf_int : Integrable u₀_inf)
    (hu₀_tend : Tendsto (fun n ↦ ∫ x : ℝ, |u₀s n x - u₀_inf x|) atTop (𝓝 0))
    {us : ℕ → ℝ → ℝ → ℝ} {u_inf : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hsols : ∀ n, IsDistributionalFiltrationSol1D (Ψs n) (u₀s n) (us n) T)
    (hsol_inf : IsDistributionalFiltrationSol1D Ψ_inf u₀_inf u_inf T) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∫ x : ℝ, |us n x t - u_inf x t| < ε := by
  let f₀s : ℕ → Lp ℝ 1 (volume : Measure ℝ) :=
    fun n ↦ (memLp_one_iff_integrable.2 (hu₀s_int n)).toLp (u₀s n)
  let f₀_inf : Lp ℝ 1 (volume : Measure ℝ) :=
    (memLp_one_iff_integrable.2 hu₀_inf_int).toLp u₀_inf
  have hf₀_tend : Tendsto f₀s atTop (𝓝 f₀_inf) := by
    rw [tendsto_Lp_one_iff_integral_abs]
    refine hu₀_tend.congr fun n ↦ MeasureTheory.integral_congr_ae ?_
    filter_upwards [(memLp_one_iff_integrable.2 (hu₀s_int n)).coeFn_toLp,
      (memLp_one_iff_integrable.2 hu₀_inf_int).coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have hunif : TendstoUniformlyOn (fun n t ↦ filtrationSemigroup1D (Ψs n) t (f₀s n))
      (fun t ↦ filtrationSemigroup1D Ψ_inf t f₀_inf) atTop (Icc 0 T) := by
    simp_rw [filtrationSemigroup1D_def]
    exact tendstoUniformlyOn_crandallLiggettSemigroup_of_tendsto_resolvent
      (fun n ↦ isAccretiveResolvent_filtrationResolvent1D (hΨs_c n) (hΨs_m n))
      (isAccretiveResolvent_filtrationResolvent1D hΨc hΨm)
      (fun n ↦ closure_accretiveDomain_filtrationResolvent1D (hΨs_c n) (hΨs_m n) ▸ mem_univ _)
      (closure_accretiveDomain_filtrationResolvent1D hΨc hΨm ▸ mem_univ _)
      hf₀_tend
      (fun lam hlam z ↦ tendsto_filtrationResolvent1D hΨs_c hΨs_m hΨc hΨm hΨ_tend
        (fun _ ↦ hlam) hlam tendsto_const_nhds tendsto_const_nhds)
      hT.le
  have huniq_n := fun n ↦ isDistributionalFiltrationSol1D_eq_filtrationSemigroup1D
    (hΨs_c n) (hΨs_m n) hT (hu₀s_int n) (hsols n)
  have huniq_inf :=
    isDistributionalFiltrationSol1D_eq_filtrationSemigroup1D hΨc hΨm hT hu₀_inf_int hsol_inf
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif ε hε] with n hn t ht
  have hdist := hn t ht
  rw [dist_comm, dist_eq_norm, L1.norm_eq_integral_norm] at hdist
  have heq : ∫ x : ℝ, |us n x t - u_inf x t| =
      ∫ a : ℝ, ‖((filtrationSemigroup1D (Ψs n) t (f₀s n) -
        filtrationSemigroup1D Ψ_inf t f₀_inf :
          Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) a‖ :=
    MeasureTheory.integral_congr_ae (((huniq_n n t ht).and (huniq_inf t ht)).and
      (Lp.coeFn_sub (filtrationSemigroup1D (Ψs n) t (f₀s n))
        (filtrationSemigroup1D Ψ_inf t f₀_inf)) |>.mono fun x ⟨⟨h1, h2⟩, hsub⟩ ↦ by
      dsimp only; rw [hsub, Pi.sub_apply, Real.norm_eq_abs, h1, h2])
  linarith

/-- **Bénilan–Crandall Stability (`t.bc2`, supremum form)**: under the hypotheses of
`filtration_benilan_crandall_1D`,
`sSup ((fun t ↦ ∫ x, |us n x t - u_inf x t|) '' Icc 0 T) → 0` as `n → ∞`. -/
theorem tendsto_sSup_filtration_benilan_crandall_1D {Ψs : ℕ → ℝ → ℝ}
    {Ψ_inf : ℝ → ℝ} (hΨs_c : ∀ n, Continuous (Ψs n)) (hΨs_m : ∀ n, Monotone (Ψs n))
    (hΨc : Continuous Ψ_inf) (hΨm : Monotone Ψ_inf)
    (hΨ_tend : ∀ r, Tendsto (fun n ↦ Ψs n r) atTop (𝓝 (Ψ_inf r)))
    {u₀s : ℕ → ℝ → ℝ} {u₀_inf : ℝ → ℝ}
    (hu₀s_int : ∀ n, Integrable (u₀s n)) (hu₀_inf_int : Integrable u₀_inf)
    (hu₀_tend : Tendsto (fun n ↦ ∫ x : ℝ, |u₀s n x - u₀_inf x|) atTop (𝓝 0))
    {us : ℕ → ℝ → ℝ → ℝ} {u_inf : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hsols : ∀ n, IsDistributionalFiltrationSol1D (Ψs n) (u₀s n) (us n) T)
    (hsol_inf : IsDistributionalFiltrationSol1D Ψ_inf u₀_inf u_inf T) :
    Tendsto (fun n ↦ sSup ((fun t ↦ ∫ x : ℝ, |us n x t - u_inf x t|) '' Icc 0 T))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (filtration_benilan_crandall_1D hΨs_c hΨs_m hΨc hΨm
    hΨ_tend hu₀s_int hu₀_inf_int hu₀_tend hT hsols hsol_inf (ε / 2) (by positivity))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnonneg : 0 ≤ sSup ((fun t ↦ ∫ x : ℝ, |us n x t - u_inf x t|) '' Icc 0 T) :=
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact integral_nonneg fun _ ↦ abs_nonneg _)
  have hle : sSup ((fun t ↦ ∫ x : ℝ, |us n x t - u_inf x t|) '' Icc 0 T) ≤ ε / 2 :=
    csSup_le ⟨_, Set.mem_image_of_mem _ ⟨le_rfl, hT.le⟩⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact (hN n hn t ht).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]; linarith

end BenilanCrandall

/-! ### 3. Distributional Existence and Uniqueness for the 1D ZKB Profile (`l.barenblatt`) -/

section ZkbUniqueness

private lemma continuous_zkbPsi {m : ℝ} (hm : 0 < m) :
    Continuous (fun r : ℝ ↦ (1 / 2 : ℝ) * |r| ^ m * r) :=
  (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hm.le)).mul continuous_id

private lemma monotone_zkbPsi {m : ℝ} (hm : 0 < m) :
    Monotone (fun r : ℝ ↦ (1 / 2 : ℝ) * |r| ^ m * r) := by
  have hnonneg_mono : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b →
      (1 / 2 : ℝ) * |a| ^ m * a ≤ (1 / 2 : ℝ) * |b| ^ m * b := fun a b ha hab ↦ by
    rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hm.le) (by positivity))
      hab ha (mul_nonneg (by positivity) (Real.rpow_nonneg (ha.trans hab) m))
  intro a b hab
  rcases le_total 0 a with ha | ha
  · exact hnonneg_mono ha hab
  · rcases le_total 0 b with hb | hb
    · have h1 : (1 / 2 : ℝ) * |a| ^ m * a ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)) ha
      have h2 : 0 ≤ (1 / 2 : ℝ) * |b| ^ m * b :=
        mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)) hb
      exact h1.trans h2
    · have hle := hnonneg_mono (neg_nonneg.2 hb) (neg_le_neg hab)
      simp only [abs_neg, mul_neg] at hle
      linarith

private lemma zkbPsi_eq_rpow_of_nonneg {m r : ℝ} (hm : 0 < m) (hr : 0 ≤ r) :
    (1 / 2 : ℝ) * |r| ^ m * r = (1 / 2 : ℝ) * r ^ (m + 1) := by
  rw [abs_of_nonneg hr, mul_assoc, ← Real.rpow_add_one' hr (by linarith : m + 1 ≠ 0)]

/-- **ZKB Distributional Existence (`l.barenblatt`)**: for `m > 0`, `θ > 0`, `ε > 0`, and `T > 0`,
the time-shifted ZKB profile `(x, t) ↦ zkbProfile m θ x (t + ε)` satisfies
`IsDistributionalFiltrationSol1D (fun r ↦ (1 / 2) * |r| ^ m * r) (zkbProfile m θ · ε) _ T`. -/
theorem zkbProfile_isDistributionalFiltrationSol1D {m θ ε T : ℝ} (hm : 0 < m) (hθ : 0 < θ)
    (hε : 0 < ε) (hT : 0 < T) :
    IsDistributionalFiltrationSol1D (fun r : ℝ ↦ (1 / 2) * |r| ^ m * r)
      (fun x ↦ zkbProfile m θ x ε) (fun x t ↦ zkbProfile m θ x (t + ε)) T := by
  refine ⟨fun t ht ↦ integrable_zkbProfile hm hθ (by linarith [ht.1]),
    fun t₀ ht₀ ↦ (tendsto_integral_abs_sub_zkbProfile hm hθ hε ht₀.1).mono_left
      (nhdsWithin_mono t₀ (show Icc 0 T ⊆ Ici 0 from fun _ ht ↦ ht.1)), ?_, ?_⟩
  · obtain ⟨C, _, hC⟩ := zkbProfile_bounded_Ici (m := m) (θ := θ) (ε := ε) hm hε
    exact ⟨C, fun t ht ↦ Eventually.of_forall fun x ↦
      hC x (t + ε) (by change ε ≤ t + ε; linarith [ht.1])⟩
  · intro φ ⟨hcd, _, ⟨δ, hδ, htm⟩⟩
    have hpde := zkbProfile_distributional_pde hm hθ hε hT (hcd.of_le (by simp))
      (fun x ↦ htm x T (by linarith))
    have heq : (∫ t in (0 : ℝ)..T, ∫ x : ℝ,
          (zkbProfile m θ x (t + ε) * deriv (fun s ↦ φ x s) t +
            (1 / 2) * |zkbProfile m θ x (t + ε)| ^ m * zkbProfile m θ x (t + ε) *
              deriv (deriv (fun y ↦ φ y t)) x)) =
        ∫ t in (0 : ℝ)..T, ∫ x : ℝ,
          (zkbProfile m θ x (t + ε) * deriv (fun s ↦ φ x s) t +
            (1 / 2) * (zkbProfile m θ x (t + ε)) ^ (m + 1) *
              deriv (deriv (fun y ↦ φ y t)) x) := by
      refine intervalIntegral.integral_congr fun t _ ↦ MeasureTheory.integral_congr_ae
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [zkbPsi_eq_rpow_of_nonneg hm (zkbProfile_nonneg m θ x (t + ε))]
    rw [heq]
    exact hpde

/-- **ZKB Distributional Uniqueness (`l.barenblatt`)**: for `m > 0`, `θ > 0`, `ε > 0`, `T > 0`,
any distributional solution `u` of `u_t - (1/2) (|u|^m u)_{xx} = 0` on `ℝ × (0, T]` with initial
datum `zkbProfile m θ · ε` equals `zkbProfile m θ · (t + ε)` almost everywhere at every
`t ∈ [0, T]`. -/
theorem zkbProfile_distributional_uniqueness {m θ ε T : ℝ} (hm : 0 < m) (hθ : 0 < θ)
    (hε : 0 < ε) (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hsol : IsDistributionalFiltrationSol1D (fun r : ℝ ↦ (1 / 2) * |r| ^ m * r)
      (fun x ↦ zkbProfile m θ x ε) u T) :
    ∀ t ∈ Icc 0 T, ∀ᵐ x, u x t = zkbProfile m θ x (t + ε) :=
  filtration_distributional_uniqueness_1D (continuous_zkbPsi hm) (monotone_zkbPsi hm) hT hsol
    (zkbProfile_isDistributionalFiltrationSol1D hm hθ hε hT)

end ZkbUniqueness

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness for `filtrationSemigroup1D`: for `Ψ = 0`, `filtrationSemigroup1D 0 t f₀`
equals `f₀` for all `t : ℝ`. -/
theorem filtrationSemigroup1D_zero_nonlinearity (t : ℝ) (f₀ : Lp ℝ 1 (volume : Measure ℝ)) :
    filtrationSemigroup1D (fun _ ↦ 0) t f₀ = f₀ := by
  rw [show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl]
  by_cases ht : t ≤ 0
  · exact filtrationSemigroup1D_of_nonpos _ ht f₀
  · push Not at ht
    have hcl := closure_accretiveDomain_filtrationResolvent1D continuous_zero monotone_const
    have hlim := (isAccretiveResolvent_filtrationResolvent1D continuous_zero
      monotone_const).tendsto_iter_resolvent_div (hcl ▸ mem_univ f₀) ht
    have hiter_gen : ∀ (m : ℕ) {lam : ℝ}, 0 < lam →
        (filtrationResolvent1D 0 lam)^[m] f₀ = f₀ := fun m lam hlam ↦ by
      induction m with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, filtrationResolvent1D_zero_nonlinearity hlam f₀]
    rw [filtrationSemigroup1D_def]
    refine tendsto_nhds_unique hlim ((tendsto_const_nhds (x := f₀)).congr' ?_)
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact (hiter_gen n (div_pos ht (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)))).symm

private lemma integrable_smoothCutoff_pos {R : ℝ} (hR : 0 < R) : Integrable (smoothCutoff R) :=
  (contDiff_smoothCutoff R).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2 * R)) (b := 2 * R))
      fun x hx ↦ by_contra fun hnot ↦ hx (smoothCutoff_eq_zero_of_two_mul_le hR <| by
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2 <;> linarith [neg_le_abs x, le_abs_self x]))

private lemma integral_eq_intervalIntegral_of_supp {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ x, R ≤ |x| → f x = 0) : ∫ x : ℝ, f x = ∫ x in (-R)..R, f x := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Icc]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Icc (-R) R
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    exact hsupp x (by rcases hx with h1 | h2 <;> linarith [neg_le_abs x, le_abs_self x])

private lemma isDistributionalFiltrationSol1D_stationary_zero {v : ℝ → ℝ} (hv : Integrable v)
    (hbdd : ∃ M : ℝ, ∀ᵐ x, |v x| ≤ M) :
    IsDistributionalFiltrationSol1D (fun _ ↦ 0) v (fun x _ ↦ v x) 1 := by
  rcases hbdd with ⟨M, hM⟩
  refine ⟨fun _ _ ↦ hv, fun _ _ ↦ by simpa using tendsto_const_nhds, ⟨M, fun _ _ ↦ hM⟩,
    fun φ ⟨hcd, ⟨_, _, hsupp⟩, ⟨_, _, htm⟩⟩ ↦ ?_⟩
  have hdt := integral_mul_sub_of_dt hv hcd zero_le_one hsupp
  have hpt : (fun x ↦ v x * (φ x 1 - φ x 0)) = fun x ↦ -(v x * φ x 0) := by
    ext x; simp [htm x 1 (by linarith)]
  simp only [zero_mul, add_zero] at hdt ⊢
  rw [hdt, hpt, MeasureTheory.integral_neg, neg_add_cancel]

/-- Positive witness for `filtration_benilan_crandall_1D`: for `Ψs n = Ψ_inf = 0` and
`u₀s n = ((n + 1 : ℝ)⁻¹ + 1) * smoothCutoff 1`, the stationary solutions converge uniformly
in `C([0, 1]; L¹(ℝ))`. -/
theorem filtration_benilan_crandall_1D_stationary_witness :
    let u₀s : ℕ → ℝ → ℝ := fun n x ↦ ((n + 1 : ℝ)⁻¹ + 1) * smoothCutoff 1 x
    let u₀_inf : ℝ → ℝ := smoothCutoff 1
    Tendsto (fun n ↦ sSup ((fun _ ↦ ∫ x : ℝ, |u₀s n x - u₀_inf x|) '' Icc (0 : ℝ) 1))
      atTop (𝓝 0) := by
  intro u₀s u₀_inf
  have hsc_int : Integrable (smoothCutoff 1) := integrable_smoothCutoff_pos one_pos
  have hsc_bdd : ∀ᵐ x, |smoothCutoff 1 x| ≤ 1 := Eventually.of_forall fun x ↦ by
    rw [abs_of_nonneg (smoothCutoff_nonneg 1 x)]; exact smoothCutoff_le_one 1 x
  have hu₀s_int : ∀ n, Integrable (u₀s n) := fun n ↦ hsc_int.const_mul _
  have hu₀_tend : Tendsto (fun n ↦ ∫ x : ℝ, |u₀s n x - u₀_inf x|) atTop (𝓝 0) := by
    have heq : ∀ n : ℕ, ∫ x : ℝ, |u₀s n x - u₀_inf x| =
        ((n : ℝ) + 1)⁻¹ * ∫ x : ℝ, |smoothCutoff 1 x| := fun n ↦ by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [u₀s, u₀_inf]
      rw [show (((n : ℝ) + 1)⁻¹ + 1) * smoothCutoff 1 x - smoothCutoff 1 x =
          ((n : ℝ) + 1)⁻¹ * smoothCutoff 1 x by ring, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹)]
    simpa [heq] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const
      (∫ x : ℝ, |smoothCutoff 1 x|)
  exact tendsto_sSup_filtration_benilan_crandall_1D (fun _ ↦ continuous_zero)
    (fun _ ↦ monotone_const) continuous_zero monotone_const (fun _ ↦ tendsto_const_nhds)
    hu₀s_int hsc_int hu₀_tend zero_lt_one
    (fun n ↦ isDistributionalFiltrationSol1D_stationary_zero (hu₀s_int n)
      ⟨((n : ℝ) + 1)⁻¹ + 1, hsc_bdd.mono fun x hx ↦ by
        dsimp only [u₀s]
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ + 1)]
        exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (mul_one _)⟩)
    (isDistributionalFiltrationSol1D_stationary_zero hsc_int ⟨1, hsc_bdd⟩)

/-- Negative witness showing the `L¹(ℝ)` initial-data convergence hypothesis in
`filtration_benilan_crandall_1D` is sharp: if `u₀s n = smoothCutoff 1` and `u₀_inf = 0` with
`Ψs n = Ψ_inf = 0`, then `∫ x, |us n x t - u_inf x t|` remains bounded below by `1` for all `n`
and `t ∈ [0, 1]`. -/
theorem not_filtration_benilan_crandall_1D_without_init_conv :
    let u₀s : ℕ → ℝ → ℝ := fun _ ↦ smoothCutoff 1
    let u₀_inf : ℝ → ℝ := 0
    (∀ n, IsDistributionalFiltrationSol1D (fun _ ↦ 0) (u₀s n) (fun x _ ↦ u₀s n x) 1) ∧
    IsDistributionalFiltrationSol1D (fun _ ↦ 0) u₀_inf (fun _ _ ↦ 0) 1 ∧
    ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ ∫ x : ℝ, |u₀s n x - 0| := by
  intro u₀s u₀_inf
  have hsc_int : Integrable (smoothCutoff 1) := integrable_smoothCutoff_pos one_pos
  refine ⟨fun n ↦ isDistributionalFiltrationSol1D_stationary_zero hsc_int
      ⟨1, Eventually.of_forall fun x ↦ by
        rw [abs_of_nonneg (smoothCutoff_nonneg 1 x)]; exact smoothCutoff_le_one 1 x⟩,
    isDistributionalFiltrationSol1D_stationary_zero (MeasureTheory.integrable_zero _ _ _)
      ⟨0, Eventually.of_forall fun _ ↦ by simp [u₀_inf]⟩,
    fun n _ _ ↦ ?_⟩
  have hind : Set.indicator (Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ)) ≤
      fun x ↦ |smoothCutoff 1 x - 0| := fun x ↦ by
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · dsimp only
      rw [Set.indicator_of_mem hx, sub_zero,
        smoothCutoff_eq_one_of_abs_le one_pos (abs_le.2 hx), abs_one]
    · rw [Set.indicator_of_notMem hx]; exact abs_nonneg _
  have hle := integral_mono (f := (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)))
    ((integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (hs := measure_Icc_lt_top.ne)))
    hsc_int.abs (fun x ↦ by simpa using hind x)
  rw [MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (by norm_num)] at hle
  dsimp only [u₀s]; norm_num at hle ⊢; linarith

private lemma not_heat_conv_of_cutoff {u₀ : ℝ → ℝ} (hχ_cd : ContDiff ℝ ∞ u₀)
    (hχ_int : Integrable u₀) (hχ_supp : ∀ x, (2 : ℝ) ≤ |x| → u₀ x = 0)
    (hu₀_bd : ∀ x, |u₀ x| ≤ 1) (hu₀_0 : u₀ 0 = 1) (hu₀_2 : u₀ 2 = 0)
    (us : ℕ → ℝ → ℝ → ℝ)
    (hus : ∀ n, IsDistributionalFiltrationSol1D id u₀ (us n) 1)
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ t ∈ Icc (0 : ℝ) 1, ∫ x : ℝ, |us n x t - u₀ x| < ε) : False := by
  have hdχ_cd : ContDiff ℝ ∞ (deriv u₀) := contDiff_deriv_of_contDiff_infty hχ_cd
  have hddχ_cd : ContDiff ℝ ∞ (deriv (deriv u₀)) := contDiff_deriv_of_contDiff_infty hdχ_cd
  have hdχ_supp : ∀ x, (3 : ℝ) ≤ |x| → deriv u₀ x = 0 := fun x hx ↦
    deriv_eq_zero_of_abs_ge (R := 2) hχ_supp (by linarith)
  have hddχ_supp : ∀ x, (4 : ℝ) ≤ |x| → deriv (deriv u₀) x = 0 := fun x hx ↦
    deriv_eq_zero_of_abs_ge (R := 3) hdχ_supp (by linarith)
  let g : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 - 4 * t)
  have hg_cd : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hdg_cd : ContDiff ℝ ∞ (deriv g) := contDiff_deriv_of_contDiff_infty hg_cd
  have hg_0 : g 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hg_1 : g 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hφ : IsSmoothCompactInitTest1D (fun x t ↦ u₀ x * g t) 1 :=
    isSmoothCompactInitTest1D_mul (R := 2) (δ := 1 / 4) hχ_cd hg_cd (by norm_num) (by norm_num)
      hχ_supp fun t ht ↦ Real.smoothTransition.zero_of_nonpos (by linarith)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := -3) (b := 3) (u := u₀) (u' := deriv u₀) (v := deriv u₀) (v' := deriv (deriv u₀))
    (fun x _ ↦ (hχ_cd.differentiable (by simp) x).hasDerivAt)
    (fun x _ ↦ (hdχ_cd.differentiable (by simp) x).hasDerivAt)
    (hdχ_cd.continuous.intervalIntegrable _ _) (hddχ_cd.continuous.intervalIntegrable _ _)
  rw [hχ_supp 3 (by norm_num), hχ_supp (-3) (by norm_num), zero_mul, zero_mul, sub_self] at hibp
  have hd_pos : 0 < ∫ x : ℝ, (deriv u₀ x) ^ 2 := by
    obtain ⟨c, hc, hderiv_c⟩ := exists_hasDerivAt_eq_slope u₀ (deriv u₀)
      (by norm_num : (0 : ℝ) < 2) hχ_cd.continuous.continuousOn
      fun x _ ↦ (hχ_cd.differentiable (by simp) x).hasDerivAt
    have hc_val : deriv u₀ c ≠ 0 := by rw [hderiv_c, hu₀_2, hu₀_0]; norm_num
    exact (intervalIntegral.integral_pos (by norm_num : (-3 : ℝ) < 3)
      (hdχ_cd.continuous.pow 2).continuousOn (fun _ _ ↦ sq_nonneg _)
      ⟨c, ⟨by linarith [hc.1], by linarith [hc.2]⟩, sq_pos_iff.2 hc_val⟩).trans_eq
      (integral_eq_intervalIntegral_of_supp (R := 3) (by norm_num) fun x hx ↦ by
        dsimp only [Pi.pow_apply]; rw [hdχ_supp x hx, zero_pow two_ne_zero]).symm
  have hibp_full :
      ∫ x : ℝ, u₀ x * deriv (deriv u₀) x = -(∫ x : ℝ, (deriv u₀ x) ^ 2) := by
    rw [integral_eq_intervalIntegral_of_supp (R := 3) (by norm_num)
        (fun x hx ↦ by rw [hχ_supp x (by linarith), zero_mul]),
      integral_eq_intervalIntegral_of_supp (R := 3) (by norm_num)
        (fun x hx ↦ by rw [hdχ_supp x hx, zero_pow two_ne_zero])]
    rw [show (fun x ↦ deriv u₀ x * deriv u₀ x) = fun x ↦ (deriv u₀ x) ^ 2 from
      funext fun x ↦ (sq (deriv u₀ x)).symm] at hibp
    linarith
  have hg_int_pos : 0 < ∫ t in (0 : ℝ)..1, g t :=
    intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) hg_cd.continuous.continuousOn
      (fun _ _ ↦ Real.smoothTransition.nonneg _)
      ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hg_0]; norm_num⟩
  have hdt_eq : ∀ x t, deriv (fun s ↦ u₀ x * g s) t = u₀ x * deriv g t := fun x t ↦
    ((hg_cd.differentiable (by simp) t).hasDerivAt.const_mul (u₀ x)).deriv
  have hdd_eq : ∀ x t, deriv (deriv (fun y ↦ u₀ y * g t)) x = deriv (deriv u₀) x * g t :=
    fun x t ↦ by
      rw [show deriv (fun y ↦ u₀ y * g t) = fun y ↦ deriv u₀ y * g t from
        funext fun y ↦ ((hχ_cd.differentiable (by simp) y).hasDerivAt.mul_const (g t)).deriv]
      exact ((hdχ_cd.differentiable (by simp) x).hasDerivAt.mul_const (g t)).deriv
  let P : ℝ → ℝ → ℝ := fun x t ↦ u₀ x * deriv g t + deriv (deriv u₀) x * g t
  have hF0_P : ∀ t, ∫ x : ℝ, u₀ x * P x t = deriv g t * (∫ x : ℝ, u₀ x ^ 2) +
      g t * (∫ x : ℝ, u₀ x * deriv (deriv u₀) x) := fun t ↦ by
    have hia : Integrable (fun x ↦ u₀ x ^ 2) := (integrable_mul_compact_of_integrable (R := 2)
      hχ_int hχ_cd.continuous hχ_supp).congr (Eventually.of_forall fun x ↦ by ring)
    have hib : Integrable (fun x ↦ u₀ x * deriv (deriv u₀) x) :=
      integrable_mul_compact_of_integrable (R := 4) hχ_int hddχ_cd.continuous hddχ_supp
    rw [show (fun x ↦ u₀ x * P x t) = fun x ↦ deriv g t * u₀ x ^ 2 +
        g t * (u₀ x * deriv (deriv u₀) x) from funext fun x ↦ by dsimp only [P]; ring,
      integral_add (hia.const_mul _) (hib.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hstat_neg : (∫ t in (0 : ℝ)..1, ∫ x : ℝ, u₀ x * P x t) +
      ∫ x : ℝ, u₀ x * (u₀ x * g 0) < 0 := by
    simp_rw [hF0_P]
    have hftc : ∫ t in (0 : ℝ)..1, deriv g t = -1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hg_cd.differentiable (by simp) t).hasDerivAt)
        (hdg_cd.continuous.intervalIntegrable _ _), hg_1, hg_0]; norm_num
    rw [intervalIntegral.integral_add ((hdg_cd.continuous.mul_const _).intervalIntegrable _ _)
        ((hg_cd.continuous.mul_const _).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hftc,
      show ∫ x : ℝ, u₀ x * (u₀ x * g 0) = ∫ x : ℝ, u₀ x ^ 2 from
        MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by rw [hg_0]; ring),
      hibp_full]
    nlinarith
  set Δ : ℝ :=
    -(∫ t in (0 : ℝ)..1, ∫ x : ℝ, u₀ x * P x t) - ∫ x : ℝ, u₀ x * (u₀ x * g 0)
  have hΔ : 0 < Δ := by dsimp only [Δ]; linarith
  obtain ⟨Bdg₀, hBdg₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hdg_cd.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨Bdd₀, hBdd₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hddχ_cd.continuous.continuousOn (s := Icc (-4 : ℝ) 4))
  set Bg : ℝ := max Bdg₀ 0; set Bdd : ℝ := max Bdd₀ 0
  have hBg : ∀ t ∈ Icc (0 : ℝ) 1, |deriv g t| ≤ Bg := fun t ht ↦
    (Real.norm_eq_abs _ ▸ hBdg₀ t ht).trans (le_max_left _ _)
  have hBdd : ∀ x, |deriv (deriv u₀) x| ≤ Bdd := fun x ↦ by
    by_cases hx : |x| ≤ 4
    · exact (Real.norm_eq_abs _ ▸ hBdd₀ x (abs_le.1 hx)).trans (le_max_left _ _)
    · rw [hddχ_supp x (not_le.1 hx).le, abs_zero]; exact le_max_right _ _
  set ε : ℝ := Δ / (2 * (Bg + Bdd + 1)); have hε : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hconv ε hε)
  have hsol_n := hus N; have hpde_n := hsol_n.2.2.2 _ hφ
  rcases hsol_n with ⟨hun_int, hun_cont, -, -⟩
  have hP_supp : ∀ x t, 4 ≤ |x| → P x t = 0 := fun x t hx ↦ by
    dsimp only [P]; rw [hχ_supp x (by linarith), hddχ_supp x hx, zero_mul, zero_mul, add_zero]
  have hP_cont : Continuous (fun p : ℝ × ℝ ↦ P p.1 p.2) :=
    (hχ_cd.continuous.comp continuous_fst |>.mul (hdg_cd.continuous.comp continuous_snd)).add
      (hddχ_cd.continuous.comp continuous_fst |>.mul (hg_cd.continuous.comp continuous_snd))
  have hF_n : IntervalIntegrable (fun t ↦ ∫ x : ℝ, us N x t * P x t) volume 0 1 :=
    (continuousOn_integral_mul_compact (R := 4) (T := 1) (by positivity)
      (fun t ht ↦ (hun_int t ht).integrableOn)
      (fun _ ht₀ ↦ tendsto_setIntegral_abs_sub_of_tendsto_integral hun_int hun_cont ht₀)
      hP_cont hP_supp).intervalIntegrable_of_Icc zero_le_one
  have hF_0 : IntervalIntegrable (fun t ↦ ∫ x : ℝ, u₀ x * P x t) volume 0 1 := by
    simp_rw [hF0_P]
    exact ((hdg_cd.continuous.mul_const _).add (hg_cd.continuous.mul_const _)).intervalIntegrable
      0 1
  have hdiff_eq : ∀ t ∈ uIcc (0 : ℝ) 1, (∫ x : ℝ, (us N x t - u₀ x) * P x t) =
      (∫ x : ℝ, us N x t * P x t) - ∫ x : ℝ, u₀ x * P x t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hint : ∀ {v : ℝ → ℝ}, Integrable v →
        Integrable (fun x ↦ v x * P x t) := fun hv ↦
      integrable_mul_compact_of_integrable (R := 4) hv
        (hP_cont.comp (continuous_id.prodMk continuous_const)) (fun x hx ↦ hP_supp x t hx)
    exact (MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦
      sub_mul _ _ _)).trans (integral_sub (hint (hun_int t ht)) (hint hχ_int))
  have hdiff_F : Δ = ∫ t in (0 : ℝ)..1, ∫ x : ℝ, (us N x t - u₀ x) * P x t := by
    have h_eq : (∫ t in (0 : ℝ)..1, ∫ x : ℝ, us N x t * P x t) =
        ∫ t in (0 : ℝ)..1, ∫ x : ℝ,
          us N x t * deriv (fun s ↦ u₀ x * g s) t +
          id (us N x t) * deriv (deriv (fun y ↦ u₀ y * g t)) x :=
      intervalIntegral.integral_congr fun t _ ↦ MeasureTheory.integral_congr_ae
        (Eventually.of_forall fun x ↦ by dsimp only [P, id]; rw [hdt_eq, hdd_eq]; ring)
    have hpde_eq : (∫ t in (0 : ℝ)..1, ∫ x : ℝ, us N x t * P x t) +
        ∫ x : ℝ, u₀ x * (u₀ x * g 0) = 0 := by rw [h_eq]; exact hpde_n
    have hsub := intervalIntegral.integral_sub hF_n hF_0
    rw [← intervalIntegral.integral_congr fun t ht ↦ hdiff_eq t ht] at hsub
    dsimp only [Δ]; linarith
  have hpt_bd : ∀ t ∈ Icc (0 : ℝ) 1,
      |∫ x : ℝ, (us N x t - u₀ x) * P x t| ≤ (Bg + Bdd) * ε := fun t ht ↦ by
    have hnorm := MeasureTheory.norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
      (fun x ↦ (us N x t - u₀ x) * P x t)
    simp only [Real.norm_eq_abs] at hnorm
    have hmono : ∫ x : ℝ, |(us N x t - u₀ x) * P x t| ≤
        ∫ x : ℝ, (Bg + Bdd) * |us N x t - u₀ x| := by
      refine integral_mono_ae (integrable_mul_compact_of_integrable (R := 4)
        ((hun_int t ht).sub hχ_int) (hP_cont.comp (continuous_id.prodMk continuous_const))
        (fun x hx ↦ hP_supp x t hx)).abs (((hun_int t ht).sub hχ_int).abs.const_mul _)
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [P]; rw [abs_mul, mul_comm (Bg + Bdd)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
      rw [abs_mul, abs_mul]
      have hg1 : |g t| ≤ 1 :=
        (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _)
      nlinarith [mul_le_mul (hu₀_bd x) (hBg t ht) (abs_nonneg _) zero_le_one,
        mul_le_mul (hBdd x) hg1 (abs_nonneg _) (by positivity)]
    rw [MeasureTheory.integral_const_mul] at hmono
    exact hnorm.trans (hmono.trans
      (mul_le_mul_of_nonneg_left (hN N le_rfl t ht).le (by positivity)))
  have hΔ_le : Δ ≤ (Bg + Bdd) * ε :=
    (le_trans (by rw [← hdiff_F]; exact le_abs_self _)
      (intervalIntegral.abs_integral_le_integral_abs zero_le_one)).trans
      ((intervalIntegral.integral_mono_on zero_le_one
        (((hF_n.sub hF_0).abs).congr fun t ht ↦ by rw [hdiff_eq t (uIoc_subset_uIcc ht)])
        intervalIntegrable_const hpt_bd).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring))
  have h_small : (Bg + Bdd) * ε < Δ :=
    (mul_lt_mul_of_pos_right (show Bg + Bdd < 2 * (Bg + Bdd + 1) by
      linarith [le_max_right Bdg₀ 0, le_max_right Bdd₀ 0]) hε).trans_eq
      (by dsimp only [ε]; rw [mul_div_cancel₀ _ (by positivity)])
  linarith

/-- Negative witness showing the pointwise convergence hypothesis `Ψs n → Ψ_inf` in
`filtration_benilan_crandall_1D` is sharp: if `Ψs n = id`, `Ψ_inf = 0`, and
`u₀ = smoothCutoff 1`, no solution sequence `us n` of `u_t - u_{xx} = 0` with
`us n(·, 0) = u₀` can converge in `C([0, 1]; L¹(ℝ))` to `u_inf(x, t) = u₀(x)`. -/
theorem not_filtration_benilan_crandall_1D_without_psi_conv :
    let u₀ : ℝ → ℝ := smoothCutoff 1
    ∀ us : ℕ → ℝ → ℝ → ℝ,
      (∀ n, IsDistributionalFiltrationSol1D id u₀ (us n) 1) →
      ¬ (∀ ε > 0, ∀ᶠ n in atTop,
          ∀ t ∈ Icc (0 : ℝ) 1, ∫ x : ℝ, |us n x t - u₀ x| < ε) := by
  intro u₀ us hus hconv
  exact not_heat_conv_of_cutoff (contDiff_smoothCutoff 1) (integrable_smoothCutoff_pos one_pos)
    (fun x hx ↦ smoothCutoff_eq_zero_of_two_mul_le one_pos (by linarith))
    (fun x ↦ by rw [abs_of_nonneg (smoothCutoff_nonneg 1 x)]; exact smoothCutoff_le_one 1 x)
    (smoothCutoff_eq_one_of_abs_le one_pos (by norm_num))
    (smoothCutoff_eq_zero_of_two_mul_le one_pos (by norm_num)) us hus hconv

end Witnesses

end PorousMedium
