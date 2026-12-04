module

public import PaperLib.Analysis.PorousMedium.BddResolvent1D

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Stationary 1D Filtration Resolvent and Bénilan–Crandall Stability

Construction of the canonical `L¹(ℝ)` Crandall–Bénilan resolvent
`filtrationResolvent1D Ψ lam = (I - lam * ∂_{xx} ∘ Ψ)⁻¹` (`0 < lam`, guarded as the identity for
`lam ≤ 0` or non-continuous / non-monotone `Ψ`) for any continuous nondecreasing `Ψ : ℝ → ℝ`:

1. **`L^∞`-Truncation Extension & Resolvent API**: `exists_filtrationResolventSol1D_approx`,
   `filtrationResolvent1D`, PDE satisfaction on `L¹ ∩ L^∞`, order preservation, `L¹`
   nonexpansivity, Crandall–Liggett resolvent identity, `IsAccretiveResolvent`, dense accretive
   domain, and Crandall–Bénilan resolvent stability `tendsto_filtrationResolvent1D`.
2. **Witnesses**: zero nonlinearity, zero datum, nonnegativity preservation, concrete smooth
   linear witness, and sharpness of `0 < lam`.

## Main declarations

- `PorousMedium.exists_filtrationResolventSol1D_approx`, `PorousMedium.filtrationResolvent1D`,
  `PorousMedium.filtrationResolvent1D_of_nonpos`, `PorousMedium.filtrationResolvent1D_pde`,
  `PorousMedium.filtrationResolvent1D_eq_of_sol`, `PorousMedium.filtrationResolvent1D_mono`,
  `PorousMedium.filtrationResolvent1D_norm_sub_le`,
  `PorousMedium.filtrationResolvent1D_resolvent_eq`,
  `PorousMedium.isAccretiveResolvent_filtrationResolvent1D`,
  `PorousMedium.closure_accretiveDomain_filtrationResolvent1D`,
  `PorousMedium.tendsto_filtrationResolvent1D`.
- Witnesses: `PorousMedium.filtrationResolvent1D_zero_nonlinearity`,
  `PorousMedium.filtrationResolvent1D_zero`, `PorousMedium.filtrationResolvent1D_nonneg_of_nonneg`,
  `PorousMedium.filtrationResolvent1D_linear_witness`,
  `PorousMedium.not_isFiltrationResolventSol1D_of_neg_lam`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set intervalIntegral
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace PorousMedium

/-! ### 1. `L^∞`-Truncation Extension, `IsAccretiveResolvent`, and Resolvent Stability -/

section FiltrationResolvent

private lemma memLp_trunc {N : ℕ} (f : Lp ℝ 1 (volume : Measure ℝ)) :
    MemLp (fun x ↦ max (-(N : ℝ)) (min (N : ℝ) (f x))) 1 (volume : Measure ℝ) := by
  have hf := memLp_one_iff_integrable.1 (Lp.memLp f)
  refine memLp_one_iff_integrable.2 (hf.norm.mono'
    (continuous_const.max (continuous_const.min continuous_id) |>.comp_aestronglyMeasurable
      hf.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  rcases le_total (f x) (-(N : ℝ)) with h1 | h1
  · have hmin : min (N : ℝ) (f x) = f x :=
      min_eq_right (h1.trans (by linarith [Nat.cast_nonneg (α := ℝ) N]))
    rw [hmin, max_eq_left h1]
    exact ⟨(neg_abs_le (f x)).trans h1, by linarith [Nat.cast_nonneg (α := ℝ) N, abs_nonneg (f x)]⟩
  · rcases le_total (f x) (N : ℝ) with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1]; exact ⟨neg_abs_le _, le_abs_self _⟩
    · rw [min_eq_left h2, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) N])]
      exact ⟨by linarith [abs_nonneg (f x)], h2.trans (le_abs_self _)⟩

private noncomputable def truncLp (N : ℕ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    Lp ℝ 1 (volume : Measure ℝ) :=
  (memLp_trunc f).toLp (fun x ↦ max (-(N : ℝ)) (min (N : ℝ) (f x)))

private lemma truncLp_ae_abs_le (N : ℕ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    ∀ᵐ x, |(truncLp N f : ℝ → ℝ) x| ≤ (N : ℝ) := by
  filter_upwards [(memLp_trunc (N := N) f).coeFn_toLp] with x hx
  rw [truncLp, hx, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) N]) (min_le_left _ _)⟩

private lemma truncLp_mono (N : ℕ) {f₁ f₂ : Lp ℝ 1 (volume : Measure ℝ)}
    (hle : (f₁ : ℝ → ℝ) ≤ᵐ[volume] f₂) :
    (truncLp N f₁ : ℝ → ℝ) ≤ᵐ[volume] truncLp N f₂ := by
  filter_upwards [(memLp_trunc (N := N) f₁).coeFn_toLp,
    (memLp_trunc (N := N) f₂).coeFn_toLp, hle] with x h1 h2 h
  rw [truncLp, truncLp, h1, h2]; exact max_le_max_left _ (min_le_min_left _ h)

private lemma tendsto_truncLp (f : Lp ℝ 1 (volume : Measure ℝ)) :
    Tendsto (fun N ↦ truncLp N f) atTop (𝓝 f) := by
  rw [tendsto_Lp_one_iff_integral_abs]
  have hf := memLp_one_iff_integrable.1 (Lp.memLp f)
  have hae : ∀ᵐ x, ∀ N : ℕ, (truncLp N f : ℝ → ℝ) x = max (-(N : ℝ)) (min (N : ℝ) (f x)) :=
    ae_all_iff.2 fun N ↦ (memLp_trunc (N := N) f).coeFn_toLp
  have h0 : (∫ _ : ℝ, (0 : ℝ)) = 0 := MeasureTheory.integral_zero _ _
  rw [← h0]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 * |f x|)
    (fun N ↦ continuous_abs.comp_aestronglyMeasurable
      ((memLp_one_iff_integrable.1 (Lp.memLp (truncLp N f))).sub hf).aestronglyMeasurable)
    (hf.abs.const_mul 2) (fun N ↦ ?_) ?_
  · filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_abs, hx N]
    have hb : |max (-(N : ℝ)) (min (N : ℝ) (f x))| ≤ |f x| := by
      rw [abs_le]
      rcases le_total (f x) (-(N : ℝ)) with h1 | h1
      · rw [min_eq_right (h1.trans (by linarith [Nat.cast_nonneg (α := ℝ) N])), max_eq_left h1]
        exact ⟨by linarith [neg_abs_le (f x)], by linarith [abs_nonneg (f x)]⟩
      · rcases le_total (f x) (N : ℝ) with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1]; exact ⟨neg_abs_le _, le_abs_self _⟩
        · rw [min_eq_left h2, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) N])]
          exact ⟨by linarith [abs_nonneg (f x)], h2.trans (le_abs_self _)⟩
    linarith [abs_sub (max (-(N : ℝ)) (min (N : ℝ) (f x))) (f x)]
  · filter_upwards [hae] with x hx
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt |f x|
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hN' : |f x| ≤ (N : ℝ) := hN₀.le.trans (Nat.cast_le.2 hN)
    rw [hx N, min_eq_right (abs_le.1 hN').2, max_eq_right (abs_le.1 hN').1, sub_self, abs_zero]

/-- Existence of the `L¹(ℝ)` Crandall–Bénilan resolvent limit obtained by `L^∞`-truncation of `f`.
-/
theorem exists_filtrationResolventSol1D_approx {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {lam : ℝ} (hlam : 0 < lam) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    ∃ w : Lp ℝ 1 (volume : Measure ℝ),
      (∀ (g u : Lp ℝ 1 (volume : Measure ℝ)),
        (∃ M : ℝ, ∀ᵐ x, |(g : ℝ → ℝ) x| ≤ M) →
        IsFiltrationResolventSol1D Ψ lam g u → ‖w - u‖ ≤ ‖f - g‖) ∧
      ((∃ M : ℝ, ∀ᵐ x, |(f : ℝ → ℝ) x| ≤ M) → IsFiltrationResolventSol1D Ψ lam f w) := by
  let wSeq : ℕ → Lp ℝ 1 (volume : Measure ℝ) := fun N ↦
    bddResolvent hΨc hΨm (Nat.cast_nonneg N) hlam (truncLp N f) (truncLp_ae_abs_le N f)
  have hw_cauchy : CauchySeq wSeq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := Metric.cauchySeq_iff.1 (tendsto_truncLp f).cauchySeq ε hε
    refine ⟨K₀, fun m hm n hn ↦ ?_⟩
    set K : ℕ := max m n
    have hm_bdd : ∀ᵐ x, |(truncLp m f : ℝ → ℝ) x| ≤ (K : ℝ) :=
      (truncLp_ae_abs_le m f).mono fun _ hx ↦ hx.trans (Nat.cast_le.2 (le_max_left m n))
    have hn_bdd : ∀ᵐ x, |(truncLp n f : ℝ → ℝ) x| ≤ (K : ℝ) :=
      (truncLp_ae_abs_le n f).mono fun _ hx ↦ hx.trans (Nat.cast_le.2 (le_max_right m n))
    have hm_eq : wSeq m = bddResolvent hΨc hΨm (Nat.cast_nonneg K) hlam (truncLp m f) hm_bdd :=
      (bddResolvent_eq_of_sol hΨc hΨm (Nat.cast_nonneg K) hlam hm_bdd
        (bddResolvent_spec hΨc hΨm (Nat.cast_nonneg m) hlam (truncLp m f)
          (truncLp_ae_abs_le m f)).1).symm
    have hn_eq : wSeq n = bddResolvent hΨc hΨm (Nat.cast_nonneg K) hlam (truncLp n f) hn_bdd :=
      (bddResolvent_eq_of_sol hΨc hΨm (Nat.cast_nonneg K) hlam hn_bdd
        (bddResolvent_spec hΨc hΨm (Nat.cast_nonneg n) hlam (truncLp n f)
          (truncLp_ae_abs_le n f)).1).symm
    rw [dist_eq_norm, hm_eq, hn_eq]
    exact (bddResolvent_norm_sub_le hΨc hΨm (Nat.cast_nonneg K) hlam
      (truncLp m f) (truncLp n f) hm_bdd hn_bdd).trans_lt (by
        simpa [dist_eq_norm] using hK₀ m hm n hn)
  obtain ⟨w, hw_tend⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  have hcontr : ∀ (g u : Lp ℝ 1 (volume : Measure ℝ)),
      (∃ M : ℝ, ∀ᵐ x, |(g : ℝ → ℝ) x| ≤ M) →
      IsFiltrationResolventSol1D Ψ lam g u → ‖w - u‖ ≤ ‖f - g‖ := by
    intro g u ⟨M, hg_bdd⟩ hu
    have hnorm_tend : Tendsto (fun N ↦ ‖wSeq N - u‖) atTop (𝓝 ‖w - u‖) :=
      (hw_tend.sub tendsto_const_nhds).norm
    have hfn_tend : Tendsto (fun N ↦ ‖truncLp N f - g‖) atTop (𝓝 ‖f - g‖) :=
      ((tendsto_truncLp f).sub tendsto_const_nhds).norm
    refine le_of_tendsto_of_tendsto hnorm_tend hfn_tend (Eventually.of_forall fun N ↦ ?_)
    set M' : ℝ := max (max M 0) (N : ℝ)
    have hM' : 0 ≤ M' := le_trans (le_max_right M 0) (le_max_left _ _)
    have hfN_bdd : ∀ᵐ x, |(truncLp N f : ℝ → ℝ) x| ≤ M' :=
      (truncLp_ae_abs_le N f).mono fun _ hx ↦ hx.trans (le_max_right _ _)
    have hg_bdd' : ∀ᵐ x, |(g : ℝ → ℝ) x| ≤ M' :=
      hg_bdd.mono fun _ hx ↦ hx.trans ((le_max_left M 0).trans (le_max_left _ _))
    have hwN_eq : wSeq N = bddResolvent hΨc hΨm hM' hlam (truncLp N f) hfN_bdd :=
      (bddResolvent_eq_of_sol hΨc hΨm hM' hlam hfN_bdd
        (bddResolvent_spec hΨc hΨm (Nat.cast_nonneg N) hlam (truncLp N f)
          (truncLp_ae_abs_le N f)).1).symm
    have hu_eq : bddResolvent hΨc hΨm hM' hlam g hg_bdd' = u :=
      bddResolvent_eq_of_sol hΨc hΨm hM' hlam hg_bdd' hu
    dsimp only; rw [hwN_eq, ← hu_eq]
    exact bddResolvent_norm_sub_le hΨc hΨm hM' hlam (truncLp N f) g hfN_bdd hg_bdd'
  refine ⟨w, hcontr, fun ⟨M, hf_bdd⟩ ↦ ?_⟩
  have hf_bdd' : ∀ᵐ x, |(f : ℝ → ℝ) x| ≤ max M 0 :=
    hf_bdd.mono fun _ hx ↦ hx.trans (le_max_left _ _)
  set u := bddResolvent hΨc hΨm (le_max_right M 0) hlam f hf_bdd'
  have hu := (bddResolvent_spec hΨc hΨm (le_max_right M 0) hlam f hf_bdd').1
  have hwu : w = u := by
    have h0 := hcontr f u ⟨max M 0, hf_bdd'⟩ hu
    rw [sub_self, norm_zero] at h0
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  rw [hwu]; exact hu

/-- Canonical `L¹(ℝ)` Crandall–Bénilan resolvent `J_{Ψ, lam} = (I - lam ∂_{xx} ∘ Ψ)⁻¹` for
continuous nondecreasing `Ψ : ℝ → ℝ` and `0 < lam`, guarded as the identity otherwise. -/
def filtrationResolvent1D (Ψ : ℝ → ℝ) (lam : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    Lp ℝ 1 (volume : Measure ℝ) :=
  @dite _ (Continuous Ψ ∧ Monotone Ψ ∧ 0 < lam) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_filtrationResolventSol1D_approx h.1 h.2.1 h.2.2 f))
    (fun _ ↦ f)

theorem filtrationResolvent1D_def (Ψ : ℝ → ℝ) (lam : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    filtrationResolvent1D Ψ lam f =
      @dite _ (Continuous Ψ ∧ Monotone Ψ ∧ 0 < lam) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (exists_filtrationResolventSol1D_approx h.1 h.2.1 h.2.2 f))
        (fun _ ↦ f) := rfl

@[simp, grind =]
theorem filtrationResolvent1D_of_nonpos {Ψ : ℝ → ℝ} {lam : ℝ} (hlam : lam ≤ 0)
    (f : Lp ℝ 1 (volume : Measure ℝ)) :
    filtrationResolvent1D Ψ lam f = f :=
  dite_eq_right fun h ↦ absurd h.2.2 (not_lt_of_ge hlam)

theorem filtrationResolvent1D_of_not_hyp {Ψ : ℝ → ℝ} {lam : ℝ}
    (h : ¬ (Continuous Ψ ∧ Monotone Ψ ∧ 0 < lam)) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    filtrationResolvent1D Ψ lam f = f :=
  dite_eq_right h

theorem filtrationResolvent1D_spec {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {lam : ℝ} (hlam : 0 < lam) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    (∀ (g u : Lp ℝ 1 (volume : Measure ℝ)),
        (∃ M : ℝ, ∀ᵐ x, |(g : ℝ → ℝ) x| ≤ M) →
        IsFiltrationResolventSol1D Ψ lam g u →
        ‖filtrationResolvent1D Ψ lam f - u‖ ≤ ‖f - g‖) ∧
      ((∃ M : ℝ, ∀ᵐ x, |(f : ℝ → ℝ) x| ≤ M) →
        IsFiltrationResolventSol1D Ψ lam f (filtrationResolvent1D Ψ lam f)) := by
  have h : Continuous Ψ ∧ Monotone Ψ ∧ 0 < lam := ⟨hΨc, hΨm, hlam⟩
  simpa only [filtrationResolvent1D, dite_eq_left h] using
    Classical.choose_spec (exists_filtrationResolventSol1D_approx hΨc hΨm hlam f)

/-- Distributional PDE solved by `filtrationResolvent1D` for `f ∈ L¹(ℝ) ∩ L^∞(ℝ)`. -/
theorem filtrationResolvent1D_pde {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {lam : ℝ} (hlam : 0 < lam) {f : Lp ℝ 1 (volume : Measure ℝ)}
    (hf_bdd : ∃ M : ℝ, ∀ᵐ x, |(f : ℝ → ℝ) x| ≤ M) :
    IsFiltrationResolventSol1D Ψ lam f (filtrationResolvent1D Ψ lam f) :=
  (filtrationResolvent1D_spec hΨc hΨm hlam f).2 hf_bdd

/-- Any `L¹ ∩ L^∞` distributional resolvent solution for bounded `f` equals
`filtrationResolvent1D Ψ lam f`. -/
theorem filtrationResolvent1D_eq_of_sol {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {lam : ℝ} (hlam : 0 < lam) {f u : Lp ℝ 1 (volume : Measure ℝ)}
    (hf_bdd : ∃ M : ℝ, ∀ᵐ x, |(f : ℝ → ℝ) x| ≤ M)
    (hu : IsFiltrationResolventSol1D Ψ lam f u) :
    filtrationResolvent1D Ψ lam f = u := by
  have h0 := (filtrationResolvent1D_spec hΨc hΨm hlam f).1 f u hf_bdd hu
  rw [sub_self, norm_zero] at h0
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

private lemma tendsto_bddResolvent_truncLp_filtrationResolvent1D {Ψ : ℝ → ℝ}
    (hΨc : Continuous Ψ) (hΨm : Monotone Ψ) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 1 (volume : Measure ℝ)) :
    Tendsto (fun N : ℕ ↦
        bddResolvent hΨc hΨm (Nat.cast_nonneg N) hlam (truncLp N f) (truncLp_ae_abs_le N f))
      atTop (𝓝 (filtrationResolvent1D Ψ lam f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (((tendsto_truncLp f).sub tendsto_const_nhds).norm.trans_eq (by rw [sub_self, norm_zero]))
  rw [norm_sub_rev, norm_sub_rev (truncLp N f) f]
  exact (filtrationResolvent1D_spec hΨc hΨm hlam f).1 (truncLp N f) _
    ⟨(N : ℝ), truncLp_ae_abs_le N f⟩
    (bddResolvent_spec hΨc hΨm (Nat.cast_nonneg N) hlam (truncLp N f) (truncLp_ae_abs_le N f)).1

/-- Order preservation (`f₁ ≤ᵐ f₂ → J lam f₁ ≤ᵐ J lam f₂`) for `filtrationResolvent1D`. -/
theorem filtrationResolvent1D_mono {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {lam : ℝ} (hlam : 0 < lam) {f₁ f₂ : Lp ℝ 1 (volume : Measure ℝ)}
    (hle : (f₁ : ℝ → ℝ) ≤ᵐ[volume] f₂) :
    (filtrationResolvent1D Ψ lam f₁ : ℝ → ℝ) ≤ᵐ[volume] filtrationResolvent1D Ψ lam f₂ := by
  let u : ℕ → Lp ℝ 1 (volume : Measure ℝ) := fun N ↦
    bddResolvent hΨc hΨm (Nat.cast_nonneg N) hlam (truncLp N f₂) (truncLp_ae_abs_le N f₂) -
    bddResolvent hΨc hΨm (Nat.cast_nonneg N) hlam (truncLp N f₁) (truncLp_ae_abs_le N f₁)
  have htend := tendsto_Lp_one_iff_integral_abs.1
    ((tendsto_bddResolvent_truncLp_filtrationResolvent1D hΨc hΨm hlam f₂).sub
      (tendsto_bddResolvent_truncLp_filtrationResolvent1D hΨc hΨm hlam f₁))
  have hnn : ∀ N, (0 : ℝ → ℝ) ≤ᵐ[volume] (u N : ℝ → ℝ) := fun N ↦ by
    filter_upwards [Lp.coeFn_sub
        (bddResolvent hΨc hΨm (Nat.cast_nonneg N) hlam (truncLp N f₂) (truncLp_ae_abs_le N f₂))
        (bddResolvent hΨc hΨm (Nat.cast_nonneg N) hlam (truncLp N f₁) (truncLp_ae_abs_le N f₁)),
      bddResolvent_mono hΨc hΨm (Nat.cast_nonneg N) hlam (truncLp_ae_abs_le N f₁)
        (truncLp_ae_abs_le N f₂) (truncLp_mono N hle)] with x hsub hm
    dsimp only [u]; rw [hsub, Pi.sub_apply]; exact sub_nonneg.2 hm
  have hge := ae_le_of_tendsto_L1 (fun N ↦ memLp_one_iff_integrable.1 (Lp.memLp (u N)))
    (memLp_one_iff_integrable.1 (Lp.memLp _)) aestronglyMeasurable_const htend hnn
  filter_upwards [hge, Lp.coeFn_sub (filtrationResolvent1D Ψ lam f₂)
    (filtrationResolvent1D Ψ lam f₁)] with x hx hsub
  rw [hsub, Pi.sub_apply] at hx; change (0 : ℝ) ≤ _ at hx; linarith

/-- `L¹` nonexpansivity `‖J lam f₁ - J lam f₂‖ ≤ ‖f₁ - f₂‖` for `filtrationResolvent1D`. -/
theorem filtrationResolvent1D_norm_sub_le {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {lam : ℝ} (hlam : 0 < lam) (f₁ f₂ : Lp ℝ 1 (volume : Measure ℝ)) :
    ‖filtrationResolvent1D Ψ lam f₁ - filtrationResolvent1D Ψ lam f₂‖ ≤ ‖f₁ - f₂‖ := by
  have htendL : Tendsto (fun N : ℕ ↦
      ‖bddResolvent hΨc hΨm (Nat.cast_nonneg N) hlam (truncLp N f₁) (truncLp_ae_abs_le N f₁) -
        bddResolvent hΨc hΨm (Nat.cast_nonneg N) hlam (truncLp N f₂) (truncLp_ae_abs_le N f₂)‖)
      atTop (𝓝 ‖filtrationResolvent1D Ψ lam f₁ - filtrationResolvent1D Ψ lam f₂‖) :=
    ((tendsto_bddResolvent_truncLp_filtrationResolvent1D hΨc hΨm hlam f₁).sub
      (tendsto_bddResolvent_truncLp_filtrationResolvent1D hΨc hΨm hlam f₂)).norm
  have htendR : Tendsto (fun N : ℕ ↦ ‖truncLp N f₁ - truncLp N f₂‖) atTop (𝓝 ‖f₁ - f₂‖) :=
    ((tendsto_truncLp f₁).sub (tendsto_truncLp f₂)).norm
  refine le_of_tendsto_of_tendsto htendL htendR (Eventually.of_forall fun N ↦ ?_)
  exact bddResolvent_norm_sub_le hΨc hΨm (Nat.cast_nonneg N) hlam (truncLp N f₁) (truncLp N f₂)
    (truncLp_ae_abs_le N f₁) (truncLp_ae_abs_le N f₂)

/-- Crandall–Liggett resolvent identity for `filtrationResolvent1D`. -/
theorem filtrationResolvent1D_resolvent_eq {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    filtrationResolvent1D Ψ mu f =
      filtrationResolvent1D Ψ lam
        ((lam / mu) • f + (1 - lam / mu) • filtrationResolvent1D Ψ mu f) := by
  have hbdd_case : ∀ (g : Lp ℝ 1 (volume : Measure ℝ)),
      (∃ M : ℝ, ∀ᵐ x, |(g : ℝ → ℝ) x| ≤ M) →
      filtrationResolvent1D Ψ mu g = filtrationResolvent1D Ψ lam
        ((lam / mu) • g + (1 - lam / mu) • filtrationResolvent1D Ψ mu g) := by
    intro g ⟨M, hg_bdd⟩
    set w := filtrationResolvent1D Ψ mu g
    have hw_sol := filtrationResolvent1D_pde hΨc hΨm hmu ⟨M, hg_bdd⟩
    rcases hw_sol with ⟨hw_int, ⟨Mw, hw_bdd⟩, hw_pde⟩
    set rhs : Lp ℝ 1 (volume : Measure ℝ) := (lam / mu) • g + (1 - lam / mu) • w
    have hrhs_ae : (rhs : ℝ → ℝ) =ᵐ[volume]
        fun x ↦ (lam / mu) * (g : ℝ → ℝ) x + (1 - lam / mu) * (w : ℝ → ℝ) x := by
      filter_upwards [Lp.coeFn_add ((lam / mu) • g) ((1 - lam / mu) • w),
        Lp.coeFn_smul (lam / mu) g, Lp.coeFn_smul (1 - lam / mu) w] with x hadd hs1 hs2
      dsimp only [rhs]; rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
    have hrhs_bdd : ∃ Mr : ℝ, ∀ᵐ x, |(rhs : ℝ → ℝ) x| ≤ Mr :=
      ⟨|lam / mu| * M + |1 - lam / mu| * Mw, by
        filter_upwards [hrhs_ae, hg_bdd, hw_bdd] with x hx hg1 hw1
        rw [hx]
        exact (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hg1 (abs_nonneg _))
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)))⟩
    have hw_sol_lam : IsFiltrationResolventSol1D Ψ lam rhs w := by
      refine ⟨hw_int, ⟨Mw, hw_bdd⟩, fun φ hφ ⟨R, hR, hsupp⟩ ↦ ?_⟩
      have hdd_cont : Continuous (deriv (deriv φ)) :=
        (contDiff_deriv_of_contDiff_infty hφ).continuous_deriv (by simp)
      have hsupp_dd : ∀ x, R + 2 ≤ |x| → deriv (deriv φ) x = 0 := fun x hx ↦
        deriv_eq_zero_of_abs_ge (fun y hy ↦ deriv_eq_zero_of_abs_ge hsupp hy) (by linarith)
      obtain ⟨Cw, hCw⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hΨc.continuousOn (s := Icc (-Mw) Mw))
      have hΨw_bdd : ∀ᵐ x, |Ψ (w x)| ≤ max Cw 0 := hw_bdd.mono fun x hx ↦ le_trans
        (by simpa [Real.norm_eq_abs] using hCw (w x) (abs_le.1 hx)) (le_max_left _ _)
      have hI1 : Integrable (fun x ↦ (w : ℝ → ℝ) x * φ x) :=
        integrable_mul_compact_of_integrable hw_int hφ.continuous hsupp
      have hI2 : Integrable (fun x ↦ Ψ ((w : ℝ → ℝ) x) * deriv (deriv φ) x) :=
        integrable_ae_bdd_mul_compact
          (hΨc.comp_aestronglyMeasurable hw_int.aestronglyMeasurable) hΨw_bdd hdd_cont hsupp_dd
      have hIg : Integrable (fun x ↦ (g : ℝ → ℝ) x * φ x) :=
        integrable_mul_compact_of_integrable (memLp_one_iff_integrable.1 (Lp.memLp g))
          hφ.continuous hsupp
      have hpde_mu := hw_pde φ hφ ⟨R, hR, hsupp⟩
      rw [show (fun x ↦ (w : ℝ → ℝ) x * φ x - mu * Ψ (w x) * deriv (deriv φ) x) =
          fun x ↦ w x * φ x - mu * (Ψ (w x) * deriv (deriv φ) x) from funext fun _ ↦ by ring,
        integral_sub hI1 (hI2.const_mul mu), MeasureTheory.integral_const_mul] at hpde_mu
      have hLHS : ∫ x, ((w : ℝ → ℝ) x * φ x - lam * Ψ (w x) * deriv (deriv φ) x) =
          (∫ x, (w : ℝ → ℝ) x * φ x) - lam * ∫ x, Ψ ((w : ℝ → ℝ) x) * deriv (deriv φ) x := by
        rw [show (fun x ↦ (w : ℝ → ℝ) x * φ x - lam * Ψ (w x) * deriv (deriv φ) x) =
            fun x ↦ w x * φ x - lam * (Ψ (w x) * deriv (deriv φ) x) from funext fun _ ↦ by ring,
          integral_sub hI1 (hI2.const_mul lam), MeasureTheory.integral_const_mul]
      have hRHS : ∫ x, (rhs : ℝ → ℝ) x * φ x =
          (lam / mu) * (∫ x, (g : ℝ → ℝ) x * φ x) +
            (1 - lam / mu) * ∫ x, (w : ℝ → ℝ) x * φ x := by
        trans ∫ x, ((lam / mu) * (g : ℝ → ℝ) x + (1 - lam / mu) * (w : ℝ → ℝ) x) * φ x
        · exact MeasureTheory.integral_congr_ae (hrhs_ae.mono fun x hx ↦ by dsimp only; rw [hx])
        · rw [show (fun x ↦ ((lam / mu) * (g : ℝ → ℝ) x + (1 - lam / mu) * w x) * φ x) =
              fun x ↦ (lam / mu) * (g x * φ x) + (1 - lam / mu) * (w x * φ x) from
                funext fun _ ↦ by ring,
            integral_add (hIg.const_mul _) (hI1.const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      rw [hLHS, hRHS, ← hpde_mu]
      have hca : (lam / mu) * mu = lam := by field_simp [hmu.ne']
      field_simp [hmu.ne']; ring
    exact (filtrationResolvent1D_eq_of_sol hΨc hΨm hlam hrhs_bdd hw_sol_lam).symm
  have hseq : ∀ N : ℕ, filtrationResolvent1D Ψ mu (truncLp N f) =
      filtrationResolvent1D Ψ lam
        ((lam / mu) • truncLp N f + (1 - lam / mu) • filtrationResolvent1D Ψ mu (truncLp N f)) :=
    fun N ↦ hbdd_case (truncLp N f) ⟨(N : ℝ), truncLp_ae_abs_le N f⟩
  have hcont_mu : Continuous (filtrationResolvent1D Ψ mu) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      simpa [dist_eq_norm] using filtrationResolvent1D_norm_sub_le hΨc hΨm hmu x y).continuous
  have hcont_lam : Continuous (filtrationResolvent1D Ψ lam) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      simpa [dist_eq_norm] using filtrationResolvent1D_norm_sub_le hΨc hΨm hlam x y).continuous
  have hL : Tendsto (fun N ↦ filtrationResolvent1D Ψ mu (truncLp N f)) atTop
      (𝓝 (filtrationResolvent1D Ψ mu f)) :=
    hcont_mu.continuousAt.tendsto.comp (tendsto_truncLp f)
  have hR : Tendsto (fun N ↦ filtrationResolvent1D Ψ lam
      ((lam / mu) • truncLp N f + (1 - lam / mu) • filtrationResolvent1D Ψ mu (truncLp N f)))
      atTop (𝓝 (filtrationResolvent1D Ψ lam
        ((lam / mu) • f + (1 - lam / mu) • filtrationResolvent1D Ψ mu f))) :=
    hcont_lam.continuousAt.tendsto.comp
      ((tendsto_const_nhds.smul (tendsto_truncLp f)).add (tendsto_const_nhds.smul hL))
  exact tendsto_nhds_unique (hL.congr fun N ↦ hseq N) hR

/-- `filtrationResolvent1D Ψ` satisfies `IsAccretiveResolvent` on `Lp ℝ 1 volume`. -/
theorem isAccretiveResolvent_filtrationResolvent1D {Ψ : ℝ → ℝ}
    (hΨc : Continuous Ψ) (hΨm : Monotone Ψ) :
    IsAccretiveResolvent (filtrationResolvent1D Ψ) :=
  ⟨fun _ hlam f₁ f₂ ↦ filtrationResolvent1D_norm_sub_le hΨc hΨm hlam f₁ f₂,
   fun _ _ hlam hmu f ↦ filtrationResolvent1D_resolvent_eq hΨc hΨm hlam hmu f⟩

private lemma tendsto_bddResolvent_seq
    (Ψs : ℕ → ℝ → ℝ) (Ψ_inf : ℝ → ℝ) (hΨs_c : ∀ k, Continuous (Ψs k))
    (hΨs_m : ∀ k, Monotone (Ψs k)) (hΨc : Continuous Ψ_inf)
    (hΨ_tend : ∀ r, Tendsto (fun k ↦ Ψs k r) atTop (𝓝 (Ψ_inf r)))
    (lams : ℕ → ℝ) (lam_inf : ℝ) (hlams_pos : ∀ k, 0 < lams k)
    (hlam_tend : Tendsto lams atTop (𝓝 lam_inf))
    {M : ℝ} (hM : 0 ≤ M) (g : Lp ℝ 1 (volume : Measure ℝ))
    (hg_bdd : ∀ᵐ x, |(g : ℝ → ℝ) x| ≤ M) (w_lim : Lp ℝ 1 (volume : Measure ℝ))
    (hw_uniq : ∀ w : ℝ → ℝ, Integrable w → (∀ᵐ x, |w x| ≤ M) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∃ R > 0, ∀ x, R ≤ |x| → φ x = 0) →
        ∫ x, (w x * φ x - lam_inf * Ψ_inf (w x) * deriv (deriv φ) x) = ∫ x, (g : ℝ → ℝ) x * φ x) →
      w =ᵐ[volume] (w_lim : ℝ → ℝ)) :
    Tendsto (fun k ↦ filtrationResolvent1D (Ψs k) (lams k) g) atTop (𝓝 w_lim) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hlam_ns : Tendsto (lams ∘ ns) atTop (𝓝 lam_inf) := hlam_tend.comp hns
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 hlam_ns 1 one_pos
  let s₀ := Finset.range (K₀ + 1)
  set Llam : ℝ := max (|lam_inf| + 1)
    (s₀.sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ K₀)⟩ (lams ∘ ns))
  have hLlam : ∀ k, lams (ns k) ≤ Llam := fun k ↦ by
    by_cases hk : k ≤ K₀
    · exact (Finset.le_sup' (lams ∘ ns) (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)
    · have hlt : dist (lams (ns k)) lam_inf < 1 := hK₀ k (by omega)
      rw [Real.dist_eq] at hlt
      exact (by linarith [(abs_lt.1 hlt).2, le_abs_self lam_inf] :
        lams (ns k) ≤ |lam_inf| + 1).trans (le_max_left _ _)
  have h1 : Tendsto (fun k ↦ |Ψs (ns k) (-M) - Ψs (ns k) 0|) atTop
      (𝓝 |Ψ_inf (-M) - Ψ_inf 0|) :=
    (((hΨ_tend (-M)).comp hns).sub ((hΨ_tend 0).comp hns)).abs
  have h2 : Tendsto (fun k ↦ |Ψs (ns k) M - Ψs (ns k) 0|) atTop
      (𝓝 |Ψ_inf M - Ψ_inf 0|) :=
    (((hΨ_tend M).comp hns).sub ((hΨ_tend 0).comp hns)).abs
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 (h1.max h2) 1 one_pos
  let s₁ := Finset.range (K₁ + 1)
  let psiAmp := fun k ↦ max |Ψs (ns k) (-M) - Ψs (ns k) 0| |Ψs (ns k) M - Ψs (ns k) 0|
  set LΨ : ℝ := max (max |Ψ_inf (-M) - Ψ_inf 0| |Ψ_inf M - Ψ_inf 0| + 1)
    (s₁.sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ K₁)⟩ psiAmp)
  have hLΨ : ∀ k, psiAmp k ≤ LΨ := fun k ↦ by
    by_cases hk : k ≤ K₁
    · exact (Finset.le_sup' psiAmp (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)
    · have hlt := hK₁ k (by omega)
      rw [Real.dist_eq] at hlt
      exact (by linarith [(abs_lt.1 hlt).2] :
        psiAmp k ≤ max |Ψ_inf (-M) - Ψ_inf 0| |Ψ_inf M - Ψ_inf 0| + 1).trans (le_max_left _ _)
  have hLlam_nn : 0 ≤ Llam := (hlams_pos (ns 0)).le.trans (hLlam 0)
  have hLΨ_nn : 0 ≤ LΨ := (le_max_of_le_left (abs_nonneg _)).trans (hLΨ 0)
  let vs : ℕ → ℝ → ℝ := fun k ↦ (filtrationResolvent1D (Ψs (ns k)) (lams (ns k)) g : ℝ → ℝ)
  have hv_sol : ∀ k, IsFiltrationResolventSol1D (Ψs (ns k)) (lams (ns k)) g (vs k) := fun k ↦
    filtrationResolvent1D_pde (hΨs_c (ns k)) (hΨs_m (ns k)) (hlams_pos (ns k)) ⟨M, hg_bdd⟩
  have hv_bdd : ∀ k, ∀ᵐ x, |vs k x| ≤ M := fun k ↦ by
    have hb := bddResolvent_eq_of_sol (hΨs_c (ns k)) (hΨs_m (ns k)) hM (hlams_pos (ns k))
      hg_bdd (hv_sol k)
    filter_upwards [(bddResolvent_spec (hΨs_c (ns k)) (hΨs_m (ns k)) hM (hlams_pos (ns k))
      g hg_bdd).2.1] with x hx
    dsimp only [vs]; rw [← hb]; exact hx
  have hv_L1 : ∀ k, ∫ x, |vs k x| ≤ ∫ x, |(g : ℝ → ℝ) x| := fun k ↦ by
    have h0 : filtrationResolvent1D (Ψs (ns k)) (lams (ns k)) 0 = 0 :=
      filtrationResolvent1D_eq_of_sol (hΨs_c (ns k)) (hΨs_m (ns k)) (hlams_pos (ns k))
        ⟨0, (Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)).mono fun _ h ↦ by
          rw [h, Pi.zero_apply, abs_zero]⟩
        (isFiltrationResolventSol1D_zero (Ψs (ns k)) (lams (ns k)))
    have hnorm := filtrationResolvent1D_norm_sub_le (hΨs_c (ns k)) (hΨs_m (ns k))
      (hlams_pos (ns k)) g 0
    rw [h0, sub_zero, sub_zero, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm] at hnorm
    simpa only [Real.norm_eq_abs] using hnorm
  have hv_trans : ∀ k (h : ℝ), ∫ x, |vs k (x + h) - vs k x| ≤
      ∫ x, |(g : ℝ → ℝ) (x + h) - g x| := fun k h ↦ by
    have hb := bddResolvent_eq_of_sol (hΨs_c (ns k)) (hΨs_m (ns k)) hM (hlams_pos (ns k))
      hg_bdd (hv_sol k)
    simpa only [vs, ← hb] using bddResolvent_translate_le (hΨs_c (ns k)) (hΨs_m (ns k)) hM
      (hlams_pos (ns k)) g hg_bdd h
  have hv_tail : ∀ k {R : ℝ}, 0 < R →
      ∫ x in {x : ℝ | 2 * R ≤ |x|}, |vs k x| ≤
        2 * (∫ x in {x : ℝ | R < |x|}, |(g : ℝ → ℝ) x|) +
          (2 * Llam * LΨ) * ∫ x, |deriv (deriv (smoothCutoff R)) x| := fun k {R} hR ↦ by
    have hb := bddResolvent_eq_of_sol (hΨs_c (ns k)) (hΨs_m (ns k)) hM (hlams_pos (ns k))
      hg_bdd (hv_sol k)
    have ht := bddResolvent_tail_le (hΨs_c (ns k)) (hΨs_m (ns k)) hM (hlams_pos (ns k))
      g hg_bdd hR
    rw [hb] at ht
    have hmul : 2 * lams (ns k) * psiAmp k ≤ 2 * Llam * LΨ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hLlam k) (by norm_num)) (hLΨ k)
        (le_max_of_le_left (abs_nonneg _)) (by positivity)
    exact ht.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hmul (integral_nonneg fun _ ↦ abs_nonneg _)))
  have hkr := kolmogorovRiesz_hyps_of_resolvent_bounds g vs
    (fun k ↦ (hv_sol k).1) hv_L1 hv_trans (by positivity) hv_tail
  have hUnif : TendstoUniformlyOn (fun k ↦ Ψs (ns k)) Ψ_inf atTop (Icc (-M) M) :=
    tendstoUniformlyOn_of_monotone_tendsto (fun k ↦ hΨs_m (ns k)) hΨc
      (fun r ↦ (hΨ_tend r).comp hns) hM
  obtain ⟨w, hw_int, ⟨σ, _, htend_w⟩, hw_bdd, hpde⟩ := exists_subseq_pde_of_seq
    (fun k ↦ Ψs (ns k)) Ψ_inf (fun k ↦ hΨs_c (ns k)) hΨc hUnif
    (lams ∘ ns) lam_inf hlam_ns (fun _ ↦ (g : ℝ → ℝ)) (g : ℝ → ℝ)
    (fun _ ↦ memLp_one_iff_integrable.1 (Lp.memLp g))
    (memLp_one_iff_integrable.1 (Lp.memLp g)) (by simp)
    vs (fun k ↦ (hv_sol k).1) hv_bdd hkr.1 hkr.2.1 hkr.2.2
    (fun k φ hφ hsupp ↦ (hv_sol k).2.2 φ hφ hsupp)
  have hae := hw_uniq w hw_int hw_bdd hpde
  refine ⟨σ, tendsto_Lp_one_iff_integral_abs.2 ?_⟩
  exact htend_w.congr fun k ↦ MeasureTheory.integral_congr_ae (hae.mono fun x hx ↦ by
    dsimp only [Function.comp_def, vs]; rw [hx])

private lemma tendsto_filtrationResolvent1D_nhdsWithin_zero {Ψ : ℝ → ℝ}
    (hΨc : Continuous Ψ) (hΨm : Monotone Ψ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    Tendsto (fun lam ↦ filtrationResolvent1D Ψ lam f) (𝓝[>] 0) (𝓝 f) := by
  have hbdd : ∀ {M : ℝ}, 0 ≤ M → ∀ (g : Lp ℝ 1 (volume : Measure ℝ)),
      (∀ᵐ x, |(g : ℝ → ℝ) x| ≤ M) →
      Tendsto (fun lam ↦ filtrationResolvent1D Ψ lam g) (𝓝[>] 0) (𝓝 g) := by
    intro M hM g hg_bdd
    refine tendsto_of_subseq_tendsto fun lams hlams ↦ ?_
    have hlams_pos : ∀ᶠ k in atTop, 0 < lams k := hlams eventually_mem_nhdsWithin
    have hlams_tend : Tendsto lams atTop (𝓝 0) := (tendsto_nhdsWithin_iff.1 hlams).1
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hlams_pos
    have ht := tendsto_bddResolvent_seq (fun _ ↦ Ψ) Ψ (fun _ ↦ hΨc) (fun _ ↦ hΨm) hΨc
      (fun _ ↦ tendsto_const_nhds) (fun k ↦ lams (k + K₀)) 0
      (fun k ↦ hK₀ (k + K₀) (Nat.le_add_left _ _))
      (hlams_tend.comp (tendsto_add_atTop_nat K₀)) hM g hg_bdd g
      (fun w hw_int _ hpde ↦ by
        have hg_int := memLp_one_iff_integrable.1 (Lp.memLp g)
        refine (ae_eq_zero_of_forall_integral_mul_contDiff_compact (hw_int.sub hg_int)
          fun φ hφ ⟨R, hR, hsupp⟩ ↦ ?_).mono fun _ hx ↦ sub_eq_zero.1 hx
        have h1 := integrable_mul_compact_of_integrable hw_int hφ.continuous hsupp
        have h2 := integrable_mul_compact_of_integrable hg_int hφ.continuous hsupp
        rw [show (fun x ↦ (w - (g : ℝ → ℝ)) x * φ x) = fun x ↦ w x * φ x - g x * φ x from
          funext fun _ ↦ by simp only [Pi.sub_apply]; ring, integral_sub h1 h2]
        have hp := hpde φ hφ ⟨R, hR, hsupp⟩
        simp only [zero_mul, sub_zero] at hp; linarith)
    exact ⟨fun k ↦ k + K₀, ht⟩
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_truncLp f) (ε / 3) (by positivity)
  have htr : Tendsto (fun lam ↦ filtrationResolvent1D Ψ lam (truncLp N f))
      (𝓝[>] 0) (𝓝 (truncLp N f)) :=
    hbdd (Nat.cast_nonneg N) (truncLp N f) (truncLp_ae_abs_le N f)
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.tendsto_nhdsWithin_nhds.1 htr (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun {lam} hlam_pos hlam_dist ↦ ?_⟩
  have h1 := filtrationResolvent1D_norm_sub_le hΨc hΨm hlam_pos f (truncLp N f)
  rw [norm_sub_rev f (truncLp N f)] at h1
  have h2 : dist (filtrationResolvent1D Ψ lam (truncLp N f)) (truncLp N f) < ε / 3 :=
    hδ_bd hlam_pos hlam_dist
  have h3 : dist (truncLp N f) f < ε / 3 := by simpa [dist_comm] using hN N le_rfl
  rw [dist_eq_norm] at h2 h3 ⊢
  calc ‖filtrationResolvent1D Ψ lam f - f‖
      ≤ ‖filtrationResolvent1D Ψ lam f - filtrationResolvent1D Ψ lam (truncLp N f)‖ +
          ‖filtrationResolvent1D Ψ lam (truncLp N f) - truncLp N f‖ + ‖truncLp N f - f‖ := by
        linarith [norm_sub_le_norm_sub_add_norm_sub
          (filtrationResolvent1D Ψ lam f) (filtrationResolvent1D Ψ lam (truncLp N f))
          (truncLp N f),
          norm_sub_le_norm_sub_add_norm_sub
          (filtrationResolvent1D Ψ lam f) (truncLp N f) f]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- The accretive domain `accretiveDomain (filtrationResolvent1D Ψ)` is dense in `Lp ℝ 1 volume`.
-/
theorem closure_accretiveDomain_filtrationResolvent1D {Ψ : ℝ → ℝ}
    (hΨc : Continuous Ψ) (hΨm : Monotone Ψ) :
    closure (accretiveDomain (filtrationResolvent1D Ψ)) = Set.univ := by
  ext f
  refine ⟨fun _ ↦ trivial, fun _ ↦ mem_closure_iff_seq_limit.2 ?_⟩
  refine ⟨fun n : ℕ ↦ filtrationResolvent1D Ψ ((n : ℝ) + 1)⁻¹ f,
    fun n ↦ (isAccretiveResolvent_filtrationResolvent1D hΨc hΨm).resolvent_mem_accretiveDomain
      (by positivity : 0 < ((n : ℝ) + 1)⁻¹) f, ?_⟩
  refine (tendsto_filtrationResolvent1D_nhdsWithin_zero hΨc hΨm f).comp ?_
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    (Eventually.of_forall fun n ↦ (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹))

/-- Crandall–Bénilan resolvent stability: pointwise convergence of continuous monotone functions
`Ψs k → Ψ_inf`, `lams k → lam_inf > 0`, and `fs k → f` in `L¹(ℝ)` imply convergence of
`filtrationResolvent1D (Ψs k) (lams k) (fs k) → filtrationResolvent1D Ψ_inf lam_inf f` in `L¹(ℝ)`.
-/
theorem tendsto_filtrationResolvent1D {Ψs : ℕ → ℝ → ℝ} {Ψ_inf : ℝ → ℝ}
    (hΨs_c : ∀ k, Continuous (Ψs k)) (hΨs_m : ∀ k, Monotone (Ψs k))
    (hΨc : Continuous Ψ_inf) (hΨm : Monotone Ψ_inf)
    (hΨ_tend : ∀ r, Tendsto (fun k ↦ Ψs k r) atTop (𝓝 (Ψ_inf r)))
    {lams : ℕ → ℝ} {lam_inf : ℝ} (hlams_pos : ∀ k, 0 < lams k) (hlam_pos : 0 < lam_inf)
    (hlam_tend : Tendsto lams atTop (𝓝 lam_inf))
    {fs : ℕ → Lp ℝ 1 (volume : Measure ℝ)} {f : Lp ℝ 1 (volume : Measure ℝ)}
    (hf_tend : Tendsto fs atTop (𝓝 f)) :
    Tendsto (fun k ↦ filtrationResolvent1D (Ψs k) (lams k) (fs k)) atTop
      (𝓝 (filtrationResolvent1D Ψ_inf lam_inf f)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_truncLp f) (ε / 4) (by positivity)
  have htr : Tendsto (fun k ↦ filtrationResolvent1D (Ψs k) (lams k) (truncLp N f)) atTop
      (𝓝 (filtrationResolvent1D Ψ_inf lam_inf (truncLp N f))) :=
    tendsto_bddResolvent_seq Ψs Ψ_inf hΨs_c hΨs_m hΨc hΨ_tend lams lam_inf hlams_pos
      hlam_tend (Nat.cast_nonneg N) (truncLp N f) (truncLp_ae_abs_le N f)
      (filtrationResolvent1D Ψ_inf lam_inf (truncLp N f))
      (fun w hw_int hw_bdd hpde ↦
        ((filtrationResolvent1D_pde hΨc hΨm hlam_pos ⟨N, truncLp_ae_abs_le N f⟩).ae_eq hΨc hΨm
          hlam_pos ⟨hw_int, ⟨N, hw_bdd⟩, hpde⟩).symm)
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 htr (ε / 4) (by positivity)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1 hf_tend (ε / 4) (by positivity)
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have h1 := filtrationResolvent1D_norm_sub_le (hΨs_c k) (hΨs_m k)
    (hlams_pos k) (fs k) (truncLp N f)
  have h2 : dist (filtrationResolvent1D (Ψs k) (lams k) (truncLp N f))
      (filtrationResolvent1D Ψ_inf lam_inf (truncLp N f)) < ε / 4 :=
    hK₁ k (le_trans (le_max_left _ _) hk)
  have h3 := filtrationResolvent1D_norm_sub_le hΨc hΨm hlam_pos (truncLp N f) f
  have h4 : dist (fs k) f < ε / 4 := hK₂ k (le_trans (le_max_right _ _) hk)
  have h5 : dist (truncLp N f) f < ε / 4 := by simpa [dist_comm] using hN N le_rfl
  rw [dist_eq_norm] at h2 h4 h5 ⊢
  have hf_tr : ‖fs k - truncLp N f‖ < ε / 2 := by
    calc ‖fs k - truncLp N f‖
        ≤ ‖fs k - f‖ + ‖f - truncLp N f‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 4 + ε / 4 := add_lt_add h4 (by simpa [norm_sub_rev] using h5)
      _ = ε / 2 := by ring
  calc ‖filtrationResolvent1D (Ψs k) (lams k) (fs k) - filtrationResolvent1D Ψ_inf lam_inf f‖
      ≤ ‖filtrationResolvent1D (Ψs k) (lams k) (fs k) -
            filtrationResolvent1D (Ψs k) (lams k) (truncLp N f)‖ +
          ‖filtrationResolvent1D (Ψs k) (lams k) (truncLp N f) -
            filtrationResolvent1D Ψ_inf lam_inf (truncLp N f)‖ +
          ‖filtrationResolvent1D Ψ_inf lam_inf (truncLp N f) -
            filtrationResolvent1D Ψ_inf lam_inf f‖ := by
        linarith [norm_sub_le_norm_sub_add_norm_sub
          (filtrationResolvent1D (Ψs k) (lams k) (fs k))
          (filtrationResolvent1D (Ψs k) (lams k) (truncLp N f))
          (filtrationResolvent1D Ψ_inf lam_inf (truncLp N f)),
          norm_sub_le_norm_sub_add_norm_sub
          (filtrationResolvent1D (Ψs k) (lams k) (fs k))
          (filtrationResolvent1D Ψ_inf lam_inf (truncLp N f))
          (filtrationResolvent1D Ψ_inf lam_inf f)]
    _ < ε / 2 + ε / 4 + ε / 4 := by linarith
    _ = ε := by ring

end FiltrationResolvent

/-! ### 2. Witnesses -/

section Witnesses

/-- Zero-nonlinearity witness: for `Ψ = 0` and `0 < lam`, `filtrationResolvent1D 0 lam f = f`. -/
theorem filtrationResolvent1D_zero_nonlinearity {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 1 (volume : Measure ℝ)) :
    filtrationResolvent1D 0 lam f = f := by
  have hseq : ∀ N : ℕ, filtrationResolvent1D 0 lam (truncLp N f) = truncLp N f := fun N ↦
    filtrationResolvent1D_eq_of_sol continuous_zero monotone_const hlam ⟨N, truncLp_ae_abs_le N f⟩
      ⟨memLp_one_iff_integrable.1 (Lp.memLp (truncLp N f)), ⟨N, truncLp_ae_abs_le N f⟩,
        fun φ _ _ ↦ by simp⟩
  have hcont : Continuous (filtrationResolvent1D 0 lam) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      simpa [dist_eq_norm] using filtrationResolvent1D_norm_sub_le continuous_zero monotone_const
        hlam x y).continuous
  exact tendsto_nhds_unique ((hcont.continuousAt.tendsto.comp (tendsto_truncLp f)).congr hseq)
    (tendsto_truncLp f)

/-- Zero-datum witness: `filtrationResolvent1D Ψ lam 0 = 0` for any continuous monotone `Ψ`. -/
theorem filtrationResolvent1D_zero {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {lam : ℝ} (hlam : 0 < lam) :
    filtrationResolvent1D Ψ lam 0 = 0 :=
  filtrationResolvent1D_eq_of_sol hΨc hΨm hlam
    ⟨0, (Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)).mono fun _ hx ↦ by
      rw [hx, Pi.zero_apply, abs_zero]⟩
    (isFiltrationResolventSol1D_zero Ψ lam)

/-- Nonnegativity preservation witness: `0 ≤ᵐ f` implies `0 ≤ᵐ filtrationResolvent1D Ψ lam f`. -/
theorem filtrationResolvent1D_nonneg_of_nonneg {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {lam : ℝ} (hlam : 0 < lam) {f : Lp ℝ 1 (volume : Measure ℝ)}
    (hf : (0 : ℝ → ℝ) ≤ᵐ[volume] f) :
    (0 : ℝ → ℝ) ≤ᵐ[volume] filtrationResolvent1D Ψ lam f := by
  have h0_le : ((0 : Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) ≤ᵐ[volume] f :=
    (Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)).and hf |>.mono fun _ ⟨h0, h⟩ ↦ by
      rw [h0]; exact h
  have hm := filtrationResolvent1D_mono hΨc hΨm hlam h0_le
  rw [filtrationResolvent1D_zero hΨc hΨm hlam] at hm
  filter_upwards [hm, Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)] with x hx h0
  rw [h0] at hx; exact hx

/-- Concrete nontrivial linear witness: for `Ψ = id`, `lam = 1`, and `w = smoothCutoff 1`,
`filtrationResolvent1D id 1 (w - w'') = w` and `w ≠ 0`. -/
theorem filtrationResolvent1D_linear_witness :
    ∃ (f w : Lp ℝ 1 (volume : Measure ℝ)),
      w ≠ 0 ∧ filtrationResolvent1D id 1 f = w := by
  let wFun : ℝ → ℝ := smoothCutoff 1
  let fFun : ℝ → ℝ := fun x ↦ wFun x - deriv (deriv wFun) x
  have hw_cd : ContDiff ℝ ∞ wFun := contDiff_smoothCutoff 1
  have hdw_cd : ContDiff ℝ ∞ (deriv wFun) := contDiff_deriv_of_contDiff_infty hw_cd
  have hddw_cd : ContDiff ℝ ∞ (deriv (deriv wFun)) := contDiff_deriv_of_contDiff_infty hdw_cd
  have hw_supp : ∀ x, (2 : ℝ) ≤ |x| → wFun x = 0 := fun x hx ↦
    smoothCutoff_eq_zero_of_two_mul_le one_pos (by linarith)
  have hdw_supp : ∀ x, (3 : ℝ) ≤ |x| → deriv wFun x = 0 := fun x hx ↦
    deriv_eq_zero_of_abs_ge hw_supp (by linarith)
  have hddw_supp : ∀ x, (4 : ℝ) ≤ |x| → deriv (deriv wFun) x = 0 := fun x hx ↦
    deriv_eq_zero_of_abs_ge hdw_supp (by linarith)
  have hw_int : Integrable wFun :=
    hw_cd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
        abs_le.1 (lt_of_not_ge fun hle ↦ hx (hw_supp x hle)).le)
  have hf_supp : ∀ x, (4 : ℝ) ≤ |x| → fFun x = 0 := fun x hx ↦ by
    dsimp only [fFun]; rw [hw_supp x (by linarith), hddw_supp x hx, sub_zero]
  have hf_cont : Continuous fFun := hw_cd.continuous.sub hddw_cd.continuous
  have hf_int : Integrable fFun :=
    hf_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
        abs_le.1 (lt_of_not_ge fun hle ↦ hx (hf_supp x hle)).le)
  set wLp : Lp ℝ 1 (volume : Measure ℝ) := (memLp_one_iff_integrable.2 hw_int).toLp wFun
  set fLp : Lp ℝ 1 (volume : Measure ℝ) := (memLp_one_iff_integrable.2 hf_int).toLp fFun
  have hw_ae := (memLp_one_iff_integrable.2 hw_int).coeFn_toLp
  have hf_ae := (memLp_one_iff_integrable.2 hf_int).coeFn_toLp
  obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cont.continuousOn (s := Icc (-4) 4))
  have hf_bdd : ∃ M : ℝ, ∀ᵐ x, |(fLp : ℝ → ℝ) x| ≤ M := ⟨max Bf 0, hf_ae.mono fun x hx ↦ by
    rw [hx]
    by_cases hx4 : |x| ≤ 4
    · exact (Real.norm_eq_abs _ ▸ hBf x (abs_le.1 hx4)).trans (le_max_left _ _)
    · rw [hf_supp x (not_le.1 hx4).le, abs_zero]; exact le_max_right _ _⟩
  have hw_ne : wLp ≠ 0 := by
    intro h0
    have h0' : (wLp : ℝ → ℝ) = ((0 : Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) :=
      congrArg (fun u : Lp ℝ 1 (volume : Measure ℝ) ↦ (u : ℝ → ℝ)) h0
    have hae : wFun =ᵐ[volume] 0 :=
      hw_ae.symm.trans (h0' ▸ Lp.coeFn_zero ℝ 1 (volume : Measure ℝ))
    have hgt : ∀ᵐ x ∂volume.restrict (Ioo (-1 : ℝ) 1), wFun x = 0 := ae_restrict_of_ae hae
    have hne_zero : (volume.restrict (Ioo (-1 : ℝ) 1)) ≠ 0 := by
      rw [ne_eq, Measure.restrict_eq_zero, Real.volume_Ioo]; simp
    have : (ae (volume.restrict (Ioo (-1 : ℝ) 1))).NeBot := ae_neBot.2 hne_zero
    obtain ⟨x, hx1, hx2⟩ := (hgt.and (ae_restrict_mem measurableSet_Ioo)).exists
    have h1 : wFun x = 1 :=
      smoothCutoff_eq_one_of_abs_le one_pos (abs_le.2 ⟨hx2.1.le, hx2.2.le⟩)
    linarith
  have hsol : IsFiltrationResolventSol1D id 1 fLp wLp := by
    refine ⟨memLp_one_iff_integrable.1 (Lp.memLp wLp), ⟨1, hw_ae.mono fun x hx ↦ by
      rw [hx, abs_of_nonneg (smoothCutoff_nonneg 1 x)]
      exact smoothCutoff_le_one 1 x⟩, fun φ hφ ⟨R, hR, hsupp⟩ ↦ ?_⟩
    set L : ℝ := max R 4 + 2; have hL : 0 < L := by positivity
    have hddφ_cont : Continuous (deriv (deriv φ)) :=
      (contDiff_deriv_of_contDiff_infty hφ).continuous_deriv (by simp)
    have hdφ_supp : ∀ x, R + 1 ≤ |x| → deriv φ x = 0 := fun x hx ↦
      deriv_eq_zero_of_abs_ge hsupp hx
    have hddφ_supp : ∀ x, R + 2 ≤ |x| → deriv (deriv φ) x = 0 := fun x hx ↦
      deriv_eq_zero_of_abs_ge hdφ_supp (by linarith)
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -L) (b := L) (u := wFun) (u' := deriv wFun)
      (v := deriv φ) (v' := deriv (deriv φ))
      (fun x _ ↦ (hw_cd.differentiable (by simp) x).hasDerivAt)
      (fun x _ ↦ ((contDiff_deriv_of_contDiff_infty hφ).differentiable (by simp) x).hasDerivAt)
      (hdw_cd.continuous.intervalIntegrable _ _) (hddφ_cont.intervalIntegrable _ _)
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -L) (b := L) (u := deriv wFun) (u' := deriv (deriv wFun))
      (v := φ) (v' := deriv φ)
      (fun x _ ↦ (hdw_cd.differentiable (by simp) x).hasDerivAt)
      (fun x _ ↦ (hφ.differentiable (by simp) x).hasDerivAt)
      (hddw_cd.continuous.intervalIntegrable _ _)
      ((contDiff_deriv_of_contDiff_infty hφ).continuous.intervalIntegrable _ _)
    rw [hw_supp L (by rw [abs_of_pos hL]; linarith [le_max_right R 4]),
      hw_supp (-L) (by rw [abs_neg, abs_of_pos hL]; linarith [le_max_right R 4]),
      zero_mul, zero_mul, sub_self] at hibp1
    rw [hdw_supp L (by rw [abs_of_pos hL]; linarith [le_max_right R 4]),
      hdw_supp (-L) (by rw [abs_neg, abs_of_pos hL]; linarith [le_max_right R 4]),
      zero_mul, zero_mul, sub_self] at hibp2
    have hI : ∫ x, (wFun x * φ x - deriv (deriv wFun) x * φ x) =
        ∫ x, (wFun x * φ x - wFun x * deriv (deriv φ) x) := by
      have h1_eq : ∫ x, (wFun x * φ x - deriv (deriv wFun) x * φ x) =
          ∫ x in (-L)..L, (wFun x * φ x - deriv (deriv wFun) x * φ x) := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_indicator measurableSet_Icc]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Icc (-L) L
        · dsimp only; rw [Set.indicator_of_mem hx]
        · dsimp only; rw [Set.indicator_of_notMem hx]
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          have hLx : L ≤ |x| := by
            rcases hx with hx | hx <;> linarith [neg_le_abs x, le_abs_self x]
          rw [hsupp x (by linarith [le_max_left R 4]), mul_zero, mul_zero, sub_self]
      have h2_eq : ∫ x, (wFun x * φ x - wFun x * deriv (deriv φ) x) =
          ∫ x in (-L)..L, (wFun x * φ x - wFun x * deriv (deriv φ) x) := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_indicator measurableSet_Icc]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Icc (-L) L
        · dsimp only; rw [Set.indicator_of_mem hx]
        · dsimp only; rw [Set.indicator_of_notMem hx]
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          have hLx : L ≤ |x| := by
            rcases hx with hx | hx <;> linarith [neg_le_abs x, le_abs_self x]
          rw [hsupp x (by linarith [le_max_left R 4]),
            hddφ_supp x (by linarith [le_max_left R 4]), mul_zero, sub_self]
      rw [h1_eq, h2_eq,
        intervalIntegral.integral_sub (f := fun x ↦ wFun x * φ x)
          (g := fun x ↦ deriv (deriv wFun) x * φ x)
          ((hw_cd.continuous.mul hφ.continuous).intervalIntegrable _ _)
          ((hddw_cd.continuous.mul hφ.continuous).intervalIntegrable _ _),
        intervalIntegral.integral_sub (f := fun x ↦ wFun x * φ x)
          (g := fun x ↦ wFun x * deriv (deriv φ) x)
          ((hw_cd.continuous.mul hφ.continuous).intervalIntegrable _ _)
          ((hw_cd.continuous.mul hddφ_cont).intervalIntegrable _ _)]
      have hswap : ∫ x in (-L)..L, deriv wFun x * deriv φ x =
          ∫ x in (-L)..L, deriv φ x * deriv wFun x :=
        intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
      linarith
    have hAeL : ∫ x, ((wLp : ℝ → ℝ) x * φ x - 1 * id ((wLp : ℝ → ℝ) x) * deriv (deriv φ) x) =
        ∫ x, (wFun x * φ x - wFun x * deriv (deriv φ) x) :=
      MeasureTheory.integral_congr_ae (hw_ae.mono fun x hx ↦ by
        dsimp only; rw [hx, id_eq, one_mul])
    have hAeR : ∫ x, (fLp : ℝ → ℝ) x * φ x =
        ∫ x, (wFun x * φ x - deriv (deriv wFun) x * φ x) :=
      MeasureTheory.integral_congr_ae (hf_ae.mono fun x hx ↦ by
        dsimp only [fFun] at hx; dsimp only; rw [hx, sub_mul])
    rw [hAeL, hAeR, hI]
  exact ⟨fLp, wLp, hw_ne,
    filtrationResolvent1D_eq_of_sol continuous_id monotone_id one_pos hf_bdd hsol⟩

/-- Sharpness witness for `0 < lam`: at `lam = -1` and `Ψ = id`, the backward Helmholtz equation
`w + w'' = 1_{[-1, 1]}` admits no `L¹ ∩ L^∞` distributional solution. -/
theorem not_isFiltrationResolventSol1D_of_neg_lam :
    ¬ ∃ w : ℝ → ℝ, IsFiltrationResolventSol1D id (-1) (Set.indicator (Icc (-1 : ℝ) 1) 1) w := by
  rintro ⟨w, hw_int, _, hw_pde⟩
  obtain ⟨C₁, C₂, hC₁, hC₂, hbd⟩ := exists_bound_deriv_smoothCutoff
  have hsin : 0 < 2 * Real.sin 1 := by
    have := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
    linarith
  set Iw : ℝ := ∫ x, |w x|
  have hIw : 0 ≤ Iw := integral_nonneg fun _ ↦ abs_nonneg _
  set R : ℝ := max 2 ((2 * C₁ + C₂) * (Iw + 1) / (2 * Real.sin 1) + 1)
  have hR1 : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  have hR0 : 0 < R := by positivity
  let χ : ℝ → ℝ := smoothCutoff R
  let φ : ℝ → ℝ := fun x ↦ χ x * Real.cos x
  have hχ_cd : ContDiff ℝ ∞ χ := contDiff_smoothCutoff R
  have hφ_cd : ContDiff ℝ ∞ φ := hχ_cd.mul Real.contDiff_cos
  have hφ_supp : ∀ x, 2 * R ≤ |x| → φ x = 0 := fun x hx ↦ by
    dsimp only [φ, χ]; rw [smoothCutoff_eq_zero_of_two_mul_le hR0 hx, zero_mul]
  have hd1 : ∀ x, deriv φ x = deriv χ x * Real.cos x - χ x * Real.sin x := fun x ↦ by
    have h1 := ((hχ_cd.differentiable (by simp) x).hasDerivAt).mul (Real.hasDerivAt_cos x)
    have hd := h1.deriv; change deriv φ x = _ at hd; rw [hd]; ring
  have hd2 : ∀ x, deriv (deriv φ) x =
      deriv (deriv χ) x * Real.cos x - 2 * deriv χ x * Real.sin x - χ x * Real.cos x := fun x ↦ by
    rw [show deriv φ = fun y ↦ deriv χ y * Real.cos y - χ y * Real.sin y from funext hd1]
    have hχd : ContDiff ℝ ∞ (deriv χ) := contDiff_deriv_of_contDiff_infty hχ_cd
    have ha := ((hχd.differentiable (by simp) x).hasDerivAt).mul (Real.hasDerivAt_cos x)
    have hb := ((hχ_cd.differentiable (by simp) x).hasDerivAt).mul (Real.hasDerivAt_sin x)
    have hd := (ha.sub hb).deriv
    change deriv (fun y ↦ deriv χ y * Real.cos y - χ y * Real.sin y) x = _ at hd
    rw [hd]; ring
  have hRHS : ∫ x, Set.indicator (Icc (-1 : ℝ) 1) 1 x * φ x = 2 * Real.sin 1 := by
    rw [show (fun x ↦ Set.indicator (Icc (-1 : ℝ) 1) 1 x * φ x) =
        (Icc (-1 : ℝ) 1).indicator Real.cos from funext fun x ↦ by
      by_cases hx : x ∈ Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, one_mul]
        dsimp only [φ, χ]
        rw [smoothCutoff_eq_one_of_abs_le hR0 ((abs_le.2 hx).trans hR1), one_mul]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]]
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sin x)
        (Real.continuous_cos.intervalIntegrable _ _)]
    simp [Real.sin_neg]; ring
  have hpde := hw_pde φ hφ_cd ⟨2 * R, by positivity, hφ_supp⟩
  have hL_eq : ∫ x, (w x * φ x - (-1) * id (w x) * deriv (deriv φ) x) =
      ∫ x, w x * (deriv (deriv χ) x * Real.cos x - 2 * deriv χ x * Real.sin x) := by
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [φ]; rw [id_eq, hd2 x]; ring
  rw [hL_eq, hRHS] at hpde
  have hbd_fn : ∀ x, |deriv (deriv χ) x * Real.cos x - 2 * deriv χ x * Real.sin x| ≤
      (2 * C₁ + C₂) / R := fun x ↦ by
    have h1 := (hbd R hR0).1 x
    have h2 := (hbd R hR0).2 x
    have h2' : |deriv (deriv χ) x| ≤ C₂ / R := h2.trans (by
      rw [sq]; exact div_le_div_of_nonneg_left hC₂ hR0 (le_mul_of_one_le_right hR0.le hR1))
    calc |deriv (deriv χ) x * Real.cos x - 2 * deriv χ x * Real.sin x|
        ≤ |deriv (deriv χ) x * Real.cos x| + |2 * deriv χ x * Real.sin x| := abs_sub _ _
      _ = |deriv (deriv χ) x| * |Real.cos x| + 2 * |deriv χ x| * |Real.sin x| := by
          rw [abs_mul, abs_mul, abs_mul, abs_two]
      _ ≤ |deriv (deriv χ) x| * 1 + 2 * |deriv χ x| * 1 := by
          gcongr <;> [exact Real.abs_cos_le_one x; exact Real.abs_sin_le_one x]
      _ ≤ C₂ / R + 2 * (C₁ / R) := by linarith
      _ = (2 * C₁ + C₂) / R := by ring
  have hint_prod : Integrable (fun x ↦ w x * (deriv (deriv χ) x * Real.cos x -
      2 * deriv χ x * Real.sin x)) :=
    (hw_int.norm.const_mul ((2 * C₁ + C₂) / R)).mono'
      (hw_int.aestronglyMeasurable.mul (((contDiff_deriv_of_contDiff_infty
        (contDiff_deriv_of_contDiff_infty hχ_cd)).continuous.mul Real.continuous_cos).sub
        ((continuous_const.mul (contDiff_deriv_of_contDiff_infty hχ_cd).continuous).mul
          Real.continuous_sin)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm ((2 * C₁ + C₂) / R)]
        exact mul_le_mul_of_nonneg_left (hbd_fn x) (abs_nonneg _))
  have hle_int : 2 * Real.sin 1 ≤ ((2 * C₁ + C₂) / R) * Iw := by
    calc 2 * Real.sin 1 = |∫ x, w x * (deriv (deriv χ) x * Real.cos x -
            2 * deriv χ x * Real.sin x)| := by rw [hpde, abs_of_pos hsin]
      _ ≤ ∫ x, |w x * (deriv (deriv χ) x * Real.cos x - 2 * deriv χ x * Real.sin x)| := by
          simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
            (fun x ↦ w x * (deriv (deriv χ) x * Real.cos x - 2 * deriv χ x * Real.sin x))
      _ ≤ ∫ x, ((2 * C₁ + C₂) / R) * |w x| :=
          integral_mono hint_prod.abs (hw_int.abs.const_mul _) fun x ↦ by
            rw [abs_mul, mul_comm ((2 * C₁ + C₂) / R)]
            exact mul_le_mul_of_nonneg_left (hbd_fn x) (abs_nonneg _)
      _ = ((2 * C₁ + C₂) / R) * Iw := MeasureTheory.integral_const_mul _ _
  have hlt_int : ((2 * C₁ + C₂) / R) * Iw < 2 * Real.sin 1 := by
    have hnum : 0 ≤ 2 * C₁ + C₂ := by positivity
    have hR2 : (2 * C₁ + C₂) * (Iw + 1) / (2 * Real.sin 1) < R :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    calc ((2 * C₁ + C₂) / R) * Iw
        ≤ ((2 * C₁ + C₂) / R) * (Iw + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hnum hR0.le)
      _ = (2 * C₁ + C₂) * (Iw + 1) / R := by ring
      _ < 2 * Real.sin 1 := by
          rw [div_lt_iff₀ hR0]
          exact (div_lt_iff₀ hsin).1 hR2 |>.trans_eq (mul_comm _ _)
  linarith

end Witnesses

end PorousMedium
