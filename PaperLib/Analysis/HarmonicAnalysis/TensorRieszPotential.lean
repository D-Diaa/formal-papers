/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Tensorized One-Dimensional Hardy–Littlewood–Sobolev Inequalities

This module develops the $n$-fold tensorized one-dimensional Riesz potential $I_\alpha^{(n)}$ and
the product Hardy–Littlewood–Sobolev quadratic energy inequalities for singular fractional kernels
$\prod_{j = 1}^n \lvert t_j - s_j \rvert^{2 H_0 - 2}$ in the super-diffusive regime
$\frac{1}{2} < H_0 < 1$.

## Main declarations

* `MeasureTheory.prodRieszPotential`: the $n$-fold tensorized one-dimensional Riesz potential
  $I_\alpha^{(n)} f(s) = \int_{\mathbb{R}^n} (\prod_{j = 1}^n \lvert s_j - t_j \rvert^{\alpha - 1})
  \lVert f(t) \rVert_{\mathrm{e}}\,\mathrm{d}t$ on `Fin n → ℝ`.
* `MeasureTheory.prodRieszPotential_def`, `MeasureTheory.prodRieszPotential_zero`,
  `MeasureTheory.prodRieszPotential_enorm`, `MeasureTheory.prodRieszPotential_const_smul`,
  `MeasureTheory.prodRieszPotential_mono_ae`, `MeasureTheory.prodRieszPotential_congr_ae`,
  `MeasureTheory.measurable_prodRieszPotential`: definitional, algebraic, and measurability API
  for `prodRieszPotential`.
* `MeasureTheory.exists_eLpNorm_prodRieszPotential_le`: boundedness of `prodRieszPotential n α`
  from $L^p(\mathbb{R}^n)$ to $L^q(\mathbb{R}^n)$ with geometric constant $C^n$ whenever
  $0 < \alpha$, $1 < p$, and $\frac{1}{q} = \frac{1}{p} - \alpha$, proved by induction on $n$
  via Minkowski's integral inequality (`TauCeti.lintegral_Lp_lintegral_le`) and the
  one-dimensional Hardy–Littlewood–Sobolev inequality (`TauCeti.exists_eLpNorm_rieszPotential_le`).
* `MeasureTheory.exists_lintegral_rpow_sub_mul_le_eLpNorm`,
  `MeasureTheory.exists_lintegral_rpow_sub_symm_le_eLpNorm`: one-dimensional fractional quadratic
  pairing inequalities on $L^{1 / H_0}(\mathbb{R})$ for $\frac{1}{2} < H_0 < 1$.
* `MeasureTheory.exists_lintegral_Ioi_rpow_sub_mul_le`,
  `MeasureTheory.exists_integral_Ioi_rpow_sub_mul_le`: half-line `(0, ∞)` extended-real and
  Bochner integral specializations for $\frac{1}{2} < H_0 < 1$.
* `MeasureTheory.exists_lintegral_prod_rpow_sub_mul_le_ennreal`: $n$-fold product
  Hardy–Littlewood–Sobolev quadratic inequality on `Fin n → ℝ` with geometric constant $C^n$.
* `MeasureTheory.exists_integral_prod_Ioi_rpow_sub_mul_le`: $n$-fold positive-orthant Bochner
  quadratic inequality on $(0, \infty)^n$ with geometric constant $b^n$.
* `MeasureTheory.lintegral_prod_rpow_sub_zero`,
  `MeasureTheory.lintegral_rpow_sub_indicator_Ioo_pos`,
  `MeasureTheory.lintegral_rpow_sub_indicator_Ioo_lt_top`,
  `MeasureTheory.lintegral_rpow_sub_one_half_eq_top`: zero-dimensional evaluation, indicator
  positivity and finiteness on $(0, 1)$, and critical-exponent divergence at $H_0 = \frac{1}{2}$.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Set Function
open scoped ENNReal NNReal

section TensorizedRieszPotential

/-- The $n$-fold tensorized one-dimensional Riesz potential of order $\alpha$ on `Fin n → ℝ`:
`I_α^{(n)} f (s) = ∫⁻ t, (∏ j : Fin n, ‖s j - t j‖ₑ ^ (α - 1)) * ‖f t‖ₑ`. -/
noncomputable def prodRieszPotential (n : ℕ) (α : ℝ) {F : Type*} [ENorm F]
    (f : (Fin n → ℝ) → F) (s : Fin n → ℝ) : ℝ≥0∞ :=
  ∫⁻ t : Fin n → ℝ, (∏ j : Fin n, ‖s j - t j‖ₑ ^ (α - 1)) * ‖f t‖ₑ

/-- Definitional unfolding of `prodRieszPotential`. -/
theorem prodRieszPotential_def (n : ℕ) (α : ℝ) {F : Type*} [ENorm F]
    (f : (Fin n → ℝ) → F) (s : Fin n → ℝ) :
    prodRieszPotential n α f s =
      ∫⁻ t : Fin n → ℝ, (∏ j : Fin n, ‖s j - t j‖ₑ ^ (α - 1)) * ‖f t‖ₑ :=
  rfl

/-- The tensorized Riesz potential of the zero function vanishes identically. -/
@[simp]
theorem prodRieszPotential_zero (n : ℕ) (α : ℝ) {G : Type*} [TopologicalSpace G]
    [ESeminormedAddMonoid G] (s : Fin n → ℝ) :
    prodRieszPotential n α (0 : (Fin n → ℝ) → G) s = 0 := by
  simp [prodRieszPotential_def]

/-- Replacing a function by its extended norm leaves its tensorized Riesz potential unchanged. -/
@[simp]
theorem prodRieszPotential_enorm (n : ℕ) (α : ℝ) {F : Type*} [ENorm F]
    (f : (Fin n → ℝ) → F) :
    prodRieszPotential n α (fun t ↦ ‖f t‖ₑ) = prodRieszPotential n α f := by
  funext s
  simp [prodRieszPotential_def]

/-- Positive homogeneity of the tensorized Riesz potential under scalar multiplication. -/
@[simp]
theorem prodRieszPotential_const_smul (n : ℕ) (α : ℝ) {𝕜 F : Type*} [NNNorm 𝕜] [ENorm F]
    [SMul 𝕜 F] [ENormSMulClass 𝕜 F] (c : 𝕜) (f : (Fin n → ℝ) → F) (s : Fin n → ℝ) :
    prodRieszPotential n α (c • f) s = ‖c‖ₑ * prodRieszPotential n α f s := by
  rw [prodRieszPotential_def, prodRieszPotential_def, ← lintegral_const_mul' _ _ eNorm_ne_top]
  exact lintegral_congr fun t ↦ by rw [Pi.smul_apply, eNorm_smul, mul_left_comm]

/-- Pointwise almost-everywhere monotonicity of the tensorized Riesz potential. -/
theorem prodRieszPotential_mono_ae {n : ℕ} {α : ℝ} {F F' : Type*} [ENorm F] [ENorm F']
    {f : (Fin n → ℝ) → F} {g : (Fin n → ℝ) → F'}
    (h : ∀ᵐ t ∂(volume : Measure (Fin n → ℝ)), ‖f t‖ₑ ≤ ‖g t‖ₑ) (s : Fin n → ℝ) :
    prodRieszPotential n α f s ≤ prodRieszPotential n α g s :=
  lintegral_mono_ae (h.mono fun _ ht ↦ mul_le_mul_right ht _)

/-- Functions whose extended norms agree almost everywhere have identical tensorized Riesz
potentials. -/
theorem prodRieszPotential_congr_ae {n : ℕ} {α : ℝ} {F F' : Type*} [ENorm F] [ENorm F']
    {f : (Fin n → ℝ) → F} {g : (Fin n → ℝ) → F'}
    (h : ∀ᵐ t ∂(volume : Measure (Fin n → ℝ)), ‖f t‖ₑ = ‖g t‖ₑ) (s : Fin n → ℝ) :
    prodRieszPotential n α f s = prodRieszPotential n α g s :=
  le_antisymm (prodRieszPotential_mono_ae (h.mono fun _ ht ↦ ht.le) s)
    (prodRieszPotential_mono_ae (h.mono fun _ ht ↦ ht.ge) s)

/-- Borel measurability of the tensorized Riesz potential when `t ↦ ‖f t‖ₑ` is measurable. -/
theorem measurable_prodRieszPotential {n : ℕ} {α : ℝ} {F : Type*} [ENorm F]
    {f : (Fin n → ℝ) → F} (hf : Measurable fun t ↦ ‖f t‖ₑ) :
    Measurable (prodRieszPotential n α f) := by
  have hk : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ∏ j : Fin n, ‖z.1 j - z.2 j‖ₑ ^ (α - 1) :=
    Finset.measurable_prod Finset.univ fun j _ ↦ by fun_prop
  rw [funext (prodRieszPotential_def n α f)]
  exact (hk.mul (hf.comp measurable_snd)).lintegral_prod_right'

/-- Helper bundling `Fin.cons` on non-dependent `Fin n → ℝ` tuples. -/
private def finConsReal {n : ℕ} (x₀ : ℝ) (x' : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  @Fin.cons n (fun _ ↦ ℝ) x₀ x'

private theorem measurable_finConsReal (n : ℕ) :
    Measurable fun z : ℝ × (Fin n → ℝ) ↦ finConsReal z.1 z.2 := by
  refine Measurable.of_eval fun j ↦ ?_
  refine Fin.cases ?_ ?_ j
  · exact measurable_fst
  · intro i
    exact (measurable_pi_apply i).comp measurable_snd

private theorem volume_finZero_univ : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
  change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) univ = 1
  rw [Measure.pi_univ]
  simp

/-- In dimension `n = 0`, the tensorized Riesz potential evaluates at the unique point. -/
private theorem prodRieszPotential_zero_dim (α : ℝ) (f : (Fin 0 → ℝ) → ℝ≥0∞)
    (s : Fin 0 → ℝ) :
    prodRieszPotential 0 α f s = f default := by
  rw [prodRieszPotential_def]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, eNorm_eq_self]
  simp_rw [Subsingleton.elim _ default]
  rw [lintegral_const, volume_finZero_univ, mul_one]

/-- Recursive decomposition of `prodRieszPotential (n + 1)` along the first coordinate. -/
private theorem prodRieszPotential_succ {n : ℕ} (α : ℝ) {f : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (s₀ : ℝ) (s' : Fin n → ℝ) :
    prodRieszPotential (n + 1) α f (finConsReal s₀ s') =
      ∫⁻ t₀ : ℝ, ‖s₀ - t₀‖ₑ ^ (α - 1) *
        prodRieszPotential n α (fun t' ↦ f (finConsReal t₀ t')) s' := by
  set e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have hem : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm _
  have he_apply (z : ℝ × (Fin n → ℝ)) : e z = finConsReal z.1 z.2 := by
    ext j
    refine Fin.cases ?_ ?_ j <;> simp [e, finConsReal]
  have hint_meas :
      Measurable fun z : ℝ × (Fin n → ℝ) ↦
        (∏ j : Fin (n + 1), ‖finConsReal s₀ s' j - e z j‖ₑ ^ (α - 1)) * ‖f (e z)‖ₑ :=
    (Finset.measurable_prod Finset.univ fun j _ ↦ by fun_prop).mul (hf.comp e.measurable).eNorm
  rw [prodRieszPotential_def, ← hem.lintegral_comp_emb e.measurableEmbedding,
    Measure.volume_eq_prod, lintegral_prod _ hint_meas.aemeasurable]
  refine lintegral_congr fun t₀ ↦ ?_
  have hinner_meas :
      Measurable fun t' : Fin n → ℝ ↦
        (∏ j : Fin n, ‖s' j - t' j‖ₑ ^ (α - 1)) * ‖f (finConsReal t₀ t')‖ₑ :=
    (Finset.measurable_prod Finset.univ fun j _ ↦ by fun_prop).mul
      (hf.comp ((measurable_finConsReal n).comp (measurable_const.prodMk measurable_id))).eNorm
  rw [prodRieszPotential_def, ← lintegral_const_mul'' _ hinner_meas.aemeasurable]
  refine lintegral_congr fun t' ↦ ?_
  rw [he_apply (t₀, t'), Fin.prod_univ_succ]
  simp [finConsReal, eNorm_eq_self, mul_assoc]

/-- Measurability of the slice `L^r(ℝ^n)` seminorm of a measurable function on `Fin (n + 1) → ℝ`. -/
private theorem measurable_eLpNorm_slice {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hg : Measurable g) {r : ℝ≥0} (hr : 0 < r) :
    Measurable fun x₀ : ℝ ↦ eLpNorm (fun x' : Fin n → ℝ ↦ g (finConsReal x₀ x')) r volume := by
  have hcons := measurable_finConsReal n
  have hpow : Measurable fun x₀ : ℝ ↦ ∫⁻ x' : Fin n → ℝ, g (finConsReal x₀ x') ^ (r : ℝ) :=
    ((hg.comp hcons).pow_const (r : ℝ)).lintegral_prod_right'
  have hrew : (fun x₀ : ℝ ↦ eLpNorm (fun x' : Fin n → ℝ ↦ g (finConsReal x₀ x')) r volume) =
      fun x₀ : ℝ ↦ (∫⁻ x' : Fin n → ℝ, g (finConsReal x₀ x') ^ (r : ℝ)) ^ (1 / (r : ℝ)) := by
    funext x₀
    have hslice : Measurable fun x' : Fin n → ℝ ↦ g (finConsReal x₀ x') :=
      hg.comp (hcons.comp (measurable_const.prodMk measurable_id))
    rw [eLpNorm_nnreal_eq_lintegral hr.ne' hslice.aestronglyMeasurable]
    simp [eNorm_eq_self]
  rw [hrew]
  exact hpow.pow_const _

/-- For a measurable `g : (Fin (n + 1) → ℝ) → ℝ≥0∞` and `0 < r`, the `L^r` seminorm on
`Fin (n + 1) → ℝ` iterates as the `L^r(ℝ)` seminorm of the slice `L^r(ℝ^n)` seminorms. -/
private theorem eLpNorm_succ_eq_eLpNorm_slice {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hg : Measurable g) {r : ℝ≥0} (hr : 0 < r) :
    eLpNorm g r volume =
      eLpNorm (fun x₀ : ℝ ↦ eLpNorm (fun x' : Fin n → ℝ ↦ g (finConsReal x₀ x')) r volume) r
        volume := by
  have hr_real : (0 : ℝ) < r := by exact_mod_cast hr
  have hslice_meas (x₀ : ℝ) : Measurable fun x' : Fin n → ℝ ↦ g (finConsReal x₀ x') :=
    hg.comp ((measurable_finConsReal n).comp (measurable_const.prodMk measurable_id))
  set e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have hem : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm _
  have he_apply (z : ℝ × (Fin n → ℝ)) : e z = finConsReal z.1 z.2 := by
    ext j
    refine Fin.cases ?_ ?_ j <;> simp [e, finConsReal]
  rw [eLpNorm_nnreal_eq_lintegral hr.ne' hg.aestronglyMeasurable,
    eLpNorm_nnreal_eq_lintegral hr.ne' (measurable_eLpNorm_slice hg hr).aestronglyMeasurable]
  simp only [eNorm_eq_self]
  congr 1
  have hpow_meas : Measurable fun z : ℝ × (Fin n → ℝ) ↦ g (e z) ^ (r : ℝ) :=
    (hg.comp e.measurable).pow_const _
  rw [← hem.lintegral_comp_emb e.measurableEmbedding, Measure.volume_eq_prod,
    lintegral_prod _ hpow_meas.aemeasurable]
  refine lintegral_congr fun x₀ ↦ ?_
  rw [eLpNorm_nnreal_eq_lintegral hr.ne' (hslice_meas x₀).aestronglyMeasurable]
  simp only [eNorm_eq_self]
  rw [one_div, ENNReal.rpow_inv_rpow hr_real.ne']
  exact lintegral_congr fun x' ↦ by rw [he_apply (x₀, x')]

/-- **Boundedness of the $n$-fold tensorized Riesz potential**: for $0 < \alpha$, $1 < p$, and
$\frac{1}{q} = \frac{1}{p} - \alpha$, there exists $C > 0$ depending only on $\alpha$ and $p$
such that `eLpNorm (prodRieszPotential n α f) q volume ≤ C ^ n * eLpNorm f p volume` for every
dimension $n \in \mathbb{N}$ and every measurable $f : (\mathrm{Fin}\,n \to \mathbb{R}) \to
[0, \infty]$. -/
theorem exists_eLpNorm_prodRieszPotential_le {α : ℝ} (hα₀ : 0 < α)
    {p q : ℝ≥0} (hp : 1 < p) (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - α) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ≥0∞), Measurable f →
      eLpNorm (prodRieszPotential n α f) q volume ≤ (C : ℝ≥0∞) ^ n * eLpNorm f p volume := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (E := ℝ) (F := ℝ≥0∞)
    volume hα₀ hp (by simpa [Module.finrank_self] using hpq)
  refine ⟨C₀ + 1, add_pos_of_nonneg_of_pos C₀.coe_nonneg zero_lt_one, fun n ↦ ?_⟩
  rcases eq_or_ne q 0 with rfl | hq
  · intro f hf
    rw [ENNReal.coe_zero,
      eLpNorm_exponent_zero (measurable_prodRieszPotential hf.eNorm).aestronglyMeasurable]
    exact zero_le
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast pos_iff_ne_zero.2 hq
  have hq_gt_one : (1 : ℝ) < q := by
    have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)
    have hq_inv_lt : (q : ℝ)⁻¹ < 1 := by linarith
    exact lt_of_not_ge fun hle ↦ not_lt_of_ge (inv_anti₀ hq_pos hle) (by simpa using hq_inv_lt)
  induction n with
  | zero =>
    intro f hf
    rw [pow_zero, one_mul, eLpNorm_nnreal_eq_lintegral hq
        (measurable_prodRieszPotential hf.eNorm).aestronglyMeasurable,
      eLpNorm_nnreal_eq_lintegral (zero_lt_one.trans hp).ne' hf.aestronglyMeasurable]
    simp only [eNorm_eq_self, prodRieszPotential_zero_dim]
    simp_rw [Subsingleton.elim _ default]
    simp only [lintegral_const, volume_finZero_univ, mul_one, one_div,
      ENNReal.rpow_rpow_inv hq_pos.ne', ENNReal.rpow_rpow_inv hp_pos.ne', le_rfl]
  | succ n ih =>
    intro f hf
    have hcons := measurable_finConsReal n
    have hf_slice (t₀ : ℝ) : Measurable fun t' : Fin n → ℝ ↦ f (finConsReal t₀ t') :=
      hf.comp (hcons.comp (measurable_const.prodMk measurable_id))
    set F : ℝ → ℝ≥0∞ := fun t₀ ↦ eLpNorm (fun t' : Fin n → ℝ ↦ f (finConsReal t₀ t')) p volume
    have hF_meas : Measurable F := measurable_eLpNorm_slice hf (zero_lt_one.trans hp)
    have hslice_bound (s₀ : ℝ) :
        eLpNorm (fun s' : Fin n → ℝ ↦ prodRieszPotential (n + 1) α f (finConsReal s₀ s')) q volume ≤
          ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) ^ n * TauCeti.rieszPotential volume α F s₀ := by
      have hslice_pot_meas :
          Measurable fun s' : Fin n → ℝ ↦ prodRieszPotential (n + 1) α f (finConsReal s₀ s') :=
        (measurable_prodRieszPotential hf.eNorm).comp
          (hcons.comp (measurable_const.prodMk measurable_id))
      set Φ : (Fin n → ℝ) → ℝ → ℝ≥0∞ := fun s' t₀ ↦
        ‖s₀ - t₀‖ₑ ^ (α - 1) * prodRieszPotential n α (fun t' ↦ f (finConsReal t₀ t')) s'
      have hΦ_meas : Measurable (uncurry Φ) := by
        have hk₁ : Measurable fun z : (Fin n → ℝ) × ℝ ↦ ‖s₀ - z.2‖ₑ ^ (α - 1) := by fun_prop
        have hk₂ : Measurable fun z : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) ↦
            (∏ j : Fin n, ‖z.1.1 j - z.2 j‖ₑ ^ (α - 1)) * f (finConsReal z.1.2 z.2) :=
          (Finset.measurable_prod Finset.univ fun j _ ↦ by fun_prop).mul
            (hf.comp (hcons.comp (measurable_snd.comp measurable_fst |>.prodMk measurable_snd)))
        exact hk₁.mul hk₂.lintegral_prod_right'
      have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := volume) (ν := volume)
        hΦ_meas.aemeasurable hq_gt_one.le
      rw [eLpNorm_nnreal_eq_lintegral hq hslice_pot_meas.aestronglyMeasurable]
      simp only [eNorm_eq_self, prodRieszPotential_succ α hf]
      refine hmink.trans ?_
      rw [TauCeti.rieszPotential_def, Module.finrank_self, Nat.cast_one,
        ← lintegral_const_mul'' _ (by
          have hk : Measurable fun t₀ : ℝ ↦ ‖s₀ - t₀‖ₑ ^ (α - 1) := by fun_prop
          exact (hk.mul hF_meas.eNorm).aemeasurable)]
      refine lintegral_mono fun t₀ ↦ ?_
      have hinner :
          (∫⁻ s' : Fin n → ℝ, Φ s' t₀ ^ (q : ℝ)) ^ (1 / (q : ℝ)) =
            ‖s₀ - t₀‖ₑ ^ (α - 1) *
              eLpNorm (prodRieszPotential n α (fun t' ↦ f (finConsReal t₀ t'))) q volume := by
        simp_rw [Φ, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
        rw [lintegral_const_mul'' _
            ((measurable_prodRieszPotential (hf_slice t₀).eNorm).pow_const _).aemeasurable,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
          ENNReal.rpow_rpow_inv hq_pos.ne',
          eLpNorm_nnreal_eq_lintegral hq
            (measurable_prodRieszPotential (hf_slice t₀).eNorm).aestronglyMeasurable]
        simp [eNorm_eq_self]
      rw [hinner, eNorm_eq_self, mul_left_comm]
      exact mul_le_mul_right (ih _ (hf_slice t₀)) _
    have h_outer_meas :
        Measurable fun s₀ : ℝ ↦
          eLpNorm (fun s' : Fin n → ℝ ↦ prodRieszPotential (n + 1) α f (finConsReal s₀ s')) q
            volume :=
      measurable_eLpNorm_slice (measurable_prodRieszPotential hf.eNorm) hq_pos
    calc
      eLpNorm (prodRieszPotential (n + 1) α f) q volume
          = eLpNorm (fun s₀ : ℝ ↦
              eLpNorm (fun s' : Fin n → ℝ ↦ prodRieszPotential (n + 1) α f (finConsReal s₀ s')) q
                volume) q volume :=
            eLpNorm_succ_eq_eLpNorm_slice (measurable_prodRieszPotential hf.eNorm) hq_pos
      _ ≤ eLpNorm (fun s₀ : ℝ ↦
            ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) ^ n * TauCeti.rieszPotential volume α F s₀) q volume := by
          refine eLpNorm_mono_eNorm h_outer_meas.aestronglyMeasurable fun s₀ ↦ ?_
          simpa [eNorm_eq_self] using hslice_bound s₀
      _ = ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) ^ n * eLpNorm (TauCeti.rieszPotential volume α F) q volume :=
          eLpNorm_const_mul_ennreal_of_pos (by positivity)
      _ ≤ ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) ^ n * (C₀ * eLpNorm F p volume) := by
          gcongr
          exact hC₀ F
      _ ≤ ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) ^ n * (((C₀ + 1 : ℝ≥0) : ℝ≥0∞) * eLpNorm F p volume) := by
          gcongr
          exact_mod_cast le_self_add
      _ = ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) ^ (n + 1) * eLpNorm f p volume := by
          rw [← mul_assoc, ← pow_succ, ← eLpNorm_succ_eq_eLpNorm_slice hf hp_pos]

end TensorizedRieszPotential

section OneDimPairing

/-- Helper computing the `L^{1/H₀}` seminorm of `Ω.indicator (fun x ↦ ENNReal.ofReal |φ x|)`
from the Bochner integral of `|φ x| ^ (1 / H₀)`. -/
private theorem eLpNorm_ofReal_abs_indicator_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Ω : Set α} (hΩ : MeasurableSet Ω) {H₀ : ℝ} (hH₀ : 0 < H₀) {φ : α → ℝ}
    (hφ_meas : Measurable φ) (hφ_int : IntegrableOn (fun x ↦ |φ x| ^ (1 / H₀)) Ω μ) :
    eLpNorm (Ω.indicator fun x ↦ ENNReal.ofReal |φ x|) (ENNReal.ofReal (1 / H₀)) μ =
      ENNReal.ofReal ((∫ x in Ω, |φ x| ^ (1 / H₀) ∂μ) ^ H₀) := by
  have hp_pos : 0 < 1 / H₀ := one_div_pos.2 hH₀
  set p : ℝ≥0 := ⟨1 / H₀, hp_pos.le⟩
  have hp_ofReal : ENNReal.ofReal (1 / H₀) = (p : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  have hp_ne : p ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact hp_pos.ne'
  have hf_meas : Measurable (Ω.indicator fun x ↦ ENNReal.ofReal |φ x|) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hφ_meas)).indicator hΩ
  rw [hp_ofReal, eLpNorm_nnreal_eq_lintegral hp_ne hf_meas.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  have hpow_ind :
      (fun x : α ↦ (Ω.indicator (fun x ↦ ENNReal.ofReal |φ x|) x) ^ (p : ℝ)) =
        Ω.indicator fun x ↦ ENNReal.ofReal (|φ x| ^ (1 / H₀)) := by
    funext x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, indicator_of_mem hx,
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
      rfl
    · rw [indicator_of_notMem hx, indicator_of_notMem hx,
        ENNReal.zero_rpow_of_pos (by exact_mod_cast hp_pos)]
  have hp_inv : 1 / (p : ℝ) = H₀ := by
    change 1 / (1 / H₀) = H₀
    exact one_div_one_div H₀
  rw [hpow_ind, lintegral_indicator hΩ, ← ofReal_integral_eq_lintegral_ofReal hφ_int
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) hH₀.le,
    hp_inv]

/-- Helper converting a finite extended-real double integral bound on a nonnegative jointly
measurable function into a Bochner double integral bound. -/
private theorem integral_integral_nonneg_le_of_lintegral_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [SigmaFinite ν] {K : α → α → ℝ} (hK_meas : Measurable (uncurry K))
    (hK_nonneg : ∀ x y, 0 ≤ K x y) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (K x y) ∂ν ∂ν ≤ ENNReal.ofReal B) :
    ∫ x, ∫ y, K x y ∂ν ∂ν ≤ B := by
  set G : α → ℝ≥0∞ := fun x ↦ ∫⁻ y, ENNReal.ofReal (K x y) ∂ν
  have hG_meas : Measurable G := (ENNReal.measurable_ofReal.comp hK_meas).lintegral_prod_right'
  have hG_ae_lt : ∀ᵐ x ∂ν, G x < ∞ :=
    ae_lt_top hG_meas (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  have hinner_int : ∀ᵐ x ∂ν, Integrable (K x) ν := by
    filter_upwards [hG_ae_lt] with x hx
    refine ⟨(hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simpa [G, Real.eNorm_eq_ofReal (hK_nonneg x _)] using hx
  have hinner_eq : ∀ᵐ x ∂ν, ENNReal.ofReal (∫ y, K x y ∂ν) = G x := by
    filter_upwards [hinner_int] with x hx
    exact ofReal_integral_eq_lintegral_ofReal hx (ae_of_all _ fun y ↦ hK_nonneg x y)
  set g : α → ℝ := fun x ↦ ∫ y, K x y ∂ν
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ integral_nonneg fun y ↦ hK_nonneg x y
  have hg_int : Integrable g ν := by
    refine ⟨AEStronglyMeasurable.integral_prod_right' hK_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hnorm : ∫⁻ x, ‖g x‖ₑ ∂ν = ∫⁻ x, G x ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hinner_eq] with x hx
      rw [Real.eNorm_eq_ofReal (hg_nonneg x), hx]
    rw [hnorm]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  have houter_eq : ENNReal.ofReal (∫ x, g x ∂ν) = ∫⁻ x, G x ∂ν := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg)]
    exact lintegral_congr_ae hinner_eq
  rw [← ENNReal.ofReal_le_ofReal_iff hB, houter_eq]
  exact hbound

/-- **One-dimensional fractional quadratic pairing inequality**: for $\frac{1}{2} < H_0 < 1$,
there exists $C > 0$ depending only on $H_0$ such that for all $f, g : \mathbb{R} \to [0, \infty]$,
`∫⁻ s, ∫⁻ t, ‖s - t‖ₑ ^ (2 * H₀ - 2) * f s * g t ≤ C * ‖f‖_{1/H₀} * ‖g‖_{1/H₀}`. -/
theorem exists_lintegral_rpow_sub_mul_le_eLpNorm {H₀ : ℝ} (hH₀ : 1 / 2 < H₀) (hH₁ : H₀ < 1) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f g : ℝ → ℝ≥0∞,
      ∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖s - t‖ₑ ^ (2 * H₀ - 2) * f s * g t ≤
        C * eLpNorm f (ENNReal.ofReal (1 / H₀)) volume *
          eLpNorm g (ENNReal.ofReal (1 / H₀)) volume := by
  have hH₀_pos : 0 < H₀ := by linarith
  have h1H₀_pos : 0 < 1 - H₀ := sub_pos.2 hH₁
  set p : ℝ≥0 := ⟨1 / H₀, by positivity⟩
  set q : ℝ≥0 := ⟨1 / (1 - H₀), by positivity⟩
  have hp_gt_one : (1 : ℝ) < p := (one_lt_div hH₀_pos).2 hH₁
  have hp_gt_one' : 1 < p := by exact_mod_cast hp_gt_one
  have hpq_conj : ((p : ℝ)).HolderConjugate (q : ℝ) := by
    refine Real.holderConjugate_iff.2 ⟨hp_gt_one, ?_⟩
    change (1 / H₀)⁻¹ + (1 / (1 - H₀))⁻¹ = 1
    rw [one_div, one_div, inv_inv, inv_inv]
    ring
  have hα : 0 < 2 * H₀ - 1 := by linarith
  have hpq_scale : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (2 * H₀ - 1) / Module.finrank ℝ ℝ := by
    change (1 / (1 - H₀))⁻¹ = (1 / H₀)⁻¹ - (2 * H₀ - 1) / Module.finrank ℝ ℝ
    simp only [one_div, inv_inv, Module.finrank_self, Nat.cast_one, div_one]
    ring
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (E := ℝ) (F := ℝ≥0∞)
    volume hα hp_gt_one' hpq_scale
  refine ⟨C₀ + 1, add_pos_of_nonneg_of_pos C₀.coe_nonneg zero_lt_one, fun f g ↦ ?_⟩
  have hp_ofReal : ENNReal.ofReal (1 / H₀) = (p : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [hp_ofReal]
  have hp_ne : p ≠ 0 := (zero_lt_one.trans hp_gt_one').ne'
  have hp_enn_ne : (p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hp_ne
  have hq_ne : q ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact hpq_conj.symm.pos.ne'
  have hC_ne : ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (add_pos_of_nonneg_of_pos C₀.coe_nonneg zero_lt_one).ne'
  rcases eq_or_ne (eLpNorm f p volume) 0 with hf0 | hf0
  · have hfae : f =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hp_enn_ne).1 hf0
    have hlhs : ∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖s - t‖ₑ ^ (2 * H₀ - 2) * f s * g t = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hfae] with s hs
      simp [hs]
    rw [hlhs]
    exact zero_le
  rcases eq_or_ne (eLpNorm g p volume) 0 with hg0 | hg0
  · have hgae : g =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hp_enn_ne).1 hg0
    have hlhs : ∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖s - t‖ₑ ^ (2 * H₀ - 2) * f s * g t = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun s ↦ ?_)
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hgae] with t ht
      simp [ht]
    rw [hlhs]
    exact zero_le
  by_cases hfm : AEStronglyMeasurable f volume
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hfm, ENNReal.mul_top hC_ne, ENNReal.top_mul hg0]
    exact le_top
  by_cases hgm : AEStronglyMeasurable g volume
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hgm, ENNReal.mul_top (mul_ne_zero hC_ne hf0)]
    exact le_top
  have hinner (s : ℝ) :
      ∫⁻ t : ℝ, ‖s - t‖ₑ ^ (2 * H₀ - 2) * f s * g t =
        f s * TauCeti.rieszPotential volume (2 * H₀ - 1) g s := by
    have hrew : (fun t : ℝ ↦ ‖s - t‖ₑ ^ (2 * H₀ - 2) * f s * g t) =
        fun t : ℝ ↦ f s * (‖s - t‖ₑ ^ (2 * H₀ - 1 - Module.finrank ℝ ℝ) * ‖g t‖ₑ) := by
      funext t
      have hexp : 2 * H₀ - 2 = 2 * H₀ - 1 - Module.finrank ℝ ℝ := by
        simp [Module.finrank_self]
        ring
      rw [hexp, eNorm_eq_self]
      ring
    rw [hrew, lintegral_const_mul'' _ (by
      have hk : Measurable fun t : ℝ ↦ ‖s - t‖ₑ ^ (2 * H₀ - 1 - Module.finrank ℝ ℝ) := by fun_prop
      exact hk.aemeasurable.mul hgm.aemeasurable.eNorm), TauCeti.rieszPotential_def]
  simp_rw [hinner]
  calc
    ∫⁻ s : ℝ, f s * TauCeti.rieszPotential volume (2 * H₀ - 1) g s
        ≤ (∫⁻ s : ℝ, f s ^ (p : ℝ)) ^ (1 / (p : ℝ)) *
            (∫⁻ s : ℝ, TauCeti.rieszPotential volume (2 * H₀ - 1) g s ^ (q : ℝ)) ^ (1 / (q : ℝ)) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq_conj hfm.aemeasurable
            (TauCeti.aemeasurable_rieszPotential hgm.aemeasurable.eNorm)
    _ = eLpNorm f p volume * eLpNorm (TauCeti.rieszPotential volume (2 * H₀ - 1) g) q volume := by
          rw [eLpNorm_nnreal_eq_lintegral hp_ne hfm,
            eLpNorm_nnreal_eq_lintegral hq_ne
              (TauCeti.aemeasurable_rieszPotential hgm.aemeasurable.eNorm).aestronglyMeasurable]
          simp [eNorm_eq_self]
    _ ≤ eLpNorm f p volume * (C₀ * eLpNorm g p volume) := by
          gcongr
          exact hC₀ g
    _ = (C₀ : ℝ≥0∞) * eLpNorm f p volume * eLpNorm g p volume := by ring
    _ ≤ ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) * eLpNorm f p volume * eLpNorm g p volume := by
          gcongr
          exact_mod_cast le_self_add

/-- Symmetric whole-space specialization of the one-dimensional fractional quadratic pairing
inequality for $\frac{1}{2} < H_0 < 1$. -/
theorem exists_lintegral_rpow_sub_symm_le_eLpNorm {H₀ : ℝ} (hH₀ : 1 / 2 < H₀) (hH₁ : H₀ < 1) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : ℝ → ℝ≥0∞,
      ∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖t - s‖ₑ ^ (2 * H₀ - 2) * f t * f s ≤
        C * eLpNorm f (ENNReal.ofReal (1 / H₀)) volume ^ (2 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_lintegral_rpow_sub_mul_le_eLpNorm hH₀ hH₁
  refine ⟨C, hC_pos, fun f ↦ ?_⟩
  have hrew :
      (∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖t - s‖ₑ ^ (2 * H₀ - 2) * f t * f s) =
        ∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖s - t‖ₑ ^ (2 * H₀ - 2) * f s * f t := by
    refine lintegral_congr fun s ↦ lintegral_congr fun t ↦ ?_
    rw [eNorm_sub_rev t s]
    ring
  rw [hrew]
  calc
    ∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖s - t‖ₑ ^ (2 * H₀ - 2) * f s * f t
        ≤ C * eLpNorm f (ENNReal.ofReal (1 / H₀)) volume *
            eLpNorm f (ENNReal.ofReal (1 / H₀)) volume := hC f f
    _ = C * eLpNorm f (ENNReal.ofReal (1 / H₀)) volume ^ (2 : ℝ) := by
          rw [mul_assoc, ← sq, ENNReal.rpow_two]

/-- Half-line `(0, ∞)` extended-real specialization of the one-dimensional fractional quadratic
pairing inequality for $\frac{1}{2} < H_0 < 1$. -/
theorem exists_lintegral_Ioi_rpow_sub_mul_le {H₀ : ℝ} (hH₀ : 1 / 2 < H₀) (hH₁ : H₀ < 1) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f g : ℝ → ℝ≥0∞,
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ),
        ‖t - s‖ₑ ^ (2 * H₀ - 2) * f t * g s ≤
        C * eLpNorm f (ENNReal.ofReal (1 / H₀)) (volume.restrict (Set.Ioi (0 : ℝ))) *
          eLpNorm g (ENNReal.ofReal (1 / H₀)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_lintegral_rpow_sub_mul_le_eLpNorm hH₀ hH₁
  refine ⟨C, hC_pos, fun f g ↦ ?_⟩
  set I : Set ℝ := Set.Ioi 0
  have hI : MeasurableSet I := measurableSet_Ioi
  have hlhs :
      ∫⁻ s in I, ∫⁻ t in I, ‖t - s‖ₑ ^ (2 * H₀ - 2) * f t * g s =
        ∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖s - t‖ₑ ^ (2 * H₀ - 2) * I.indicator g s * I.indicator f t := by
    rw [← lintegral_indicator hI]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ I
    · rw [indicator_of_mem hs, ← lintegral_indicator hI]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t ∈ I
      · simp only [indicator_of_mem hs, indicator_of_mem ht, eNorm_sub_rev t s]
        ring
      · simp [indicator_of_notMem ht]
    · simp [indicator_of_notMem hs]
  rw [hlhs, ← eLpNorm_indicator_eq_eLpNorm_restrict hI.nullMeasurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict hI.nullMeasurableSet, mul_right_comm]
  exact hC (I.indicator g) (I.indicator f)

/-- Half-line `(0, ∞)` Bochner integral specialization of the one-dimensional fractional quadratic
pairing inequality for $\frac{1}{2} < H_0 < 1$. -/
theorem exists_integral_Ioi_rpow_sub_mul_le {H₀ : ℝ} (hH₀ : 1 / 2 < H₀) (hH₁ : H₀ < 1) :
    ∃ b > 0, ∀ φ : ℝ → ℝ, Measurable φ → IntegrableOn (fun t ↦ |φ t| ^ (1 / H₀)) (Set.Ioi 0) →
      ∫ s in Set.Ioi 0, ∫ t in Set.Ioi 0, |t - s| ^ (2 * H₀ - 2) * |φ t| * |φ s| ≤
        b * (∫ t in Set.Ioi 0, |φ t| ^ (1 / H₀)) ^ (2 * H₀) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_lintegral_rpow_sub_mul_le_eLpNorm hH₀ hH₁
  have hH₀_pos : 0 < H₀ := by linarith
  refine ⟨(C : ℝ), NNReal.coe_pos.2 hC_pos, fun φ hφ_meas hφ_int ↦ ?_⟩
  set I : Set ℝ := Set.Ioi 0
  have hI : MeasurableSet I := measurableSet_Ioi
  set ν : Measure ℝ := volume.restrict I
  set f : ℝ → ℝ≥0∞ := I.indicator fun t ↦ ENNReal.ofReal |φ t|
  have hnorm_eq := eLpNorm_ofReal_abs_indicator_eq hI hH₀_pos hφ_meas hφ_int
  have hK_meas : Measurable (uncurry fun s t : ℝ ↦ |t - s| ^ (2 * H₀ - 2) * |φ t| * |φ s|) := by
    fun_prop
  have hK_nonneg : ∀ s t : ℝ, 0 ≤ |t - s| ^ (2 * H₀ - 2) * |φ t| * |φ s| := fun s t ↦ by
    positivity
  have hint_nonneg : 0 ≤ ∫ t in I, |φ t| ^ (1 / H₀) :=
    integral_nonneg fun t ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hB_nonneg : 0 ≤ (C : ℝ) * (∫ t in I, |φ t| ^ (1 / H₀)) ^ (2 * H₀) := by positivity
  have hlint_bound :
      ∫⁻ s in I, ∫⁻ t in I, ENNReal.ofReal (|t - s| ^ (2 * H₀ - 2) * |φ t| * |φ s|) ≤
        ENNReal.ofReal ((C : ℝ) * (∫ t in I, |φ t| ^ (1 / H₀)) ^ (2 * H₀)) := by
    have hae_eq {s : ℝ} (hs : s ∈ I) :
        ∀ᵐ t ∂ν, ENNReal.ofReal (|t - s| ^ (2 * H₀ - 2) * |φ t| * |φ s|) =
          ‖s - t‖ₑ ^ (2 * H₀ - 2) * f s * f t := by
      have hne : ∀ᵐ t ∂ν, t ≠ s := by
        rw [ae_iff]
        push Not
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le
      filter_upwards [hne, ae_restrict_mem hI] with t ht htI
      have hpos : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 (Ne.symm ht))
      have hdist : ENNReal.ofReal (|t - s| ^ (2 * H₀ - 2)) = ‖s - t‖ₑ ^ (2 * H₀ - 2) := by
        rw [abs_sub_comm, ← ENNReal.ofReal_rpow_of_pos hpos, ← Real.eNorm_eq_ofReal hpos.le,
          Real.eNorm_abs]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), hdist]
      simp only [f, indicator_of_mem hs, indicator_of_mem htI]
      ring
    have hrew :
        ∫⁻ s in I, ∫⁻ t in I, ENNReal.ofReal (|t - s| ^ (2 * H₀ - 2) * |φ t| * |φ s|) =
          ∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖s - t‖ₑ ^ (2 * H₀ - 2) * f s * f t := by
      rw [← lintegral_indicator hI]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ I
      · rw [indicator_of_mem hs, lintegral_congr_ae (hae_eq hs), ← lintegral_indicator hI]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ I
        · simp [f, indicator_of_mem hs, indicator_of_mem ht]
        · simp [f, indicator_of_notMem ht]
      · simp [f, indicator_of_notMem hs]
    rw [hrew]
    calc
      ∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖s - t‖ₑ ^ (2 * H₀ - 2) * f s * f t
          ≤ C * eLpNorm f (ENNReal.ofReal (1 / H₀)) volume *
              eLpNorm f (ENNReal.ofReal (1 / H₀)) volume := hC f f
      _ = ENNReal.ofReal ((C : ℝ) * (∫ t in I, |φ t| ^ (1 / H₀)) ^ (2 * H₀)) := by
            rw [hnorm_eq, mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hint_nonneg _),
              ← Real.rpow_add_of_nonneg hint_nonneg hH₀_pos.le hH₀_pos.le, ← two_mul,
              ← ENNReal.ofReal_coe_nnreal (p := C), ← ENNReal.ofReal_mul C.coe_nonneg]
  exact integral_integral_nonneg_le_of_lintegral_le hK_meas hK_nonneg hB_nonneg hlint_bound

end OneDimPairing

section ProductPairing

/-- **$n$-fold product Hardy–Littlewood–Sobolev quadratic inequality**: for $\frac{1}{2} < H_0 < 1$,
there exists $C > 0$ depending only on $H_0$ such that for every $n \in \mathbb{N}$ and all
measurable $f, g : (\mathrm{Fin}\,n \to \mathbb{R}) \to [0, \infty]$,
`∫⁻ s, ∫⁻ t, (∏ j, ‖t j - s j‖ₑ ^ (2 * H₀ - 2)) * f t * g s ≤ C ^ n * ‖f‖_{1/H₀} * ‖g‖_{1/H₀}`. -/
theorem exists_lintegral_prod_rpow_sub_mul_le_ennreal {H₀ : ℝ} (hH₀ : 1 / 2 < H₀) (hH₁ : H₀ < 1) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (n : ℕ) (f g : (Fin n → ℝ) → ℝ≥0∞),
      Measurable f → Measurable g →
      ∫⁻ s : Fin n → ℝ, ∫⁻ t : Fin n → ℝ,
        (∏ j : Fin n, ‖t j - s j‖ₑ ^ (2 * H₀ - 2)) * f t * g s ≤
        (C : ℝ≥0∞) ^ n * eLpNorm f (ENNReal.ofReal (1 / H₀)) volume *
          eLpNorm g (ENNReal.ofReal (1 / H₀)) volume := by
  have hH₀_pos : 0 < H₀ := by linarith
  have h1H₀_pos : 0 < 1 - H₀ := sub_pos.2 hH₁
  set p : ℝ≥0 := ⟨1 / H₀, by positivity⟩
  set q : ℝ≥0 := ⟨1 / (1 - H₀), by positivity⟩
  have hp_gt_one : (1 : ℝ) < p := (one_lt_div hH₀_pos).2 hH₁
  have hp_gt_one' : 1 < p := by exact_mod_cast hp_gt_one
  have hpq_conj : ((p : ℝ)).HolderConjugate (q : ℝ) := by
    refine Real.holderConjugate_iff.2 ⟨hp_gt_one, ?_⟩
    change (1 / H₀)⁻¹ + (1 / (1 - H₀))⁻¹ = 1
    rw [one_div, one_div, inv_inv, inv_inv]
    ring
  have hα₀ : 0 < 2 * H₀ - 1 := by linarith
  have hpq_scale : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (2 * H₀ - 1) := by
    change (1 / (1 - H₀))⁻¹ = (1 / H₀)⁻¹ - (2 * H₀ - 1)
    rw [one_div, one_div, inv_inv, inv_inv]
    ring
  obtain ⟨C, hC_pos, hC⟩ := exists_eLpNorm_prodRieszPotential_le hα₀ hp_gt_one' hpq_scale
  refine ⟨C, hC_pos, fun n f g hf hg ↦ ?_⟩
  have hp_ofReal : ENNReal.ofReal (1 / H₀) = (p : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [hp_ofReal]
  have hp_ne : p ≠ 0 := (zero_lt_one.trans hp_gt_one').ne'
  have hq_ne : q ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact hpq_conj.symm.pos.ne'
  have hinner (s : Fin n → ℝ) :
      ∫⁻ t : Fin n → ℝ, (∏ j : Fin n, ‖t j - s j‖ₑ ^ (2 * H₀ - 2)) * f t * g s =
        prodRieszPotential n (2 * H₀ - 1) f s * g s := by
    have hrew :
        (fun t : Fin n → ℝ ↦ (∏ j : Fin n, ‖t j - s j‖ₑ ^ (2 * H₀ - 2)) * f t * g s) =
          fun t : Fin n → ℝ ↦
            ((∏ j : Fin n, ‖s j - t j‖ₑ ^ (2 * H₀ - 1 - 1)) * ‖f t‖ₑ) * g s := by
      funext t
      have hexp : 2 * H₀ - 2 = 2 * H₀ - 1 - 1 := by ring
      simp_rw [eNorm_sub_rev _ (s _), hexp, eNorm_eq_self]
    have hkern_meas :
        Measurable fun t : Fin n → ℝ ↦
          (∏ j : Fin n, ‖s j - t j‖ₑ ^ (2 * H₀ - 1 - 1)) * ‖f t‖ₑ :=
      (Finset.measurable_prod Finset.univ fun j _ ↦ by fun_prop).mul hf.eNorm
    rw [hrew, lintegral_mul_const (g s) hkern_meas, prodRieszPotential_def]
  simp_rw [hinner]
  calc
    ∫⁻ s : Fin n → ℝ, prodRieszPotential n (2 * H₀ - 1) f s * g s
        ≤ (∫⁻ s : Fin n → ℝ, prodRieszPotential n (2 * H₀ - 1) f s ^ (q : ℝ)) ^ (1 / (q : ℝ)) *
            (∫⁻ s : Fin n → ℝ, g s ^ (p : ℝ)) ^ (1 / (p : ℝ)) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq_conj.symm
            (measurable_prodRieszPotential hf.eNorm).aemeasurable hg.aemeasurable
    _ = eLpNorm (prodRieszPotential n (2 * H₀ - 1) f) q volume * eLpNorm g p volume := by
          rw [eLpNorm_nnreal_eq_lintegral hq_ne
              (measurable_prodRieszPotential hf.eNorm).aestronglyMeasurable,
            eLpNorm_nnreal_eq_lintegral hp_ne hg.aestronglyMeasurable]
          simp [eNorm_eq_self]
    _ ≤ ((C : ℝ≥0∞) ^ n * eLpNorm f p volume) * eLpNorm g p volume := by
          gcongr
          exact hC n f hf

/-- **$n$-fold positive-orthant Bochner quadratic inequality**: for $\frac{1}{2} < H_0 < 1$,
there exists $b > 0$ depending only on $H_0$ such that for every $n \in \mathbb{N}$ and every
measurable $\varphi : (\mathrm{Fin}\,n \to \mathbb{R}) \to \mathbb{R}$ with
$\lvert \varphi \rvert^{1 / H_0}$ integrable on $(0, \infty)^n$, the iterated Bochner integral
of $(\prod_j \lvert t_j - s_j \rvert^{2 H_0 - 2}) \lvert \varphi(t) \rvert \lvert \varphi(s) \rvert$
over $(0, \infty)^n \times (0, \infty)^n$ is at most
$b^n (\int_{(0, \infty)^n} \lvert \varphi(t) \rvert^{1 / H_0}\,\mathrm{d}t)^{2 H_0}$. -/
theorem exists_integral_prod_Ioi_rpow_sub_mul_le {H₀ : ℝ} (hH₀ : 1 / 2 < H₀) (hH₁ : H₀ < 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (φ : (Fin n → ℝ) → ℝ), Measurable φ →
      IntegrableOn (fun t ↦ |φ t| ^ (1 / H₀))
        (Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ))) →
      ∫ s in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
        ∫ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
          (∏ j : Fin n, |t j - s j| ^ (2 * H₀ - 2)) * |φ t| * |φ s| ≤
        b ^ n * (∫ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
          |φ t| ^ (1 / H₀)) ^ (2 * H₀) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_lintegral_prod_rpow_sub_mul_le_ennreal hH₀ hH₁
  have hH₀_pos : 0 < H₀ := by linarith
  refine ⟨(C : ℝ), NNReal.coe_pos.2 hC_pos, fun n φ hφ_meas hφ_int ↦ ?_⟩
  set Ω : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ))
  have hΩ : MeasurableSet Ω := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  set ν : Measure (Fin n → ℝ) := volume.restrict Ω
  set f : (Fin n → ℝ) → ℝ≥0∞ := Ω.indicator fun t ↦ ENNReal.ofReal |φ t|
  have hf_meas : Measurable f :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hφ_meas)).indicator hΩ
  have hnorm_eq := eLpNorm_ofReal_abs_indicator_eq hΩ hH₀_pos hφ_meas hφ_int
  have hK_meas :
      Measurable (uncurry fun s t : Fin n → ℝ ↦
        (∏ j : Fin n, |t j - s j| ^ (2 * H₀ - 2)) * |φ t| * |φ s|) :=
    ((Finset.measurable_prod Finset.univ fun j _ ↦ by fun_prop).mul
      (by fun_prop)).mul (by fun_prop)
  have hK_nonneg : ∀ s t : Fin n → ℝ,
      0 ≤ (∏ j : Fin n, |t j - s j| ^ (2 * H₀ - 2)) * |φ t| * |φ s| := fun s t ↦
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (abs_nonneg _)) (abs_nonneg _)
  have hint_nonneg : 0 ≤ ∫ t in Ω, |φ t| ^ (1 / H₀) :=
    integral_nonneg fun t ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hB_nonneg : 0 ≤ (C : ℝ) ^ n * (∫ t in Ω, |φ t| ^ (1 / H₀)) ^ (2 * H₀) := by positivity
  have hlint_bound :
      ∫⁻ s in Ω, ∫⁻ t in Ω,
        ENNReal.ofReal ((∏ j : Fin n, |t j - s j| ^ (2 * H₀ - 2)) * |φ t| * |φ s|) ≤
        ENNReal.ofReal ((C : ℝ) ^ n * (∫ t in Ω, |φ t| ^ (1 / H₀)) ^ (2 * H₀)) := by
    have hae_eq {s : Fin n → ℝ} (hs : s ∈ Ω) :
        ∀ᵐ t ∂ν,
          ENNReal.ofReal ((∏ j : Fin n, |t j - s j| ^ (2 * H₀ - 2)) * |φ t| * |φ s|) =
            (∏ j : Fin n, ‖t j - s j‖ₑ ^ (2 * H₀ - 2)) * f t * f s := by
      have hcoord : ∀ j : Fin n, ∀ᵐ t ∂ν, t j ≠ s j := by
        intro j
        rw [ae_iff]
        push Not
        have hnull : volume {t : Fin n → ℝ | t j = s j} = 0 := by
          rcases n with _ | m
          · exact Fin.elim0 j
          · set e : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j).symm
            have hem : MeasurePreserving e volume volume :=
              (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j).symm _
            have hpre : e ⁻¹' {t : Fin (m + 1) → ℝ | t j = s j} = {s j} ×ˢ univ := by
              ext ⟨x₀, x'⟩
              simp [e]
            rw [← hem.measure_preimage_emb e.measurableEmbedding, hpre, Measure.volume_eq_prod,
              Measure.prod_prod, Real.volume_singleton, zero_mul]
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans hnull.le) zero_le
      filter_upwards [ae_all_iff.2 hcoord, ae_restrict_mem hΩ] with t ht htΩ
      have hprod_eq :
          ENNReal.ofReal (∏ j : Fin n, |t j - s j| ^ (2 * H₀ - 2)) =
            ∏ j : Fin n, ‖t j - s j‖ₑ ^ (2 * H₀ - 2) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hpos : 0 < |t j - s j| := abs_pos.2 (sub_ne_zero.2 (ht j))
        rw [← ENNReal.ofReal_rpow_of_pos hpos, ← Real.eNorm_eq_ofReal hpos.le, Real.eNorm_abs]
      rw [ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun j _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)),
        ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        hprod_eq]
      simp [f, indicator_of_mem htΩ, indicator_of_mem hs]
    have hrew :
        ∫⁻ s in Ω, ∫⁻ t in Ω,
          ENNReal.ofReal ((∏ j : Fin n, |t j - s j| ^ (2 * H₀ - 2)) * |φ t| * |φ s|) =
          ∫⁻ s : Fin n → ℝ, ∫⁻ t : Fin n → ℝ,
            (∏ j : Fin n, ‖t j - s j‖ₑ ^ (2 * H₀ - 2)) * f t * f s := by
      rw [← lintegral_indicator hΩ]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Ω
      · rw [indicator_of_mem hs, lintegral_congr_ae (hae_eq hs), ← lintegral_indicator hΩ]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ Ω
        · simp [f, indicator_of_mem hs, indicator_of_mem ht]
        · simp [f, indicator_of_notMem ht]
      · simp [f, indicator_of_notMem hs]
    rw [hrew]
    calc
      ∫⁻ s : Fin n → ℝ, ∫⁻ t : Fin n → ℝ,
          (∏ j : Fin n, ‖t j - s j‖ₑ ^ (2 * H₀ - 2)) * f t * f s
          ≤ (C : ℝ≥0∞) ^ n * eLpNorm f (ENNReal.ofReal (1 / H₀)) volume *
              eLpNorm f (ENNReal.ofReal (1 / H₀)) volume := hC n f f hf_meas hf_meas
      _ = ENNReal.ofReal ((C : ℝ) ^ n * (∫ t in Ω, |φ t| ^ (1 / H₀)) ^ (2 * H₀)) := by
            rw [hnorm_eq, mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hint_nonneg _),
              ← Real.rpow_add_of_nonneg hint_nonneg hH₀_pos.le hH₀_pos.le, ← two_mul,
              ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal (p := C ^ n),
              NNReal.coe_pow, ← ENNReal.ofReal_mul (pow_nonneg C.coe_nonneg n)]
  exact integral_integral_nonneg_le_of_lintegral_le hK_meas hK_nonneg hB_nonneg hlint_bound

end ProductPairing

section Benchmarks

/-- **Zero-dimensional exact evaluation**: for `n = 0`, the empty product equals `1` and
integration against the unit Dirac mass on `Fin 0 → ℝ` evaluates at `default`. -/
theorem lintegral_prod_rpow_sub_zero (H₀ : ℝ) (f g : (Fin 0 → ℝ) → ℝ≥0∞) :
    ∫⁻ s : Fin 0 → ℝ, ∫⁻ t : Fin 0 → ℝ,
      (∏ j : Fin 0, ‖t j - s j‖ₑ ^ (2 * H₀ - 2)) * f t * g s =
      f default * g default := by
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  simp_rw [Subsingleton.elim _ default]
  rw [lintegral_const, volume_finZero_univ, mul_one, lintegral_const, volume_finZero_univ, mul_one]

/-- **Positivity benchmark on `Set.Ioo 0 1`**: the fractional quadratic pairing of the indicator
function of `(0, 1)` is strictly positive for every exponent parameter $H_0 \in \mathbb{R}$. -/
theorem lintegral_rpow_sub_indicator_Ioo_pos (H₀ : ℝ) :
    0 < ∫⁻ s : ℝ, ∫⁻ t : ℝ,
      ‖s - t‖ₑ ^ (2 * H₀ - 2) *
        (Set.Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) s *
        (Set.Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) t := by
  rw [pos_iff_ne_zero]
  intro hzero
  set I : Set ℝ := Set.Ioo 0 1
  set ind : ℝ → ℝ≥0∞ := I.indicator 1
  have hind_meas : Measurable ind := measurable_const.indicator measurableSet_Ioo
  have houter_meas :
      Measurable fun s : ℝ ↦ ∫⁻ t : ℝ, ‖s - t‖ₑ ^ (2 * H₀ - 2) * ind s * ind t :=
    (((by fun_prop : Measurable fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ₑ ^ (2 * H₀ - 2)).mul
      (hind_meas.comp measurable_fst)).mul (hind_meas.comp measurable_snd)).lintegral_prod_right'
  have hae_s : ∀ᵐ s ∂(volume : Measure ℝ), ∫⁻ t : ℝ, ‖s - t‖ₑ ^ (2 * H₀ - 2) * ind s * ind t = 0 :=
    (lintegral_eq_zero_iff houter_meas).1 hzero
  have hI_pos : (0 : ℝ≥0∞) < volume I := by simp [I]
  have hI_nonempty :
      (I ∩ {s : ℝ | ∫⁻ t : ℝ, ‖s - t‖ₑ ^ (2 * H₀ - 2) * ind s * ind t = 0}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : I ⊆ {s : ℝ | ∫⁻ t : ℝ, ‖s - t‖ₑ ^ (2 * H₀ - 2) * ind s * ind t ≠ 0} :=
      fun s hs hseq ↦ Set.eq_empty_iff_forall_notMem.1 hempty s ⟨hs, hseq⟩
    exact hI_pos.ne' (measure_mono_null hsub (ae_iff.1 hae_s))
  obtain ⟨s, hsI, hs0⟩ := hI_nonempty
  have hinner_meas : Measurable fun t : ℝ ↦ ‖s - t‖ₑ ^ (2 * H₀ - 2) * ind s * ind t :=
    ((by fun_prop : Measurable fun t : ℝ ↦ ‖s - t‖ₑ ^ (2 * H₀ - 2)).mul measurable_const).mul
      hind_meas
  have hae_t : ∀ᵐ t ∂(volume : Measure ℝ), ‖s - t‖ₑ ^ (2 * H₀ - 2) * ind s * ind t = 0 :=
    (lintegral_eq_zero_iff hinner_meas).1 hs0
  have hIs_pos : (0 : ℝ≥0∞) < volume (I \ {s}) := by
    rw [measure_sdiff_null (measure_singleton s)]
    exact hI_pos
  have hIs_nonempty :
      ((I \ {s}) ∩ {t : ℝ | ‖s - t‖ₑ ^ (2 * H₀ - 2) * ind s * ind t = 0}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : I \ {s} ⊆ {t : ℝ | ‖s - t‖ₑ ^ (2 * H₀ - 2) * ind s * ind t ≠ 0} :=
      fun t ht hteq ↦ Set.eq_empty_iff_forall_notMem.1 hempty t ⟨ht, hteq⟩
    exact hIs_pos.ne' (measure_mono_null hsub (ae_iff.1 hae_t))
  obtain ⟨t, ⟨htI, hts⟩, ht0⟩ := hIs_nonempty
  have hst_ne : s - t ≠ 0 := sub_ne_zero.2 (Ne.symm hts)
  have hkern_ne : ‖s - t‖ₑ ^ (2 * H₀ - 2) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 (eNorm_ne_zero.2 hst_ne)) eNorm_ne_top).ne'
  change ‖s - t‖ₑ ^ (2 * H₀ - 2) * ind s * ind t = 0 at ht0
  dsimp only [ind] at ht0
  rw [indicator_of_mem hsI, indicator_of_mem htI] at ht0
  simp only [Pi.one_apply, mul_one] at ht0
  exact hkern_ne ht0

/-- **Finiteness benchmark on `Set.Ioo 0 1`**: for $\frac{1}{2} < H_0 < 1$, the fractional
quadratic pairing of the indicator function of `(0, 1)` is strictly finite. -/
theorem lintegral_rpow_sub_indicator_Ioo_lt_top {H₀ : ℝ} (hH₀ : 1 / 2 < H₀) (hH₁ : H₀ < 1) :
    ∫⁻ s : ℝ, ∫⁻ t : ℝ,
      ‖s - t‖ₑ ^ (2 * H₀ - 2) *
        (Set.Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) s *
        (Set.Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) t < ∞ := by
  obtain ⟨C, _, hC⟩ := exists_lintegral_rpow_sub_mul_le_eLpNorm hH₀ hH₁
  have hH₀_pos : 0 < H₀ := by linarith
  have hp_pos : 0 < 1 / H₀ := one_div_pos.2 hH₀_pos
  set p : ℝ≥0 := ⟨1 / H₀, hp_pos.le⟩
  have hp_ofReal : ENNReal.ofReal (1 / H₀) = (p : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  have hp_ne : (p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (NNReal.coe_ne_zero.1 hp_pos.ne')
  set ind : ℝ → ℝ≥0∞ := (Set.Ioo (0 : ℝ) 1).indicator fun _ ↦ 1
  have hnorm : eLpNorm ind (ENNReal.ofReal (1 / H₀)) volume = 1 := by
    dsimp only [ind]
    rw [hp_ofReal,
      eLpNorm_indicator_const measurableSet_Ioo.nullMeasurableSet hp_ne ENNReal.coe_ne_top]
    simp
  refine (hC ind ind).trans_lt ?_
  rw [hnorm, mul_one, mul_one]
  exact ENNReal.coe_lt_top

/-- **Critical-exponent sharpness at $H_0 = \frac{1}{2}$**: when $H_0 = \frac{1}{2}$ (so
$2 H_0 - 2 = -1$), the fractional quadratic pairing of $\mathbf{1}_{(0, 1)} \in L^2(\mathbb{R})$
diverges to $\infty$. -/
theorem lintegral_rpow_sub_one_half_eq_top :
    ∫⁻ s in Set.Ioo (0 : ℝ) 1, ∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ‖s - t‖ₑ ^ (-1 : ℝ) = ∞ := by
  have h_inv_top (a : ℝ) (ha : 0 < a) :
      ∫⁻ u in Set.Ioo 0 a, ENNReal.ofReal u⁻¹ = ∞ := by
    set J : ℕ → Set ℝ := fun k ↦ Set.Ioo (a * (1 / 2 : ℝ) ^ (k + 1)) (a * (1 / 2 : ℝ) ^ k)
    have hJ_meas (k : ℕ) : MeasurableSet (J k) := measurableSet_Ioo
    have hJ_sub (k : ℕ) : J k ⊆ Set.Ioo 0 a := fun u hu ↦
      ⟨lt_trans (by positivity) hu.1,
        hu.2.trans_le (mul_le_of_le_one_right ha.le (pow_le_one₀ (by positivity) (by norm_num)))⟩
    have hJ_disj : Pairwise (Disjoint on J) := by
      have hlt_disj {m n : ℕ} (hlt : m < n) : Disjoint (J m) (J n) := by
        rw [Set.disjoint_left]
        intro u hum hun
        have hle : a * (1 / 2 : ℝ) ^ n ≤ a * (1 / 2 : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt hlt)) ha.le
        linarith [hum.1, hun.2]
      intro m n hmn
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · exact hlt_disj hlt
      · exact (hlt_disj hgt).symm
    have hJ_lower (k : ℕ) : ENNReal.ofReal (1 / 2) ≤ ∫⁻ u in J k, ENNReal.ofReal u⁻¹ := by
      have hpt : ∀ u ∈ J k, ENNReal.ofReal (a⁻¹ * (2 : ℝ) ^ k) ≤ ENNReal.ofReal u⁻¹ := by
        intro u hu
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul_inv : (a * (1 / 2 : ℝ) ^ k)⁻¹ = a⁻¹ * (2 : ℝ) ^ k := by
          rw [mul_inv, one_div, inv_pow, inv_inv]
        rw [← hmul_inv]
        exact inv_anti₀ (lt_trans (by positivity) hu.1) hu.2.le
      have hvol : volume (J k) = ENNReal.ofReal (a * (1 / 2 : ℝ) ^ (k + 1)) := by
        rw [Real.volume_Ioo]
        congr 1
        rw [pow_succ]
        ring
      calc
        ENNReal.ofReal (1 / 2)
            = ENNReal.ofReal ((a⁻¹ * (2 : ℝ) ^ k) * (a * (1 / 2 : ℝ) ^ (k + 1))) := by
              congr 1
              rw [pow_succ, one_div, inv_pow]
              field_simp [ha.ne']
        _ = ENNReal.ofReal (a⁻¹ * (2 : ℝ) ^ k) * volume (J k) := by
              rw [hvol, ENNReal.ofReal_mul (by positivity)]
        _ = ∫⁻ _ in J k, ENNReal.ofReal (a⁻¹ * (2 : ℝ) ^ k) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ u in J k, ENNReal.ofReal u⁻¹ := setLIntegral_mono' (hJ_meas k) hpt
    have hsum_le : ∑' k : ℕ, ∫⁻ u in J k, ENNReal.ofReal u⁻¹ ≤
        ∫⁻ u in Set.Ioo 0 a, ENNReal.ofReal u⁻¹ := by
      rw [← lintegral_iUnion hJ_meas hJ_disj]
      exact lintegral_mono_set (Set.iUnion_subset hJ_sub)
    have hsum_top : (∑' k : ℕ, ∫⁻ u in J k, ENNReal.ofReal u⁻¹) = ∞ := by
      refine eq_top_iff.2 ?_
      calc
        (∞ : ℝ≥0∞) = ∑' _ : ℕ, ENNReal.ofReal (1 / 2) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)).symm
        _ ≤ ∑' k : ℕ, ∫⁻ u in J k, ENNReal.ofReal u⁻¹ := tsum_le_tsum hJ_lower
    exact eq_top_iff.2 (hsum_top.symm.trans_le hsum_le)
  have hinner_top (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖s - t‖ₑ ^ (-1 : ℝ) = ∞ := by
    have hsub : Set.Ioo s 1 ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_left hs.1.le
    have htrans :
        ∫⁻ t in Set.Ioo s 1, ‖s - t‖ₑ ^ (-1 : ℝ) =
          ∫⁻ u in Set.Ioo 0 (1 - s), ENNReal.ofReal u⁻¹ := by
      have hemp : MeasurePreserving (fun u : ℝ ↦ s + u) volume volume :=
        measurePreserving_add_left volume s
      rw [← lintegral_indicator measurableSet_Ioo,
        ← hemp.lintegral_comp_emb (Homeomorph.addLeft s).measurableEmbedding,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Set.Ioo 0 (1 - s)
      · have hsu : s + u ∈ Set.Ioo s 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hdist : ‖s - (s + u)‖ₑ = ENNReal.ofReal u := by
          rw [sub_add_cancel_left, eNorm_neg, Real.eNorm_eq_ofReal hu.1.le]
        rw [indicator_of_mem hsu, indicator_of_mem hu, hdist,
          ENNReal.ofReal_rpow_of_pos hu.1, Real.rpow_neg_one]
      · have hsu : s + u ∉ Set.Ioo s 1 := fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [indicator_of_notMem hsu, indicator_of_notMem hu]
    exact eq_top_iff.2 ((h_inv_top (1 - s) (sub_pos.2 hs.2)).symm.trans_le
      (htrans.symm.trans_le (lintegral_mono_set hsub)))
  calc
    ∫⁻ s in Set.Ioo (0 : ℝ) 1, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖s - t‖ₑ ^ (-1 : ℝ)
        = ∫⁻ _ in Set.Ioo (0 : ℝ) 1, (∞ : ℝ≥0∞) :=
          setLIntegral_congr_fun measurableSet_Ioo hinner_top
    _ = ∞ * volume (Set.Ioo (0 : ℝ) 1) := setLIntegral_const _ _
    _ = ∞ := by simp

end Benchmarks

end MeasureTheory
