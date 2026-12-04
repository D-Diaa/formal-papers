module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# One-Sided Marchaud Fractional Derivative and Weighted Past-Tail Space

Develops the one-sided Marchaud fractional derivative of order $\alpha \in (0, 1)$ on $\mathbb{R}$,
its associated weighted past-tail integrability space $\mathcal{L}_\alpha^-(\mathbb{R})$,
sufficient local regularity conditions for kernel integrability, linearity, translation and scaling
invariance, temporal extremum and strong minimum principles, uniform bounds for bounded globally
Lipschitz functions, and smooth compactly supported cutoff witnesses.

## Main declarations

- `MeasureTheory.marchaudConst`, `MeasureTheory.marchaudConst_pos`: the Marchaud normalization
  constant $c_\alpha = \alpha / \Gamma(1 - \alpha)$ and its positivity for $\alpha \in (0, 1)$.
- `MeasureTheory.MemMarchaudTail`, `MeasureTheory.memMarchaudTail_iff`: the weighted past-tail
  space $\mathcal{L}_\alpha^-(\mathbb{R})$ of measurable functions integrable against
  $(1 + |\tau|^{1 + \alpha})^{-1}$ on every left half-line $(-\infty, t]$, together with local
  integrability, linear closure, boundedness, translation/scaling closure, and positive/negative
  witnesses (`MeasureTheory.memMarchaudTail_const_one`,
  `MeasureTheory.not_memMarchaudTail_abs_rpow`).
- `MeasureTheory.marchaudDeriv`: the one-sided Marchaud fractional derivative
  $(D_t^\alpha f)(t) = c_\alpha \int_{-\infty}^t (f(t) - f(\tau)) / (t - \tau)^{1 + \alpha}\,
  \mathrm{d}\tau$.
- `MeasureTheory.integrableOn_marchaudKernel`,
  `MeasureTheory.integrableOn_marchaudKernel_of_differentiableWithinAt_Iic`,
  `MeasureTheory.integrableOn_marchaudKernel_of_differentiableAt`: kernel integrability under
  left-Lipschitz or one-sided/two-sided differentiability hypotheses.
- `MeasureTheory.marchaudDeriv_add`, `MeasureTheory.marchaudDeriv_sub`,
  `MeasureTheory.marchaudDeriv_neg`, `MeasureTheory.marchaudDeriv_const_mul`,
  `MeasureTheory.marchaudDeriv_comp_sub`, `MeasureTheory.marchaudDeriv_comp_div`,
  `MeasureTheory.marchaudDeriv_comp_sub_div`: linearity, translation invariance, and scaling
  homogeneity of order $\alpha$.
- `MeasureTheory.marchaudDeriv_nonpos_of_le`,
  `MeasureTheory.marchaudDeriv_le_of_le_and_nonneg_on_Iic`,
  `MeasureTheory.marchaudDeriv_neg_of_neg_of_le`,
  `MeasureTheory.eq_zero_on_Iic_of_marchaudDeriv_eq_zero`: extremum and strong minimum principles
  in time.
- `MeasureTheory.abs_marchaudDeriv_le_of_bounded_lipschitz`,
  `MeasureTheory.exists_smooth_cutoff_Ioo_one_two`: uniform Marchaud derivative bound for bounded
  globally Lipschitz functions and existence of a smooth compactly supported temporal cutoff.
-/

open Filter MeasureTheory Set
open scoped Topology Real

namespace MeasureTheory

/-! ### Marchaud Normalization Constant -/

/-- Normalization constant $c_\alpha = \alpha / \Gamma(1 - \alpha)$ for the one-sided Marchaud
fractional derivative of order $\alpha$. -/
@[expose] public noncomputable def marchaudConst (α : ℝ) : ℝ :=
  α / Real.Gamma (1 - α)

/-- Definitional unfolding of `marchaudConst`. -/
public theorem marchaudConst_def (α : ℝ) :
    marchaudConst α = α / Real.Gamma (1 - α) :=
  rfl

/-- Positivity of the Marchaud normalization constant for $\alpha \in (0, 1)$. -/
public theorem marchaudConst_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < marchaudConst α := by
  rw [marchaudConst_def]
  exact div_pos hα₀ (Real.Gamma_pos_of_pos (sub_pos.mpr hα₁))

/-! ### Weighted Past-Tail Space -/

/-- The weighted past-tail space $\mathcal{L}_\alpha^-(\mathbb{R})$ of almost everywhere strongly
measurable functions $f \colon \mathbb{R} \to \mathbb{R}$ such that
$\tau \mapsto f(\tau) / (1 + |\tau|^{1 + \alpha})$ is integrable on $(-\infty, t]$ for every
$t \in \mathbb{R}$. -/
def MemMarchaudTail (α : ℝ) (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧
    ∀ t : ℝ, IntegrableOn (fun τ : ℝ ↦ f τ / (1 + |τ| ^ (1 + α))) (Iic t) volume

@[simp, grind =]
theorem memMarchaudTail_iff (α : ℝ) (f : ℝ → ℝ) :
    MemMarchaudTail α f ↔
      AEStronglyMeasurable f volume ∧
        ∀ t : ℝ, IntegrableOn (fun τ : ℝ ↦ f τ / (1 + |τ| ^ (1 + α))) (Iic t) volume :=
  Iff.rfl

/-- Extract a.e. strong measurability from membership in the Marchaud past-tail space. -/
theorem MemMarchaudTail.aestronglyMeasurable {α : ℝ} {f : ℝ → ℝ} (hf : MemMarchaudTail α f) :
    AEStronglyMeasurable f volume :=
  hf.1

/-- Extract weighted integrability on $(-\infty, t]$ from membership in the Marchaud past-tail
space. -/
theorem MemMarchaudTail.integrableOn_weighted {α : ℝ} {f : ℝ → ℝ} (hf : MemMarchaudTail α f)
    (t : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ f τ / (1 + |τ| ^ (1 + α))) (Iic t) volume :=
  hf.2 t

private lemma one_add_abs_rpow_pos (α τ : ℝ) : 0 < 1 + |τ| ^ (1 + α) := by
  have h : 0 ≤ |τ| ^ (1 + α) := Real.rpow_nonneg (abs_nonneg τ) (1 + α)
  linarith

private lemma measurable_one_add_abs_rpow (α : ℝ) :
    Measurable (fun τ : ℝ ↦ 1 + |τ| ^ (1 + α)) :=
  measurable_const.add (continuous_abs.measurable.pow_const (1 + α))

private lemma aestronglyMeasurable_div_real {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : Measurable g) :
    AEStronglyMeasurable (fun τ : ℝ ↦ f τ / g τ) μ := by
  exact (hf.mul hg.inv.aestronglyMeasurable).congr
    (Eventually.of_forall fun τ ↦ (div_eq_mul_inv (f τ) (g τ)).symm)

private lemma integrableOn_inv_one_add_abs_rpow {α : ℝ} (hα : 0 < α) (t : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ (1 + |τ| ^ (1 + α))⁻¹) (Iic t) volume := by
  let a : ℝ := max t 1
  have hsub : Iic t ⊆ Iic a := Iic_subset_Iic.mpr (le_max_left t 1)
  refine IntegrableOn.mono_set ?_ hsub
  have hunion : Iic a = Iic (-1 : ℝ) ∪ Ioc (-1 : ℝ) a := by
    have hle : (-1 : ℝ) ≤ a := by linarith [le_max_right t 1]
    exact (Iic_union_Ioc_eq_Iic hle).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ (1 + |τ| ^ (1 + α))⁻¹)
        (volume.restrict (Iic (-1 : ℝ))) :=
      (measurable_one_add_abs_rpow α).inv.aestronglyMeasurable.restrict
    have hdom : IntegrableOn (fun τ : ℝ ↦ (-τ) ^ (-(1 + α))) (Iic (-1 : ℝ)) volume := by
      have h1 : IntegrableOn (fun s : ℝ ↦ s ^ (-(1 + α))) (Ioi (1 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      have h2 : IntegrableOn (fun s : ℝ ↦ s ^ (-(1 + α))) (Ici (1 : ℝ)) volume :=
        (integrableOn_Ici_iff_integrableOn_Ioi (b := (1 : ℝ))).mpr h1
      have hm : MeasurableEmbedding (fun τ : ℝ ↦ -τ) := (Homeomorph.neg ℝ).measurableEmbedding
      have hmap : IntegrableOn (fun s : ℝ ↦ s ^ (-(1 + α))) (Ici (1 : ℝ))
          (Measure.map (fun τ : ℝ ↦ -τ) volume) := by
        rwa [Measure.map_neg_eq_self (volume : Measure ℝ)]
      rw [hm.integrableOn_map_iff] at hmap
      have hpre : (fun τ : ℝ ↦ -τ) ⁻¹' Ici (1 : ℝ) = Iic (-1 : ℝ) := by
        ext τ
        simp only [mem_preimage, mem_Ici, mem_Iic]
        constructor <;> intro h <;> linarith
      simpa only [Function.comp_def, hpre] using hmap
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with τ hτ
    have hneg : 0 < -τ := by linarith [mem_Iic.mp hτ]
    have habs : |τ| = -τ := abs_of_neg (by linarith [mem_Iic.mp hτ])
    have hpos1 : 0 < 1 + |τ| ^ (1 + α) := one_add_abs_rpow_pos α τ
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos1), habs, Real.rpow_neg hneg.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hneg (1 + α)) (by linarith)
  · have hcont : ContinuousOn (fun τ : ℝ ↦ (1 + |τ| ^ (1 + α))⁻¹) (Icc (-1 : ℝ) a) := by
      refine ContinuousOn.inv₀ ?_ (fun τ _ ↦ (one_add_abs_rpow_pos α τ).ne')
      refine continuousOn_const.add ?_
      exact ContinuousOn.rpow_const continuous_abs.continuousOn (fun _ _ ↦ Or.inr (by linarith))
    exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self

private lemma rpow_add_le_const_mul {p : ℝ} (hp : 0 < p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have hmax : x + y ≤ 2 * max x y := by
    linarith [le_max_left x y, le_max_right x y]
  have h1 : (x + y) ^ p ≤ (2 * max x y) ^ p :=
    Real.rpow_le_rpow (add_nonneg hx hy) hmax hp.le
  have h2 : (2 * max x y) ^ p = 2 ^ p * (max x y) ^ p :=
    Real.mul_rpow zero_le_two (le_max_of_le_left hx)
  have h3 : (max x y) ^ p ≤ x ^ p + y ^ p := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy]
      linarith [Real.rpow_nonneg hx p]
    · rw [max_eq_left hyx]
      linarith [Real.rpow_nonneg hy p]
  calc
    (x + y) ^ p ≤ 2 ^ p * (max x y) ^ p := h2 ▸ h1
    _ ≤ 2 ^ p * (x ^ p + y ^ p) :=
      mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg zero_le_two p)

private lemma mul_div_rpow_one_add {c x α : ℝ} (hx : 0 < x) :
    (c * x) / x ^ (1 + α) = c * x ^ (-α) := by
  rw [Real.rpow_add hx, Real.rpow_one, Real.rpow_neg hx.le]
  field_simp [hx.ne', (Real.rpow_pos_of_pos hx α).ne']

/-- Every function in the Marchaud past-tail space for $\alpha > 0$ is locally integrable on
$\mathbb{R}$. -/
theorem MemMarchaudTail.locallyIntegrable {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf : MemMarchaudTail α f) : LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  have hKsub : K ⊆ Icc (-R) R := by
    intro τ hτ
    have hmem := hR hτ
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem
    exact hmem
  refine IntegrableOn.mono_set ?_ hKsub
  have hw := hf.integrableOn_weighted R
  have hwIcc : IntegrableOn (fun τ : ℝ ↦ f τ / (1 + |τ| ^ (1 + α))) (Icc (-R) R) volume :=
    hw.mono_set (fun _ hx ↦ hx.2)
  let C : ℝ := 1 + |R| ^ (1 + α)
  refine (hwIcc.norm.const_mul C).mono' hf.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  have habs_le : |τ| ≤ |R| := by
    rw [abs_le]
    exact ⟨by linarith [le_abs_self R, hτ.1], by linarith [le_abs_self R, hτ.2]⟩
  have hden_pos : 0 < 1 + |τ| ^ (1 + α) := one_add_abs_rpow_pos α τ
  have hden_le : 1 + |τ| ^ (1 + α) ≤ C := by
    have hrpow : |τ| ^ (1 + α) ≤ |R| ^ (1 + α) :=
      Real.rpow_le_rpow (abs_nonneg τ) habs_le (by linarith)
    dsimp only [C]
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  calc
    |f τ| = (1 + |τ| ^ (1 + α)) * (|f τ| / (1 + |τ| ^ (1 + α))) := by
      field_simp [hden_pos.ne']
    _ ≤ C * (|f τ| / (1 + |τ| ^ (1 + α))) :=
      mul_le_mul_of_nonneg_right hden_le (div_nonneg (abs_nonneg _) hden_pos.le)

/-- The zero function belongs to the Marchaud past-tail space for every $\alpha \in \mathbb{R}$. -/
theorem memMarchaudTail_zero (α : ℝ) : MemMarchaudTail α 0 := by
  refine ⟨aestronglyMeasurable_zero, fun t ↦ ?_⟩
  simp only [Pi.zero_apply, zero_div]
  exact integrableOn_zero

/-- Any bounded a.e. strongly measurable function belongs to the Marchaud past-tail space for
$\alpha > 0$. -/
theorem memMarchaudTail_of_bounded {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable f volume) (hbdd : ∃ M : ℝ, ∀ τ : ℝ, |f τ| ≤ M) :
    MemMarchaudTail α f := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨hmeas, fun t ↦ ?_⟩
  have hdom : IntegrableOn (fun τ : ℝ ↦ M * (1 + |τ| ^ (1 + α))⁻¹) (Iic t) volume :=
    (integrableOn_inv_one_add_abs_rpow hα t).const_mul M
  have hmeas_q : AEStronglyMeasurable (fun τ : ℝ ↦ f τ / (1 + |τ| ^ (1 + α)))
      (volume.restrict (Iic t)) :=
    aestronglyMeasurable_div_real hmeas.restrict (measurable_one_add_abs_rpow α)
  refine hdom.mono' hmeas_q ?_
  filter_upwards with τ
  have hpos := one_add_abs_rpow_pos α τ
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hM τ) (inv_nonneg.mpr hpos.le)

/-- Every constant function belongs to the Marchaud past-tail space for $\alpha > 0$. -/
theorem memMarchaudTail_const {α : ℝ} (hα : 0 < α) (c : ℝ) :
    MemMarchaudTail α (fun _ ↦ c) :=
  memMarchaudTail_of_bounded hα aestronglyMeasurable_const ⟨|c|, fun _ ↦ le_rfl⟩

/-- The constant function $1$ belongs to `MemMarchaudTail α` for every $\alpha > 0$. -/
theorem memMarchaudTail_const_one {α : ℝ} (hα : 0 < α) :
    MemMarchaudTail α (fun _ ↦ (1 : ℝ)) :=
  memMarchaudTail_const hα 1

/-- Closure of `MemMarchaudTail` under pointwise addition. -/
theorem MemMarchaudTail.add {α : ℝ} {f g : ℝ → ℝ} (hf : MemMarchaudTail α f)
    (hg : MemMarchaudTail α g) : MemMarchaudTail α (fun τ ↦ f τ + g τ) := by
  refine ⟨hf.1.add hg.1, fun t ↦ ?_⟩
  have h := (hf.2 t).add (hg.2 t)
  exact h.congr_fun (fun τ _ ↦ (add_div (f τ) (g τ) _).symm) measurableSet_Iic

/-- Closure of `MemMarchaudTail` under pointwise negation. -/
theorem MemMarchaudTail.neg {α : ℝ} {f : ℝ → ℝ} (hf : MemMarchaudTail α f) :
    MemMarchaudTail α (fun τ ↦ -f τ) := by
  refine ⟨hf.1.neg, fun t ↦ ?_⟩
  have h := (hf.2 t).neg
  exact h.congr_fun (fun τ _ ↦ (neg_div _ (f τ)).symm) measurableSet_Iic

/-- Closure of `MemMarchaudTail` under pointwise subtraction. -/
theorem MemMarchaudTail.sub {α : ℝ} {f g : ℝ → ℝ} (hf : MemMarchaudTail α f)
    (hg : MemMarchaudTail α g) : MemMarchaudTail α (fun τ ↦ f τ - g τ) := by
  refine ⟨hf.1.sub hg.1, fun t ↦ ?_⟩
  have h := (hf.2 t).sub (hg.2 t)
  exact h.congr_fun (fun τ _ ↦ (sub_div (f τ) (g τ) _).symm) measurableSet_Iic

/-- Closure of `MemMarchaudTail` under left scalar multiplication. -/
theorem MemMarchaudTail.const_mul {α : ℝ} {f : ℝ → ℝ} (hf : MemMarchaudTail α f) (c : ℝ) :
    MemMarchaudTail α (fun τ ↦ c * f τ) := by
  refine ⟨hf.1.const_mul c, fun t ↦ ?_⟩
  have h : IntegrableOn (fun τ : ℝ ↦ c * (f τ / (1 + |τ| ^ (1 + α)))) (Iic t) volume :=
    (hf.2 t).const_mul c
  exact h.congr_fun (fun τ _ ↦ (mul_div_assoc c (f τ) _).symm) measurableSet_Iic

private lemma inv_le_const_mul_inv_of_le {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (h : b ≤ C * a) : a⁻¹ ≤ C * b⁻¹ := by
  rw [inv_le_comm₀ ha (mul_pos hC (inv_pos.mpr hb)), mul_inv, inv_inv]
  calc
    C⁻¹ * b ≤ C⁻¹ * (C * a) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hC.le)
    _ = a := by field_simp [hC.ne']

/-- Closure of `MemMarchaudTail` under translation $\tau \mapsto f(\tau - t_0)$ for $\alpha > 0$. -/
theorem MemMarchaudTail.comp_sub {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ} (hf : MemMarchaudTail α f)
    (t₀ : ℝ) : MemMarchaudTail α (fun τ ↦ f (τ - t₀)) := by
  have hmp : MeasurePreserving (fun τ : ℝ ↦ τ - t₀) volume volume :=
    measurePreserving_sub_right volume t₀
  have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ f (τ - t₀)) volume :=
    hf.1.comp_measurePreserving hmp
  refine ⟨hmeas, fun t ↦ ?_⟩
  have hshift : IntegrableOn (fun τ : ℝ ↦ f (τ - t₀) / (1 + |τ - t₀| ^ (1 + α)))
      (Iic t) volume := by
    let g : ℝ → ℝ := (Iic (t - t₀)).indicator (fun s ↦ f s / (1 + |s| ^ (1 + α)))
    have hg : Integrable g volume :=
      (integrable_indicator_iff measurableSet_Iic).mpr (hf.2 (t - t₀))
    have hg_comp : Integrable (fun τ : ℝ ↦ g (τ - t₀)) volume :=
      (hmp.integrable_comp_emb (Homeomorph.subRight t₀).measurableEmbedding).mpr hg
    have hEq : (fun τ : ℝ ↦ g (τ - t₀)) =
        (Iic t).indicator (fun τ ↦ f (τ - t₀) / (1 + |τ - t₀| ^ (1 + α))) := by
      ext τ
      have hiff : τ - t₀ ≤ t - t₀ ↔ τ ≤ t := sub_le_sub_iff_right t₀
      by_cases hτ : τ ≤ t
      · rw [indicator_of_mem (mem_Iic.mpr hτ)]
        simp only [g, indicator_of_mem (mem_Iic.mpr (hiff.mpr hτ))]
      · rw [indicator_of_notMem (show τ ∉ Iic t from hτ)]
        simp only [g, indicator_of_notMem (show τ - t₀ ∉ Iic (t - t₀) from mt hiff.mp hτ)]
    rwa [hEq, integrable_indicator_iff measurableSet_Iic] at hg_comp
  let C : ℝ := 2 ^ (1 + α) * (1 + |t₀| ^ (1 + α))
  have hmeas_q : AEStronglyMeasurable (fun τ : ℝ ↦ f (τ - t₀) / (1 + |τ| ^ (1 + α)))
      (volume.restrict (Iic t)) :=
    aestronglyMeasurable_div_real hmeas.restrict (measurable_one_add_abs_rpow α)
  refine (hshift.norm.const_mul C).mono' hmeas_q ?_
  filter_upwards with τ
  have hpos₁ : 0 < 1 + |τ| ^ (1 + α) := one_add_abs_rpow_pos α τ
  have hpos₂ : 0 < 1 + |τ - t₀| ^ (1 + α) := one_add_abs_rpow_pos α (τ - t₀)
  have hp : 0 < 1 + α := by linarith
  have hpow : |τ - t₀| ^ (1 + α) ≤ 2 ^ (1 + α) * (|τ| ^ (1 + α) + |t₀| ^ (1 + α)) :=
    (Real.rpow_le_rpow (abs_nonneg _) (abs_sub τ t₀) hp.le).trans
      (rpow_add_le_const_mul hp (abs_nonneg τ) (abs_nonneg t₀))
  have h2ge : (1 : ℝ) ≤ 2 ^ (1 + α) := Real.one_le_rpow one_le_two hp.le
  have hbound : 1 + |τ - t₀| ^ (1 + α) ≤ C * (1 + |τ| ^ (1 + α)) := by
    dsimp only [C]
    have ha : 0 ≤ |τ| ^ (1 + α) := Real.rpow_nonneg (abs_nonneg τ) (1 + α)
    have hb : 0 ≤ |t₀| ^ (1 + α) := Real.rpow_nonneg (abs_nonneg t₀) (1 + α)
    nlinarith [mul_nonneg ha hb]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hpos₁, abs_of_pos hpos₂]
  have hdiv := inv_le_const_mul_inv_of_le hpos₁ hpos₂ (by positivity : 0 < C) hbound
  calc
    |f (τ - t₀)| / (1 + |τ| ^ (1 + α))
        = |f (τ - t₀)| * (1 + |τ| ^ (1 + α))⁻¹ := div_eq_mul_inv _ _
    _ ≤ |f (τ - t₀)| * (C * (1 + |τ - t₀| ^ (1 + α))⁻¹) :=
        mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
    _ = C * (|f (τ - t₀)| / (1 + |τ - t₀| ^ (1 + α))) := by ring

/-- Closure of `MemMarchaudTail` under positive rescaling $\tau \mapsto f(\tau / r)$ for
$r > 0$. -/
theorem MemMarchaudTail.comp_div {α r : ℝ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : MemMarchaudTail α f) : MemMarchaudTail α (fun τ ↦ f (τ / r)) := by
  have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ f (τ / r)) volume := by
    have hsmul : (fun τ : ℝ ↦ f (τ / r)) = fun τ : ℝ ↦ f (r⁻¹ • τ) := by
      ext τ; simp [div_eq_inv_mul, smul_eq_mul]
    rw [hsmul]
    let e : ℝ ≃ᵐ ℝ :=
      (Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero hr.ne')).unit).toMeasurableEquiv
    have hmp : QuasiMeasurePreserving (fun τ : ℝ ↦ r⁻¹ • τ) volume volume := by
      refine ⟨e.measurable.aemeasurable, ?_⟩
      rw [Measure.map_addHaar_smul volume (inv_ne_zero hr.ne')]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    exact hf.1.comp_quasiMeasurePreserving hmp
  refine ⟨hmeas, fun t ↦ ?_⟩
  have hscale : IntegrableOn (fun τ : ℝ ↦ f (τ / r) / (1 + |τ / r| ^ (1 + α)))
      (Iic t) volume := by
    let g : ℝ → ℝ := (Iic (t / r)).indicator (fun s ↦ f s / (1 + |s| ^ (1 + α)))
    have hg : Integrable g volume := (integrable_indicator_iff measurableSet_Iic).mpr (hf.2 (t / r))
    have hg_comp : Integrable (fun τ : ℝ ↦ g (r⁻¹ • τ)) volume :=
      (integrable_comp_smul_iff volume g (inv_ne_zero hr.ne')).mpr hg
    have hEq : (fun τ : ℝ ↦ g (r⁻¹ • τ)) =
        (Iic t).indicator (fun τ ↦ f (τ / r) / (1 + |τ / r| ^ (1 + α))) := by
      ext τ
      have hdiv_eq : r⁻¹ • τ = τ / r := by rw [smul_eq_mul, div_eq_inv_mul]
      have hiff : τ / r ≤ t / r ↔ τ ≤ t := div_le_div_iff_of_pos_right hr
      rw [hdiv_eq]
      by_cases hτ : τ ≤ t
      · rw [indicator_of_mem (mem_Iic.mpr hτ)]
        simp only [g, indicator_of_mem (mem_Iic.mpr (hiff.mpr hτ))]
      · rw [indicator_of_notMem (show τ ∉ Iic t from hτ)]
        simp only [g, indicator_of_notMem (show τ / r ∉ Iic (t / r) from mt hiff.mp hτ)]
    rwa [hEq, integrable_indicator_iff measurableSet_Iic] at hg_comp
  let C : ℝ := max 1 (r ^ (-(1 + α)))
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmeas_q : AEStronglyMeasurable (fun τ : ℝ ↦ f (τ / r) / (1 + |τ| ^ (1 + α)))
      (volume.restrict (Iic t)) :=
    aestronglyMeasurable_div_real hmeas.restrict (measurable_one_add_abs_rpow α)
  refine (hscale.norm.const_mul C).mono' hmeas_q ?_
  filter_upwards with τ
  have hpos₁ : 0 < 1 + |τ| ^ (1 + α) := one_add_abs_rpow_pos α τ
  have hpos₂ : 0 < 1 + |τ / r| ^ (1 + α) := one_add_abs_rpow_pos α (τ / r)
  have hpow : |τ / r| ^ (1 + α) = r ^ (-(1 + α)) * |τ| ^ (1 + α) := by
    rw [abs_div, abs_of_pos hr, Real.div_rpow (abs_nonneg τ) hr.le,
      Real.rpow_neg hr.le, div_eq_inv_mul]
  have hbound : 1 + |τ / r| ^ (1 + α) ≤ C * (1 + |τ| ^ (1 + α)) := by
    rw [hpow, mul_add, mul_one]
    exact add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg τ) _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hpos₁, abs_of_pos hpos₂]
  have hdiv := inv_le_const_mul_inv_of_le hpos₁ hpos₂ hCpos hbound
  calc
    |f (τ / r)| / (1 + |τ| ^ (1 + α))
        = |f (τ / r)| * (1 + |τ| ^ (1 + α))⁻¹ := div_eq_mul_inv _ _
    _ ≤ |f (τ / r)| * (C * (1 + |τ / r| ^ (1 + α))⁻¹) :=
        mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
    _ = C * (|f (τ / r)| / (1 + |τ / r| ^ (1 + α))) := by ring

/-- Negative witness for `MemMarchaudTail`: the function $\tau \mapsto |\tau|^{1 + \alpha}$ grows
too rapidly at $-\infty$ to lie in $\mathcal{L}_\alpha^-(\mathbb{R})$ for $\alpha > 0$. -/
theorem not_memMarchaudTail_abs_rpow {α : ℝ} (hα : 0 < α) :
    ¬ MemMarchaudTail α (fun τ : ℝ ↦ |τ| ^ (1 + α)) := by
  intro hf
  have hw := hf.2 (-1)
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Iic (-1 : ℝ)) volume := by
    refine hw.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with τ hτ
    have hge1 : (1 : ℝ) ≤ |τ| := by
      have : τ ≤ -1 := mem_Iic.mp hτ
      rw [abs_of_neg (by linarith)]
      linarith
    have hpow_ge1 : (1 : ℝ) ≤ |τ| ^ (1 + α) := Real.one_le_rpow hge1 (by linarith)
    have hpos : 0 < 1 + |τ| ^ (1 + α) := one_add_abs_rpow_pos α τ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    rw [le_div_iff₀ hpos]
    linarith
  have hmeas_lt : volume (Iic (-1 : ℝ)) < ⊤ := by
    have hiff := (integrableOn_const_iff (C := (1 / 2 : ℝ))).mp hconst
    rcases hiff with h0 | hfin
    · norm_num at h0
    · exact hfin
  rw [Real.volume_Iic] at hmeas_lt
  exact lt_irrefl _ hmeas_lt

/-! ### One-Sided Marchaud Fractional Derivative -/

/-- The one-sided Marchaud fractional derivative of order $\alpha$:
$(D_t^\alpha f)(t) = c_\alpha \int_{-\infty}^t \frac{f(t) - f(\tau)}{(t - \tau)^{1 + \alpha}}\,
\mathrm{d}\tau$. -/
noncomputable def marchaudDeriv (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  marchaudConst α * ∫ τ in Iio t, (f t - f τ) / (t - τ) ^ (1 + α)

/-- Definitional unfolding of `marchaudDeriv`. -/
theorem marchaudDeriv_def (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    marchaudDeriv α f t = marchaudConst α * ∫ τ in Iio t, (f t - f τ) / (t - τ) ^ (1 + α) :=
  rfl

@[simp]
theorem marchaudDeriv_zero (α : ℝ) (t : ℝ) : marchaudDeriv α 0 t = 0 := by
  simp [marchaudDeriv_def]

@[simp]
theorem marchaudDeriv_const (α c t : ℝ) : marchaudDeriv α (fun _ ↦ c) t = 0 := by
  simp [marchaudDeriv_def]

/-! ### Kernel Integrability and Algebraic Calculus -/

private lemma integral_Iio_sub_rpow_eq {α t s : ℝ} (hα : 0 < α) (hs : s < t) :
    ∫ τ in Iio s, (t - τ) ^ (-(1 + α)) = (t - s) ^ (-α) / α := by
  have hpos : 0 < t - s := sub_pos.mpr hs
  have h1 : ∫ u in Ioi (t - s), u ^ (-(1 + α)) = (t - s) ^ (-α) / α := by
    rw [integral_Ioi_rpow_of_lt (by linarith) hpos]
    have h1' : -(1 + α) + 1 = -α := by ring
    rw [h1', neg_div_neg_eq]
  rw [← h1]
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
    ← integral_sub_left_eq_self (μ := volume)
      (fun u : ℝ ↦ (Ioi (t - s)).indicator (fun x : ℝ ↦ x ^ (-(1 + α))) u) t]
  refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
  by_cases hτ : τ < s
  · have hτ' : t - s < t - τ := by linarith
    simp [hτ, hτ']
  · have hτ' : ¬ t - s < t - τ := by linarith
    simp [hτ, hτ']

private lemma integrableOn_sub_left {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : IntegrableOn f s volume) (t : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ f (t - τ)) ((fun τ : ℝ ↦ t - τ) ⁻¹' s) volume := by
  have hmp : MeasurePreserving (fun τ : ℝ ↦ t - τ) volume volume :=
    (volume : Measure ℝ).measurePreserving_sub_left t
  have hind : Integrable (s.indicator f) volume := (integrable_indicator_iff hs).mpr hf
  have hcomp : Integrable (fun τ : ℝ ↦ s.indicator f (t - τ)) volume :=
    (hmp.integrable_comp_emb (Homeomorph.subLeft t).measurableEmbedding).mpr hind
  have hpre_meas : MeasurableSet ((fun τ : ℝ ↦ t - τ) ⁻¹' s) :=
    hs.preimage (measurable_const.sub measurable_id)
  have hEq : (fun τ : ℝ ↦ s.indicator f (t - τ)) =
      ((fun τ : ℝ ↦ t - τ) ⁻¹' s).indicator (fun τ ↦ f (t - τ)) := by
    ext τ
    by_cases hτ : t - τ ∈ s
    · simp [hτ]
    · simp [hτ]
  rwa [hEq, integrable_indicator_iff hpre_meas] at hcomp

private lemma integrableOn_Iio_sub_rpow {α t s : ℝ} (hα : 0 < α) (hs : s < t) :
    IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (-(1 + α))) (Iio s) volume := by
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 + α))) (Ioi (t - s)) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (sub_pos.mpr hs)
  have h2 := integrableOn_sub_left measurableSet_Ioi h1 t
  have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Ioi (t - s) = Iio s := by
    ext τ
    simp only [mem_preimage, mem_Ioi, mem_Iio]
    constructor <;> intro h <;> linarith
  rwa [hpre] at h2

private lemma integrableOn_Ioo_sub_rpow {α t δ : ℝ} (hα₁ : α < 1) (hδ : 0 < δ) :
    IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (-α)) (Ioo (t - δ) t) volume := by
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-α)) (Ioo (0 : ℝ) δ) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mpr (by linarith)
  have h2 := integrableOn_sub_left measurableSet_Ioo h1 t
  have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Ioo (0 : ℝ) δ = Ioo (t - δ) t := by
    ext τ
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1', h2'⟩ <;> constructor <;> linarith
  rwa [hpre] at h2

private lemma aestronglyMeasurable_marchaudKernel (α : ℝ) {f : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable f volume) (t : ℝ) :
    AEStronglyMeasurable (fun τ : ℝ ↦ (f t - f τ) / (t - τ) ^ (1 + α)) volume := by
  have hnum : AEStronglyMeasurable (fun τ : ℝ ↦ f t - f τ) volume :=
    aestronglyMeasurable_const.sub hmeas
  have hden : Measurable (fun τ : ℝ ↦ (t - τ) ^ (1 + α)) :=
    (measurable_const.sub measurable_id).pow_const (1 + α)
  exact aestronglyMeasurable_div_real hnum hden

/-- Integrability of the Marchaud kernel on $(-\infty, t)$ for
$f \in \mathcal{L}_\alpha^-(\mathbb{R})$ with a one-sided Lipschitz bound on $[t - \delta, t]$. -/
theorem integrableOn_marchaudKernel {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {f : ℝ → ℝ}
    (hf : MemMarchaudTail α f) {t δ L : ℝ} (hδ : 0 < δ)
    (hlip : ∀ τ ∈ Icc (t - δ) t, |f t - f τ| ≤ L * (t - τ)) :
    IntegrableOn (fun τ : ℝ ↦ (f t - f τ) / (t - τ) ^ (1 + α)) (Iio t) volume := by
  have hsplit : Iio t = Iic (t - δ) ∪ Ioo (t - δ) t := by
    ext τ
    simp only [mem_Iio, mem_union, mem_Iic, mem_Ioo]
    constructor
    · intro hτ
      rcases le_or_gt τ (t - δ) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hτ⟩
    · rintro (h | ⟨_, h⟩)
      · linarith
      · exact h
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have htail_f : IntegrableOn (fun τ : ℝ ↦ f τ / (t - τ) ^ (1 + α)) (Iic (t - δ)) volume := by
      have hw : IntegrableOn (fun τ : ℝ ↦ f τ / (1 + |τ| ^ (1 + α))) (Iic (t - δ)) volume :=
        hf.2 (t - δ)
      let C : ℝ := (1 + 2 ^ (1 + α) * |t| ^ (1 + α)) * δ ^ (-(1 + α)) + 2 ^ (1 + α)
      have hmeas_q : AEStronglyMeasurable (fun τ : ℝ ↦ f τ / (t - τ) ^ (1 + α))
          (volume.restrict (Iic (t - δ))) :=
        aestronglyMeasurable_div_real hf.1.restrict
          ((measurable_const.sub measurable_id).pow_const (1 + α))
      refine (hw.norm.const_mul C).mono' hmeas_q ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with τ hτ
      have hge : δ ≤ t - τ := by linarith [mem_Iic.mp hτ]
      have hpos : 0 < t - τ := hδ.trans_le hge
      have hden_pos : 0 < (t - τ) ^ (1 + α) := Real.rpow_pos_of_pos hpos (1 + α)
      have hw_pos : 0 < 1 + |τ| ^ (1 + α) := one_add_abs_rpow_pos α τ
      have habs_le : |τ| ≤ |t| + (t - τ) := by
        have : τ = t - (t - τ) := by ring
        calc
          |τ| = |t - (t - τ)| := by rw [← this]
          _ ≤ |t| + |t - τ| := abs_sub t (t - τ)
          _ = |t| + (t - τ) := by rw [abs_of_pos hpos]
      have hpow : |τ| ^ (1 + α) ≤ 2 ^ (1 + α) * (|t| ^ (1 + α) + (t - τ) ^ (1 + α)) :=
        (Real.rpow_le_rpow (abs_nonneg τ) habs_le (by linarith)).trans
          (rpow_add_le_const_mul (by linarith) (abs_nonneg t) hpos.le)
      have hratio : (1 + |τ| ^ (1 + α)) / (t - τ) ^ (1 + α) ≤ C := by
        have h1 : (1 + 2 ^ (1 + α) * |t| ^ (1 + α)) / (t - τ) ^ (1 + α) ≤
            (1 + 2 ^ (1 + α) * |t| ^ (1 + α)) * δ ^ (-(1 + α)) := by
          rw [div_eq_mul_inv, Real.rpow_neg hδ.le]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact inv_anti₀ (Real.rpow_pos_of_pos hδ (1 + α))
            (Real.rpow_le_rpow hδ.le hge (by linarith))
        calc
          (1 + |τ| ^ (1 + α)) / (t - τ) ^ (1 + α)
              ≤ (1 + 2 ^ (1 + α) * (|t| ^ (1 + α) + (t - τ) ^ (1 + α))) / (t - τ) ^ (1 + α) :=
              div_le_div_of_nonneg_right (by linarith) hden_pos.le
          _ = (1 + 2 ^ (1 + α) * |t| ^ (1 + α)) / (t - τ) ^ (1 + α) + 2 ^ (1 + α) := by
              field_simp [hden_pos.ne']
              ring
          _ ≤ C := by dsimp only [C]; linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hden_pos,
        abs_of_pos hw_pos]
      calc
        |f τ| / (t - τ) ^ (1 + α)
            = ((1 + |τ| ^ (1 + α)) / (t - τ) ^ (1 + α)) * (|f τ| / (1 + |τ| ^ (1 + α))) := by
            field_simp [hw_pos.ne', hden_pos.ne']
        _ ≤ C * (|f τ| / (1 + |τ| ^ (1 + α))) :=
            mul_le_mul_of_nonneg_right hratio (div_nonneg (abs_nonneg _) hw_pos.le)
    have htail_c : IntegrableOn (fun τ : ℝ ↦ f t / (t - τ) ^ (1 + α)) (Iic (t - δ)) volume := by
      have hr : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (-(1 + α))) (Iic (t - δ)) volume :=
        (integrableOn_Iic_iff_integrableOn_Iio (b := t - δ)).mpr
          (integrableOn_Iio_sub_rpow hα₀ (by linarith))
      have hcm : IntegrableOn (fun τ : ℝ ↦ f t * (t - τ) ^ (-(1 + α))) (Iic (t - δ)) volume :=
        hr.const_mul (f t)
      refine hcm.congr_fun (fun τ hτ ↦ ?_) measurableSet_Iic
      have hpos : 0 < t - τ := by linarith [mem_Iic.mp hτ]
      dsimp only
      rw [Real.rpow_neg hpos.le, div_eq_mul_inv]
    exact (htail_c.sub htail_f).congr_fun (fun τ _ ↦ (sub_div (f t) (f τ) _).symm) measurableSet_Iic
  · have hdom : IntegrableOn (fun τ : ℝ ↦ max L 0 * (t - τ) ^ (-α)) (Ioo (t - δ) t) volume :=
      (integrableOn_Ioo_sub_rpow hα₁ hδ).const_mul (max L 0)
    refine hdom.mono' (aestronglyMeasurable_marchaudKernel α hf.1 t).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hpos : 0 < t - τ := sub_pos.mpr hτ.2
    have hden_pos : 0 < (t - τ) ^ (1 + α) := Real.rpow_pos_of_pos hpos (1 + α)
    have hlip_τ : |f t - f τ| ≤ L * (t - τ) := hlip τ ⟨hτ.1.le, hτ.2.le⟩
    have hL_le : L * (t - τ) ≤ max L 0 * (t - τ) :=
      mul_le_mul_of_nonneg_right (le_max_left L 0) hpos.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    calc
      |f t - f τ| / (t - τ) ^ (1 + α)
          ≤ (max L 0 * (t - τ)) / (t - τ) ^ (1 + α) :=
          div_le_div_of_nonneg_right (hlip_τ.trans hL_le) hden_pos.le
      _ = max L 0 * (t - τ) ^ (-α) := mul_div_rpow_one_add hpos

/-- Integrability of the Marchaud kernel on $(-\infty, t)$ for
$f \in \mathcal{L}_\alpha^-(\mathbb{R})$ that is left-differentiable at $t$. -/
theorem integrableOn_marchaudKernel_of_differentiableWithinAt_Iic {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) {f : ℝ → ℝ} (hf : MemMarchaudTail α f) {t : ℝ}
    (hd : DifferentiableWithinAt ℝ f (Iic t) t) :
    IntegrableOn (fun τ : ℝ ↦ (f t - f τ) / (t - τ) ^ (1 + α)) (Iio t) volume := by
  obtain ⟨f', hf'⟩ := hd
  have h1 : ∀ᶠ τ in 𝓝[Iic t] t, ‖f τ - f t - f' (τ - t)‖ ≤ 1 * ‖τ - t‖ :=
    hf'.isLittleO.bound zero_lt_one
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨δ, hδ, hδ_bound⟩ := h1
  refine integrableOn_marchaudKernel hα₀ hα₁ hf (δ := δ / 2) (L := ‖f'‖ + 1) (half_pos hδ) ?_
  intro τ hτ
  have hdist : dist τ t < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτ.2)]
    linarith [hτ.1]
  have hbd := hδ_bound hdist hτ.2
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hbd
  have hlin : |f' (τ - t)| ≤ ‖f'‖ * |τ - t| := by
    simpa [Real.norm_eq_abs] using f'.le_opNorm (τ - t)
  have hsub : |f t - f τ| = |f τ - f t| := abs_sub_comm (f t) (f τ)
  have hsub2 : |τ - t| = t - τ := by
    rw [abs_of_nonpos (sub_nonpos.mpr hτ.2), neg_sub]
  have htri : |f τ - f t| ≤ |f τ - f t - f' (τ - t)| + |f' (τ - t)| := by
    simpa using abs_add_le (f τ - f t - f' (τ - t)) (f' (τ - t))
  rw [hsub2] at hbd hlin
  rw [hsub]
  linarith

/-- Integrability of the Marchaud kernel on $(-\infty, t)$ for
$f \in \mathcal{L}_\alpha^-(\mathbb{R})$ that is differentiable at $t$. -/
theorem integrableOn_marchaudKernel_of_differentiableAt {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {f : ℝ → ℝ} (hf : MemMarchaudTail α f) {t : ℝ} (hd : DifferentiableAt ℝ f t) :
    IntegrableOn (fun τ : ℝ ↦ (f t - f τ) / (t - τ) ^ (1 + α)) (Iio t) volume :=
  integrableOn_marchaudKernel_of_differentiableWithinAt_Iic hα₀ hα₁ hf hd.differentiableWithinAt

/-- Additivity of the Marchaud fractional derivative on functions with integrable kernels at $t$. -/
theorem marchaudDeriv_add {α : ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : IntegrableOn (fun τ : ℝ ↦ (f t - f τ) / (t - τ) ^ (1 + α)) (Iio t) volume)
    (hg : IntegrableOn (fun τ : ℝ ↦ (g t - g τ) / (t - τ) ^ (1 + α)) (Iio t) volume) :
    marchaudDeriv α (fun τ ↦ f τ + g τ) t = marchaudDeriv α f t + marchaudDeriv α g t := by
  rw [marchaudDeriv_def, marchaudDeriv_def, marchaudDeriv_def, ← mul_add, ← integral_add hf hg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Iio (fun τ _ ↦ ?_)
  ring

/-- Subtractivity of the Marchaud fractional derivative on functions with integrable kernels at
$t$. -/
theorem marchaudDeriv_sub {α : ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : IntegrableOn (fun τ : ℝ ↦ (f t - f τ) / (t - τ) ^ (1 + α)) (Iio t) volume)
    (hg : IntegrableOn (fun τ : ℝ ↦ (g t - g τ) / (t - τ) ^ (1 + α)) (Iio t) volume) :
    marchaudDeriv α (fun τ ↦ f τ - g τ) t = marchaudDeriv α f t - marchaudDeriv α g t := by
  rw [marchaudDeriv_def, marchaudDeriv_def, marchaudDeriv_def, ← mul_sub, ← integral_sub hf hg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Iio (fun τ _ ↦ ?_)
  ring

/-- Homogeneity of the Marchaud fractional derivative under negation. -/
theorem marchaudDeriv_neg (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    marchaudDeriv α (fun τ ↦ -f τ) t = -marchaudDeriv α f t := by
  rw [marchaudDeriv_def, marchaudDeriv_def, ← mul_neg, ← integral_neg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Iio (fun τ _ ↦ ?_)
  ring

/-- Homogeneity of the Marchaud fractional derivative under left scalar multiplication. -/
theorem marchaudDeriv_const_mul (α c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    marchaudDeriv α (fun τ ↦ c * f τ) t = c * marchaudDeriv α f t := by
  rw [marchaudDeriv_def, marchaudDeriv_def]
  have hint :
      ∫ τ in Iio t, (c * f t - c * f τ) / (t - τ) ^ (1 + α) =
        c * ∫ τ in Iio t, (f t - f τ) / (t - τ) ^ (1 + α) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iio (fun τ _ ↦ ?_)
    ring
  rw [hint]
  ring

/-- Translation invariance of the Marchaud fractional derivative. -/
theorem marchaudDeriv_comp_sub (α : ℝ) (f : ℝ → ℝ) (t₀ t : ℝ) :
    marchaudDeriv α (fun τ ↦ f (τ - t₀)) t = marchaudDeriv α f (t - t₀) := by
  rw [marchaudDeriv_def, marchaudDeriv_def]
  congr 1
  let h : ℝ → ℝ :=
    (Iio (t - t₀)).indicator (fun s ↦ (f (t - t₀) - f s) / ((t - t₀) - s) ^ (1 + α))
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Iio,
    ← integral_sub_right_eq_self (μ := volume) h t₀]
  refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
  by_cases hτ : τ < t
  · have hτ' : τ - t₀ < t - t₀ := sub_lt_sub_right hτ t₀
    simp only [h, indicator_of_mem (mem_Iio.mpr hτ), indicator_of_mem (mem_Iio.mpr hτ'),
      sub_sub_sub_cancel_right]
  · have hτ' : ¬ τ - t₀ < t - t₀ := fun h' ↦ hτ ((sub_lt_sub_iff_right t₀).mp h')
    simp [h, hτ, hτ']

/-- Scaling homogeneity of the Marchaud fractional derivative under $\tau \mapsto f(\tau / r)$ for
$r > 0$. -/
theorem marchaudDeriv_comp_div {α r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) (t : ℝ) :
    marchaudDeriv α (fun τ ↦ f (τ / r)) t = r ^ (-α) * marchaudDeriv α f (t / r) := by
  rw [marchaudDeriv_def, marchaudDeriv_def, ← mul_assoc, mul_comm (r ^ (-α)), mul_assoc]
  congr 1
  have hscale :
      (∫ τ in Iio t, (f (t / r) - f (τ / r)) / (t - τ) ^ (1 + α)) =
        ∫ τ, (Iio (t / r)).indicator
          (fun u : ℝ ↦ (f (t / r) - f u) / (r * (t / r - u)) ^ (1 + α)) (τ / r) := by
    rw [← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    have hiff : τ / r < t / r ↔ τ < t := div_lt_div_iff_of_pos_right hr
    by_cases hτ : τ < t
    · have hτ' : τ / r < t / r := hiff.mpr hτ
      simp only [indicator_of_mem (mem_Iio.mpr hτ), indicator_of_mem (mem_Iio.mpr hτ')]
      congr 2
      field_simp [hr.ne']
    · have hτ' : ¬ τ / r < t / r := fun h ↦ hτ (hiff.mp h)
      simp [hτ, hτ']
  rw [hscale, Measure.integral_comp_div, abs_of_pos hr, smul_eq_mul,
    ← integral_const_mul, ← integral_const_mul, ← integral_indicator measurableSet_Iio]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  by_cases hu : u < t / r
  · have hpos : 0 < t / r - u := sub_pos.mpr hu
    simp only [indicator_of_mem (mem_Iio.mpr hu)]
    rw [Real.mul_rpow hr.le hpos.le, Real.rpow_add hr, Real.rpow_one, Real.rpow_neg hr.le]
    field_simp [hr.ne', (Real.rpow_pos_of_pos hr α).ne',
      (Real.rpow_pos_of_pos hpos (1 + α)).ne']
  · simp [hu]

/-- Combined translation and positive scaling invariance of the Marchaud fractional derivative. -/
theorem marchaudDeriv_comp_sub_div {α r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) (t₀ t : ℝ) :
    marchaudDeriv α (fun τ ↦ f ((τ - t₀) / r)) t =
      r ^ (-α) * marchaudDeriv α f ((t - t₀) / r) := by
  have h1 := marchaudDeriv_comp_sub α (fun u ↦ f (u / r)) t₀ t
  have h2 := marchaudDeriv_comp_div (α := α) hr f (t - t₀)
  exact h1.trans h2

/-! ### Extremum and Strong Minimum Principles in Time -/

/-- Nonpositivity of the Marchaud derivative at a past global minimum $f(t) \le f(\tau)$ for all
$\tau < t$. -/
theorem marchaudDeriv_nonpos_of_le {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {f : ℝ → ℝ} {t : ℝ}
    (hle : ∀ τ < t, f t ≤ f τ) : marchaudDeriv α f t ≤ 0 := by
  rw [marchaudDeriv_def]
  refine mul_nonpos_of_nonneg_of_nonpos (marchaudConst_pos hα₀ hα₁).le ?_
  refine integral_nonpos_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with τ hτ
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle τ hτ))
    (Real.rpow_nonneg (sub_pos.mpr hτ).le _)

private lemma iio_eq_iio_union_ico {s t : ℝ} (hst : s < t) :
    Iio t = Iio s ∪ Ico s t := by
  ext τ
  simp only [mem_Iio, mem_union, mem_Ico]
  constructor
  · intro hτ
    rcases lt_or_ge τ s with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hτ⟩
  · rintro (h | ⟨_, h⟩)
    · exact h.trans hst
    · exact h

private lemma disjoint_iio_ico (s t : ℝ) : Disjoint (Iio s) (Ico s t) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1

/-- Quantitative upper bound for the Marchaud derivative at a minimum over $(t_1, t)$ when $f \ge 0$
on $(-\infty, t_1]$. -/
theorem marchaudDeriv_le_of_le_and_nonneg_on_Iic {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {f : ℝ → ℝ} {t₁ t : ℝ} (ht : t₁ < t)
    (hint : IntegrableOn (fun τ : ℝ ↦ (f t - f τ) / (t - τ) ^ (1 + α)) (Iio t) volume)
    (hle : ∀ τ ∈ Ioo t₁ t, f t ≤ f τ) (hinit : ∀ τ ≤ t₁, 0 ≤ f τ) :
    marchaudDeriv α f t ≤ (marchaudConst α / α) * (t - t₁) ^ (-α) * f t := by
  have hint1 : IntegrableOn (fun τ : ℝ ↦ (f t - f τ) / (t - τ) ^ (1 + α)) (Iio t₁) volume :=
    hint.mono_set (Iio_subset_Iio ht.le)
  have hint2 : IntegrableOn (fun τ : ℝ ↦ (f t - f τ) / (t - τ) ^ (1 + α)) (Ico t₁ t) volume :=
    hint.mono_set Ico_subset_Iio_self
  have hI2_nonpos :
      ∫ τ in Ico t₁ t, (f t - f τ) / (t - τ) ^ (1 + α) ≤ 0 := by
    rw [integral_Ico_eq_integral_Ioo]
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle τ hτ))
      (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)
  have hdom : IntegrableOn (fun τ : ℝ ↦ f t * (t - τ) ^ (-(1 + α))) (Iio t₁) volume :=
    (integrableOn_Iio_sub_rpow hα₀ ht).const_mul (f t)
  have hI1_le :
      ∫ τ in Iio t₁, (f t - f τ) / (t - τ) ^ (1 + α) ≤
        ∫ τ in Iio t₁, f t * (t - τ) ^ (-(1 + α)) := by
    refine setIntegral_mono_on hint1 hdom measurableSet_Iio fun τ hτ ↦ ?_
    have hpos : 0 < t - τ := sub_pos.mpr (hτ.trans ht)
    rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith [hinit τ hτ.le])
      (Real.rpow_nonneg hpos.le _)
  have hI1_eval :
      ∫ τ in Iio t₁, f t * (t - τ) ^ (-(1 + α)) = f t * ((t - t₁) ^ (-α) / α) := by
    rw [integral_const_mul, integral_Iio_sub_rpow_eq hα₀ ht]
  rw [marchaudDeriv_def, iio_eq_iio_union_ico ht,
    setIntegral_union (disjoint_iio_ico t₁ t) measurableSet_Ico hint1 hint2]
  have hsum :
      (∫ τ in Iio t₁, (f t - f τ) / (t - τ) ^ (1 + α)) +
        (∫ τ in Ico t₁ t, (f t - f τ) / (t - τ) ^ (1 + α)) ≤
        f t * ((t - t₁) ^ (-α) / α) := by
    linarith [hI1_le, hI1_eval, hI2_nonpos]
  calc
    marchaudConst α *
        ((∫ τ in Iio t₁, (f t - f τ) / (t - τ) ^ (1 + α)) +
          ∫ τ in Ico t₁ t, (f t - f τ) / (t - τ) ^ (1 + α))
        ≤ marchaudConst α * (f t * ((t - t₁) ^ (-α) / α)) :=
        mul_le_mul_of_nonneg_left hsum (marchaudConst_pos hα₀ hα₁).le
    _ = (marchaudConst α / α) * (t - t₁) ^ (-α) * f t := by ring

/-- Strict negativity of the Marchaud derivative at a strictly negative minimum over $(t_1, t)$
when $f \ge 0$ on $(-\infty, t_1]$. -/
theorem marchaudDeriv_neg_of_neg_of_le {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {f : ℝ → ℝ}
    {t₁ t : ℝ} (ht : t₁ < t)
    (hint : IntegrableOn (fun τ : ℝ ↦ (f t - f τ) / (t - τ) ^ (1 + α)) (Iio t) volume)
    (hle : ∀ τ ∈ Ioo t₁ t, f t ≤ f τ) (hinit : ∀ τ ≤ t₁, 0 ≤ f τ) (hneg : f t < 0) :
    marchaudDeriv α f t < 0 := by
  have hle' := marchaudDeriv_le_of_le_and_nonneg_on_Iic hα₀ hα₁ ht hint hle hinit
  have hcoeff : 0 < (marchaudConst α / α) * (t - t₁) ^ (-α) :=
    mul_pos (div_pos (marchaudConst_pos hα₀ hα₁) hα₀)
      (Real.rpow_pos_of_pos (sub_pos.mpr ht) (-α))
  exact hle'.trans_lt (mul_neg_of_pos_of_neg hcoeff hneg)

/-- Strong minimum principle in time: if $f$ is continuous and nonnegative on $(-\infty, t]$,
$f(t) = 0$, the Marchaud kernel is integrable on $(-\infty, t)$, and $(D_t^\alpha f)(t) = 0$, then
$f$ vanishes identically on $(-\infty, t]$. -/
theorem eq_zero_on_Iic_of_marchaudDeriv_eq_zero {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {f : ℝ → ℝ} {t : ℝ}
    (hint : IntegrableOn (fun τ : ℝ ↦ (f t - f τ) / (t - τ) ^ (1 + α)) (Iio t) volume)
    (hcont : ContinuousOn f (Iic t)) (hnn : ∀ τ ≤ t, 0 ≤ f τ) (h0 : f t = 0)
    (hD : marchaudDeriv α f t = 0) : ∀ τ ≤ t, f τ = 0 := by
  rw [marchaudDeriv_def] at hD
  have hint_zero : ∫ τ in Iio t, (f t - f τ) / (t - τ) ^ (1 + α) = 0 :=
    (mul_eq_zero.mp hD).resolve_left (marchaudConst_pos hα₀ hα₁).ne'
  have hg_int : IntegrableOn (fun τ : ℝ ↦ f τ / (t - τ) ^ (1 + α)) (Iio t) volume := by
    refine hint.neg.congr_fun (fun τ _ ↦ ?_) measurableSet_Iio
    simp [h0, neg_div]
  have hg_nn : 0 ≤ᵐ[volume.restrict (Iio t)] fun τ : ℝ ↦ f τ / (t - τ) ^ (1 + α) := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with τ hτ
    exact div_nonneg (hnn τ (mem_Iio.mp hτ).le) (Real.rpow_nonneg (sub_pos.mpr hτ).le _)
  have hg_int_zero : ∫ τ in Iio t, f τ / (t - τ) ^ (1 + α) = 0 := by
    have hEq : ∫ τ in Iio t, f τ / (t - τ) ^ (1 + α) =
        -∫ τ in Iio t, (f t - f τ) / (t - τ) ^ (1 + α) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Iio (fun τ _ ↦ ?_)
      simp [h0, neg_div]
    rw [hEq, hint_zero, neg_zero]
  have hae : (fun τ : ℝ ↦ f τ / (t - τ) ^ (1 + α)) =ᵐ[volume.restrict (Iio t)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hg_int_zero
  intro τ hτ
  rcases eq_or_lt_of_le hτ with rfl | hlt
  · exact h0
  · by_contra hne
    have hpos : 0 < f τ := lt_of_le_of_ne (hnn τ hτ) (Ne.symm hne)
    have hcont_at : ContinuousAt f τ :=
      hcont.continuousAt (Iic_mem_nhds hlt)
    have hmem : ∀ᶠ s in 𝓝 τ, 0 < f s ∧ s < t :=
      (hcont_at.eventually (Ioi_mem_nhds hpos)).and (Iio_mem_nhds hlt)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmem
    have hIoo_sub : Ioo (τ - ε) (τ + ε) ⊆ {s : ℝ | s < t ∧ 0 < f s} := by
      intro s hs
      have hdist : dist s τ < ε := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have ⟨hf_pos, hs_lt⟩ := hball hdist
      exact ⟨hs_lt, hf_pos⟩
    have hIoo_sub_Iio : Ioo (τ - ε) (τ + ε) ⊆ Iio t := fun s hs ↦ (hIoo_sub hs).1
    have hzero_ae : ∀ᵐ s ∂volume.restrict (Ioo (τ - ε) (τ + ε)),
        f s / (t - s) ^ (1 + α) = 0 :=
      ae_restrict_of_ae_restrict_of_subset hIoo_sub_Iio hae
    have hpos_ae : ∀ᵐ s ∂volume.restrict (Ioo (τ - ε) (τ + ε)),
        0 < f s / (t - s) ^ (1 + α) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have ⟨hs_lt, hf_pos⟩ := hIoo_sub hs
      exact div_pos hf_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs_lt) (1 + α))
    have hfalse_ae : ∀ᵐ _ ∂volume.restrict (Ioo (τ - ε) (τ + ε)), False := by
      filter_upwards [hzero_ae, hpos_ae] with s h1 h2
      linarith
    have hvol_zero : volume (Ioo (τ - ε) (τ + ε)) = 0 := by
      rw [ae_iff] at hfalse_ae
      simpa [Measure.restrict_apply_univ] using hfalse_ae
    have hvol_pos : 0 < volume (Ioo (τ - ε) (τ + ε)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hvol_pos.ne' hvol_zero

/-! ### Uniform Bound for Bounded Globally Lipschitz Functions and Smooth Cutoffs -/

/-- Uniform bound on the Marchaud derivative of a bounded globally Lipschitz function:
$|(D_t^\alpha \eta)(t)| \le c_\alpha (2 M / \alpha + L / (1 - \alpha))$. -/
theorem abs_marchaudDeriv_le_of_bounded_lipschitz {α M L : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {η : ℝ → ℝ} (hmeas : AEStronglyMeasurable η volume)
    (hbdd : ∀ τ : ℝ, |η τ| ≤ M) (hlip : ∀ t τ : ℝ, |η t - η τ| ≤ L * |t - τ|) (t : ℝ) :
    |marchaudDeriv α η t| ≤ marchaudConst α * (2 * M / α + L / (1 - α)) := by
  have hdom1 : IntegrableOn (fun τ : ℝ ↦ (2 * M) * (t - τ) ^ (-(1 + α))) (Iio (t - 1)) volume :=
    (integrableOn_Iio_sub_rpow hα₀ (by linarith)).const_mul (2 * M)
  have hdom2 : IntegrableOn (fun τ : ℝ ↦ L * (t - τ) ^ (-α)) (Ico (t - 1) t) volume :=
    (integrableOn_Ico_iff_integrableOn_Ioo (a := t - 1) (b := t)).mpr
      ((integrableOn_Ioo_sub_rpow hα₁ zero_lt_one).const_mul L)
  have hker_meas := aestronglyMeasurable_marchaudKernel α hmeas t
  have hpt1 : ∀ τ ∈ Iio (t - 1),
      |(η t - η τ) / (t - τ) ^ (1 + α)| ≤ (2 * M) * (t - τ) ^ (-(1 + α)) := by
    intro τ hτ
    have hpos : 0 < t - τ := by linarith [mem_Iio.mp hτ]
    have hden_pos : 0 < (t - τ) ^ (1 + α) := Real.rpow_pos_of_pos hpos (1 + α)
    rw [abs_div, abs_of_pos hden_pos, Real.rpow_neg hpos.le, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    calc
      |η t - η τ| ≤ |η t| + |η τ| := abs_sub (η t) (η τ)
      _ ≤ M + M := add_le_add (hbdd t) (hbdd τ)
      _ = 2 * M := by ring
  have hpt2 : ∀ τ ∈ Ico (t - 1) t,
      |(η t - η τ) / (t - τ) ^ (1 + α)| ≤ L * (t - τ) ^ (-α) := by
    intro τ hτ
    have hpos : 0 < t - τ := sub_pos.mpr hτ.2
    have hden_pos : 0 < (t - τ) ^ (1 + α) := Real.rpow_pos_of_pos hpos (1 + α)
    rw [abs_div, abs_of_pos hden_pos]
    calc
      |η t - η τ| / (t - τ) ^ (1 + α)
          ≤ (L * |t - τ|) / (t - τ) ^ (1 + α) :=
          div_le_div_of_nonneg_right (hlip t τ) hden_pos.le
      _ = L * (t - τ) ^ (-α) := by
          rw [abs_of_pos hpos]
          exact mul_div_rpow_one_add hpos
  have hint1 : IntegrableOn (fun τ : ℝ ↦ (η t - η τ) / (t - τ) ^ (1 + α))
      (Iio (t - 1)) volume := by
    refine hdom1.mono' hker_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with τ hτ
    simpa only [Real.norm_eq_abs] using hpt1 τ hτ
  have hint2 : IntegrableOn (fun τ : ℝ ↦ (η t - η τ) / (t - τ) ^ (1 + α))
      (Ico (t - 1) t) volume := by
    refine hdom2.mono' hker_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with τ hτ
    simpa only [Real.norm_eq_abs] using hpt2 τ hτ
  have hbound1 :
      |∫ τ in Iio (t - 1), (η t - η τ) / (t - τ) ^ (1 + α)| ≤ 2 * M / α := by
    calc
      |∫ τ in Iio (t - 1), (η t - η τ) / (t - τ) ^ (1 + α)|
          ≤ ∫ τ in Iio (t - 1), |(η t - η τ) / (t - τ) ^ (1 + α)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ τ in Iio (t - 1), (2 * M) * (t - τ) ^ (-(1 + α)) :=
          setIntegral_mono_on hint1.abs hdom1 measurableSet_Iio hpt1
      _ = 2 * M / α := by
          rw [integral_const_mul, integral_Iio_sub_rpow_eq hα₀ (by linarith)]
          have h1 : t - (t - 1) = 1 := by ring
          rw [h1, Real.one_rpow]
          ring
  have hbound2 :
      |∫ τ in Ico (t - 1) t, (η t - η τ) / (t - τ) ^ (1 + α)| ≤ L / (1 - α) := by
    have heval : ∫ τ in Ico (t - 1) t, L * (t - τ) ^ (-α) = L / (1 - α) := by
      rw [integral_Ico_eq_integral_Ioo, integral_const_mul]
      have hchange : ∫ τ in Ioo (t - 1) t, (t - τ) ^ (-α) = ∫ u in Ioo (0 : ℝ) 1, u ^ (-α) := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
          ← integral_sub_left_eq_self (μ := volume)
            (fun u : ℝ ↦ (Ioo (0 : ℝ) 1).indicator (fun x : ℝ ↦ x ^ (-α)) u) t]
        refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
        have hiff : 0 < t - τ ∧ t - τ < 1 ↔ t - 1 < τ ∧ τ < t := by
          constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
        by_cases hτ : τ ∈ Ioo (t - 1) t
        · have hτ' : t - τ ∈ Ioo (0 : ℝ) 1 := hiff.mpr hτ
          simp [hτ, hτ']
        · have hτ' : t - τ ∉ Ioo (0 : ℝ) 1 := fun h ↦ hτ (hiff.mp h)
          simp [hτ, hτ']
      rw [hchange, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith : -1 < -α))]
      have hpos : 0 < -α + 1 := by linarith
      rw [Real.one_rpow, Real.zero_rpow hpos.ne', sub_zero]
      have : -α + 1 = 1 - α := by ring
      rw [this]
      ring
    calc
      |∫ τ in Ico (t - 1) t, (η t - η τ) / (t - τ) ^ (1 + α)|
          ≤ ∫ τ in Ico (t - 1) t, |(η t - η τ) / (t - τ) ^ (1 + α)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ τ in Ico (t - 1) t, L * (t - τ) ^ (-α) :=
          setIntegral_mono_on hint2.abs hdom2 measurableSet_Ico hpt2
      _ = L / (1 - α) := heval
  rw [marchaudDeriv_def, abs_mul, abs_of_pos (marchaudConst_pos hα₀ hα₁),
    iio_eq_iio_union_ico (by linarith : t - 1 < t),
    setIntegral_union (disjoint_iio_ico (t - 1) t) measurableSet_Ico hint1 hint2]
  refine mul_le_mul_of_nonneg_left ?_ (marchaudConst_pos hα₀ hα₁).le
  exact (abs_add_le _ _).trans (add_le_add hbound1 hbound2)

/-- Existence of a smooth compactly supported cutoff function $\eta \in C_c^\infty(\mathbb{R})$
with $\mathrm{supp}(\eta) \subset (-2, 2)$, $0 \le \eta \le 1$ on $\mathbb{R}$, and
$\eta \equiv 1$ on $[-1, 1]$. -/
theorem exists_smooth_cutoff_Ioo_one_two :
    ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Ioo (-2 : ℝ) 2 ∧ (∀ t : ℝ, 0 ≤ η t ∧ η t ≤ 1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, η t = 1) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, zero_lt_one, by norm_num⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, fun t ↦ ⟨b.nonneg, b.le_one⟩, fun t ht ↦ ?_⟩
  · rw [b.tsupport_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at ht
    change -(3 / 2 : ℝ) ≤ t ∧ t ≤ 3 / 2 at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · refine b.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    exact ht

end MeasureTheory
