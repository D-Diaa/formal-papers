module

public import PaperLib.Dynamics.Ergodic.NiceRecurrence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Bernoulli-Shift Correlation and Prescribed-Measure Characterizations of Nice Recurrence

Building on `PaperLib.Dynamics.Ergodic.NiceRecurrence.Basic`, this module establishes functional
and prescribed-measure characterizations of sets failing nice recurrence via Bernoulli
product-shift extensions, both for `ℕ`-transformations and for general measure-preserving
additive-group actions:

1. **Bernoulli marginals and right-translation shifts**:
   `PaperLib.MeasureTheory.bernoulliMarginAlpha`, `PaperLib.MeasureTheory.bernoulliMargin`,
   `PaperLib.MeasureTheory.addBernoulliShift`, and shift measure preservation on `G → ℝ`.
2. **Correlation and prescribed-measure characterizations**:
   `PaperLib.MeasureTheory.not_isNiceRecurrence_iff_exists_unit_neg_correlation`,
   `PaperLib.MeasureTheory.not_isNiceRecurrence_iff_exists_neg_correlation`,
   `PaperLib.MeasureTheory.not_isNiceRecurrence_iff_sSup_lt_zero`, and
   `PaperLib.MeasureTheory.not_isNiceRecurrence_iff_exists_measureReal_eq`.
3. **Additive-group actions**: `PaperLib.MeasureTheory.IsAddGroupNiceRecurrence`, its Bernoulli
   correlation characterization, and concrete witnesses on `ℤ`.

## Main definitions

- `PaperLib.MeasureTheory.bernoulliMarginAlpha`: normalized Lebesgue probability marginal on
  `[-α / (1 - α), 1]` for `α < 1`.
- `PaperLib.MeasureTheory.bernoulliMargin`: symmetric normalized Lebesgue probability marginal on
  `[-1, 1]` at `α = 1 / 2`.
- `PaperLib.MeasureTheory.addBernoulliShift`: right-translation shift on `G → ℝ`.
- `PaperLib.MeasureTheory.IsAddGroupNiceRecurrence`: sets of nice recurrence for
  measure-preserving `G`-actions in universe `max v u`.

## Main results

- `PaperLib.MeasureTheory.measurePreserving_addBernoulliShift`,
  `PaperLib.MeasureTheory.not_isNiceRecurrence_iff_exists_unit_neg_correlation`,
  `PaperLib.MeasureTheory.not_isNiceRecurrence_iff_exists_neg_correlation`,
  `PaperLib.MeasureTheory.not_isNiceRecurrence_iff_sSup_lt_zero`,
  `PaperLib.MeasureTheory.not_isNiceRecurrence_iff_exists_measureReal_eq`.
- `PaperLib.MeasureTheory.not_isAddGroupNiceRecurrence_iff_exists_neg_correlation`,
  `PaperLib.MeasureTheory.isAddGroupNiceRecurrence_int_compl_zero`,
  `PaperLib.MeasureTheory.not_isAddGroupNiceRecurrence_int_odd`.

## References

- H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*, Princeton
  University Press, 1981, doi:10.1515/9781400855162.
- P. Walters, *An Introduction to Ergodic Theory*, Springer, 1982, doi:10.1007/978-1-4612-5775-2.
- V. Bergelson, *Sets of recurrence of $\mathbb{Z}^m$-actions and properties of sets of
  differences in $\mathbb{Z}^m$*, J. London Math. Soc. (2) **31** (1985), 295–304,
  doi:10.1112/jlms/s2-31.2.295.
- I. Kříž, *Large independent sets in shift-invariant graphs*, Graphs Combin. **3** (1987),
  145–158, doi:10.1007/bf01788538.
- A. Fish and S. Skinner, *An inverse of Furstenberg's correspondence principle and applications to
  nice recurrence*, Discrete Contin. Dyn. Syst. **45** (2025), 4238–4248,
  doi:10.3934/dcds.2025055.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory

/-- Normalized Lebesgue probability marginal $(1 - \alpha) \, \lambda|_{[-\alpha/(1-\alpha), 1]}$
on $\mathbb{R}$ associated with a target threshold measure $\alpha \in (0, 1)$. -/
@[expose] noncomputable def bernoulliMarginAlpha (α : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - α) • volume.restrict (Icc (-α / (1 - α)) 1)

/-- Definitional equation for `PaperLib.MeasureTheory.bernoulliMarginAlpha`. -/
theorem bernoulliMarginAlpha_def (α : ℝ) :
    bernoulliMarginAlpha α =
      ENNReal.ofReal (1 - α) • volume.restrict (Icc (-α / (1 - α)) 1) :=
  rfl

/-- Symmetric normalized Lebesgue probability marginal $\frac{1}{2} \, \lambda|_{[-1, 1]}$ on
$\mathbb{R}$, obtained by specializing `PaperLib.MeasureTheory.bernoulliMarginAlpha` to
$\alpha = 1/2$. -/
@[expose] noncomputable def bernoulliMargin : Measure ℝ :=
  bernoulliMarginAlpha (1 / 2)

/-- Definitional equation for `PaperLib.MeasureTheory.bernoulliMargin`. -/
theorem bernoulliMargin_def : bernoulliMargin = bernoulliMarginAlpha (1 / 2) :=
  rfl

/-- Explicit formula for `PaperLib.MeasureTheory.bernoulliMargin` on $[-1, 1]$. -/
theorem bernoulliMargin_eq :
    bernoulliMargin = ENNReal.ofReal (1 / 2) • volume.restrict (Icc (-1 : ℝ) 1) := by
  rw [bernoulliMargin_def, bernoulliMarginAlpha_def]
  norm_num

/-- For every $\alpha < 1$, `bernoulliMarginAlpha α` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_bernoulliMarginAlpha {α : ℝ} (hα1 : α < 1) :
    IsProbabilityMeasure (bernoulliMarginAlpha α) := by
  refine ⟨?_⟩
  rw [bernoulliMarginAlpha_def, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
    smul_eq_mul, ← ENNReal.ofReal_mul (by linarith)]
  have hne : 1 - α ≠ 0 := by linarith
  have hmul : (1 - α) * (1 - -α / (1 - α)) = 1 := by field_simp; ring
  rw [hmul, ENNReal.ofReal_one]

/-- The symmetric marginal `bernoulliMargin` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_bernoulliMargin : IsProbabilityMeasure bernoulliMargin :=
  isProbabilityMeasure_bernoulliMarginAlpha (by norm_num)

/-- Cumulative distribution of `bernoulliMarginAlpha α` for $\alpha < 1$ and $t \le 1$. -/
@[simp]
theorem bernoulliMarginAlpha_Iic {α t : ℝ} (hα1 : α < 1) (ht_hi : t ≤ 1) :
    bernoulliMarginAlpha α (Iic t) = ENNReal.ofReal (α + (1 - α) * t) := by
  rw [bernoulliMarginAlpha_def, smul_apply, Measure.restrict_apply measurableSet_Iic, smul_eq_mul]
  have hinter : Iic t ∩ Icc (-α / (1 - α)) 1 = Icc (-α / (1 - α)) t := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht_hi⟩⟩
  rw [hinter, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  have hne : 1 - α ≠ 0 := by linarith
  have hmul : (1 - α) * (t - -α / (1 - α)) = α + (1 - α) * t := by field_simp; ring
  rw [hmul]

/-- Cumulative distribution of `bernoulliMargin` for $t \le 1$. -/
@[simp]
theorem bernoulliMargin_Iic {t : ℝ} (ht_hi : t ≤ 1) :
    bernoulliMargin (Iic t) = ENNReal.ofReal ((1 + t) / 2) := by
  rw [bernoulliMargin_def, bernoulliMarginAlpha_Iic (by norm_num) ht_hi]
  congr 1
  ring

/-- Right-translation shift $(\sigma_g \omega)(h) = \omega(h + g)$ on configurations
$\omega : G \to \mathbb{R}$. -/
@[expose] def addBernoulliShift {G : Type*} [Add G] (g : G) (ω : G → ℝ) : G → ℝ :=
  fun h ↦ ω (h + g)

/-- Definitional equation for `PaperLib.MeasureTheory.addBernoulliShift`. -/
theorem addBernoulliShift_def {G : Type*} [Add G] (g : G) (ω : G → ℝ) :
    addBernoulliShift g ω = fun h ↦ ω (h + g) :=
  rfl

/-- Coordinatewise evaluation of `PaperLib.MeasureTheory.addBernoulliShift`. -/
@[simp]
theorem addBernoulliShift_apply {G : Type*} [Add G] (g : G) (ω : G → ℝ) (h : G) :
    addBernoulliShift g ω h = ω (h + g) :=
  rfl

/-- Shifting by `0` acts as the identity on `G → ℝ`. -/
@[simp]
theorem addBernoulliShift_zero {G : Type*} [AddZeroClass G] (ω : G → ℝ) :
    addBernoulliShift (0 : G) ω = ω := by
  ext h; simp

/-- Composition of right-translation shifts satisfies the left-action law
$\sigma_{g_1}(\sigma_{g_2} \omega) = \sigma_{g_1 + g_2} \omega$ on any additive semigroup. -/
theorem addBernoulliShift_add {G : Type*} [AddSemigroup G] (g₁ g₂ : G) (ω : G → ℝ) :
    addBernoulliShift (g₁ + g₂) ω = addBernoulliShift g₁ (addBernoulliShift g₂ ω) := by
  ext h
  simp [add_assoc]

/-- Iterating `addBernoulliShift g` $n$ times shifts by $n \cdot g$. -/
theorem addBernoulliShift_iterate {G : Type*} [AddMonoid G] (g : G) (n : ℕ) (ω : G → ℝ) :
    (addBernoulliShift g)^[n] ω = addBernoulliShift (n • g) ω := by
  induction n generalizing ω with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    ext h
    simp [succ_nsmul, add_assoc]

/-- For every additive group $G$ and probability measure $\nu$ on $\mathbb{R}$,
`addBernoulliShift g` preserves the infinite product measure $\nu^{\otimes G}$. -/
theorem measurePreserving_addBernoulliShift {G : Type*} [AddGroup G] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (g : G) :
    MeasurePreserving (addBernoulliShift g)
      (Measure.infinitePi fun _ : G ↦ ν) (Measure.infinitePi fun _ : G ↦ ν) := by
  have hmeas : Measurable (addBernoulliShift g) :=
    measurable_pi_iff.mpr fun h ↦ measurable_pi_apply (h + g)
  refine ⟨hmeas, ?_⟩
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply hmeas (.pi s.countable_toSet fun _ _ ↦ ht _)]
  let e : G ↪ G := (Equiv.addRight g).toEmbedding
  have hpre : addBernoulliShift g ⁻¹' (↑s : Set G).pi t =
      (↑(s.map e) : Set G).pi (fun k ↦ t (k - g)) := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map, addBernoulliShift_apply]
    refine ⟨fun h k hk ↦ ?_, fun h a ha ↦ ?_⟩
    · rcases hk with ⟨a, ha, rfl⟩
      simpa [e, add_sub_cancel_right] using h a ha
    · have hk := h (e a) ⟨a, ha, rfl⟩
      simpa [e, add_sub_cancel_right] using hk
  rw [hpre, Measure.infinitePi_pi _ (fun k _ ↦ ht (k - g)), Finset.prod_map]
  exact Finset.prod_congr rfl fun h _ ↦ by simp [e, add_sub_cancel_right]

private theorem infinitePi_eval_zero_mem {G : Type*} [Zero G] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {B : Set ℝ} (hB : MeasurableSet B) :
    (Measure.infinitePi fun _ : G ↦ ν) {ω : G → ℝ | ω 0 ∈ B} = ν B := by
  have heq : {ω : G → ℝ | ω 0 ∈ B} = (↑({0} : Finset G) : Set G).pi (fun _ ↦ B) := by
    ext ω; simp
  rw [heq, Measure.infinitePi_pi _ (fun _ _ ↦ hB), Finset.prod_singleton]

private theorem infinitePi_eval_zero_and_mem {G : Type*} [Zero G] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {g : G} (hg : g ≠ 0) {B₁ B₂ : Set ℝ}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    (Measure.infinitePi fun _ : G ↦ ν) {ω : G → ℝ | ω 0 ∈ B₁ ∧ ω g ∈ B₂} = ν B₁ * ν B₂ := by
  classical
  have heq : {ω : G → ℝ | ω 0 ∈ B₁ ∧ ω g ∈ B₂} =
      (↑({0, g} : Finset G) : Set G).pi (fun k ↦ if k = 0 then B₁ else B₂) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, fun h ↦ ⟨by simpa using h 0 (Or.inl rfl), by simpa [hg] using h g (Or.inr rfl)⟩⟩
    rintro ⟨h0, hg'⟩ k (rfl | rfl)
    · simp [h0]
    · simp [hg, hg']
  have hm : ∀ k ∈ ({0, g} : Finset G), MeasurableSet (if k = 0 then B₁ else B₂) := by
    intro k _
    split_ifs <;> assumption
  rw [heq, Measure.infinitePi_pi _ hm, Finset.prod_pair hg.symm]
  simp [hg]

private theorem integrable_of_abs_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private theorem bernoulliAlpha_extension {G : Type*} [AddGroup G]
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {α : ℝ} (hα1 : α < 1)
    {f : X → ℝ} (hf : Measurable f)
    (hf_bdd : ∀ x, |f x| ≤ min 1 (α / (1 - α)))
    (hf_mean : ∫ x, f x ∂μ = 0) :
    let ν := (Measure.infinitePi fun _ : G ↦ bernoulliMarginAlpha α).prod μ
    let A : Set ((G → ℝ) × X) := {p | p.1 0 ≤ f p.2}
    MeasurableSet A ∧ ν.real A = α ∧
      ∀ {g : G}, g ≠ 0 → ∀ {T : X → X}, MeasurePreserving T μ μ →
        MeasurePreserving (Prod.map (addBernoulliShift g) T) ν ν ∧
          ν.real (A ∩ (Prod.map (addBernoulliShift g) T) ⁻¹' A) =
            α ^ 2 + (1 - α) ^ 2 * ∫ x, f x * f (T x) ∂μ := by
  have hprob_α : IsProbabilityMeasure (bernoulliMarginAlpha α) :=
    isProbabilityMeasure_bernoulliMarginAlpha hα1
  let μΩ : Measure (G → ℝ) := Measure.infinitePi fun _ : G ↦ bernoulliMarginAlpha α
  let ν : Measure ((G → ℝ) × X) := μΩ.prod μ
  let A : Set ((G → ℝ) × X) := {p | p.1 0 ≤ f p.2}
  have hA : MeasurableSet A :=
    measurableSet_le ((measurable_pi_apply 0).comp measurable_fst) (hf.comp measurable_snd)
  have hf_lo : ∀ x, -α / (1 - α) ≤ f x := fun x ↦ by
    have h1 : |f x| ≤ α / (1 - α) := (hf_bdd x).trans (min_le_right _ _)
    have h2 := neg_abs_le (f x)
    rw [neg_div]
    linarith
  have hf_hi : ∀ x, f x ≤ 1 := fun x ↦
    (le_abs_self (f x)).trans ((hf_bdd x).trans (min_le_left _ _))
  have hlin_nonneg : ∀ x, 0 ≤ α + (1 - α) * f x := fun x ↦ by
    have hpos : 0 < 1 - α := by linarith
    have hmul : (1 - α) * (-α / (1 - α)) ≤ (1 - α) * f x :=
      mul_le_mul_of_nonneg_left (hf_lo x) hpos.le
    have hsimp : (1 - α) * (-α / (1 - α)) = -α := by
      have hne : 1 - α ≠ 0 := hpos.ne'
      field_simp
    linarith
  have hf_abs1 : ∀ x, |f x| ≤ 1 := fun x ↦ (hf_bdd x).trans (min_le_left _ _)
  have hint_f : Integrable f μ := integrable_of_abs_le μ hf hf_abs1
  have hνA : ν.real A = α := by
    have hslice : ∀ x, μΩ ((fun ω ↦ (ω, x)) ⁻¹' A) = ENNReal.ofReal (α + (1 - α) * f x) := by
      intro x
      have heq : (fun ω : G → ℝ ↦ (ω, x)) ⁻¹' A = {ω | ω 0 ∈ Iic (f x)} := rfl
      rw [heq, infinitePi_eval_zero_mem _ measurableSet_Iic,
        bernoulliMarginAlpha_Iic hα1 (hf_hi x)]
    have hlin_meas : Measurable fun x ↦ α + (1 - α) * f x :=
      measurable_const.add (measurable_const.mul hf)
    rw [Measure.real, Measure.prod_apply_symm hA]
    simp_rw [hslice]
    rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hlin_nonneg)
      hlin_meas.aestronglyMeasurable,
      integral_add (integrable_const α) (hint_f.const_mul (1 - α)),
      integral_const, probReal_univ, one_smul, integral_const_mul, hf_mean, mul_zero, add_zero]
  refine ⟨hA, hνA, fun {g} hg {T} hT ↦ ?_⟩
  let S := Prod.map (addBernoulliShift g) T
  have hS_mp : MeasurePreserving S ν ν :=
    (measurePreserving_addBernoulliShift (bernoulliMarginAlpha α) g).prod hT
  refine ⟨hS_mp, ?_⟩
  have hAS : MeasurableSet (A ∩ S ⁻¹' A) := hA.inter (hS_mp.measurable hA)
  have hslice2 : ∀ x, μΩ ((fun ω ↦ (ω, x)) ⁻¹' (A ∩ S ⁻¹' A)) =
      ENNReal.ofReal ((α + (1 - α) * f x) * (α + (1 - α) * f (T x))) := by
    intro x
    have heq : (fun ω : G → ℝ ↦ (ω, x)) ⁻¹' (A ∩ S ⁻¹' A) =
        {ω | ω 0 ∈ Iic (f x) ∧ ω g ∈ Iic (f (T x))} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, A, S, Prod.map,
        addBernoulliShift_apply, zero_add, mem_Iic]
    rw [heq, infinitePi_eval_zero_and_mem _ hg measurableSet_Iic measurableSet_Iic,
      bernoulliMarginAlpha_Iic hα1 (hf_hi x),
      bernoulliMarginAlpha_Iic hα1 (hf_hi (T x)),
      ← ENNReal.ofReal_mul (hlin_nonneg x)]
  have hprod_meas : Measurable fun x ↦ (α + (1 - α) * f x) * (α + (1 - α) * f (T x)) :=
    (measurable_const.add (measurable_const.mul hf)).mul
      (measurable_const.add (measurable_const.mul (hf.comp hT.measurable)))
  have hprod_nonneg : ∀ x, 0 ≤ (α + (1 - α) * f x) * (α + (1 - α) * f (T x)) :=
    fun x ↦ mul_nonneg (hlin_nonneg x) (hlin_nonneg (T x))
  change ν.real (A ∩ S ⁻¹' A) = _
  rw [Measure.real, Measure.prod_apply_symm hAS]
  simp_rw [hslice2]
  rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hprod_nonneg)
    hprod_meas.aestronglyMeasurable]
  have hint_fT : Integrable (fun x ↦ f (T x)) μ :=
    integrable_of_abs_le μ (hf.comp hT.measurable) fun x ↦ hf_abs1 (T x)
  have hint_mul : Integrable (fun x ↦ f x * f (T x)) μ := by
    refine integrable_of_abs_le μ (hf.mul (hf.comp hT.measurable)) (C := 1) fun x ↦ ?_
    rw [abs_mul]
    nlinarith [hf_abs1 x, hf_abs1 (T x), abs_nonneg (f (T x))]
  have hexpand : (fun x ↦ (α + (1 - α) * f x) * (α + (1 - α) * f (T x))) =
      fun x ↦ (α ^ 2 + α * (1 - α) * f x + α * (1 - α) * f (T x)) +
        (1 - α) ^ 2 * (f x * f (T x)) := by
    ext x; ring
  have hint1 : Integrable (fun x ↦ α ^ 2 + α * (1 - α) * f x) μ :=
    (integrable_const (α ^ 2)).add (hint_f.const_mul _)
  have hint2 : Integrable (fun x ↦ α ^ 2 + α * (1 - α) * f x + α * (1 - α) * f (T x)) μ :=
    hint1.add (hint_fT.const_mul _)
  have hmean_T : ∫ x, f (T x) ∂μ = 0 := by
    rw [← integral_map hT.aemeasurable hf.aestronglyMeasurable, hT.map_eq, hf_mean]
  rw [hexpand, integral_add hint2 (hint_mul.const_mul _),
    integral_add hint1 (hint_fT.const_mul _),
    integral_add (integrable_const _) (hint_f.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, hf_mean, hmean_T]
  ring

private theorem indicator_centered_step {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {S : X → X} (hS : MeasurePreserving S μ μ)
    {A : Set X} (hA : MeasurableSet A) :
    let f : X → ℝ := fun x ↦ A.indicator 1 x - μ.real A
    Measurable f ∧ (∀ x, |f x| ≤ 1) ∧ (∫ x, f x ∂μ = 0) ∧
      ∫ x, f x * f (S x) ∂μ = μ.real (A ∩ S ⁻¹' A) - μ.real A ^ 2 := by
  let f : X → ℝ := fun x ↦ A.indicator 1 x - μ.real A
  have hf_meas : Measurable f := (measurable_const.indicator hA).sub measurable_const
  have hμA_le : μ.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans probReal_univ.le
  have hμA_ge : 0 ≤ μ.real A := measureReal_nonneg
  have hf_bdd : ∀ x, |f x| ≤ 1 := by
    intro x
    dsimp [f]
    by_cases hx : x ∈ A
    · simp only [hx, indicator_of_mem, Pi.one_apply, abs_le]; constructor <;> linarith
    · simp only [hx, not_false_eq_true, indicator_of_notMem, zero_sub, abs_neg,
        abs_of_nonneg hμA_ge]
      exact hμA_le
  have hint_ind : Integrable (fun x ↦ A.indicator (1 : X → ℝ) x) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  have hf_mean : ∫ x, f x ∂μ = 0 := by
    dsimp [f]
    rw [integral_sub hint_ind (integrable_const _), integral_indicator_one hA,
      integral_const, probReal_univ, one_smul, sub_self]
  have hSA : MeasurableSet (S ⁻¹' A) := hS.measurable hA
  have hint_S : Integrable (fun x ↦ (S ⁻¹' A).indicator (1 : X → ℝ) x) μ :=
    (integrable_const (1 : ℝ)).indicator hSA
  have hint_inter : Integrable (fun x ↦ (A ∩ S ⁻¹' A).indicator (1 : X → ℝ) x) μ :=
    (integrable_const (1 : ℝ)).indicator (hA.inter hSA)
  have hi1 : Integrable
      (fun x ↦ (A ∩ S ⁻¹' A).indicator (1 : X → ℝ) x - μ.real A * A.indicator 1 x) μ :=
    hint_inter.sub (hint_ind.const_mul _)
  have hi2 : Integrable
      (fun x ↦ μ.real A * (S ⁻¹' A).indicator (1 : X → ℝ) x - μ.real A ^ 2) μ :=
    (hint_S.const_mul _).sub (integrable_const _)
  have hexp : (fun x ↦ f x * f (S x)) = fun x ↦
      ((A ∩ S ⁻¹' A).indicator (1 : X → ℝ) x - μ.real A * A.indicator 1 x) -
        (μ.real A * (S ⁻¹' A).indicator (1 : X → ℝ) x - μ.real A ^ 2) := by
    ext x
    dsimp [f]
    by_cases hx1 : x ∈ A <;> by_cases hx2 : S x ∈ A <;> simp [hx1, hx2] <;> ring
  refine ⟨hf_meas, hf_bdd, hf_mean, ?_⟩
  rw [hexp, integral_sub hi1 hi2,
    integral_sub hint_inter (hint_ind.const_mul _),
    integral_sub (hint_S.const_mul _) (integrable_const _),
    integral_indicator_one (hA.inter hSA), integral_const_mul, integral_indicator_one hA,
    integral_const_mul, integral_indicator_one hSA,
    hS.measureReal_preimage hA.nullMeasurableSet,
    integral_const, probReal_univ, one_smul]
  ring

private theorem prodMap_iterate {α β : Type*} (f : α → α) (g : β → β) (n : ℕ) :
    (Prod.map f g)^[n] = Prod.map (f^[n]) (g^[n]) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    ext ⟨x, y⟩ <;> simp [Function.iterate_succ_apply', ih, Prod.map]

/-- Functional characterization of non-nice-recurrence with unit-bounded observables: for any set
of positive integers $R$, $R$ fails to be a set of nice recurrence if and only if there exist a
probability-preserving system $(X, \mu, T)$ and a measurable $f : X \to \mathbb{R}$ with
$|f| \le 1$, $\int_X f \, d\mu = 0$, and a uniform negative correlation bound
$\int_X f(x) f(T^n x) \, d\mu \le -c$ (`c \in (0, 1]`) for all $n \in R$. -/
theorem not_isNiceRecurrence_iff_exists_unit_neg_correlation.{u} {R : Set ℕ}
    (hR : ∀ n ∈ R, 0 < n) :
    ¬ IsNiceRecurrence.{u} R ↔
      ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
        (T : X → X) (_ : MeasurePreserving T μ μ) (f : X → ℝ),
        Measurable f ∧ (∀ x, |f x| ≤ 1) ∧ (∫ x, f x ∂μ = 0) ∧
        ∃ c ∈ Ioc (0 : ℝ) 1, ∀ n ∈ R, ∫ x, f x * f (T^[n] x) ∂μ ≤ -c := by
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · rw [isNiceRecurrence_iff] at hnot
    push Not at hnot
    obtain ⟨X, mX, μ, hprob, T, hT, A, hA, ε, hε, hfail⟩ := hnot
    obtain ⟨hf_meas, hf_bdd, hf_mean, -⟩ := indicator_centered_step μ (hT.iterate 0) hA
    let c := min ε 1
    have hc_mem : c ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hε zero_lt_one, min_le_right _ _⟩
    refine ⟨X, mX, μ, hprob, T, hT, _, hf_meas, hf_bdd, hf_mean, c, hc_mem, fun n hn ↦ ?_⟩
    have hf_corr := (indicator_centered_step μ (hT.iterate n) hA).2.2.2
    have hlt := hfail n hn (hR n hn)
    have hge0 : 0 ≤ μ.real (A ∩ T^[n] ⁻¹' A) := measureReal_nonneg
    have hμA_le : μ.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans probReal_univ.le
    have hμA_ge : 0 ≤ μ.real A := measureReal_nonneg
    have hsq_le : μ.real A ^ 2 ≤ 1 := by nlinarith
    rw [hf_corr]
    rcases le_or_gt ε 1 with hε1 | hε1
    · simp only [c, min_eq_left hε1]; linarith
    · simp only [c, min_eq_right hε1.le]; linarith
  · rintro ⟨X, mX, μ, hprob, T, hT, f, hf_meas, hf_bdd, hf_mean, c, ⟨hc0, _⟩, hcorr⟩ hnice
    have hprob_half : IsProbabilityMeasure (bernoulliMarginAlpha (1 / 2)) :=
      isProbabilityMeasure_bernoulliMarginAlpha (by norm_num)
    have hbnd_half : ∀ x, |f x| ≤ min 1 ((1 / 2 : ℝ) / (1 - 1 / 2)) := by
      intro x; norm_num; exact hf_bdd x
    obtain ⟨hA, hνA, hstep⟩ := bernoulliAlpha_extension (G := ℤ) μ
      (α := 1 / 2) (by norm_num) hf_meas hbnd_half hf_mean
    let ν := (Measure.infinitePi fun _ : ℤ ↦ bernoulliMarginAlpha (1 / 2)).prod μ
    have hprob_ν : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    let S := Prod.map (addBernoulliShift (1 : ℤ)) T
    have hS_mp : MeasurePreserving S ν ν := (hstep one_ne_zero hT).1
    have hε_pos : 0 < c / 8 := by linarith
    obtain ⟨n, hn, hpos, hret⟩ := @hnice ((ℤ → ℝ) × X) _ ν hprob_ν S hS_mp _ hA (c / 8) hε_pos
    have hiter : S^[n] = Prod.map (addBernoulliShift (n : ℤ)) (T^[n]) := by
      rw [prodMap_iterate]
      ext ⟨ω, x⟩
      · simp [addBernoulliShift_iterate]
      · rfl
    have hnz : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hpos)
    have hval := (hstep hnz (hT.iterate n)).2
    rw [← hiter] at hval
    have hcn := hcorr n hn
    dsimp only [ν] at hret
    rw [hνA, hval] at hret
    linarith

/-- Functional characterization of sets of positive integers failing nice recurrence via bounded
measurable mean-zero functions with a uniform negative correlation gap. -/
theorem not_isNiceRecurrence_iff_exists_neg_correlation.{u} {R : Set ℕ}
    (hR : ∀ n ∈ R, 0 < n) :
    ¬ IsNiceRecurrence.{u} R ↔
      ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
        (T : X → X) (_ : MeasurePreserving T μ μ) (f : X → ℝ),
        Measurable f ∧ (∃ M, ∀ x, |f x| ≤ M) ∧ (∫ x, f x ∂μ = 0) ∧
        ∃ c > 0, ∀ n ∈ R, ∫ x, f x * f (T^[n] x) ∂μ ≤ -c := by
  rw [not_isNiceRecurrence_iff_exists_unit_neg_correlation hR]
  refine ⟨?_, ?_⟩
  · rintro ⟨X, mX, μ, hprob, T, hT, f, hf, hbdd, hmean, c, ⟨hc0, _⟩, hcorr⟩
    exact ⟨X, mX, μ, hprob, T, hT, f, hf, ⟨1, hbdd⟩, hmean, c, hc0, hcorr⟩
  · rintro ⟨X, mX, μ, hprob, T, hT, f, hf, ⟨M, hM⟩, hmean, c, hc0, hcorr⟩
    let K := max M 1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    let g : X → ℝ := fun x ↦ f x / K
    have hg_meas : Measurable g := hf.div_const K
    have hg_bdd : ∀ x, |g x| ≤ 1 := fun x ↦ by
      dsimp [g]
      rw [abs_div, abs_of_pos hK_pos, div_le_one hK_pos]
      exact (hM x).trans (le_max_left M 1)
    have hg_mean : ∫ x, g x ∂μ = 0 := by
      dsimp [g]
      rw [integral_div, hmean, zero_div]
    let c' := min (c / K ^ 2) 1
    have hc'_pos : 0 < c' := lt_min (by positivity) zero_lt_one
    refine ⟨X, mX, μ, hprob, T, hT, g, hg_meas, hg_bdd, hg_mean,
      c', ⟨hc'_pos, min_le_right _ _⟩, fun n hn ↦ ?_⟩
    have heq : (fun x ↦ g x * g (T^[n] x)) = fun x ↦ (f x * f (T^[n] x)) / K ^ 2 := by
      ext x; dsimp [g]; ring
    rw [heq, integral_div]
    have hdiv : (∫ x, f x * f (T^[n] x) ∂μ) / K ^ 2 ≤ -(c / K ^ 2) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (hcorr n hn) (sq_nonneg K)
    have hc'_le : c' ≤ c / K ^ 2 := min_le_left _ _
    linarith

/-- Supremum-form functional characterization of nonempty sets of positive integers failing nice
recurrence: $R$ is not a set of nice recurrence if and only if there exist a probability
measure-preserving system $(X, \mu, T)$ and a bounded measurable function $f : X \to \mathbb{R}$
with $\int_X f \, d\mu = 0$ and $\sup_{n \in R} \int_X f \cdot T^n f \, d\mu < 0$. -/
theorem not_isNiceRecurrence_iff_sSup_lt_zero.{u} {R : Set ℕ}
    (hR : ∀ n ∈ R, 0 < n) (hR_ne : R.Nonempty) :
    ¬ IsNiceRecurrence.{u} R ↔
      ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
        (T : X → X) (_ : MeasurePreserving T μ μ) (f : X → ℝ),
        Measurable f ∧ (∃ M, ∀ x, |f x| ≤ M) ∧ (∫ x, f x ∂μ = 0) ∧
        sSup ((fun n : ℕ ↦ ∫ x, f x * f (T^[n] x) ∂μ) '' R) < 0 := by
  rw [not_isNiceRecurrence_iff_exists_neg_correlation hR]
  refine ⟨?_, ?_⟩
  · rintro ⟨X, mX, μ, hprob, T, hT, f, hf, ⟨M, hM⟩, hmean, c, hc0, hcorr⟩
    refine ⟨X, mX, μ, hprob, T, hT, f, hf, ⟨M, hM⟩, hmean, ?_⟩
    have hne_img : ((fun n : ℕ ↦ ∫ x, f x * f (T^[n] x) ∂μ) '' R).Nonempty := hR_ne.image _
    have hle : sSup ((fun n : ℕ ↦ ∫ x, f x * f (T^[n] x) ∂μ) '' R) ≤ -c := by
      refine csSup_le hne_img ?_
      rintro _ ⟨n, hn, rfl⟩
      exact hcorr n hn
    linarith
  · rintro ⟨X, mX, μ, hprob, T, hT, f, hf, ⟨M, hM⟩, hmean, hsup⟩
    have hM0 : 0 ≤ max M 0 := le_max_right M 0
    have hbdd_img : BddAbove ((fun n : ℕ ↦ ∫ x, f x * f (T^[n] x) ∂μ) '' R) := by
      refine ⟨(max M 0) ^ 2, ?_⟩
      rintro _ ⟨n, _, rfl⟩
      have hprod_le : ∀ x, |f x * f (T^[n] x)| ≤ (max M 0) ^ 2 := fun x ↦ by
        rw [abs_mul, sq]
        exact mul_le_mul ((hM x).trans (le_max_left M 0))
          ((hM (T^[n] x)).trans (le_max_left M 0)) (abs_nonneg _) hM0
      calc ∫ x, f x * f (T^[n] x) ∂μ
          ≤ |∫ x, f x * f (T^[n] x) ∂μ| := le_abs_self _
        _ = ‖∫ x, f x * f (T^[n] x) ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x, ‖f x * f (T^[n] x)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _x, (max M 0) ^ 2 ∂μ := by
            refine integral_mono ?_ (integrable_const _) fun x ↦ ?_
            · exact (integrable_of_abs_le μ (hf.mul (hf.comp (hT.iterate n).measurable))
                hprod_le).norm
            · rw [Real.norm_eq_abs]; exact hprod_le x
        _ = (max M 0) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
    let c := -sSup ((fun n : ℕ ↦ ∫ x, f x * f (T^[n] x) ∂μ) '' R)
    refine ⟨X, mX, μ, hprob, T, hT, f, hf, ⟨M, hM⟩, hmean, c, by dsimp [c]; linarith,
      fun n hn ↦ ?_⟩
    have hle : ∫ x, f x * f (T^[n] x) ∂μ ≤
        sSup ((fun m : ℕ ↦ ∫ x, f x * f (T^[m] x) ∂μ) '' R) :=
      le_csSup hbdd_img ⟨n, hn, rfl⟩
    dsimp [c]
    linarith

/-- Prescribed-measure characterization of non-nice-recurrence: for every $R \subseteq \mathbb{N}$
and every target measure $\alpha \in (0, 1)$, $R$ fails to be a set of nice recurrence if and only
if there exist a probability-preserving system $(X, \mu, T)$, a measurable set $A \subseteq X$ of
exact measure $\mu(A) = \alpha$, and $\varepsilon > 0$ such that
$\mu(A \cap T^{-n} A) < \alpha^2 - \varepsilon$ for all positive $n \in R$. -/
theorem not_isNiceRecurrence_iff_exists_measureReal_eq.{u} (R : Set ℕ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ IsNiceRecurrence.{u} R ↔
      ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
        (T : X → X) (_ : MeasurePreserving T μ μ) (A : Set X) (_ : MeasurableSet A)
        (ε : ℝ), 0 < ε ∧ μ.real A = α ∧
        ∀ n ∈ R, 0 < n → μ.real (A ∩ T^[n] ⁻¹' A) < α ^ 2 - ε := by
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · rw [← isNiceRecurrence_diff_zero_iff] at hnot
    have hpos_R : ∀ n ∈ R \ {0}, 0 < n := fun n hn ↦ Nat.pos_of_ne_zero hn.2
    rw [not_isNiceRecurrence_iff_exists_unit_neg_correlation hpos_R] at hnot
    obtain ⟨X, mX, μ, hprob, T, hT, f, hf_meas, hf_bdd, hf_mean, c, ⟨hc0, _⟩, hcorr⟩ := hnot
    have hprob_α : IsProbabilityMeasure (bernoulliMarginAlpha α) :=
      isProbabilityMeasure_bernoulliMarginAlpha hα1
    let κ := min 1 (α / (1 - α))
    have hκ_pos : 0 < κ := lt_min zero_lt_one (div_pos hα0 (by linarith))
    let g : X → ℝ := fun x ↦ κ * f x
    have hg_meas : Measurable g := measurable_const.mul hf_meas
    have hg_bdd : ∀ x, |g x| ≤ min 1 (α / (1 - α)) := fun x ↦ by
      dsimp [g]
      rw [abs_mul, abs_of_pos hκ_pos]
      exact mul_le_of_le_one_right hκ_pos.le (hf_bdd x)
    have hg_mean : ∫ x, g x ∂μ = 0 := by dsimp [g]; rw [integral_const_mul, hf_mean, mul_zero]
    obtain ⟨hA, hνA, hstep⟩ := bernoulliAlpha_extension (G := ℤ) μ hα1 hg_meas hg_bdd hg_mean
    let ν := (Measure.infinitePi fun _ : ℤ ↦ bernoulliMarginAlpha α).prod μ
    have hprob_ν : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    let S := Prod.map (addBernoulliShift (1 : ℤ)) T
    have hS_mp : MeasurePreserving S ν ν := (hstep one_ne_zero hT).1
    let ε := (1 - α) ^ 2 * κ ^ 2 * c / 2
    have hε_pos : 0 < ε := by
      have h1 : 0 < 1 - α := by linarith
      dsimp [ε]; positivity
    refine ⟨(ℤ → ℝ) × X, _, ν, hprob_ν, S, hS_mp, _, hA, ε, hε_pos, hνA,
      fun n hn hpos ↦ ?_⟩
    have hiter : S^[n] = Prod.map (addBernoulliShift (n : ℤ)) (T^[n]) := by
      rw [prodMap_iterate]
      ext ⟨ω, x⟩
      · simp [addBernoulliShift_iterate]
      · rfl
    have hnz : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hpos)
    have hval := (hstep hnz (hT.iterate n)).2
    rw [← hiter] at hval
    have hg_corr : ∫ x, g x * g (T^[n] x) ∂μ = κ ^ 2 * ∫ x, f x * f (T^[n] x) ∂μ := by
      have heq : (fun x ↦ g x * g (T^[n] x)) = fun x ↦ κ ^ 2 * (f x * f (T^[n] x)) := by
        ext x; dsimp [g]; ring
      rw [heq, integral_const_mul]
    have hcn := hcorr n ⟨hn, Nat.ne_of_gt hpos⟩
    have hprod_le : (1 - α) ^ 2 * (κ ^ 2 * ∫ x, f x * f (T^[n] x) ∂μ) ≤
        -((1 - α) ^ 2 * κ ^ 2 * c) := by
      have hnonneg : 0 ≤ (1 - α) ^ 2 * κ ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hcn hnonneg
      linarith
    dsimp only [ν, ε] at hε_pos ⊢
    rw [hval, hg_corr]
    linarith [hprod_le, hε_pos]
  · rintro ⟨X, mX, μ, hprob, T, hT, A, hA, ε, hε, hμA, hlt⟩ hnice
    obtain ⟨n, hn, hpos, hge⟩ := hnice μ hT hA hε
    have hlt_n := hlt n hn hpos
    rw [hμA] at hge
    linarith

/-- A subset $R \subseteq G$ of an additive group $G$ is a *set of nice recurrence for
measure-preserving $G$-actions* (in universe `max v u`) if for every probability space $(X, \mu)$
in `Type (max v u)`, every measure-preserving action $T : G \to X \to X$ satisfying
$T_0 = \mathrm{id}$ and $T_{g_1 + g_2} = T_{g_1} \circ T_{g_2}$, every measurable set
$A \subseteq X$, and every $\varepsilon > 0$, there exists a nonzero $g \in R$ such that
$\mu(A \cap T_g^{-1} A) \ge \mu(A)^2 - \varepsilon$. -/
@[expose] def IsAddGroupNiceRecurrence.{u, v} {G : Type v} [AddGroup G] (R : Set G) : Prop :=
  ∀ ⦃X : Type (max v u)⦄ [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    ⦃T : G → X → X⦄, (∀ x, T 0 x = x) → (∀ g₁ g₂ x, T (g₁ + g₂) x = T g₁ (T g₂ x)) →
    (∀ g, MeasurePreserving (T g) μ μ) →
    ∀ ⦃A : Set X⦄, MeasurableSet A →
    ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ g ∈ R, g ≠ 0 ∧ μ.real A ^ 2 - ε ≤ μ.real (A ∩ T g ⁻¹' A)

/-- Definitional equation for `PaperLib.MeasureTheory.IsAddGroupNiceRecurrence`. -/
theorem isAddGroupNiceRecurrence_def.{u, v} {G : Type v} [AddGroup G] (R : Set G) :
    IsAddGroupNiceRecurrence.{u, v} R =
      ∀ ⦃X : Type (max v u)⦄ [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        ⦃T : G → X → X⦄, (∀ x, T 0 x = x) → (∀ g₁ g₂ x, T (g₁ + g₂) x = T g₁ (T g₂ x)) →
        (∀ g, MeasurePreserving (T g) μ μ) →
        ∀ ⦃A : Set X⦄, MeasurableSet A →
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ g ∈ R, g ≠ 0 ∧ μ.real A ^ 2 - ε ≤ μ.real (A ∩ T g ⁻¹' A) :=
  rfl

/-- Logical characterization of `PaperLib.MeasureTheory.IsAddGroupNiceRecurrence`. -/
theorem isAddGroupNiceRecurrence_iff.{u, v} {G : Type v} [AddGroup G] {R : Set G} :
    IsAddGroupNiceRecurrence.{u, v} R ↔
      ∀ ⦃X : Type (max v u)⦄ [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        ⦃T : G → X → X⦄, (∀ x, T 0 x = x) → (∀ g₁ g₂ x, T (g₁ + g₂) x = T g₁ (T g₂ x)) →
        (∀ g, MeasurePreserving (T g) μ μ) →
        ∀ ⦃A : Set X⦄, MeasurableSet A →
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ g ∈ R, g ≠ 0 ∧ μ.real A ^ 2 - ε ≤ μ.real (A ∩ T g ⁻¹' A) :=
  Iff.rfl

/-- Monotonicity of `PaperLib.MeasureTheory.IsAddGroupNiceRecurrence` under set inclusion. -/
theorem IsAddGroupNiceRecurrence.mono.{u, v} {G : Type v} [AddGroup G] {R₁ R₂ : Set G}
    (hR : IsAddGroupNiceRecurrence.{u, v} R₁) (h : R₁ ⊆ R₂) :
    IsAddGroupNiceRecurrence.{u, v} R₂ := by
  intro X _ μ _ T hT0 hTadd hTmp A hA ε hε
  obtain ⟨g, hg, hne, hbound⟩ := hR μ hT0 hTadd hTmp hA hε
  exact ⟨g, h hg, hne, hbound⟩

/-- Removing `0` from $R \subseteq G$ does not change `IsAddGroupNiceRecurrence`. -/
@[simp]
theorem isAddGroupNiceRecurrence_diff_zero_iff.{u, v} {G : Type v} [AddGroup G] {R : Set G} :
    IsAddGroupNiceRecurrence.{u, v} (R \ {0}) ↔ IsAddGroupNiceRecurrence.{u, v} R := by
  refine ⟨fun h ↦ h.mono sdiff_subset, fun h X _ μ _ T hT0 hTadd hTmp A hA ε hε ↦ ?_⟩
  obtain ⟨g, hg, hne, hbound⟩ := h μ hT0 hTadd hTmp hA hε
  exact ⟨g, ⟨hg, hne⟩, hne, hbound⟩

/-- The empty subset of an additive group $G$ is not a set of nice recurrence. -/
@[simp]
theorem not_isAddGroupNiceRecurrence_empty.{u, v} {G : Type v} [AddGroup G] :
    ¬ IsAddGroupNiceRecurrence.{u, v} (∅ : Set G) := by
  intro h
  obtain ⟨g, hg, -⟩ := h (Measure.dirac (PUnit.unit : PUnit.{max v u + 1}))
    (T := fun _ x ↦ x) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ ↦ MeasurePreserving.id _)
    MeasurableSet.univ one_pos
  exact hg

/-- Bernoulli-shift functional characterization of sets of nonzero group elements failing nice
recurrence for measure-preserving additive-group actions. -/
theorem not_isAddGroupNiceRecurrence_iff_exists_neg_correlation.{u, v} {G : Type v} [AddGroup G]
    {R : Set G} (hR : ∀ g ∈ R, g ≠ 0) :
    ¬ IsAddGroupNiceRecurrence.{u, v} R ↔
      ∃ (X : Type (max v u)) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
        (T : G → X → X), (∀ x, T 0 x = x) ∧ (∀ g₁ g₂ x, T (g₁ + g₂) x = T g₁ (T g₂ x)) ∧
        (∀ g, MeasurePreserving (T g) μ μ) ∧
        ∃ f : X → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧ (∫ x, f x ∂μ = 0) ∧
          ∃ c ∈ Ioc (0 : ℝ) 1, ∀ g ∈ R, ∫ x, f x * f (T g x) ∂μ ≤ -c := by
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · rw [isAddGroupNiceRecurrence_iff] at hnot
    push Not at hnot
    obtain ⟨X, mX, μ, hprob, T, hT0, hTadd, hTmp, A, hA, ε, hε, hfail⟩ := hnot
    obtain ⟨hf_meas, hf_bdd, hf_mean, -⟩ := indicator_centered_step μ (hTmp 0) hA
    let c := min ε 1
    have hc_mem : c ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hε zero_lt_one, min_le_right _ _⟩
    refine ⟨X, mX, μ, hprob, T, hT0, hTadd, hTmp, _, hf_meas, hf_bdd, hf_mean, c, hc_mem,
      fun g hg ↦ ?_⟩
    have hcorr := (indicator_centered_step μ (hTmp g) hA).2.2.2
    have hlt := hfail g hg (hR g hg)
    have hge0 : 0 ≤ μ.real (A ∩ T g ⁻¹' A) := measureReal_nonneg
    have hμA_le : μ.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans probReal_univ.le
    have hμA_ge : 0 ≤ μ.real A := measureReal_nonneg
    have hsq_le : μ.real A ^ 2 ≤ 1 := by nlinarith
    rw [hcorr]
    rcases le_or_gt ε 1 with hε1 | hε1
    · simp only [c, min_eq_left hε1]; linarith
    · simp only [c, min_eq_right hε1.le]; linarith
  · rintro ⟨X, mX, μ, hprob, T, hT0, hTadd, hTmp, f, hf_meas, hf_bdd, hf_mean,
      c, ⟨hc0, _⟩, hcorr⟩ hnice
    have hprob_half : IsProbabilityMeasure (bernoulliMarginAlpha (1 / 2)) :=
      isProbabilityMeasure_bernoulliMarginAlpha (by norm_num)
    have hbnd_half : ∀ x, |f x| ≤ min 1 ((1 / 2 : ℝ) / (1 - 1 / 2)) := by
      intro x; norm_num; exact hf_bdd x
    obtain ⟨hA, hνA, hstep⟩ := bernoulliAlpha_extension (G := G) μ
      (α := 1 / 2) (by norm_num) hf_meas hbnd_half hf_mean
    let ν := (Measure.infinitePi fun _ : G ↦ bernoulliMarginAlpha (1 / 2)).prod μ
    have hprob_ν : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    let S : G → (G → ℝ) × X → (G → ℝ) × X := fun g ↦ Prod.map (addBernoulliShift g) (T g)
    have hS0 : ∀ z, S 0 z = z := fun ⟨ω, x⟩ ↦ by simp [S, hT0]
    have hSadd : ∀ g₁ g₂ z, S (g₁ + g₂) z = S g₁ (S g₂ z) := fun g₁ g₂ ⟨ω, x⟩ ↦ by
      simp [S, addBernoulliShift_add, hTadd]
    have hSmp : ∀ g, MeasurePreserving (S g) ν ν := fun g ↦
      (@measurePreserving_addBernoulliShift G _ _ hprob_half g).prod (hTmp g)
    have hε_pos : 0 < c / 8 := by linarith
    obtain ⟨g, hg, hne, hret⟩ :=
      @hnice ((G → ℝ) × X) _ ν hprob_ν S hS0 hSadd hSmp _ hA (c / 8) hε_pos
    have hval := (hstep hne (hTmp g)).2
    have hcg := hcorr g hg
    dsimp only [ν] at hret
    rw [hνA, hval] at hret
    linarith

/-- Concrete positive witness for `IsAddGroupNiceRecurrence`: the set of nonzero integers is a set
of nice recurrence for measure-preserving $\mathbb{Z}$-actions. -/
theorem isAddGroupNiceRecurrence_int_compl_zero.{u} :
    IsAddGroupNiceRecurrence.{u, 0} ({0}ᶜ : Set ℤ) := by
  intro X _ μ _ T hT0 hTadd hTmp A hA ε hε
  obtain ⟨n, hn, _, hbound⟩ := isNiceRecurrence_Ioi_zero.{u} μ (hTmp 1) hA hε
  have hiter : ∀ m : ℕ, ∀ x : X, (T 1)^[m] x = T (m : ℤ) x := by
    intro m
    induction m with
    | zero => intro x; simp [hT0]
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', ih x, ← hTadd]
      congr 1
      omega
  have hpre : (T 1)^[n] ⁻¹' A = T (n : ℤ) ⁻¹' A := by ext x; simp [hiter n x]
  have hnz : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn)
  exact ⟨(n : ℤ), hnz, hnz, hpre ▸ hbound⟩

/-- Concrete negative witness for `IsAddGroupNiceRecurrence` on a nontrivial group: the set of odd
integers is not a set of nice recurrence for measure-preserving $\mathbb{Z}$-actions. -/
theorem not_isAddGroupNiceRecurrence_int_odd.{u} :
    ¬ IsAddGroupNiceRecurrence.{u, 0} {z : ℤ | Odd z} := by
  intro hodd
  let mY : MeasurableSpace (ULift.{u} Bool) := ⊤
  let μ : @Measure (ULift.{u} Bool) mY :=
    (2⁻¹ : ℝ≥0∞) • (@Measure.dirac _ mY ⟨true⟩ + @Measure.dirac _ mY ⟨false⟩)
  have hprob : @IsProbabilityMeasure (ULift.{u} Bool) mY μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, add_apply,
      @Measure.dirac_apply' _ mY _ _ trivial, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 from one_add_one_eq_two, ENNReal.inv_mul_cancel]
    · exact two_ne_zero
    · exact ENNReal.ofNat_ne_top
  let T : ℤ → ULift.{u} Bool → ULift.{u} Bool :=
    fun z b ↦ if Even z then b else ⟨!b.down⟩
  have hT0 : ∀ b, T 0 b = b := fun b ↦ by simp [T]
  have hTadd : ∀ z₁ z₂ b, T (z₁ + z₂) b = T z₁ (T z₂ b) := by
    intro z₁ z₂ ⟨b⟩
    rcases Int.even_or_odd z₁ with h1 | h1 <;> rcases Int.even_or_odd z₂ with h2 | h2
    · simp [T, h1, h2, h1.add h2]
    · have h2' : ¬ Even z₂ := Int.not_even_iff_odd.mpr h2
      have hsum : ¬ Even (z₁ + z₂) := Int.not_even_iff_odd.mpr (h1.add_odd h2)
      simp [T, h1, h2', hsum]
    · have h1' : ¬ Even z₁ := Int.not_even_iff_odd.mpr h1
      have hsum_odd : Odd (z₁ + z₂) := add_comm z₂ z₁ ▸ h2.add_odd h1
      have hsum : ¬ Even (z₁ + z₂) := Int.not_even_iff_odd.mpr hsum_odd
      simp [T, h1', h2, hsum]
    · have h1' : ¬ Even z₁ := Int.not_even_iff_odd.mpr h1
      have h2' : ¬ Even z₂ := Int.not_even_iff_odd.mpr h2
      simp [T, h1', h2', h1.add_odd h2]
  have hTmp : ∀ z, @MeasurePreserving _ _ mY mY (T z) μ μ := by
    intro z
    refine ⟨fun _ _ ↦ trivial, ?_⟩
    ext s _
    rw [@Measure.map_apply _ _ mY mY _ _ (fun _ _ ↦ trivial) _ trivial]
    simp only [μ, smul_apply, add_apply, @Measure.dirac_apply' _ mY _ _ trivial]
    by_cases hz : Even z
    · simp [T, hz]
    · have h1 : (T z ⁻¹' s).indicator (1 : ULift.{u} Bool → ℝ≥0∞) ⟨true⟩ =
          s.indicator 1 ⟨false⟩ := by
        by_cases hs : (⟨false⟩ : ULift.{u} Bool) ∈ s <;> simp [T, hz, hs]
      have h2 : (T z ⁻¹' s).indicator (1 : ULift.{u} Bool → ℝ≥0∞) ⟨false⟩ =
          s.indicator 1 ⟨true⟩ := by
        by_cases hs : (⟨true⟩ : ULift.{u} Bool) ∈ s <;> simp [T, hz, hs]
      rw [h1, h2, add_comm]
  let A : Set (ULift.{u} Bool) := {⟨true⟩}
  have hμA : μ.real A = 1 / 2 := by
    rw [Measure.real]
    simp only [μ, A, smul_apply, add_apply, @Measure.dirac_apply' _ mY _ _ trivial, smul_eq_mul]
    have ht : ({⟨true⟩} : Set (ULift.{u} Bool)).indicator 1 ⟨true⟩ = (1 : ℝ≥0∞) := by simp
    have hf : ({⟨true⟩} : Set (ULift.{u} Bool)).indicator 1 ⟨false⟩ = (0 : ℝ≥0∞) := by simp
    rw [ht, hf, add_zero, mul_one, ENNReal.toReal_inv]
    norm_num
  obtain ⟨z, hz, -, hret⟩ := @hodd (ULift.{u} Bool) mY μ hprob T hT0 hTadd hTmp A trivial
    (1 / 8) (by norm_num)
  have hempty : A ∩ T z ⁻¹' A = ∅ := by
    ext ⟨b⟩
    have hz' : ¬ Even z := Int.not_even_iff_odd.mpr hz
    simp only [A, mem_inter_iff, mem_singleton_iff, mem_preimage, ULift.ext_iff,
      mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    simp [T, hz']
  rw [hμA, hempty, measureReal_empty] at hret
  norm_num at hret

end PaperLib.MeasureTheory
