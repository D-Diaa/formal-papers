module

public import PaperLib.Probability.LargeDeviations.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.Separation.CompletelyRegular

import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion

/-!
# Varadhan's Integral Lemma and Bryc's Inverse Variational Principle

This module formalizes Laplace's variational method for large deviations
(`\label{sec:ldp-varadhan-bryc}`): Varadhan's integral lemma (`\label{thm:varadhan-lemma}`) and
Bryc's inverse variational principle (`\label{thm:bryc-inverse-varadhan}`), extending
`PaperLib.Probability.LargeDeviations.Basic` and `TauCeti.Probability.LargeDeviations.Basic`.

## Main declarations

- `varadhanDualOn`, `varadhanDualOn_def`, `varadhanDualOn_eq_sSup_image`, `varadhanDualOn_empty`,
  `varadhanDualOn_singleton`, `varadhanDualOn_mono_set`, `varadhanDualOn_mono_fun`,
  `varadhanDualOn_anti_rate`, `varadhanDualOn_add_const`
- `varadhanDual`, `varadhanDual_def`, `varadhanDual_eq_sSup_range`, `varadhanDual_add_const`,
  `varadhanDual_indicator_compl_singleton`
- `HasVaradhanTailCondition`, `hasVaradhanTailCondition_def`,
  `hasVaradhanTailCondition_of_bddAbove`, `hasVaradhanTailCondition_boundedContinuous`,
  `hasVaradhanTailCondition_of_exp_moment`
- `varadhan_lower_bound_open`, `HasWeakLDP.varadhan_lower_bound_open`,
  `HasLDP.varadhan_lower_bound_open`, `HasLDP.varadhan_lower_bound`,
  `varadhan_upper_bound_compact`, `HasWeakLDP.varadhan_upper_bound_compact`,
  `HasLDP.tendsto_varadhan`, `HasLDP.tendsto_varadhan_prob`,
  `HasLDP.tendsto_varadhan_boundedContinuous`,
  `HasLDP.tendsto_varadhan_integral_boundedContinuous`
- `brycRate`, `brycRate_def`, `brycRate_apply`, `lowerSemicontinuous_brycRate`,
  `hasWeakLDP_brycRate`, `isGoodRateFunction_brycRate`, `hasLDP_brycRate`,
  `hasLDP_brycRate_of_compactSpace`, `varadhanDual_brycRate_eq`
- `tendsto_varadhan_dirac_real`, `brycRate_dirac_real`, `varadhanCounterexampleMeasure`,
  `instIsProbabilityMeasureVaradhanCounterexampleMeasure`,
  `isGoodRateFunction_indicator_compl_zero_real`, `hasLDP_varadhanCounterexampleMeasure`,
  `varadhanDual_id_indicator_compl_zero_real`, `tendsto_varadhanCounterexample_id_top`,
  `hasVaradhanTailCondition_varadhanCounterexample_zero`,
  `not_hasVaradhanTailCondition_varadhanCounterexample_id`
-/

public section

open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal

namespace TauCeti.Probability

/-! ### Variational Laplace Dual and Tail Condition -/

section DualAPI

variable {ι X : Type*}

/-- Restricted Varadhan variational functional `sup_{x ∈ S, I x < ∞} (φ x - I x)` in `EReal`. -/
noncomputable def varadhanDualOn (S : Set X) (I : X → ℝ≥0∞) (φ : X → ℝ) : EReal :=
  sSup ((fun x : X ↦ (φ x : EReal) - (I x : EReal)) '' {x ∈ S | I x ≠ ∞})

/-- Definitional expansion of `varadhanDualOn`. -/
theorem varadhanDualOn_def (S : Set X) (I : X → ℝ≥0∞) (φ : X → ℝ) :
    varadhanDualOn S I φ =
      sSup ((fun x : X ↦ (φ x : EReal) - (I x : EReal)) '' {x ∈ S | I x ≠ ∞}) := by rfl

/-- Since `(φ x : EReal) - ⊤ = ⊥`, restricting to `{x ∈ S | I x ≠ ∞}` agrees with taking the
supremum of `(φ x : EReal) - (I x : EReal)` over all `x ∈ S`. -/
theorem varadhanDualOn_eq_sSup_image (S : Set X) (I : X → ℝ≥0∞) (φ : X → ℝ) :
    varadhanDualOn S I φ = sSup ((fun x : X ↦ (φ x : EReal) - (I x : EReal)) '' S) := by
  refine le_antisymm (sSup_le_sSup (image_mono fun _ hx ↦ hx.1)) (sSup_le fun _ ⟨x, hxS, hEq⟩ ↦ ?_)
  subst hEq; by_cases hxI : I x = ∞
  · simp [hxI]
  · exact le_sSup (mem_image_of_mem _ ⟨hxS, hxI⟩)

/-- Over the empty set, the restricted Varadhan dual equals `⊥`. -/
@[simp, grind =]
theorem varadhanDualOn_empty (I : X → ℝ≥0∞) (φ : X → ℝ) :
    varadhanDualOn (∅ : Set X) I φ = ⊥ := by simp [varadhanDualOn]

/-- Over a singleton `{x}`, the restricted Varadhan dual equals `(φ x : EReal) - (I x : EReal)`. -/
@[simp]
theorem varadhanDualOn_singleton (x : X) (I : X → ℝ≥0∞) (φ : X → ℝ) :
    varadhanDualOn ({x} : Set X) I φ = (φ x : EReal) - (I x : EReal) := by
  simp [varadhanDualOn_eq_sSup_image]

/-- Monotonicity of `varadhanDualOn` in the domain `S`. -/
theorem varadhanDualOn_mono_set {S T : Set X} (hST : S ⊆ T) (I : X → ℝ≥0∞) (φ : X → ℝ) :
    varadhanDualOn S I φ ≤ varadhanDualOn T I φ := by
  rw [varadhanDualOn_eq_sSup_image, varadhanDualOn_eq_sSup_image]
  exact sSup_le_sSup (image_mono hST)

/-- Pointwise monotonicity of `varadhanDualOn` in `φ` on `S`. -/
theorem varadhanDualOn_mono_fun (S : Set X) (I : X → ℝ≥0∞) {φ ψ : X → ℝ}
    (hφψ : ∀ x ∈ S, φ x ≤ ψ x) : varadhanDualOn S I φ ≤ varadhanDualOn S I ψ := by
  rw [varadhanDualOn_eq_sSup_image, varadhanDualOn_eq_sSup_image]
  exact sSup_le fun _ ⟨x, hxS, hEq⟩ ↦ hEq ▸
    (EReal.sub_le_sub (EReal.coe_le_coe_iff.2 (hφψ x hxS)) le_rfl).trans
      (le_sSup (mem_image_of_mem _ hxS))

/-- Pointwise antitonicity of `varadhanDualOn` in the rate `I` on `S`. -/
theorem varadhanDualOn_anti_rate (S : Set X) {I₁ I₂ : X → ℝ≥0∞}
    (hI : ∀ x ∈ S, I₁ x ≤ I₂ x) (φ : X → ℝ) :
    varadhanDualOn S I₂ φ ≤ varadhanDualOn S I₁ φ := by
  rw [varadhanDualOn_eq_sSup_image, varadhanDualOn_eq_sSup_image]
  exact sSup_le fun _ ⟨x, hxS, hEq⟩ ↦ hEq ▸
    (EReal.sub_le_sub le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.2 (hI x hxS))).trans
      (le_sSup (mem_image_of_mem _ hxS))

private noncomputable def addCoeOrderIso (c : ℝ) : EReal ≃o EReal where
  toFun x := (c : EReal) + x
  invFun x := ((-c : ℝ) : EReal) + x
  left_inv x := by
    dsimp only; rw [add_comm, EReal.coe_neg, ← sub_eq_add_neg, EReal.add_sub_cancel_left]
  right_inv x := by
    dsimp only
    rw [add_comm, ← neg_neg (c : EReal), ← EReal.coe_neg, ← sub_eq_add_neg,
      EReal.add_sub_cancel_left]
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk]; rw [add_comm (c : EReal) x, add_comm (c : EReal) y]
    exact (EReal.addLECancellable_coe c).add_le_add_iff_right

/-- Adding a real constant `c` to `φ` shifts `varadhanDualOn S I φ` by `(c : EReal)`. -/
theorem varadhanDualOn_add_const (S : Set X) (I : X → ℝ≥0∞) (φ : X → ℝ) (c : ℝ) :
    varadhanDualOn S I (fun x ↦ φ x + c) = varadhanDualOn S I φ + (c : EReal) := by
  rw [varadhanDualOn_eq_sSup_image, varadhanDualOn_eq_sSup_image, add_comm _ (c : EReal)]
  change sSup ((fun x : X ↦ ((φ x + c : ℝ) : EReal) - (I x : EReal)) '' S) =
    addCoeOrderIso c (sSup ((fun x : X ↦ (φ x : EReal) - (I x : EReal)) '' S))
  have himg : ((fun x : X ↦ ((φ x + c : ℝ) : EReal) - (I x : EReal)) '' S) =
      addCoeOrderIso c '' ((fun x : X ↦ (φ x : EReal) - (I x : EReal)) '' S) := by
    rw [← image_comp]; congr 1; ext x
    change ((φ x + c : ℝ) : EReal) - (I x : EReal) =
      (c : EReal) + ((φ x : EReal) - (I x : EReal))
    rcases eq_or_ne (I x) ∞ with htop | hfin
    · simp [htop]
    · lift I x to ℝ≥0 using hfin with r
      rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
      congr 1; ring
  rw [himg, sSup_image, (addCoeOrderIso c).map_sSup]

/-- Global Varadhan variational functional `sup_{x : X, I x < ∞} (φ x - I x)` in `EReal`. -/
noncomputable def varadhanDual (I : X → ℝ≥0∞) (φ : X → ℝ) : EReal :=
  varadhanDualOn Set.univ I φ

/-- Definitional expansion of `varadhanDual`. -/
theorem varadhanDual_def (I : X → ℝ≥0∞) (φ : X → ℝ) :
    varadhanDual I φ = varadhanDualOn Set.univ I φ := by rfl

/-- `varadhanDual I φ` equals the supremum of `(φ x : EReal) - (I x : EReal)` over `x : X`. -/
theorem varadhanDual_eq_sSup_range (I : X → ℝ≥0∞) (φ : X → ℝ) :
    varadhanDual I φ = sSup (Set.range fun x : X ↦ (φ x : EReal) - (I x : EReal)) := by
  rw [varadhanDual_def, varadhanDualOn_eq_sSup_image, image_univ]

/-- Adding a real constant `c` to `φ` shifts `varadhanDual I φ` by `(c : EReal)`. -/
@[simp]
theorem varadhanDual_add_const (I : X → ℝ≥0∞) (φ : X → ℝ) (c : ℝ) :
    varadhanDual I (fun x ↦ φ x + c) = varadhanDual I φ + (c : EReal) :=
  varadhanDualOn_add_const Set.univ I φ c

/-- For the Dirac rate function vanishing only at `x₀`, `varadhanDual` evaluates `φ` at `x₀`. -/
@[simp, grind =]
theorem varadhanDual_indicator_compl_singleton (x₀ : X) (φ : X → ℝ) :
    varadhanDual (Set.indicator ({x₀}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞))) φ =
      (φ x₀ : EReal) := by
  rw [varadhanDual_eq_sSup_range]
  refine le_antisymm (sSup_le fun _ ⟨x, hEq⟩ ↦ hEq ▸ ?_) (le_sSup ⟨x₀, by simp⟩)
  by_cases hx : x = x₀
  · subst hx; simp
  · simp [Set.indicator_of_mem (show x ∈ ({x₀} : Set X)ᶜ from hx)]

/-- **Varadhan's tail condition.** The upper tail exponential integrals of `φ` on `{x | M ≤ φ x}`
have scaled logarithmic upper limit tending to `⊥` (`-∞`) as `M → +∞`. -/
def HasVaradhanTailCondition [MeasurableSpace X] (l : Filter ι) (ε : ι → ℝ≥0)
    (μ : ι → Measure X) (φ : X → ℝ) : Prop :=
  Tendsto (fun M : ℝ ↦ limsup (fun i ↦ ((ε i : ℝ) : EReal) *
    ENNReal.log (∫⁻ x in {x | M ≤ φ x},
      ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l) atTop (𝓝 ⊥)

/-- Definitional unfolding of `HasVaradhanTailCondition`. -/
theorem hasVaradhanTailCondition_def [MeasurableSpace X] (l : Filter ι) (ε : ι → ℝ≥0)
    (μ : ι → Measure X) (φ : X → ℝ) :
    HasVaradhanTailCondition l ε μ φ ↔
      Tendsto (fun M : ℝ ↦ limsup (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (∫⁻ x in {x | M ≤ φ x},
          ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l) atTop (𝓝 ⊥) := Iff.rfl

end DualAPI

/-! ### Varadhan's Integral Lemma -/

section VaradhanLemma

variable {ι X : Type*}

private lemma limsup_coe_add {l : Filter ι} (c : ℝ) (u : ι → EReal) :
    limsup (fun i ↦ (c : EReal) + u i) l = (c : EReal) + limsup u l :=
  (OrderIso.limsup_apply (addCoeOrderIso c)).symm

private lemma liminf_coe_add {l : Filter ι} (c : ℝ) (u : ι → EReal) :
    liminf (fun i ↦ (c : EReal) + u i) l = (c : EReal) + liminf u l :=
  (OrderIso.liminf_apply (addCoeOrderIso c)).symm

private lemma mul_log_ofReal_exp_div_mul {e : ℝ≥0} (he : 0 < e) (c : ℝ) (x : ℝ≥0∞) :
    ((e : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (c / (e : ℝ))) * x) =
      (c : EReal) + ((e : ℝ) : EReal) * ENNReal.log x := by
  have he_real : (0 : ℝ) < (e : ℝ) := NNReal.coe_pos.2 he
  rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 he_real.le) (EReal.coe_ne_top _),
    ← EReal.coe_mul, mul_div_cancel₀ _ he_real.ne']

private lemma limsup_mul_log_eq_bot_of_eventually_zero {l : Filter ι} {ε : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {u : ι → ℝ≥0∞} (hu : ∀ᶠ i in l, u i = 0) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l = ⊥ := by
  have hEq : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (u i)) =ᶠ[l] fun _ ↦ (⊥ : EReal) := by
    filter_upwards [hε_pos, hu] with i hi hui
    simp only [hui, ENNReal.log_zero]
    exact EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 hi))
  rw [limsup_congr hEq, limsup_const_bot]

private lemma limsup_setLIntegral_le_add [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (μ : ι → Measure X) {S : Set X} (hS : MeasurableSet S)
    {φ : X → ℝ} (c : ℝ) (hφ : ∀ x ∈ S, φ x ≤ c) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in S, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤
      (c : EReal) + limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i S)) l := by
  refine (limsup_le_limsup (hε_pos.mono fun i hi ↦ ?_)).trans_eq (limsup_coe_add c _)
  have hint : ∫⁻ x in S, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i ≤
      ENNReal.ofReal (Real.exp (c / (ε i : ℝ))) * μ i S :=
    (setLIntegral_mono' hS fun x hx ↦ ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hφ x hx) (NNReal.coe_nonneg _)))).trans_eq
      (by simp)
  rw [← mul_log_ofReal_exp_div_mul hi c (μ i S)]
  exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hint) (by exact_mod_cast (ε i).2)

private lemma limsup_mul_log_univ_le_zero [MeasurableSpace X] (l : Filter ι) [l.NeBot]
    (ε : ι → ℝ≥0) (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0 := by
  have hzero : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) =
      fun _ ↦ (0 : EReal) := funext fun _ ↦ by simp [measure_univ]
  rw [hzero, limsup_const]

/-- **Varadhan's Integral Lemma (a): Open-set variational lower bound.** If `μ` satisfies the
open-set LDP lower bound with `I` and `ε > 0` eventually along `l`, then for every open `G ⊆ X`
and lower semicontinuous `φ`, `varadhanDualOn G I φ` bounds the scaled logarithmic lower limit of
`∫⁻ x in G, exp (φ x / ε i) ∂μ i` from below. -/
theorem varadhan_lower_bound_open [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (hlow : ∀ U : Set X, IsOpen U → -(↑(sInf (I '' U)) : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U)) l)
    {G : Set X} (hG : IsOpen G) {φ : X → ℝ} (hφ : LowerSemicontinuous φ) :
    varadhanDualOn G I φ ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in G, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l := by
  rw [varadhanDualOn_def]
  refine sSup_le fun _ ⟨x₀, ⟨hx₀G, hx₀I⟩, hEq⟩ ↦ hEq ▸ ?_
  lift I x₀ to ℝ≥0 using hx₀I with r hr
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
  have hδ : 0 < (φ x₀ - (r : ℝ)) - z := sub_pos.2
    (by rwa [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hz)
  set δ : ℝ := (φ x₀ - (r : ℝ)) - z
  set U : Set X := G ∩ {x : X | φ x₀ - δ < φ x}
  have hU_open : IsOpen U := hG.inter (hφ.isOpen_preimage _)
  have hIU : sInf (I '' U) ≤ r := hr ▸ sInf_le (mem_image_of_mem I ⟨hx₀G, by simp [hδ]⟩)
  have hpoint : ∀ᶠ i in l,
      ((φ x₀ - δ : ℝ) : EReal) + ((ε i : ℝ) : EReal) * ENNReal.log (μ i U) ≤
        ((ε i : ℝ) : EReal) *
          ENNReal.log (∫⁻ x in G, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i) := by
    filter_upwards [hε_pos] with i hi
    have hconst : ENNReal.ofReal (Real.exp ((φ x₀ - δ) / (ε i : ℝ))) * μ i U =
        ∫⁻ _ in U, ENNReal.ofReal (Real.exp ((φ x₀ - δ) / (ε i : ℝ))) ∂μ i := by simp
    have hint_le := hconst.trans_le ((setLIntegral_mono' hU_open.measurableSet fun x hx ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (div_le_div_of_nonneg_right hx.2.le (NNReal.coe_nonneg _)))).trans
      (lintegral_mono_set Set.inter_subset_left))
    rw [← mul_log_ofReal_exp_div_mul hi (φ x₀ - δ) (μ i U)]
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hint_le) (by exact_mod_cast (ε i).2)
  have hneg_r : -((r : ℝ) : EReal) ≤ -(↑(sInf (I '' U)) : EReal) := by
    rw [← EReal.coe_nnreal_eq_coe_real]
    exact EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hIU)
  have hz_eq : (z : EReal) = ((φ x₀ - δ : ℝ) : EReal) + -((r : ℝ) : EReal) := by
    rw [← EReal.coe_neg, ← EReal.coe_add]; congr 1; dsimp [δ]; ring
  exact (hz_eq.trans_le (add_le_add_right hneg_r _)).trans
    ((add_le_add_right (hlow U hU_open) _).trans
      ((liminf_coe_add (φ x₀ - δ) _).symm.trans_le (liminf_le_liminf hpoint)))

/-- Open-set Varadhan lower bound for `HasWeakLDP`. -/
theorem HasWeakLDP.varadhan_lower_bound_open [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (hw : HasWeakLDP l ε μ I) {G : Set X} (hG : IsOpen G) {φ : X → ℝ}
    (hφ : LowerSemicontinuous φ) :
    varadhanDualOn G I φ ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in G, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l :=
  TauCeti.Probability.varadhan_lower_bound_open hε_pos hw.lower_bound hG hφ

/-- Open-set Varadhan lower bound for `HasLDP`. -/
theorem HasLDP.varadhan_lower_bound_open [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) {G : Set X} (hG : IsOpen G) {φ : X → ℝ}
    (hφ : LowerSemicontinuous φ) :
    varadhanDualOn G I φ ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in G, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l :=
  TauCeti.Probability.varadhan_lower_bound_open hε_pos
    (fun U hU ↦ sInf_image (f := I) (s := U) ▸ h.lower_bound U hU) hG hφ

/-- Global Varadhan lower bound on `X` for `HasLDP` and lower semicontinuous `φ`. -/
theorem HasLDP.varadhan_lower_bound [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) {φ : X → ℝ} (hφ : LowerSemicontinuous φ) :
    varadhanDual I φ ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l := by
  simpa [varadhanDual_def] using h.varadhan_lower_bound_open hε_pos isOpen_univ hφ

/-- **Varadhan's Integral Lemma (b): Compact-set variational upper bound.** On a Hausdorff space
`X` with open sets measurable, if `I` is lower semicontinuous, `μ` satisfies the compact-set upper
bound, `ε → 0`, and `ε > 0` eventually along `l`, then for every compact `K ⊆ X` and upper
semicontinuous `φ : X → ℝ`, `limsup (ε i * log (∫⁻ x in K, exp (φ x / ε i) ∂μ i))` is at most
`varadhanDualOn K I φ`. -/
theorem varadhan_upper_bound_compact [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (hI_lsc : LowerSemicontinuous I)
    (hub : ∀ C : Set X, IsCompact C →
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i C)) l ≤ -(↑(sInf (I '' C)) : EReal))
    {K : Set X} (hK : IsCompact K) {φ : X → ℝ} (hφ : UpperSemicontinuous φ) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (∫⁻ x in K, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤
      varadhanDualOn K I φ := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [limsup_mul_log_eq_bot_of_eventually_zero hε_pos (Eventually.of_forall fun _ ↦ by simp)]
    exact bot_le
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  obtain ⟨A, hΛA, hAz⟩ := EReal.exists_between_coe_real hz
  set δ : ℝ := z - A
  have hδ : 0 < δ := sub_pos.2 (EReal.coe_lt_coe_iff.1 hAz)
  let _ : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hcover : ∀ x : K, ∃ C : Set X, IsCompact C ∧ MeasurableSet C ∧
      (Subtype.val ⁻¹' C) ∈ 𝓝 x ∧ (∀ y ∈ C, φ y ≤ φ x + δ) ∧
      (((φ x - A : ℝ) : EReal)) ≤ (↑(sInf (I '' C)) : EReal) := fun x ↦ by
    have hWx : ∃ W : Set X, IsOpen W ∧ (x : X) ∈ W ∧
        ∀ y ∈ W, (((φ x - A : ℝ) : EReal)) ≤ (I y : EReal) := by
      rcases lt_or_ge (φ x - A) 0 with hneg | hnonneg
      · exact ⟨Set.univ, isOpen_univ, trivial, fun y _ ↦
          (EReal.coe_neg'.2 hneg).le.trans (EReal.coe_ennreal_nonneg _)⟩
      · have hIx_gt : ENNReal.ofReal (φ x - A) < I x := by
          by_cases hItop : I x = ∞
          · simp [hItop]
          · have hle_dual : (φ x : EReal) - (I x : EReal) ≤ varadhanDualOn K I φ := by
              rw [varadhanDualOn_eq_sSup_image]
              exact le_sSup (mem_image_of_mem _ x.2)
            have hlt_A := lt_of_le_of_lt hle_dual hΛA
            obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, I x = r :=
              ⟨(I x).toNNReal, (ENNReal.coe_toNNReal hItop).symm⟩
            rw [hr, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hlt_A
            rw [hr, ENNReal.ofReal_lt_coe_iff hnonneg]; linarith
        refine ⟨{y : X | ENNReal.ofReal (φ x - A) < I y}, hI_lsc.isOpen_preimage _, hIx_gt,
          fun y hy ↦ ?_⟩
        have h1 := EReal.coe_ennreal_le_coe_ennreal_iff.2 hy.le
        rwa [EReal.coe_ennreal_ofReal, max_eq_left hnonneg] at h1
    obtain ⟨W, hW_open, hxW, hW_le⟩ := hWx
    obtain ⟨F, ⟨hFx, hFclosed⟩, hFsub⟩ := (closed_nhds_basis x).mem_iff.1
      ((continuous_subtype_val.isOpen_preimage _
        ((hφ.isOpen_preimage (φ x + δ)).inter hW_open)).mem_nhds ⟨lt_add_of_pos_right _ hδ, hxW⟩)
    have hC_cpt : IsCompact (Subtype.val '' F) := hFclosed.isCompact.image continuous_subtype_val
    refine ⟨Subtype.val '' F, hC_cpt, hC_cpt.isClosed.measurableSet,
      Filter.mem_of_superset hFx fun y hy ↦ ⟨y, hy, rfl⟩,
      by rintro _ ⟨y, hy, rfl⟩; exact (hFsub hy).1.le, ?_⟩
    rcases lt_or_ge (φ x - A) 0 with hneg | hnonneg
    · exact (EReal.coe_neg'.2 hneg).le.trans (EReal.coe_ennreal_nonneg _)
    · have hle_sInf : ENNReal.ofReal (φ x - A) ≤ sInf (I '' (Subtype.val '' F)) := by
        refine le_sInf ?_; rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hnonneg]
        exact hW_le y (hFsub hy).2
      have h2 := EReal.coe_ennreal_le_coe_ennreal_iff.2 hle_sInf
      rwa [EReal.coe_ennreal_ofReal, max_eq_left hnonneg] at h2
  choose C hC_cpt hC_meas hC_nhds hC_φ hC_I using hcover
  obtain ⟨S, _, hS_cover⟩ := isCompact_univ.elim_nhds_subcover
    (fun x : K ↦ interior (Subtype.val ⁻¹' C x))
    (fun x _ ↦ isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 (hC_nhds x)))
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hxS, _⟩ := mem_iUnion₂.1 (hS_cover (mem_univ (⟨hKne.some, hKne.some_mem⟩ : K)))
    exact ⟨x, hxS⟩
  have hK_sub : K ⊆ ⋃ x ∈ S, C x := fun y hy ↦ by
    obtain ⟨x, hxS, hxmem⟩ := mem_iUnion₂.1 (hS_cover (mem_univ (⟨y, hy⟩ : K)))
    exact mem_biUnion hxS (interior_subset hxmem : (⟨y, hy⟩ : K) ∈ Subtype.val ⁻¹' C x)
  refine ((limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone ((lintegral_mono_set hK_sub).trans
      (TauCeti.lintegral_biUnion_finset_le S C _))) (by exact_mod_cast (ε i).2))).trans_eq
    (limsup_mul_log_finset_sum_of_nonempty hε hS_ne _)).trans (Finset.sup_le fun x _ ↦ ?_)
  have hnegI : -(↑(sInf (I '' C x)) : EReal) ≤ ((-(φ x - A) : ℝ) : EReal) := by
    rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 (hC_I x)
  refine (limsup_setLIntegral_le_add hε_pos μ (hC_meas x) (φ x + δ) (hC_φ x)).trans
    ((add_le_add_right ((hub (C x) (hC_cpt x)).trans hnegI) _).trans ?_)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]; dsimp [δ]; linarith

/-- Compact-set Varadhan upper bound for `HasWeakLDP`. -/
theorem HasWeakLDP.varadhan_upper_bound_compact [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} {I : X → ℝ≥0∞} (hw : HasWeakLDP l ε μ I)
    {K : Set X} (hK : IsCompact K) {φ : X → ℝ} (hφ : UpperSemicontinuous φ) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (∫⁻ x in K, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤
      varadhanDualOn K I φ :=
  TauCeti.Probability.varadhan_upper_bound_compact hε hε_pos hw.lowerSemicontinuous hw.upper_bound
    hK hφ

private lemma exists_slab_partition {L M δ : ℝ} (hLM : L < M) (hδ : 0 < δ) :
    ∃ (m : ℕ) (y : ℕ → ℝ), 0 < m ∧ (∀ k < m, y (k + 1) - y k ≤ δ) ∧
      Set.Icc L M ⊆ ⋃ k ∈ Finset.range m, Set.Icc (y k) (y (k + 1)) := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((M - L) / δ)
  set m : ℕ := k₀ + 1
  have hm_real : (0 : ℝ) < m := by positivity
  set step : ℝ := (M - L) / m
  have hstep_pos : 0 < step := div_pos (sub_pos.2 hLM) hm_real
  set y : ℕ → ℝ := fun k ↦ L + (k : ℝ) * step
  refine ⟨m, y, Nat.succ_pos _, fun k _ ↦ ?_, fun u ⟨huL, huM⟩ ↦ ?_⟩
  · rw [show y (k + 1) - y k = step by dsimp [y]; push_cast; ring]
    refine (div_le_iff₀ hm_real).2 ?_
    linarith [(div_lt_iff₀ hδ).1 (lt_trans hk₀ (by dsimp [m]; push_cast; linarith : _ < (m : ℝ)))]
  · by_cases hu_eq : u = M
    · refine Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_self k₀)) ?_
      have hyM : y m = M := by dsimp [y, step]; rw [mul_div_cancel₀ _ hm_real.ne']; ring
      have hyk₀ : y k₀ ≤ M := by
        rw [← hyM]; dsimp [y]; nlinarith [show (k₀ : ℝ) ≤ m by dsimp [m]; push_cast; linarith]
      exact ⟨hu_eq ▸ hyk₀, hu_eq ▸ hyM.ge⟩
    · set k : ℕ := ⌊(u - L) / step⌋₊
      have hk_lt : k < m := (Nat.floor_lt (div_nonneg (sub_nonneg.2 huL) hstep_pos.le)).2 <| by
        dsimp [step]; rw [div_div_eq_mul_div, div_lt_iff₀ (sub_pos.2 hLM), mul_comm (m : ℝ)]
        exact mul_lt_mul_of_pos_right (sub_lt_sub_right (lt_of_le_of_ne huM hu_eq) L) hm_real
      refine Set.mem_biUnion (Finset.mem_range.2 hk_lt) ⟨?_, ?_⟩
      · dsimp [y]; linarith [(le_div_iff₀ hstep_pos).1
          (Nat.floor_le (div_nonneg (sub_nonneg.2 huL) hstep_pos.le))]
      · have hlt_succ : (u - L) / step < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        dsimp [y]; push_cast; linarith [(div_lt_iff₀ hstep_pos).1 hlt_succ]

/-- **Varadhan's Integral Lemma (c): Global Laplace–Varadhan Theorem under Tail Negligibility.**
If `μ` satisfies `HasLDP l ε μ I` along a nontrivial filter `l` with `ε → 0`, `ε > 0` eventually,
and `limsup (ε i * log (μ i univ)) ≤ 0`, then for every continuous `φ : X → ℝ` satisfying
`HasVaradhanTailCondition l ε μ φ`, the scaled logarithmic Laplace integrals converge along `l`
to `varadhanDual I φ` (requiring neither `T2Space X` nor goodness of `I`). -/
theorem HasLDP.tendsto_varadhan [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I)
    (hμ_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0)
    {φ : X → ℝ} (hφ : Continuous φ) (htail : HasVaradhanTailCondition l ε μ φ) :
    Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l
      (𝓝 (varadhanDual I φ)) := by
  have hlow := h.varadhan_lower_bound hε_pos hφ.lowerSemicontinuous
  suffices hup : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤
      varadhanDual I φ by
    have hls : liminf (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤
      limsup (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l := liminf_le_limsup
    exact tendsto_of_liminf_eq_limsup (le_antisymm (hls.trans hup) hlow)
      (le_antisymm hup (hlow.trans hls))
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  obtain ⟨B, hΛB, hBz⟩ := EReal.exists_between_coe_real hz
  set δ : ℝ := z - B
  have hδ : 0 < δ := sub_pos.2 (EReal.coe_lt_coe_iff.1 hBz)
  set L : ℝ := B - 1
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 ((EReal.tendsto_nhds_bot_iff_real.1 htail) B)
  set M : ℝ := max M₀ (L + 1)
  have hLM : L < M := lt_of_lt_of_le (lt_add_one L) (le_max_right M₀ (L + 1))
  obtain ⟨m, y, hm_pos, hy_mesh, hy_cover⟩ := exists_slab_partition hLM hδ
  set F : ℕ → Set X := fun k ↦ {x : X | y k ≤ φ x ∧ φ x ≤ y (k + 1)}
  have hF_closed : ∀ k, IsClosed (F k) := fun k ↦
    (isClosed_le continuous_const hφ).inter (isClosed_le hφ continuous_const)
  have hA0_le : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in {x | φ x < L},
        ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤ (z : EReal) := by
    have hle_univ : limsup (fun i ↦
        ((ε i : ℝ) : EReal) * ENNReal.log (μ i {x | φ x < L})) l ≤ 0 :=
      (limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (measure_mono (subset_univ _))) (by exact_mod_cast (ε i).2))).trans
        hμ_univ
    refine (limsup_setLIntegral_le_add hε_pos μ (isOpen_lt hφ continuous_const).measurableSet L
      (fun _ hx ↦ le_of_lt hx)).trans ((add_le_add_right hle_univ (L : EReal)).trans ?_)
    rw [add_zero, EReal.coe_le_coe_iff]; dsimp [L]; linarith [EReal.coe_lt_coe_iff.1 hBz]
  have hFk_le : ∀ k ∈ Finset.range m, limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in F k, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤
      (z : EReal) := fun k hk ↦ by
    have hmesh_k := hy_mesh k (Finset.mem_range.1 hk)
    refine (limsup_setLIntegral_le_add hε_pos μ (hF_closed k).measurableSet (y (k + 1))
      (fun _ hx ↦ hx.2)).trans ((add_le_add_right (h.upper_bound (F k) (hF_closed k)) _).trans ?_)
    rcases eq_or_ne (⨅ x ∈ F k, I x) ∞ with htop | hfin
    · simp [htop]
    · lift (⨅ x ∈ F k, I x) to ℝ≥0 using hfin with r hr
      have h_inf_bound : y (k + 1) - (r : ℝ) ≤ z := by
        by_contra hgt; push Not at hgt
        set η : ℝ := (y (k + 1) - (r : ℝ) - z) / 2
        let r_plus : ℝ≥0 := ⟨(r : ℝ) + η, add_nonneg r.2 (by dsimp [η]; linarith)⟩
        have hex : ∃ x₂ ∈ F k, I x₂ < (r_plus : ℝ≥0∞) := by
          simpa only [iInf_lt_iff, exists_prop] using (show (⨅ x ∈ F k, I x) < (r_plus : ℝ≥0∞) by
            rw [← hr, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
            change (r : ℝ) < (r : ℝ) + η; dsimp [η]; linarith)
        obtain ⟨x₂, hx₂F, hx₂_lt⟩ := hex
        obtain ⟨r₂, hr₂⟩ : ∃ r₂ : ℝ≥0, I x₂ = r₂ :=
          ⟨(I x₂).toNNReal, (ENNReal.coe_toNNReal (ne_top_of_lt hx₂_lt)).symm⟩
        rw [hr₂, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hx₂_lt
        have hr₂_lt : (r₂ : ℝ) < (r : ℝ) + η := hx₂_lt
        have h1 : (φ x₂ : EReal) - (I x₂ : EReal) < (B : EReal) :=
          lt_of_le_of_lt (by rw [varadhanDual_eq_sSup_range]; exact le_sSup ⟨x₂, rfl⟩) hΛB
        rw [hr₂, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at h1
        dsimp [δ, η] at *; linarith [hx₂F.1]
      rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  have hcover_X : (Set.univ : Set X) =
      {x | φ x < L} ∪ ((⋃ k ∈ Finset.range m, F k) ∪ {x | M ≤ φ x}) := by
    ext x; simp only [mem_univ, mem_union, mem_ofPred_eq, true_iff]
    rcases lt_or_ge (φ x) L with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ((le_or_gt M (φ x)).symm.imp
        (fun h2 ↦ by simpa [F] using hy_cover ⟨h1, h2.le⟩) id)
  have hint_split : ∀ i, ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i ≤
      (∫⁻ x in {x | φ x < L}, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i) +
        ((∑ k ∈ Finset.range m,
          ∫⁻ x in F k, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i) +
        (∫⁻ x in {x | M ≤ φ x}, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) := fun i ↦ by
    rw [← setLIntegral_univ, hcover_X]
    exact (lintegral_union_le _ _ _).trans (add_le_add_right ((lintegral_union_le _ _ _).trans
      (add_le_add_left (TauCeti.lintegral_biUnion_finset_le (Finset.range m) F _) _)) _)
  refine ((limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone (hint_split i)) (by exact_mod_cast (ε i).2))).trans_eq ?_).trans
    (max_le hA0_le (max_le (Finset.sup_le hFk_le) ((hM₀ M (le_max_left _ _)).le.trans hBz.le)))
  rw [limsup_mul_log_add hε, limsup_mul_log_add hε,
    limsup_mul_log_finset_sum_of_nonempty hε (Finset.nonempty_range_iff.2 hm_pos.ne')]

/-- Global Varadhan Integral Theorem for probability measures (`μ i univ = 1`). -/
theorem HasLDP.tendsto_varadhan_prob [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) {φ : X → ℝ} (hφ : Continuous φ)
    (htail : HasVaradhanTailCondition l ε μ φ) :
    Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l
      (𝓝 (varadhanDual I φ)) :=
  h.tendsto_varadhan hε hε_pos (limsup_mul_log_univ_le_zero l ε μ) hφ htail

/-- **Sufficient Condition 1 for Varadhan's Tail Condition: Boundedness Above.** Any function
`φ : X → ℝ` whose range is bounded above satisfies `HasVaradhanTailCondition` whenever `ε > 0`
eventually along `l`. -/
theorem hasVaradhanTailCondition_of_bddAbove [MeasurableSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < ε i) (μ : ι → Measure X)
    {φ : X → ℝ} (hbdd : BddAbove (Set.range φ)) : HasVaradhanTailCondition l ε μ φ := by
  obtain ⟨C, hC⟩ := hbdd
  refine tendsto_nhds_of_eventually_eq (eventually_atTop.2 ⟨C + 1, fun M hM ↦ ?_⟩)
  have hempty : {x : X | M ≤ φ x} = ∅ := eq_empty_of_forall_notMem fun x hx ↦
    not_le_of_gt (lt_of_le_of_lt (hC (mem_range_self x)) (by linarith)) hx
  exact limsup_mul_log_eq_bot_of_eventually_zero hε_pos
    (Eventually.of_forall fun _ ↦ by simp [hempty])

/-- Every bounded continuous function `φ : X →ᵇ ℝ` satisfies `HasVaradhanTailCondition`. -/
theorem hasVaradhanTailCondition_boundedContinuous [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (μ : ι → Measure X) (φ : X →ᵇ ℝ) : HasVaradhanTailCondition l ε μ φ :=
  hasVaradhanTailCondition_of_bddAbove hε_pos μ
    ⟨‖φ‖, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (φ.norm_coe_le_norm x)).2⟩

/-- **Varadhan's Integral Theorem for Bounded Continuous Potentials.** Under `HasLDP l ε μ I`
and `limsup (ε i * log (μ i univ)) ≤ 0`, every `φ : X →ᵇ ℝ` satisfies Varadhan's formula. -/
theorem HasLDP.tendsto_varadhan_boundedContinuous [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} {I : X → ℝ≥0∞} (h : HasLDP l ε μ I)
    (hμ_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0)
    (φ : X →ᵇ ℝ) :
    Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l
      (𝓝 (varadhanDual I φ)) :=
  h.tendsto_varadhan hε hε_pos hμ_univ φ.continuous
    (hasVaradhanTailCondition_boundedContinuous hε_pos μ φ)

/-- Bochner-integral formulation of Varadhan's theorem for `φ : X →ᵇ ℝ` and probability
measures `μ i`. -/
theorem HasLDP.tendsto_varadhan_integral_boundedContinuous [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) (φ : X →ᵇ ℝ) :
    Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal (∫ x, Real.exp (φ x / (ε i : ℝ)) ∂μ i))) l
      (𝓝 (varadhanDual I φ)) := by
  refine (h.tendsto_varadhan_boundedContinuous hε hε_pos
    (limsup_mul_log_univ_le_zero l ε μ) φ).congr' (hε_pos.mono fun i _ ↦ ?_)
  have hint : Integrable (fun x ↦ Real.exp (φ x / (ε i : ℝ))) (μ i) :=
    (integrable_const (Real.exp (‖φ‖ / |(ε i : ℝ)|))).mono'
      (Real.continuous_exp.comp (φ.continuous.div_const _)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
        exact (le_abs_self _).trans ((abs_div _ _).trans_le
          (div_le_div_of_nonneg_right (φ.norm_coe_le_norm x) (abs_nonneg _))))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]

/-- **Sufficient Condition 2 for Varadhan's Tail Condition: Superlinear Exponential Moment.**
If for some `γ > 1` the scaled logarithmic `γ`-moment of `exp (φ / ε i)` has `limsup < ⊤`,
then any Borel measurable `φ : X → ℝ` satisfies `HasVaradhanTailCondition`. -/
theorem hasVaradhanTailCondition_of_exp_moment [MeasurableSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X}
    {φ : X → ℝ} (hφ : Measurable φ) {γ : ℝ} (hγ : 1 < γ)
    (hmom : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (γ * φ x / (ε i : ℝ))) ∂μ i)) l < ⊤) :
    HasVaradhanTailCondition l ε μ φ := by
  obtain ⟨R, hmom_R, _⟩ := EReal.exists_between_coe_real hmom
  rw [HasVaradhanTailCondition, EReal.tendsto_nhds_bot_iff_real]
  intro A
  have hγ1 : 0 < γ - 1 := sub_pos.2 hγ
  refine eventually_atTop.2 ⟨max 1 ((R - A + 1) / (γ - 1)), fun M hM ↦ ?_⟩
  have hpt : ∀ᶠ i in l, ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in {x | M ≤ φ x}, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i) ≤
      ((-(γ - 1) * M : ℝ) : EReal) + ((ε i : ℝ) : EReal) *
        ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (γ * φ x / (ε i : ℝ))) ∂μ i) := by
    filter_upwards [hε_pos] with i hi
    have hint : ∫⁻ x in {x | M ≤ φ x}, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i ≤
        ENNReal.ofReal (Real.exp ((-(γ - 1) * M) / (ε i : ℝ))) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (γ * φ x / (ε i : ℝ))) ∂μ i := by
      refine (setLIntegral_mono' (measurableSet_le measurable_const hφ) fun x hx ↦ ?_).trans
        ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le
          (mul_le_mul_right (setLIntegral_le_lintegral _ _) _))
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      rw [← add_div, div_le_div_iff_of_pos_right (NNReal.coe_pos.2 hi)]
      linarith [mul_le_mul_of_nonneg_left hx hγ1.le]
    rw [← mul_log_ofReal_exp_div_mul hi (-(γ - 1) * M) _]
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hint) (by exact_mod_cast (ε i).2)
  refine lt_of_le_of_lt ((limsup_le_limsup hpt).trans_eq (limsup_coe_add _ _))
    (lt_of_le_of_lt (add_le_add_right hmom_R.le _) ?_)
  rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
  linarith [(div_le_iff₀ hγ1).1 (le_trans (le_max_right _ _) hM)]

end VaradhanLemma

/-! ### Bryc's Inverse Variational Principle -/

section BrycInverse

variable {ι X : Type*}

/-- **Bryc's variational rate function.** Given a real functional `Λ : (X →ᵇ ℝ) → ℝ`,
`brycRate Λ x` is the Legendre-type supremum `sup_{f ∈ C_b(X, ℝ)} ofReal (f x - Λ f)`. -/
noncomputable def brycRate [TopologicalSpace X] (Λ : (X →ᵇ ℝ) → ℝ) (x : X) : ℝ≥0∞ :=
  sSup ((fun f : X →ᵇ ℝ ↦ ENNReal.ofReal (f x - Λ f)) '' Set.univ)

/-- Definitional expansion of `brycRate`. -/
theorem brycRate_def [TopologicalSpace X] (Λ : (X →ᵇ ℝ) → ℝ) :
    brycRate Λ =
      fun x ↦ sSup ((fun f : X →ᵇ ℝ ↦ ENNReal.ofReal (f x - Λ f)) '' Set.univ) := by rfl

/-- Pointwise evaluation of `brycRate`. -/
theorem brycRate_apply [TopologicalSpace X] (Λ : (X →ᵇ ℝ) → ℝ) (x : X) :
    brycRate Λ x =
      sSup ((fun f : X →ᵇ ℝ ↦ ENNReal.ofReal (f x - Λ f)) '' Set.univ) := by rfl

/-- `brycRate Λ` is unconditionally lower semicontinuous as a supremum of continuous maps. -/
theorem lowerSemicontinuous_brycRate [TopologicalSpace X] (Λ : (X →ᵇ ℝ) → ℝ) :
    LowerSemicontinuous (brycRate Λ) := by
  rw [show brycRate Λ = fun x ↦ ⨆ f : X →ᵇ ℝ, ENNReal.ofReal (f x - Λ f) by
    ext x; rw [brycRate_apply, image_univ, sSup_range]]
  exact lowerSemicontinuous_iSup fun f ↦
    (ENNReal.continuous_ofReal.comp (f.continuous.sub continuous_const)).lowerSemicontinuous

private lemma bryc_functional_add_const [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} {Λ : (X →ᵇ ℝ) → ℝ}
    (hΛ : ∀ f : X →ᵇ ℝ, Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / (ε i : ℝ))) ∂μ i)) l
      (𝓝 (Λ f : EReal)))
    (f : X →ᵇ ℝ) (c : ℝ) : Λ (f + BoundedContinuousFunction.const X c) = Λ f + c := by
  have hEq : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (∫⁻ x, ENNReal.ofReal
      (Real.exp ((f + BoundedContinuousFunction.const X c) x / (ε i : ℝ))) ∂μ i))
      =ᶠ[l] fun i ↦ (c : EReal) + ((ε i : ℝ) : EReal) *
        ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / (ε i : ℝ))) ∂μ i) := by
    filter_upwards [hε_pos] with i hi
    have hfun : (fun x ↦ ENNReal.ofReal
        (Real.exp ((f + BoundedContinuousFunction.const X c) x / (ε i : ℝ)))) =
        fun x ↦ ENNReal.ofReal (Real.exp (c / (ε i : ℝ))) *
          ENNReal.ofReal (Real.exp (f x / (ε i : ℝ))) := funext fun x ↦ by
      simp only [FunLike.coe_add, Pi.add_apply, BoundedContinuousFunction.const_apply,
        add_comm (f x) c, add_div, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_log_ofReal_exp_div_mul hi c _
  have ht2 : Tendsto (fun i ↦ (c : EReal) + ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / (ε i : ℝ))) ∂μ i)) l
      (𝓝 (((c + Λ f : ℝ) : EReal))) := by
    rw [EReal.coe_add]; exact (addCoeOrderIso c).continuous.continuousAt.tendsto.comp (hΛ f)
  linarith [EReal.coe_eq_coe_iff.1
    (tendsto_nhds_unique ((hΛ (f + BoundedContinuousFunction.const X c)).congr' hEq) ht2)]

private lemma exists_bcf_separating_open [TopologicalSpace X] [CompletelyRegularSpace X]
    {G : Set X} (hG : IsOpen G) {x₀ : X} (hx₀ : x₀ ∈ G) {M : ℝ} (hM : 0 ≤ M) :
    ∃ f : X →ᵇ ℝ, f x₀ = 0 ∧ (∀ y, f y ≤ 0) ∧ (∀ y ∈ Gᶜ, f y = -M) := by
  obtain ⟨ψ, hψ_cont, hψ_x₀, hψ_Gc⟩ :=
    CompletelyRegularSpace.completely_regular_isOpen x₀ G hG hx₀
  refine ⟨BoundedContinuousFunction.mkOfBound
      ⟨fun y ↦ -M * (ψ y : ℝ), continuous_const.mul (continuous_subtype_val.comp hψ_cont)⟩ M ?_,
    by simp [hψ_x₀], fun y ↦ ?_, fun y hy ↦ ?_⟩
  · intro x y; change |-M * (ψ x : ℝ) - -M * (ψ y : ℝ)| ≤ M
    exact abs_le.2 ⟨by nlinarith [(ψ x).2.1, (ψ x).2.2, (ψ y).2.1, (ψ y).2.2],
      by nlinarith [(ψ x).2.1, (ψ x).2.2, (ψ y).2.1, (ψ y).2.2]⟩
  · change -M * (ψ y : ℝ) ≤ 0; nlinarith [(ψ y).2.1]
  · change -M * (ψ y : ℝ) = -M; simp [show ψ y = 1 from hψ_Gc hy]

/-- **Bryc's Weak Large Deviation Principle on Completely Regular Spaces.** If `X` is
completely regular with open sets measurable, `μ i` are probability measures, `ε → 0` and
`ε > 0` eventually along a nontrivial filter `l`, and the real limit `Λ f` exists for every
`f : X →ᵇ ℝ`, then `μ` satisfies `HasWeakLDP l ε μ (brycRate Λ)` (without requiring
`T2Space X` or exponential tightness). -/
theorem hasWeakLDP_brycRate [TopologicalSpace X] [CompletelyRegularSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] {Λ : (X →ᵇ ℝ) → ℝ}
    (hΛ : ∀ f : X →ᵇ ℝ, Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / (ε i : ℝ))) ∂μ i)) l
      (𝓝 (Λ f : EReal))) :
    HasWeakLDP l ε μ (brycRate Λ) where
  lowerSemicontinuous := lowerSemicontinuous_brycRate Λ
  upper_bound K hK := by
    classical
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · rw [limsup_mul_log_eq_bot_of_eventually_zero hε_pos
        (Eventually.of_forall fun _ ↦ by simp)]
      exact bot_le
    refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    rcases lt_or_ge (-z) 0 with hzn | hz0
    · have h1 : ∀ i, ((ε i : ℝ) : EReal) * ENNReal.log (μ i K) ≤ 0 := fun i ↦
        mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast (ε i).2)
          (ENNReal.log_le_zero_iff.2 prob_le_one)
      exact ((limsup_le_limsup (Eventually.of_forall h1)).trans_eq (limsup_const 0)).trans
        (EReal.coe_pos.2 (neg_neg_iff_pos.1 hzn)).le
    · set A : ℝ := -z
      have hA_lt_inf : ENNReal.ofReal A < sInf (brycRate Λ '' K) := by
        rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hz0]
        change ((-z : ℝ) : EReal) < (↑(sInf (brycRate Λ '' K)) : EReal)
        rw [EReal.coe_neg]; simpa using EReal.neg_lt_neg_iff.2 hz
      have hfx : ∀ x : K, ∃ g : X →ᵇ ℝ, Λ g = 0 ∧ A < g x := fun x ↦ by
        have hx_gt := lt_of_lt_of_le hA_lt_inf (sInf_le (mem_image_of_mem _ x.2))
        rw [brycRate_apply] at hx_gt; obtain ⟨_, ⟨f, -, rfl⟩, hf_gt⟩ := lt_sSup_iff.1 hx_gt
        refine ⟨f + BoundedContinuousFunction.const X (-Λ f),
          by rw [bryc_functional_add_const hε_pos hΛ]; ring, ?_⟩
        simp only [FunLike.coe_add, Pi.add_apply, BoundedContinuousFunction.const_apply]
        linarith [(ENNReal.ofReal_lt_ofReal_iff'.1 hf_gt).1]
      choose g hg_zero hg_gt using hfx
      set U : K → Set X := fun x ↦ {y : X | A < g x y}
      have hU_open : ∀ x : K, IsOpen (U x) := fun x ↦ isOpen_lt continuous_const (g x).continuous
      let _ : CompactSpace K := isCompact_iff_compactSpace.1 hK
      obtain ⟨T, _, hT_cover⟩ := isCompact_univ.elim_nhds_subcover
        (fun x : K ↦ Subtype.val ⁻¹' U x)
        (fun x _ ↦ (continuous_subtype_val.isOpen_preimage _ (hU_open x)).mem_nhds (hg_gt x))
      have hT_ne : T.Nonempty := by
        obtain ⟨x, hxT, _⟩ := mem_iUnion₂.1 (hT_cover (mem_univ (⟨hKne.some, hKne.some_mem⟩ : K)))
        exact ⟨x, hxT⟩
      have hK_sub : K ⊆ ⋃ x ∈ T, U x := fun y hy ↦ by
        obtain ⟨x, hxT, hxU⟩ := mem_iUnion₂.1 (hT_cover (mem_univ (⟨y, hy⟩ : K)))
        exact mem_biUnion hxT hxU
      refine ((limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (measure_mono hK_sub)) (by exact_mod_cast (ε i).2))).trans_eq
        (limsup_mul_log_measure_biUnion_finset_of_nonempty hε μ hT_ne U)).trans
        (Finset.sup_le fun x _ ↦ ?_)
      have hpt : ∀ᶠ i in l, ((ε i : ℝ) : EReal) * ENNReal.log (μ i (U x)) ≤
          ((-A : ℝ) : EReal) + ((ε i : ℝ) : EReal) *
            ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp (g x y / (ε i : ℝ))) ∂μ i) := by
        filter_upwards [hε_pos] with i hi
        have hmeas_le : μ i (U x) ≤ ENNReal.ofReal (Real.exp (-A / (ε i : ℝ))) *
            ∫⁻ y, ENNReal.ofReal (Real.exp (g x y / (ε i : ℝ))) ∂μ i := by
          have hconst : μ i (U x) = ∫⁻ _ in U x, (1 : ℝ≥0∞) ∂μ i := by simp
          refine hconst.trans_le ((setLIntegral_mono' (hU_open x).measurableSet fun y hy ↦ ?_).trans
            ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le
              (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)))
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← add_div,
            ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp
            (div_nonneg (by linarith [show A < g x y from hy]) (NNReal.coe_nonneg _)))
        rw [← mul_log_ofReal_exp_div_mul hi (-A) _]
        exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hmeas_le) (by exact_mod_cast (ε i).2)
      refine ((limsup_le_limsup hpt).trans_eq (limsup_coe_add (-A) _)).trans ?_
      rw [(hΛ (g x)).limsup_eq, hg_zero x]; dsimp [A]; simp
  lower_bound G hG := by
    rw [EReal.neg_le, sInf_image, EReal.coe_ennreal_iInf]
    refine le_iInf fun x₀ ↦ ?_
    rw [EReal.coe_ennreal_iInf]
    refine le_iInf fun hx₀G ↦ EReal.neg_le.1 ?_
    rcases eq_top_or_lt_top (brycRate Λ x₀) with htop | _
    · simp [htop]
    refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
    obtain ⟨z', hz_z', hz'_I⟩ := EReal.exists_between_coe_real hz
    have hr_pos : 0 < -z' := EReal.coe_pos.1 (lt_of_le_of_lt (EReal.coe_ennreal_nonneg _)
      (by rw [EReal.coe_neg]; simpa using EReal.neg_lt_neg_iff.2 hz'_I))
    set M : ℝ := -z' + 1
    obtain ⟨f, hfx₀, hf_nonpos, hf_Gc⟩ :=
      exists_bcf_separating_open hG hx₀G (by dsimp [M]; linarith : 0 ≤ M)
    have hΛ_ge : -(brycRate Λ x₀ : EReal) ≤ (Λ f : EReal) :=
      EReal.neg_le_of_neg_le <| EReal.coe_neg (Λ f) ▸
        EReal.coe_le_coe_ennreal_of_ofReal_le <| by
          rw [brycRate_apply]
          simpa [hfx₀] using le_sSup
            (mem_image_of_mem (fun g : X →ᵇ ℝ ↦ ENNReal.ofReal (g x₀ - Λ g)) (mem_univ f))
    have hint_bound : ∀ᶠ i in l, ∫⁻ y, ENNReal.ofReal (Real.exp (f y / (ε i : ℝ))) ∂μ i ≤
        μ i G + ENNReal.ofReal (Real.exp (-M / (ε i : ℝ))) := hε_pos.mono fun i _ ↦ by
      rw [← lintegral_add_compl _ hG.measurableSet]; refine add_le_add ?_ ?_
      · have hcG : ∫⁻ _ in G, (1 : ℝ≥0∞) ∂μ i = μ i G := by simp
        refine (setLIntegral_mono' hG.measurableSet fun y _ ↦ ?_).trans_eq hcG
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (hf_nonpos y) (NNReal.coe_nonneg _)))
      · have hconst : ∫⁻ _ in Gᶜ, ENNReal.ofReal (Real.exp (-M / (ε i : ℝ))) ∂μ i =
            ENNReal.ofReal (Real.exp (-M / (ε i : ℝ))) * μ i Gᶜ := by simp
        exact (setLIntegral_mono' hG.isClosed_compl.measurableSet fun y hy ↦ by
          rw [hf_Gc y hy]).trans (hconst.trans_le (mul_le_of_le_one_right' prob_le_one))
    have hc : Tendsto (fun i ↦ (ε i : ℝ) * Real.log 2) l (𝓝 0) := by
      simpa using (NNReal.tendsto_coe.2 hε).mul_const (Real.log 2)
    have hzz' : z < z' := EReal.coe_lt_coe_iff.1 hz_z'
    refine le_liminf_of_le (h := ?_)
    filter_upwards [hε_pos, hint_bound, (tendsto_order.1 (hΛ f)).1 _ (lt_of_lt_of_le hz'_I hΛ_ge),
      (tendsto_order.1 hc).2 _
        (lt_min (by linarith : 0 < (z' - z) / 2) (by norm_num : 0 < (1 : ℝ) / 2))]
      with i hi hsum hi1 hi2
    set c_i : ℝ := (ε i : ℝ) * Real.log 2
    have hstep : (z' : EReal) < (c_i : EReal) +
        max (((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) ((-M : ℝ) : EReal) := by
      refine lt_of_lt_of_le hi1 ((mul_le_mul_of_nonneg_left (ENNReal.log_monotone hsum)
        (by exact_mod_cast (ε i).2)).trans ?_)
      have h2 := mul_log_add_le_coe_add_max (ε i) (μ i G)
        (ENNReal.ofReal (Real.exp (-M / (ε i : ℝ))))
      rwa [show ((ε i : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (-M / (ε i : ℝ)))) =
        ((-M : ℝ) : EReal) by simpa using mul_log_ofReal_exp_div_mul hi (-M) 1] at h2
    rcases le_total (((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) ((-M : ℝ) : EReal)
      with hle | hle
    · rw [max_eq_right hle] at hstep
      exact absurd (lt_trans hstep (by rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; dsimp [M]
                                       linarith [lt_of_lt_of_le hi2 (min_le_right _ _)]))
        (lt_irrefl _)
    · rw [max_eq_left hle] at hstep
      have hgood : (c_i : EReal) + (z : EReal) < (z' : EReal) := by
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith [lt_of_lt_of_le hi2 (min_le_left _ _)]
      exact le_of_not_gt fun hcontr ↦
        not_le_of_gt (lt_trans hgood hstep) (add_le_add_right hcontr.le (c_i : EReal))

/-- **Bryc's Inverse Varadhan Theorem (a1): Goodness of `brycRate Λ`.** Under exponential
tightness on a completely regular Hausdorff space `X`, `brycRate Λ` is a good rate function. -/
theorem isGoodRateFunction_brycRate [TopologicalSpace X] [CompletelyRegularSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] (ht : IsExponentiallyTight l ε μ)
    {Λ : (X →ᵇ ℝ) → ℝ}
    (hΛ : ∀ f : X →ᵇ ℝ, Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / (ε i : ℝ))) ∂μ i)) l
      (𝓝 (Λ f : EReal))) : IsGoodRateFunction (brycRate Λ) :=
  (hasWeakLDP_brycRate hε hε_pos hΛ).isGoodRateFunction_of_isExponentiallyTight ht

/-- **Bryc's Inverse Varadhan Theorem (a2): Full Large Deviation Principle.** On a completely
regular space `X`, exponential tightness and existence of `Λ f` on `X →ᵇ ℝ` yield the full
`HasLDP l ε μ (brycRate Λ)`. -/
theorem hasLDP_brycRate [TopologicalSpace X] [CompletelyRegularSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] (ht : IsExponentiallyTight l ε μ)
    {Λ : (X →ᵇ ℝ) → ℝ}
    (hΛ : ∀ f : X →ᵇ ℝ, Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / (ε i : ℝ))) ∂μ i)) l
      (𝓝 (Λ f : EReal))) : HasLDP l ε μ (brycRate Λ) :=
  (hasWeakLDP_brycRate hε hε_pos hΛ).hasLDP_of_isExponentiallyTight hε ht

/-- Compact-space specialization of Bryc's theorem (where exponential tightness is automatic). -/
theorem hasLDP_brycRate_of_compactSpace [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] {Λ : (X →ᵇ ℝ) → ℝ}
    (hΛ : ∀ f : X →ᵇ ℝ, Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / (ε i : ℝ))) ∂μ i)) l
      (𝓝 (Λ f : EReal))) : HasLDP l ε μ (brycRate Λ) ∧ IsGoodRateFunction (brycRate Λ) :=
  let ht := isExponentiallyTight_of_compactSpace hε_pos μ
  ⟨hasLDP_brycRate hε hε_pos ht hΛ, isGoodRateFunction_brycRate hε hε_pos ht hΛ⟩

/-- **Bryc's Inverse Varadhan Theorem (b): Variational Dual Recovery.** Under the hypotheses of
Bryc's theorem, `(Λ f : EReal) = varadhanDual (brycRate Λ) f` for every `f : X →ᵇ ℝ`. -/
theorem varadhanDual_brycRate_eq [TopologicalSpace X] [CompletelyRegularSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] (ht : IsExponentiallyTight l ε μ)
    {Λ : (X →ᵇ ℝ) → ℝ}
    (hΛ : ∀ f : X →ᵇ ℝ, Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / (ε i : ℝ))) ∂μ i)) l
      (𝓝 (Λ f : EReal))) (f : X →ᵇ ℝ) :
    (Λ f : EReal) = varadhanDual (brycRate Λ) f :=
  tendsto_nhds_unique (hΛ f)
    ((hasLDP_brycRate hε hε_pos ht hΛ).tendsto_varadhan_boundedContinuous
      hε hε_pos (limsup_mul_log_univ_le_zero l ε μ) f)

end BrycInverse

/-! ### Non-Vacuity and Tail-Condition Necessity Witnesses on `ℝ` -/

section Witnesses

/-- Positive witness on `ℝ`: for `Measure.dirac x₀`, every `φ : ℝ →ᵇ ℝ` has scaled logarithmic
Laplace limit equal to `φ x₀`. -/
theorem tendsto_varadhan_dirac_real (x₀ : ℝ) (φ : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)))
        ∂Measure.dirac x₀)) atTop (𝓝 (φ x₀ : EReal)) := by
  simpa using (hasLDP_dirac_real x₀).tendsto_varadhan_boundedContinuous
    (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    (Eventually.of_forall fun _ ↦ by positivity)
    (limsup_mul_log_univ_le_zero atTop _ _) φ

/-- Positive Bryc witness on `ℝ`: the Bryc rate of `f ↦ f x₀` on `ℝ →ᵇ ℝ` equals the Dirac
indicator rate `0` at `x₀` and `∞` elsewhere. -/
theorem brycRate_dirac_real (x₀ : ℝ) :
    brycRate (fun f : ℝ →ᵇ ℝ ↦ f x₀) = Set.indicator ({x₀}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞)) :=
  HasLDP.rate_unique
    (hasLDP_brycRate
      (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
      (Eventually.of_forall fun _ ↦ by positivity)
      (isExponentiallyTight_dirac_real x₀) (tendsto_varadhan_dirac_real x₀))
    (hasLDP_dirac_real x₀)

/-- **Tail-condition necessity counterexample measure on `ℝ`.** At step `n`, place mass
`1 - exp (-(n + 1)^2)` at `0` and mass `exp (-(n + 1)^2)` at `(n + 1)^2`. This family satisfies
a good-rate LDP at speed `(n + 1)⁻¹` with Dirac rate at `0`, yet `x ↦ x` blows up to `+∞`. -/
noncomputable def varadhanCounterexampleMeasure (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - Real.exp (-((n : ℝ) + 1) ^ 2)) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (Real.exp (-((n : ℝ) + 1) ^ 2)) • Measure.dirac (((n : ℝ) + 1) ^ 2)

/-- Each `varadhanCounterexampleMeasure n` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureVaradhanCounterexampleMeasure (n : ℕ) :
    IsProbabilityMeasure (varadhanCounterexampleMeasure n) where
  measure_univ := by
    simp only [varadhanCounterexampleMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul,
      mul_one]
    have hle : Real.exp (-((n : ℝ) + 1) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) n; nlinarith)
    rw [← ENNReal.ofReal_add (sub_nonneg.2 hle) (Real.exp_nonneg _), sub_add_cancel,
      ENNReal.ofReal_one]

/-- The Dirac rate `Set.indicator ({0}ᶜ) (fun _ ↦ ∞)` is a good rate function on `ℝ`. -/
theorem isGoodRateFunction_indicator_compl_zero_real :
    IsGoodRateFunction (Set.indicator ({(0 : ℝ)}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞))) where
  lowerSemicontinuous := isClosed_singleton.isOpen_compl.lowerSemicontinuous_indicator bot_le
  isCompact_sublevel α hα := by
    rw [show {x : ℝ | Set.indicator ({(0 : ℝ)}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞)) x ≤ α} = {0} by
      ext x; by_cases hx : x = 0 <;> simp [hx, hα]]
    exact isCompact_singleton

private lemma biInf_indicator_compl_zero_of_mem {S : Set ℝ} (h0 : (0 : ℝ) ∈ S) :
    (⨅ x ∈ S, Set.indicator ({(0 : ℝ)}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞)) x) = 0 :=
  le_antisymm (iInf₂_le_of_le 0 h0 (by simp)) bot_le

private lemma biInf_indicator_compl_zero_of_notMem {S : Set ℝ} (h0 : (0 : ℝ) ∉ S) :
    (⨅ x ∈ S, Set.indicator ({(0 : ℝ)}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞)) x) = ∞ :=
  le_antisymm le_top (le_iInf₂ fun x hx ↦ by
    simp [Set.indicator_of_mem (show x ∈ ({(0 : ℝ)}ᶜ : Set ℝ) from fun hx0 ↦ h0 (hx0 ▸ hx))])

/-- `varadhanCounterexampleMeasure` satisfies `HasLDP` on `ℝ` at speed `((n + 1 : ℝ≥0))⁻¹`
with the good rate function `Set.indicator ({0}ᶜ) (fun _ ↦ ∞)`. -/
theorem hasLDP_varadhanCounterexampleMeasure :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) varadhanCounterexampleMeasure
      (Set.indicator ({(0 : ℝ)}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞))) where
  lowerSemicontinuous := isGoodRateFunction_indicator_compl_zero_real.lowerSemicontinuous
  lower_bound G hG := by
    by_cases h0 : (0 : ℝ) ∈ G
    · rw [biInf_indicator_compl_zero_of_mem h0]
      have hpos : ∀ n : ℕ, 0 < 1 - Real.exp (-((n : ℝ) + 1) ^ 2) := fun n ↦
        sub_pos.2 (Real.exp_lt_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) n; nlinarith))
      have hge : ∀ n : ℕ, 1 - Real.exp (-1) ≤ 1 - Real.exp (-((n : ℝ) + 1) ^ 2) := fun n ↦
        sub_le_sub_left (Real.exp_le_exp.2 (by have := Nat.cast_nonneg (α := ℝ) n; nlinarith)) 1
      have hmul0 : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
          |Real.log (1 - Real.exp (-1))|) atTop (𝓝 0) := by
        simpa [one_div] using
          (NNReal.tendsto_coe.2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))).mul_const
            |Real.log (1 - Real.exp (-1))|
      have hreal : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
          Real.log (1 - Real.exp (-((n : ℝ) + 1) ^ 2))) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n ↦ ?_) hmul0
        rw [norm_mul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
        have hln : Real.log (1 - Real.exp (-((n : ℝ) + 1) ^ 2)) ≤ 0 :=
          Real.log_nonpos (hpos n).le (by linarith [Real.exp_pos (-((n : ℝ) + 1) ^ 2)])
        have hlg := Real.log_le_log (sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))) (hge n)
        rw [Real.norm_eq_abs, abs_of_nonpos hln, abs_of_nonpos (hlg.trans hln)]; linarith
      have ht_ereal : Tendsto (fun n : ℕ ↦ ((((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
          Real.log (1 - Real.exp (-((n : ℝ) + 1) ^ 2)) : ℝ) : EReal)) atTop (𝓝 0) := by
        simpa using EReal.tendsto_coe.2 hreal
      have hlim : Tendsto (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (1 - Real.exp (-((n : ℝ) + 1) ^ 2)))) atTop (𝓝 0) :=
        ht_ereal.congr fun n ↦ by rw [ENNReal.log_ofReal_of_pos (hpos n), EReal.coe_mul]
      have h0_le : -((0 : ℝ≥0∞) : EReal) ≤ liminf (fun n : ℕ ↦
          (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
            ENNReal.log (ENNReal.ofReal (1 - Real.exp (-((n : ℝ) + 1) ^ 2)))) atTop := by
        simpa using hlim.liminf_eq.symm.le
      refine h0_le.trans (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_))
      have hm : ENNReal.ofReal (1 - Real.exp (-((n : ℝ) + 1) ^ 2)) ≤
          varadhanCounterexampleMeasure n G := by
        simp only [varadhanCounterexampleMeasure, add_apply, smul_apply,
          Measure.dirac_apply' _ hG.measurableSet, Set.indicator_of_mem h0, Pi.one_apply,
          smul_eq_mul, mul_one]
        exact le_self_add
      exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hm)
        (EReal.coe_nonneg.2 (NNReal.coe_nonneg _))
    · simp [biInf_indicator_compl_zero_of_notMem h0]
  upper_bound F hF := by
    by_cases h0 : (0 : ℝ) ∈ F
    · rw [biInf_indicator_compl_zero_of_mem h0]
      have h1 : ∀ n : ℕ, (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log (varadhanCounterexampleMeasure n F) ≤ 0 := fun n ↦
        mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (NNReal.coe_nonneg _))
          (ENNReal.log_le_zero_iff.2 prob_le_one)
      simpa using (limsup_le_limsup (Eventually.of_forall h1)).trans_eq (limsup_const 0)
    · rw [biInf_indicator_compl_zero_of_notMem h0]
      have hpt : ∀ n : ℕ, (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log (varadhanCounterexampleMeasure n F) ≤ ((-(n : ℝ) - 1 : ℝ) : EReal) := by
        intro n
        have hbound : varadhanCounterexampleMeasure n F ≤
            ENNReal.ofReal (Real.exp (-((n : ℝ) + 1) ^ 2)) := by
          simp only [varadhanCounterexampleMeasure, add_apply, smul_apply,
            Measure.dirac_apply' _ hF.measurableSet, Set.indicator_of_notMem h0, smul_eq_mul,
            mul_zero, zero_add]
          exact mul_le_of_le_one_right' (by by_cases hmem : ((n : ℝ) + 1) ^ 2 ∈ F <;> simp [hmem])
        refine (mul_le_mul_of_nonneg_left (ENNReal.log_monotone hbound)
          (EReal.coe_nonneg.2 (NNReal.coe_nonneg _))).trans_eq ?_
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul]
        congr 1; rw [NNReal.coe_inv]; push_cast; field_simp; ring
      have hlim_bot : Tendsto (fun n : ℕ ↦ ((-(n : ℝ) - 1 : ℝ) : EReal)) atTop (𝓝 ⊥) := by
        rw [EReal.tendsto_coe_nhds_bot_iff]
        exact tendsto_atTop_atBot.2 fun b ↦ ⟨⌈-b⌉₊, fun n hn ↦ by
          linarith [le_trans (Nat.le_ceil (-b)) (by exact_mod_cast hn : (⌈-b⌉₊ : ℝ) ≤ n)]⟩
      exact le_of_le_of_eq (limsup_le_limsup (Eventually.of_forall hpt))
        (by simpa using hlim_bot.limsup_eq)

/-- On the counterexample rate `Set.indicator ({0}ᶜ) (fun _ ↦ ∞)`, the Varadhan variational
dual of the continuous potential `φ(x) = x` equals `0`. -/
theorem varadhanDual_id_indicator_compl_zero_real :
    varadhanDual (Set.indicator ({(0 : ℝ)}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞))) id = 0 := by simp

/-- **Failure of Varadhan's formula without the tail condition.** Although
`varadhanCounterexampleMeasure` satisfies `HasLDP` on `ℝ` with a good rate function whose
variational dual on `id : ℝ → ℝ` is `0`, the scaled logarithmic Laplace integrals of `id`
diverge to `⊤` (`+∞`) rather than `0`. -/
theorem tendsto_varadhanCounterexample_id_top :
    Tendsto (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (∫⁻ x : ℝ,
        ENNReal.ofReal (Real.exp (x / ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)))
        ∂varadhanCounterexampleMeasure n)) atTop (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]; intro B
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 B)
  refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmeas_fn : Measurable (fun x : ℝ ↦
      ENNReal.ofReal (Real.exp (x / ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)))) :=
    Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp (measurable_id.div_const _))
  have hint_ge : ENNReal.ofReal (Real.exp (((n : ℝ) + 1) ^ 3 - ((n : ℝ) + 1) ^ 2)) ≤
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x / ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)))
        ∂varadhanCounterexampleMeasure n := by
    rw [varadhanCounterexampleMeasure, lintegral_add_measure]; refine le_trans ?_ le_add_self
    rw [lintegral_smul_measure, lintegral_dirac' _ hmeas_fn, smul_eq_mul,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [NNReal.coe_inv]; push_cast; rw [div_inv_eq_mul]; linarith
  have hlog_eq : (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal (Real.exp (((n : ℝ) + 1) ^ 3 - ((n : ℝ) + 1) ^ 2))) =
      ((((n : ℝ) + 1) ^ 2 - ((n : ℝ) + 1) : ℝ) : EReal) := by
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul]
    congr 1; rw [NNReal.coe_inv]; push_cast; field_simp
  have hB_lt : (B : EReal) < ((((n : ℝ) + 1) ^ 2 - ((n : ℝ) + 1) : ℝ) : EReal) := by
    rw [EReal.coe_lt_coe_iff]
    have hBN : B < (n : ℝ) := lt_of_le_of_lt (le_max_right 0 B)
      (lt_of_lt_of_le hN (by exact_mod_cast hn))
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact lt_of_lt_of_le hB_lt (hlog_eq ▸ mul_le_mul_of_nonneg_left (ENNReal.log_monotone hint_ge)
    (EReal.coe_nonneg.2 (NNReal.coe_nonneg _)))

/-- Positive witness for `HasVaradhanTailCondition` on the same nontrivial family
`varadhanCounterexampleMeasure`: the zero potential satisfies Varadhan's tail condition. -/
theorem hasVaradhanTailCondition_varadhanCounterexample_zero :
    HasVaradhanTailCondition atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      varadhanCounterexampleMeasure (fun _ : ℝ ↦ (0 : ℝ)) :=
  hasVaradhanTailCondition_of_bddAbove (Eventually.of_forall fun _ ↦ by positivity)
    varadhanCounterexampleMeasure ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

/-- Consequently, `id : ℝ → ℝ` violates `HasVaradhanTailCondition` under
`varadhanCounterexampleMeasure`. -/
theorem not_hasVaradhanTailCondition_varadhanCounterexample_id :
    ¬ HasVaradhanTailCondition atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        varadhanCounterexampleMeasure id := by
  intro htail
  have ht0 := hasLDP_varadhanCounterexampleMeasure.tendsto_varadhan_prob
    (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    (Eventually.of_forall fun _ ↦ by positivity) continuous_id htail
  rw [varadhanDual_id_indicator_compl_zero_real] at ht0
  exact EReal.zero_ne_top (tendsto_nhds_unique ht0 tendsto_varadhanCounterexample_id_top)

end Witnesses

end TauCeti.Probability
