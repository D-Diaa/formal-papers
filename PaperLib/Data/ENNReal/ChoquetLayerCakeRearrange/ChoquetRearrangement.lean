module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Extended Nonnegative Choquet Integral, Schmeidler Equivalence, and Discrete Rearrangement

Unconditional theory of the `ℝ≥0∞`-valued Choquet layer-cake integral and discrete decreasing
rearrangement under standard Lean axioms, without continuity or finiteness hypotheses on the
capacity.

## Main Results

- `Data.ChordalCountableChoquet.ennrealChoquetIntegral`: layer-cake Choquet integral and
  capacity API (`IsMonotoneCapacity`, `IsSubmodularCapacity`, homogeneity, constant additivity).
- `Data.ChordalCountableChoquet.ennrealChoquetIntegral_eq_lintegral_upperQuantile` and
  `Data.ChordalCountableChoquet.ennrealChoquetIntegral_add_of_comonotonic`: upper-quantile
  representation and comonotonic additivity for arbitrary monotone capacities.
- `Data.ChordalCountableChoquet.choquetIntegral_subadditive_iff_submodular`: Schmeidler's
  subadditivity–submodularity equivalence via dyadic `ε`-shift approximation.
- `Data.ChordalCountableChoquet.ennreal_decreasingRearrangement_hardyLittlewood`: discrete
  Hardy–Littlewood rearrangement inequality for arbitrary `ι : Type u`.
- Concrete non-vacuity and sharpness witnesses on `Bool`, `ℕ`, and `Fin 3`.
-/

public section

namespace Data.ChordalCountableChoquet

open scoped ENNReal
open MeasureTheory Set

universe u

/-! ### Private Layer-Cake & Change-of-Variable Helpers -/

private lemma measurable_antitone_superlevel {α : Type u} (ν : Set α → ℝ≥0∞)
    (hν : Monotone ν) (f : α → ℝ≥0∞) :
    Measurable fun t : ℝ => ν {x | ENNReal.ofReal t < f x} :=
  Antitone.measurable fun _ _ hab => hν fun _ hx => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hab) hx

private lemma setLIntegral_indicator_ofReal_lt (y : ℝ≥0∞) :
    (∫⁻ t in Ioi (0 : ℝ),
        ({t : ℝ | ENNReal.ofReal t < y}).indicator (fun _ => (1 : ℝ≥0∞)) t) = y := by
  have hm : MeasurableSet {t : ℝ | ENNReal.ofReal t < y} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  rw [lintegral_indicator hm, setLIntegral_const, one_mul, Measure.restrict_apply hm]
  rcases eq_or_ne y 0 with rfl | hy0; · simp
  rcases eq_or_ne y ⊤ with rfl | hyTop; · simp [Real.volume_Ioi]
  rw [show {t : ℝ | ENNReal.ofReal t < y} ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) y.toReal by
      ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
      conv_lhs => rw [← ENNReal.ofReal_toReal hyTop]
      rw [ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hy0 hyTop), and_comm],
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hyTop]

private lemma lintegral_eq_lintegral_meas_lt_ennreal {β : Type*} [MeasurableSpace β]
    (μ : Measure β) [SFinite μ] {g : β → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x ∂μ) = ∫⁻ u in Ioi (0 : ℝ), μ {x | ENNReal.ofReal u < g x} := by
  let F : β → ℝ → ℝ≥0∞ := fun x u =>
    ({p : β × ℝ | ENNReal.ofReal p.2 < g p.1}).indicator (fun _ => (1 : ℝ≥0∞)) (x, u)
  have hF : Measurable (Function.uncurry F) := measurable_const.indicator
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hg.comp measurable_fst))
  rw [show (∫⁻ x, g x ∂μ) = ∫⁻ x, (∫⁻ u in Ioi (0 : ℝ), F x u) ∂μ by
        congr 1; ext x; exact (setLIntegral_indicator_ofReal_lt (g x)).symm,
    lintegral_lintegral_swap hF.aemeasurable]
  congr 1; ext u
  rw [show (fun x => F x u) = ({x : β | ENNReal.ofReal u < g x}).indicator (fun _ => 1) by
    ext x; by_cases h : ENNReal.ofReal u < g x <;> simp [F, Set.indicator, h]]
  exact lintegral_indicator_one (measurableSet_lt measurable_const hg)

private lemma setLIntegral_Ioo_comp_add_right (g : ℝ → ℝ≥0∞) (a b c : ℝ) :
    (∫⁻ t in Ioo a b, g (t + c)) = ∫⁻ u in Ioo (a + c) (b + c), g u := by
  rw [show (∫⁻ t in Ioo a b, g (t + c)) = ∫⁻ t, ((Ioo (a + c) (b + c)).indicator g) (t + c) by
        rw [← lintegral_indicator measurableSet_Ioo]; congr 1; ext t
        by_cases ht : a < t ∧ t < b <;> simp [Set.indicator, ht, add_lt_add_iff_right],
    MeasureTheory.lintegral_add_right_eq_self ((Ioo (a + c) (b + c)).indicator g) c,
    lintegral_indicator measurableSet_Ioo]

private lemma setLIntegral_Ioi_comp_mul_left {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Ioi (0 : ℝ), g (r⁻¹ * t)) = ENNReal.ofReal r * ∫⁻ u in Ioi (0 : ℝ), g u := by
  have hmap : Measure.map (fun t : ℝ => r⁻¹ * t) volume = ENNReal.ofReal r • volume := by
    ext s hs
    rw [Measure.map_apply (measurable_const_mul r⁻¹) hs, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Real.volume_preimage_mul_left (inv_ne_zero hr.ne'), inv_inv, abs_of_pos hr]
  rw [show (∫⁻ t in Ioi (0 : ℝ), g (r⁻¹ * t)) = ∫⁻ t, ((Ioi (0 : ℝ)).indicator g) (r⁻¹ * t) by
        rw [← lintegral_indicator measurableSet_Ioi]; congr 1; ext t; by_cases ht : 0 < t
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (mul_pos (inv_pos.2 hr) ht)]
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem
            (fun h => ht ((mul_pos_iff_of_pos_left (inv_pos.2 hr)).1 h))],
    ← lintegral_map (hg.indicator measurableSet_Ioi) (measurable_const_mul r⁻¹),
    hmap, lintegral_smul_measure, smul_eq_mul, lintegral_indicator measurableSet_Ioi]

private lemma setLIntegral_Ioi_eq_Ioo_tsum {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ t in Ioi (0 : ℝ), h t) = ∫⁻ s in Ioo (0 : ℝ) 1, ∑' k : ℕ, h (s + (k : ℝ)) := by
  have hae : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] ⋃ k : ℕ, Ioo (k : ℝ) ((k : ℝ) + 1) :=
    (ae_subset.2 (measure_mono_null (t := Set.range (Nat.cast : ℕ → ℝ)) (fun t ht => by
      by_contra hnot; exact ht.2 (mem_iUnion.2 ⟨⌊t⌋₊, lt_of_le_of_ne (Nat.floor_le ht.1.le)
        (fun h => hnot ⟨⌊t⌋₊, h⟩), Nat.lt_floor_add_one t⟩))
      ((Set.countable_range (Nat.cast : ℕ → ℝ)).measure_zero volume))).antisymm
      (ae_subset.2 (by rw [Set.sdiff_eq_empty.2 fun _ ht => by
        rcases mem_iUnion.1 ht with ⟨k, hk⟩; exact lt_of_le_of_lt (Nat.cast_nonneg k) hk.1,
        measure_empty]))
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => Ioo (k : ℝ) ((k : ℝ) + 1)) := by
    intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro _ hti htj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [hti.2, htj.1, show (i : ℝ) + 1 ≤ j from by exact_mod_cast Nat.succ_le_of_lt hlt]
    · linarith [htj.2, hti.1, show (j : ℝ) + 1 ≤ i from by exact_mod_cast Nat.succ_le_of_lt hgt]
  rw [setLIntegral_congr hae, lintegral_iUnion (fun _ => measurableSet_Ioo) hdisj,
    show (fun k : ℕ => ∫⁻ t in Ioo (k : ℝ) ((k : ℝ) + 1), h t) =
      fun k : ℕ => ∫⁻ s in Ioo (0 : ℝ) 1, h (s + (k : ℝ)) by
        ext k; rw [setLIntegral_Ioo_comp_add_right h 0 1 (k : ℝ), zero_add, add_comm]]
  exact (lintegral_tsum (f := fun k : ℕ => fun s : ℝ => h (s + (k : ℝ)))
    fun k => (hh.comp (measurable_id.add_const (k : ℝ))).aemeasurable).symm

private lemma setLIntegral_finset_sum {ι : Type u} (S : Finset ι) {f : ι → ℝ → ℝ≥0∞}
    (hf : ∀ i ∈ S, Measurable (f i)) (A : Set ℝ) :
    (∫⁻ t in A, ∑ i ∈ S, f i t) = ∑ i ∈ S, ∫⁻ t in A, f i t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t by
          ext t; exact Finset.sum_insert ha,
      lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma tsum_indicator_one_eq_encard (S : Set ℕ) :
    (∑' k : ℕ, S.indicator (fun _ => (1 : ℝ≥0∞)) k) = S.encard.toENNReal := by
  by_cases hfin : S.Finite
  · rw [tsum_eq_sum (s := hfin.toFinset) fun _ hk => Set.indicator_of_notMem
        (fun h => hk (hfin.mem_toFinset.2 h)) _,
      Finset.sum_congr rfl fun _ hk => Set.indicator_of_mem (hfin.mem_toFinset.1 hk) _,
      Finset.sum_const, nsmul_eq_mul, mul_one, hfin.encard_eq_coe_toFinset_card,
      ENat.toENNReal_coe]
  rw [Set.Infinite.encard_eq hfin, ENat.toENNReal_top, eq_top_iff]
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt c.toReal
  obtain ⟨T, hTsub, hTcard⟩ := Set.Infinite.exists_subset_card_eq hfin M
  have hle : (M : ℝ≥0∞) ≤ ∑' k : ℕ, S.indicator (fun _ => (1 : ℝ≥0∞)) k :=
    (by rw [Finset.sum_const, hTcard, nsmul_eq_mul, mul_one] :
      (M : ℝ≥0∞) = ∑ _ ∈ T, (1 : ℝ≥0∞)).trans_le
      ((Finset.sum_congr rfl fun _ hk =>
        (Set.indicator_of_mem (hTsub hk) (fun _ => 1)).symm).trans_le (sum_le_tsum T))
  exact lt_of_lt_of_le (by
    rw [← ENNReal.ofReal_toReal (ne_top_of_lt hc), ← ENNReal.ofReal_natCast M]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hM)).2 hM) hle

/-! ### Part 1: `ℝ≥0∞`-Valued Choquet Layer-Cake Integral & Capacity API -/

/-- A normalized monotone `ℝ≥0∞`-valued capacity on `α`: `ν ∅ = 0` and `Monotone ν`. -/
def IsMonotoneCapacity {α : Type u} (ν : Set α → ℝ≥0∞) : Prop := ν ∅ = 0 ∧ Monotone ν

/-- Unfolding characterization of `IsMonotoneCapacity`. -/
theorem isMonotoneCapacity_def {α : Type u} (ν : Set α → ℝ≥0∞) :
    IsMonotoneCapacity ν ↔ ν ∅ = 0 ∧ Monotone ν := by rfl

/-- A monotone capacity vanishes on the empty set. -/
theorem IsMonotoneCapacity.empty {α : Type u} {ν : Set α → ℝ≥0∞}
    (hν : IsMonotoneCapacity ν) : ν ∅ = 0 := hν.1

/-- A monotone capacity is monotone with respect to set inclusion. -/
theorem IsMonotoneCapacity.mono {α : Type u} {ν : Set α → ℝ≥0∞}
    (hν : IsMonotoneCapacity ν) : Monotone ν := hν.2

/-- A submodular (2-alternating) `ℝ≥0∞`-valued set function. -/
def IsSubmodularCapacity {α : Type u} (ν : Set α → ℝ≥0∞) : Prop :=
  ∀ A B : Set α, ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B

/-- Unfolding characterization of `IsSubmodularCapacity`. -/
theorem isSubmodularCapacity_def {α : Type u} (ν : Set α → ℝ≥0∞) :
    IsSubmodularCapacity ν ↔ ∀ A B : Set α, ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B := by rfl

/-- The `ℝ≥0∞`-valued Choquet layer-cake integral of `f : α → ℝ≥0∞` with respect to `ν`. -/
noncomputable def ennrealChoquetIntegral {α : Type u} (ν : Set α → ℝ≥0∞)
    (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ν {x | ENNReal.ofReal t < f x}

/-- Unfolding equation for `ennrealChoquetIntegral`. -/
theorem ennrealChoquetIntegral_def {α : Type u} (ν : Set α → ℝ≥0∞) (f : α → ℝ≥0∞) :
    ennrealChoquetIntegral ν f = ∫⁻ t in Ioi (0 : ℝ), ν {x | ENNReal.ofReal t < f x} := by rfl

/-- The Choquet integral of the zero function vanishes whenever `ν ∅ = 0`. -/
@[simp]
theorem ennrealChoquetIntegral_zero {α : Type u} {ν : Set α → ℝ≥0∞} (hν : ν ∅ = 0) :
    ennrealChoquetIntegral ν (0 : α → ℝ≥0∞) = 0 := by
  rw [ennrealChoquetIntegral_def,
    show (fun t : ℝ => ν {x : α | ENNReal.ofReal t < (0 : α → ℝ≥0∞) x}) = fun _ => 0 by
      ext t; rw [show {x : α | ENNReal.ofReal t < (0 : α → ℝ≥0∞) x} = ∅ by ext x; simp, hν],
    lintegral_zero]

/-- Monotonicity of `ennrealChoquetIntegral` in the integrand for monotone capacities. -/
theorem ennrealChoquetIntegral_mono {α : Type u} {ν : Set α → ℝ≥0∞} (hν : Monotone ν)
    {f g : α → ℝ≥0∞} (hfg : f ≤ g) :
    ennrealChoquetIntegral ν f ≤ ennrealChoquetIntegral ν g :=
  lintegral_mono fun _ => hν fun x hx => lt_of_lt_of_le hx (hfg x)

/-- Monotonicity of `ennrealChoquetIntegral` in the capacity. -/
theorem ennrealChoquetIntegral_mono_capacity {α : Type u} {ν₁ ν₂ : Set α → ℝ≥0∞}
    (hν : ν₁ ≤ ν₂) (f : α → ℝ≥0∞) :
    ennrealChoquetIntegral ν₁ f ≤ ennrealChoquetIntegral ν₂ f :=
  lintegral_mono fun _ => hν _

/-- The Choquet integral of `c · 1_A` equals `c * ν A` for all `c : ℝ≥0∞` (including `0` and `⊤`)
whenever `ν ∅ = 0`. -/
theorem ennrealChoquetIntegral_indicator_const {α : Type u} {ν : Set α → ℝ≥0∞}
    (hν : ν ∅ = 0) (A : Set α) (c : ℝ≥0∞) :
    ennrealChoquetIntegral ν (A.indicator fun _ => c) = c * ν A := by
  rw [ennrealChoquetIntegral_def]
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [show (A.indicator fun _ : α => (0 : ℝ≥0∞)) = 0 by ext x; simp, zero_mul]
    simpa [ennrealChoquetIntegral_def] using ennrealChoquetIntegral_zero hν
  rcases eq_or_ne c ⊤ with rfl | hcTop
  · have hc : ∀ t ∈ Ioi (0 : ℝ), ν {x | ENNReal.ofReal t < A.indicator (fun _ => ⊤) x} = ν A :=
      fun _ _ => by congr 1; ext x; by_cases hx : x ∈ A <;> simp [hx, ENNReal.ofReal_lt_top]
    rw [setLIntegral_congr_fun measurableSet_Ioi hc, setLIntegral_const, Real.volume_Ioi, mul_comm]
  have hcr : 0 < c.toReal := ENNReal.toReal_pos hc0 hcTop
  have hc : ∀ t ∈ Ioi (0 : ℝ), ν {x | ENNReal.ofReal t < A.indicator (fun _ => c) x} =
        (Ioo (0 : ℝ) c.toReal).indicator (fun _ => ν A) t := fun t ht => by
    by_cases hlt : t < c.toReal
    · rw [Set.indicator_of_mem (mem_Ioo.2 ⟨ht, hlt⟩)]; congr 1; ext x; by_cases hx : x ∈ A
      · simp only [Set.indicator_of_mem hx, mem_ofPred_eq]; rw [← ENNReal.ofReal_toReal hcTop]
        exact iff_of_true ((ENNReal.ofReal_lt_ofReal_iff hcr).2 hlt) hx
      · simp [hx]
    · rw [Set.indicator_of_notMem fun h => hlt (mem_Ioo.1 h).2, show {x | ENNReal.ofReal t <
          A.indicator (fun _ => c) x} = ∅ by
            ext x; by_cases hx : x ∈ A
            · simp only [Set.indicator_of_mem hx, mem_ofPred_eq, mem_empty_iff_false, iff_false,
                not_lt]
              exact (ENNReal.ofReal_le_ofReal (le_of_not_gt hlt)).trans_eq'
                (ENNReal.ofReal_toReal hcTop)
            · simp only [Set.indicator_of_notMem hx, mem_ofPred_eq, mem_empty_iff_false, iff_false,
                not_lt, zero_le],
        hν]
  rw [setLIntegral_congr_fun measurableSet_Ioi hc, lintegral_indicator measurableSet_Ioo,
    setLIntegral_const, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2
    (fun _ hx => (mem_Ioo.1 hx).1), Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hcTop,
    mul_comm]

/-- The Choquet integral of a constant function `c` equals `c * ν Set.univ` when `ν ∅ = 0`. -/
@[simp]
theorem ennrealChoquetIntegral_const {α : Type u} {ν : Set α → ℝ≥0∞}
    (hν : ν ∅ = 0) (c : ℝ≥0∞) :
    ennrealChoquetIntegral ν (fun _ => c) = c * ν Set.univ := by
  simpa [Set.indicator_univ] using ennrealChoquetIntegral_indicator_const hν Set.univ c

/-- Positive homogeneity of `ennrealChoquetIntegral` for all finite scalars `c ≠ ⊤` under a
monotone capacity. Sharpness of `c ≠ ⊤` is witnessed by `natInfiniteCap_top_mul_ne`. -/
theorem ennrealChoquetIntegral_const_mul {α : Type u} {ν : Set α → ℝ≥0∞}
    (hν : IsMonotoneCapacity ν) {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : α → ℝ≥0∞) :
    ennrealChoquetIntegral ν (fun x => c * f x) = c * ennrealChoquetIntegral ν f := by
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [show (fun x => (0 : ℝ≥0∞) * f x) = 0 by ext x; simp, zero_mul,
      ennrealChoquetIntegral_zero hν.empty]
  have hcr : 0 < c.toReal := ENNReal.toReal_pos hc0 hc
  have hcongr : ∀ t ∈ Ioi (0 : ℝ),
      ν {x | ENNReal.ofReal t < c * f x} = ν {x | ENNReal.ofReal (c.toReal⁻¹ * t) < f x} :=
    fun t _ => by
      congr 1; ext x; simp only [mem_ofPred_eq]
      rw [ENNReal.ofReal_mul (le_of_lt (inv_pos.2 hcr)), ENNReal.ofReal_inv_of_pos hcr,
        ENNReal.ofReal_toReal hc]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h' := ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.2 hc) (ENNReal.inv_ne_top.2 hc0) h
        rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul] at h'
      · have h' := ENNReal.mul_lt_mul_right hc0 hc h
        rwa [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc, one_mul] at h'
  rw [ennrealChoquetIntegral_def, ennrealChoquetIntegral_def,
    setLIntegral_congr_fun measurableSet_Ioi hcongr,
    setLIntegral_Ioi_comp_mul_left (measurable_antitone_superlevel ν hν.mono f) hcr,
    ENNReal.ofReal_toReal hc]

/-- Positive homogeneity for all `c : ℝ≥0∞` (including `c = ⊤`) when the monotone capacity `ν` is
continuous from below along increasing sequences. -/
theorem ennrealChoquetIntegral_const_mul_of_continuousFromBelow {α : Type u} {ν : Set α → ℝ≥0∞}
    (hν : IsMonotoneCapacity ν)
    (hcont : ∀ s : ℕ → Set α, Monotone s → ν (⋃ n, s n) = ⨆ n, ν (s n))
    (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    ennrealChoquetIntegral ν (fun x => c * f x) = c * ennrealChoquetIntegral ν f := by
  rcases eq_or_ne c ⊤ with rfl | hcTop
  · have hc : ∀ t ∈ Ioi (0 : ℝ), ν {x | ENNReal.ofReal t < ⊤ * f x} = ν {x | 0 < f x} :=
      fun _ _ => by
        congr 1; ext x; rcases eq_or_ne (f x) 0 with hfx | hfx <;>
          simp [hfx, ENNReal.top_mul, ENNReal.ofReal_lt_top, pos_iff_ne_zero]
    rw [ennrealChoquetIntegral_def, setLIntegral_congr_fun measurableSet_Ioi hc, setLIntegral_const,
      Real.volume_Ioi]
    rcases eq_or_ne (ν {x | 0 < f x}) 0 with hzero | hpos0
    · rw [hzero, zero_mul, show ennrealChoquetIntegral ν f = 0 by
        rw [ennrealChoquetIntegral_def, setLIntegral_congr_fun measurableSet_Ioi fun t _ =>
          le_antisymm ((hν.mono fun _ hx =>
            lt_of_le_of_lt (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal t) hx).trans_eq hzero) zero_le,
          lintegral_zero], mul_zero]
    have hseq : {x | 0 < f x} = ⋃ n : ℕ, {x | ENNReal.ofReal (1 / ((n : ℝ) + 1)) < f x} := by
      ext x; simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hx => ?_, fun ⟨_, hn⟩ => lt_of_le_of_lt zero_le hn⟩
      rcases eq_or_ne (f x) ⊤ with htop | hne; · exact ⟨0, by simp [htop]⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos (ne_of_gt hx) hne)
      exact ⟨n, by rw [← ENNReal.ofReal_toReal hne]; exact
        (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (ne_of_gt hx) hne)).2 hn⟩
    have hpos : (⨆ n : ℕ, ν {x | ENNReal.ofReal (1 / ((n : ℝ) + 1)) < f x}) ≠ 0 := by
      rw [← hcont _ fun _ _ hmn _ hx => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)))
        hx, ← hseq]; exact hpos0
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < ν {x | ENNReal.ofReal (1 / ((n : ℝ) + 1)) < f x} := by
      by_contra hall; push Not at hall
      exact hpos (le_antisymm (iSup_le fun n => le_of_eq (le_antisymm (hall n) zero_le)) zero_le)
    set a : ℝ := 1 / ((n : ℝ) + 1); have ha : 0 < a := by positivity
    have hint_pos : 0 < ennrealChoquetIntegral ν f :=
      (ENNReal.mul_pos (ne_of_gt hn) (ne_of_gt (ENNReal.ofReal_pos.2 ha))).trans_le
        ((by rw [setLIntegral_const, Real.volume_Ioo, sub_zero] : ν {x | ENNReal.ofReal a < f x} *
          ENNReal.ofReal a = ∫⁻ _ in Ioo (0 : ℝ) a, ν {x | ENNReal.ofReal a < f x}).trans_le
          ((setLIntegral_mono' measurableSet_Ioo fun _ ht =>
            hν.mono fun _ hx => lt_trans ((ENNReal.ofReal_lt_ofReal_iff ha).2 ht.2) hx).trans
            (lintegral_mono_set fun _ hx => hx.1)))
    rw [ENNReal.mul_top hpos0, ENNReal.top_mul (ne_of_gt hint_pos)]
  · exact ennrealChoquetIntegral_const_mul hν hcTop f

/-! ### Part 2: Upper Quantile Representation & Comonotonic Additivity -/

/-- Two `ℝ≥0∞`-valued functions are comonotonic if they never vary in strictly opposite
directions. -/
def IsComonotonic {α : Type u} (f g : α → ℝ≥0∞) : Prop :=
  ∀ x y : α, (f x < f y → g x ≤ g y) ∧ (g x < g y → f x ≤ f y)

/-- Unfolding characterization of `IsComonotonic`. -/
theorem isComonotonic_def {α : Type u} (f g : α → ℝ≥0∞) :
    IsComonotonic f g ↔ ∀ x y : α, (f x < f y → g x ≤ g y) ∧ (g x < g y → f x ≤ f y) := by rfl

/-- Equivalent order-pair characterization of comonotonicity. -/
theorem isComonotonic_iff_le_or_ge {α : Type u} {f g : α → ℝ≥0∞} :
    IsComonotonic f g ↔
      ∀ x y : α, (f x ≤ f y ∧ g x ≤ g y) ∨ (f y ≤ f x ∧ g y ≤ g x) := by
  refine ⟨fun h x y => ?_, fun h x y => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
  · rcases lt_trichotomy (f x) (f y) with hlt | heq | hgt
    · exact Or.inl ⟨le_of_lt hlt, (h x y).1 hlt⟩
    · rcases le_total (g x) (g y) with hle | hge
      · exact Or.inl ⟨le_of_eq heq, hle⟩
      · exact Or.inr ⟨le_of_eq heq.symm, hge⟩
    · exact Or.inr ⟨le_of_lt hgt, (h y x).1 hgt⟩
  · rcases h x y with ⟨_, hg⟩ | ⟨hf, _⟩
    · exact hg
    · exact absurd hlt (not_lt.2 hf)
  · rcases h x y with ⟨hf, _⟩ | ⟨_, hg⟩
    · exact hf
    · exact absurd hlt (not_lt.2 hg)

/-- Reflexivity of comonotonicity. -/
theorem IsComonotonic.refl {α : Type u} (f : α → ℝ≥0∞) : IsComonotonic f f :=
  fun _ _ => ⟨le_of_lt, le_of_lt⟩

/-- Symmetry of comonotonicity. -/
theorem IsComonotonic.symm {α : Type u} {f g : α → ℝ≥0∞} (h : IsComonotonic f g) :
    IsComonotonic g f := fun x y => ⟨(h x y).2, (h x y).1⟩

/-- Every constant function is comonotonic with every function on the left. -/
theorem isComonotonic_const_left {α : Type u} (c : ℝ≥0∞) (g : α → ℝ≥0∞) :
    IsComonotonic (fun _ => c) g := fun _ _ => ⟨fun h => absurd h (lt_irrefl c), fun _ => le_rfl⟩

/-- Every constant function is comonotonic with every function on the right. -/
theorem isComonotonic_const_right {α : Type u} (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    IsComonotonic f (fun _ => c) := (isComonotonic_const_left c f).symm

/-- Multiplying one side of a comonotonic pair by any `c : ℝ≥0∞` preserves comonotonicity. -/
theorem IsComonotonic.const_mul {α : Type u} {f g : α → ℝ≥0∞}
    (h : IsComonotonic f g) (c : ℝ≥0∞) :
    IsComonotonic (fun x => c * f x) g := fun x y =>
  ⟨fun hlt => (h x y).1 (by
      by_contra hnot; have hle : f y ≤ f x := le_of_not_gt hnot
      exact not_lt.2 (show c * f y ≤ c * f x by gcongr) hlt),
    fun hlt => by dsimp only; have := (h x y).2 hlt; gcongr⟩

/-- Superlevel sets of comonotonic functions are totally ordered by inclusion. -/
theorem isComonotonic_superlevel_subset_or_subset {α : Type u} {f g : α → ℝ≥0∞}
    (h : IsComonotonic f g) (a b : ℝ≥0∞) :
    {x | a < f x} ⊆ {x | b < g x} ∨ {x | b < g x} ⊆ {x | a < f x} := by
  by_contra hnot; simp only [not_or, Set.not_subset] at hnot
  rcases hnot with ⟨⟨x, hfx, hgx⟩, ⟨y, hgy, hfy⟩⟩
  exact hgx (lt_of_lt_of_le hgy ((h y x).1 (lt_of_le_of_lt (le_of_not_gt hfy) hfx)))

/-- The upper quantile of `f : α → ℝ≥0∞` with respect to `ν`. -/
noncomputable def choquetUpperQuantile {α : Type u} (ν : Set α → ℝ≥0∞)
    (f : α → ℝ≥0∞) (u : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (t : ℝ≥0∞) (_ : u < ν {x | t < f x}), t

/-- Unfolding equation for `choquetUpperQuantile`. -/
theorem choquetUpperQuantile_def {α : Type u} (ν : Set α → ℝ≥0∞)
    (f : α → ℝ≥0∞) (u : ℝ≥0∞) :
    choquetUpperQuantile ν f u = ⨆ (t : ℝ≥0∞) (_ : u < ν {x | t < f x}), t := by rfl

/-- `choquetUpperQuantile ν f` is antitone in the level parameter `u`. -/
theorem choquetUpperQuantile_antitone {α : Type u} (ν : Set α → ℝ≥0∞) (f : α → ℝ≥0∞) :
    Antitone (choquetUpperQuantile ν f) := fun _ _ hu =>
  iSup₂_le fun t ht => le_iSup₂_of_le t (lt_of_le_of_lt hu ht) le_rfl

/-- `choquetUpperQuantile ν · u` is monotone in `f` whenever `ν` is monotone. -/
theorem choquetUpperQuantile_mono {α : Type u} {ν : Set α → ℝ≥0∞} (hν : Monotone ν)
    {f g : α → ℝ≥0∞} (hfg : f ≤ g) (u : ℝ≥0∞) :
    choquetUpperQuantile ν f u ≤ choquetUpperQuantile ν g u :=
  iSup₂_le fun t ht => le_iSup₂_of_le t
    (lt_of_lt_of_le ht (hν fun x hx => lt_of_lt_of_le hx (hfg x))) le_rfl

private lemma volume_Ioi_superlevel_eq_upperQuantile {α : Type u} {ν : Set α → ℝ≥0∞}
    (hν : Monotone ν) (f : α → ℝ≥0∞) (u : ℝ≥0∞) :
    (volume.restrict (Ioi (0 : ℝ))) {t : ℝ | u < ν {x | ENNReal.ofReal t < f x}} =
      choquetUpperQuantile ν f u := by
  rw [Measure.restrict_apply
    (measurableSet_lt measurable_const (measurable_antitone_superlevel ν hν f))]
  set S : Set ℝ := {t : ℝ | u < ν {x | ENNReal.ofReal t < f x}} ∩ Ioi (0 : ℝ)
  have hleQ : ∀ t ∈ S, ENNReal.ofReal t ≤ choquetUpperQuantile ν f u := fun t ht =>
    le_iSup₂_of_le (ENNReal.ofReal t) ht.1 le_rfl
  have hmemS : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < choquetUpperQuantile ν f u → t ∈ S := by
    intro t ht0 hlt; rw [choquetUpperQuantile_def, lt_iSup_iff] at hlt
    rcases hlt with ⟨_, hs⟩; rw [lt_iSup_iff] at hs; rcases hs with ⟨hsu, hts⟩
    exact ⟨lt_of_lt_of_le hsu (hν fun _ hx => lt_trans hts hx), ht0⟩
  rcases eq_or_ne (choquetUpperQuantile ν f u) 0 with hQ0 | hQ0
  · rw [show S = ∅ by ext t; exact iff_of_false (fun ht =>
      not_lt.2 ((hleQ t ht).trans_eq hQ0) (ENNReal.ofReal_pos.2 ht.2)) id, measure_empty, hQ0]
  rcases eq_or_ne (choquetUpperQuantile ν f u) ⊤ with hQTop | hQTop
  · rw [show S = Ioi (0 : ℝ) by ext t; exact
      ⟨fun ht => ht.2, fun ht => hmemS t ht (hQTop ▸ ENNReal.ofReal_lt_top)⟩,
      Real.volume_Ioi, hQTop]
  set q : ℝ := (choquetUpperQuantile ν f u).toReal
  have hqr : 0 < q := ENNReal.toReal_pos hQ0 hQTop
  refine le_antisymm ((measure_mono (s := S) (t := Ioc (0 : ℝ) q) fun t ht => ⟨ht.2, by
      have hle := hleQ t ht
      rwa [← ENNReal.ofReal_toReal hQTop, ENNReal.ofReal_le_ofReal_iff hqr.le] at hle⟩).trans_eq
      (by rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal hQTop])) ?_
  rw [show choquetUpperQuantile ν f u = volume (Ioo (0 : ℝ) q) by
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hQTop]]
  exact measure_mono fun t ht => hmemS t ht.1 (by
    rw [← ENNReal.ofReal_toReal hQTop]; exact (ENNReal.ofReal_lt_ofReal_iff hqr).2 ht.2)

/-- Upper-quantile representation of the `ℝ≥0∞`-valued Choquet integral for any monotone set
function `ν` (zero continuity assumptions required). -/
theorem ennrealChoquetIntegral_eq_lintegral_upperQuantile {α : Type u} {ν : Set α → ℝ≥0∞}
    (hν : Monotone ν) (f : α → ℝ≥0∞) :
    ennrealChoquetIntegral ν f =
      ∫⁻ u in Ioi (0 : ℝ), choquetUpperQuantile ν f (ENNReal.ofReal u) := by
  rw [ennrealChoquetIntegral_def,
    lintegral_eq_lintegral_meas_lt_ennreal (volume.restrict (Ioi (0 : ℝ)))
      (measurable_antitone_superlevel ν hν f)]
  congr 1; ext u; exact volume_Ioi_superlevel_eq_upperQuantile hν f (ENNReal.ofReal u)

private lemma iSup_subtype_lt_eq (x : ℝ≥0∞) :
    (⨆ a : {a : ℝ≥0∞ // a < x}, (a : ℝ≥0∞)) = x :=
  le_antisymm (iSup_le fun a => le_of_lt a.2) (le_of_forall_lt fun _ hc => by
    obtain ⟨m, hcm, hmx⟩ := exists_between hc
    exact lt_of_lt_of_le hcm (le_iSup (fun a : {a : ℝ≥0∞ // a < x} => (a : ℝ≥0∞)) ⟨m, hmx⟩))

/-- Additivity of the upper quantile for comonotonic `ℝ≥0∞`-valued functions under any monotone
set function `ν`. -/
theorem choquetUpperQuantile_add_of_comonotonic {α : Type u} {ν : Set α → ℝ≥0∞}
    (hν : Monotone ν) {f g : α → ℝ≥0∞} (hfg : IsComonotonic f g) (u : ℝ≥0∞) :
    choquetUpperQuantile ν (fun x => f x + g x) u =
      choquetUpperQuantile ν f u + choquetUpperQuantile ν g u := by
  have hle : choquetUpperQuantile ν f u + choquetUpperQuantile ν g u ≤
      choquetUpperQuantile ν (fun x => f x + g x) u := by
    rcases eq_or_ne (choquetUpperQuantile ν f u) 0 with hQf0 | hQf0
    · rw [hQf0, zero_add]; exact choquetUpperQuantile_mono hν (fun _ => le_add_self) u
    rcases eq_or_ne (choquetUpperQuantile ν g u) 0 with hQg0 | hQg0
    · rw [hQg0, add_zero]; exact choquetUpperQuantile_mono hν (fun _ => le_self_add) u
    have hpair : ∀ a b : ℝ≥0∞, a < choquetUpperQuantile ν f u →
        b < choquetUpperQuantile ν g u →
          a + b ≤ choquetUpperQuantile ν (fun x => f x + g x) u := by
      intro a b ha hb; rw [choquetUpperQuantile_def, lt_iSup_iff] at ha hb
      rcases ha with ⟨_, hsa⟩; rw [lt_iSup_iff] at hsa; rcases hsa with ⟨hsau, has⟩
      rcases hb with ⟨_, hsb⟩; rw [lt_iSup_iff] at hsb; rcases hsb with ⟨hsbu, hbs⟩
      have hu : u < ν ({x | a < f x} ∩ {x | b < g x}) := by
        have ha' : u < ν {x | a < f x} := lt_of_lt_of_le hsau (hν fun _ hx => lt_trans has hx)
        have hb' : u < ν {x | b < g x} := lt_of_lt_of_le hsbu (hν fun _ hx => lt_trans hbs hx)
        rcases isComonotonic_superlevel_subset_or_subset hfg a b with hsub | hsub
        · rwa [inter_eq_left.2 hsub]
        · rwa [inter_eq_right.2 hsub]
      exact le_iSup₂_of_le (a + b)
        (lt_of_lt_of_le hu (hν fun _ hx => ENNReal.add_lt_add hx.1 hx.2)) le_rfl
    have : Nonempty {b : ℝ≥0∞ // b < choquetUpperQuantile ν g u} :=
      ⟨⟨0, pos_iff_ne_zero.2 hQg0⟩⟩
    have : Nonempty {a : ℝ≥0∞ // a < choquetUpperQuantile ν f u} :=
      ⟨⟨0, pos_iff_ne_zero.2 hQf0⟩⟩
    rw [← iSup_subtype_lt_eq (choquetUpperQuantile ν f u), add_comm, ENNReal.add_iSup]
    refine iSup_le fun a => ?_
    rw [add_comm, ← iSup_subtype_lt_eq (choquetUpperQuantile ν g u), ENNReal.add_iSup]
    exact iSup_le fun b => hpair a.1 b.1 a.2 b.2
  refine le_antisymm (iSup₂_le fun t ht => ?_) hle; by_contra hnot
  have hlt : choquetUpperQuantile ν f u + choquetUpperQuantile ν g u < t := lt_of_not_ge hnot
  have hQfTop : choquetUpperQuantile ν f u ≠ ⊤ := fun h => by simp [h] at hlt
  have hQgTop : choquetUpperQuantile ν g u ≠ ⊤ := fun h => by simp [h] at hlt
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : ℝ≥0∞,
      choquetUpperQuantile ν f u < a ∧ choquetUpperQuantile ν g u < b ∧ a + b ≤ t := by
    rcases eq_or_ne t ⊤ with rfl | htTop
    · exact ⟨choquetUpperQuantile ν f u + 1, choquetUpperQuantile ν g u + 1,
        ENNReal.lt_add_right hQfTop one_ne_zero, ENNReal.lt_add_right hQgTop one_ne_zero, le_top⟩
    have hsum_lt : (choquetUpperQuantile ν f u).toReal +
          (choquetUpperQuantile ν g u).toReal < t.toReal := by
      rw [← ENNReal.toReal_add hQfTop hQgTop]; exact ENNReal.toReal_strict_mono htTop hlt
    let qf := (choquetUpperQuantile ν f u).toReal; let qg := (choquetUpperQuantile ν g u).toReal
    let δ := (t.toReal - (qf + qg)) / 2
    have hδ : 0 < δ := by dsimp only [δ, qf, qg]; linarith
    have hqf0 : 0 ≤ qf := ENNReal.toReal_nonneg; have hqg0 : 0 ≤ qg := ENNReal.toReal_nonneg
    refine ⟨ENNReal.ofReal (qf + δ), ENNReal.ofReal (qg + δ), ?_, ?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal hQfTop]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    · rw [← ENNReal.ofReal_toReal hQgTop]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    · rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_toReal htTop]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [δ, qf, qg]; linarith)
  have hνa : ν {x | a < f x} ≤ u := by
    by_contra hlt_u; exact not_lt.2 (le_iSup₂_of_le (f := fun s (_ : u < ν {x | s < f x}) => s)
      a (lt_of_not_ge hlt_u) le_rfl) ha
  have hνb : ν {x | b < g x} ≤ u := by
    by_contra hlt_u; exact not_lt.2 (le_iSup₂_of_le (f := fun s (_ : u < ν {x | s < g x}) => s)
      b (lt_of_not_ge hlt_u) le_rfl) hb
  have hsub_u : {x | t < f x + g x} ⊆ {x | a < f x} ∪ {x | b < g x} := fun _ hx => by
    by_contra hnm; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnm
    exact not_lt.2 ((add_le_add hnm.1 hnm.2).trans hab) hx
  rcases isComonotonic_superlevel_subset_or_subset hfg a b with hsub | hsub
  · exact not_lt.2 ((hν (hsub_u.trans (union_eq_right.2 hsub).subset)).trans hνb) ht
  · exact not_lt.2 ((hν (hsub_u.trans (union_eq_left.2 hsub).subset)).trans hνa) ht

/-- Comonotonic additivity of the `ℝ≥0∞`-valued Choquet integral for any monotone set function
`ν` (zero continuity or finiteness assumptions required). -/
theorem ennrealChoquetIntegral_add_of_comonotonic {α : Type u} {ν : Set α → ℝ≥0∞}
    (hν : Monotone ν) {f g : α → ℝ≥0∞} (hfg : IsComonotonic f g) :
    ennrealChoquetIntegral ν (fun x => f x + g x) =
      ennrealChoquetIntegral ν f + ennrealChoquetIntegral ν g := by
  rw [ennrealChoquetIntegral_eq_lintegral_upperQuantile hν,
    ennrealChoquetIntegral_eq_lintegral_upperQuantile hν,
    ennrealChoquetIntegral_eq_lintegral_upperQuantile hν,
    show (fun u : ℝ => choquetUpperQuantile ν (fun x => f x + g x) (ENNReal.ofReal u)) =
      fun u : ℝ => choquetUpperQuantile ν f (ENNReal.ofReal u) +
        choquetUpperQuantile ν g (ENNReal.ofReal u) by
      ext u; exact choquetUpperQuantile_add_of_comonotonic hν hfg (ENNReal.ofReal u)]
  exact lintegral_add_left
    ((choquetUpperQuantile_antitone ν f).comp_monotone ENNReal.ofReal_mono).measurable _

/-- Translation invariance (constant additivity) of `ennrealChoquetIntegral` for all `c : ℝ≥0∞`
(including `0` and `⊤`) under any monotone capacity `ν`. -/
theorem ennrealChoquetIntegral_add_const {α : Type u} {ν : Set α → ℝ≥0∞}
    (hν : IsMonotoneCapacity ν) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    ennrealChoquetIntegral ν (fun x => f x + c) =
      ennrealChoquetIntegral ν f + c * ν Set.univ := by
  rw [ennrealChoquetIntegral_add_of_comonotonic hν.mono (isComonotonic_const_right f c),
    ennrealChoquetIntegral_const hν.empty]

/-! ### Part 3: Schmeidler's Subadditivity–Submodularity Equivalence -/

/-- Lattice submodularity of the Choquet integral: for any monotone submodular capacity `ν`,
`∫^C (f ⊔ g) + ∫^C (f ⊓ g) ≤ ∫^C f + ∫^C g`. -/
theorem ennrealChoquetIntegral_sup_add_inf_le {α : Type u} {ν : Set α → ℝ≥0∞}
    (hν : Monotone ν) (hsub : IsSubmodularCapacity ν) (f g : α → ℝ≥0∞) :
    ennrealChoquetIntegral ν (f ⊔ g) + ennrealChoquetIntegral ν (f ⊓ g) ≤
      ennrealChoquetIntegral ν f + ennrealChoquetIntegral ν g := by
  rw [ennrealChoquetIntegral_def, ennrealChoquetIntegral_def, ennrealChoquetIntegral_def,
    ennrealChoquetIntegral_def, ← lintegral_add_left (measurable_antitone_superlevel ν hν (f ⊔ g)),
    ← lintegral_add_left (measurable_antitone_superlevel ν hν f)]
  refine lintegral_mono fun t => ?_
  rw [show {x | ENNReal.ofReal t < (f ⊔ g) x} =
        {x | ENNReal.ofReal t < f x} ∪ {x | ENNReal.ofReal t < g x} by ext x; simp,
      show {x | ENNReal.ofReal t < (f ⊓ g) x} =
        {x | ENNReal.ofReal t < f x} ∩ {x | ENNReal.ofReal t < g x} by ext x; simp]
  exact hsub _ _

private lemma ennrealChoquetIntegral_add_indicator_one_le {α : Type u} {ν : Set α → ℝ≥0∞}
    (hν : IsMonotoneCapacity ν) (hsub : IsSubmodularCapacity ν) (f : α → ℝ≥0∞) (B : Set α) :
    ennrealChoquetIntegral ν (fun x => f x + B.indicator (fun _ => (1 : ℝ≥0∞)) x) ≤
      ennrealChoquetIntegral ν f + ν B := by
  rw [ennrealChoquetIntegral_def, ennrealChoquetIntegral_def,
    setLIntegral_Ioi_eq_Ioo_tsum (measurable_antitone_superlevel ν hν.mono _),
    setLIntegral_Ioi_eq_Ioo_tsum (measurable_antitone_superlevel ν hν.mono f)]
  have hpt : ∀ s ∈ Ioo (0 : ℝ) 1,
      (∑' k : ℕ, ν {x | ENNReal.ofReal (s + (k : ℝ)) <
          f x + B.indicator (fun _ => (1 : ℝ≥0∞)) x}) ≤
        (∑' k : ℕ, ν {x | ENNReal.ofReal (s + (k : ℝ)) < f x}) + ν B := by
    intro s hs; set E : ℕ → Set α := fun k => {x | ENNReal.ofReal (s + (k : ℝ)) < f x}
    have hE : Antitone E := fun _ _ hij _ hx => lt_of_le_of_lt
      (ENNReal.ofReal_le_ofReal (by linarith [Nat.cast_le (α := ℝ).2 hij])) hx
    let A : ℕ → Set α := fun k => match k with | 0 => E 0 ∪ B | m + 1 => E (m + 1) ∪ (E m ∩ B)
    have htel : ∀ N : ℕ, (∑ k ∈ Finset.range (N + 1), ν (A k)) + ν (E N ∩ B) ≤
        (∑ k ∈ Finset.range (N + 1), ν (E k)) + ν B := fun N => by
      induction N with
      | zero => simpa [A] using hsub (E 0) B
      | succ N ih =>
        have hstep : ν (A (N + 1)) + ν (E (N + 1) ∩ B) ≤ ν (E (N + 1)) + ν (E N ∩ B) := by
          have h := hsub (E (N + 1)) (E N ∩ B)
          rwa [← inter_assoc, inter_eq_left.2 (hE (Nat.le_succ N))] at h
        calc (∑ k ∈ Finset.range (N + 2), ν (A k)) + ν (E (N + 1) ∩ B)
            = (∑ k ∈ Finset.range (N + 1), ν (A k)) + (ν (A (N + 1)) + ν (E (N + 1) ∩ B)) := by
              rw [Finset.sum_range_succ, add_assoc]
          _ ≤ (∑ k ∈ Finset.range (N + 1), ν (A k)) + (ν (E (N + 1)) + ν (E N ∩ B)) := by gcongr
          _ = ((∑ k ∈ Finset.range (N + 1), ν (A k)) + ν (E N ∩ B)) + ν (E (N + 1)) := by
              rw [add_comm (ν (E (N + 1))) (ν (E N ∩ B)), ← add_assoc]
          _ ≤ ((∑ k ∈ Finset.range (N + 1), ν (E k)) + ν B) + ν (E (N + 1)) := by gcongr
          _ = (∑ k ∈ Finset.range (N + 2), ν (E k)) + ν B := by
              rw [Finset.sum_range_succ (n := N + 1), add_right_comm]
    have hmatch : ∀ k : ℕ, {x | ENNReal.ofReal (s + (k : ℝ)) <
        f x + B.indicator (fun _ => (1 : ℝ≥0∞)) x} = A k := fun k => by
      cases k with
      | zero =>
        ext x; simp only [A, E, Nat.cast_zero, add_zero, mem_ofPred_eq, mem_union]
        by_cases hx : x ∈ B
        · simp only [Set.indicator_of_mem hx, hx, or_true, iff_true]
          exact lt_of_lt_of_le (by rw [← ENNReal.ofReal_one]
                                   exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hs.2)
            le_add_self
        · simp [hx]
      | succ m =>
        ext x; simp only [A, E, Nat.cast_succ, mem_ofPred_eq, mem_union, mem_inter_iff]
        have hsum : ENNReal.ofReal (s + ((m : ℝ) + 1)) = ENNReal.ofReal (s + (m : ℝ)) + 1 := by
          rw [← add_assoc, ENNReal.ofReal_add (by linarith [hs.1, Nat.cast_nonneg (α := ℝ) m])
            zero_le_one, ENNReal.ofReal_one]
        by_cases hx : x ∈ B
        · simp only [Set.indicator_of_mem hx, hx, and_true, hsum,
            ENNReal.add_lt_add_iff_right ENNReal.one_ne_top]
          exact ⟨Or.inr, fun h => h.elim (lt_of_le_of_lt le_self_add) id⟩
        · simp [hx]
    simpa only [hmatch] using (show (∑' k : ℕ, ν (A k)) ≤ (∑' k : ℕ, ν (E k)) + ν B by
      rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N => ?_; cases N with
      | zero => simp
      | succ M =>
        have hs' := sum_le_tsum (Finset.range (M + 1)) (f := fun k => ν (E k))
        exact le_self_add.trans ((htel M).trans (by gcongr)))
  exact (setLIntegral_mono' measurableSet_Ioo hpt).trans_eq (by
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo,
      sub_zero, ENNReal.ofReal_one, mul_one])

/-- Adding a scaled indicator `c · 1_B` satisfies subadditivity under any monotone submodular
capacity `ν`, for all `c : ℝ≥0∞` (including `0` and `⊤`). -/
theorem ennrealChoquetIntegral_add_indicator_le {α : Type u} {ν : Set α → ℝ≥0∞}
    (hν : IsMonotoneCapacity ν) (hsub : IsSubmodularCapacity ν)
    (f : α → ℝ≥0∞) (B : Set α) (c : ℝ≥0∞) :
    ennrealChoquetIntegral ν (fun x => f x + B.indicator (fun _ => c) x) ≤
      ennrealChoquetIntegral ν f + c * ν B := by
  rcases eq_or_ne c 0 with rfl | hc0; · simp
  rcases eq_or_ne c ⊤ with rfl | hcTop
  · rcases eq_or_ne (ν B) 0 with hB0 | hBpos
    · rw [hB0, mul_zero, add_zero, ennrealChoquetIntegral_def, ennrealChoquetIntegral_def]
      refine setLIntegral_mono' measurableSet_Ioi fun t _ => ?_
      rw [show {x | ENNReal.ofReal t < f x + B.indicator (fun _ => (⊤ : ℝ≥0∞)) x} =
          {x | ENNReal.ofReal t < f x} ∪ B by
            ext x; by_cases hx : x ∈ B <;> simp [hx, ENNReal.ofReal_lt_top]]
      have hstep := hsub {x | ENNReal.ofReal t < f x} B
      rw [hB0, add_zero] at hstep; exact le_self_add.trans hstep
    · rw [ENNReal.top_mul hBpos, add_top]; exact le_top
  rw [show (fun x => f x + B.indicator (fun _ => c) x) =
        fun x => c * (c⁻¹ * f x + B.indicator (fun _ => (1 : ℝ≥0∞)) x) by
          ext x; rw [mul_add, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hcTop, one_mul]
          by_cases hx : x ∈ B <;> simp [hx], ennrealChoquetIntegral_const_mul hν hcTop]
  have h1 := ennrealChoquetIntegral_add_indicator_one_le hν hsub (fun x => c⁻¹ * f x) B
  calc c * ennrealChoquetIntegral ν (fun x => c⁻¹ * f x + B.indicator (fun _ => 1) x)
      ≤ c * (ennrealChoquetIntegral ν (fun x => c⁻¹ * f x) + ν B) := by gcongr
    _ = ennrealChoquetIntegral ν f + c * ν B := by
        rw [mul_add, ennrealChoquetIntegral_const_mul hν (ENNReal.inv_ne_top.2 hc0),
          ← mul_assoc, ENNReal.mul_inv_cancel hc0 hcTop, one_mul]

private lemma dyadic_step_approx_bound (y : ℝ≥0∞) (n N : ℕ) :
    min (N : ℝ≥0∞) y ≤
      (∑ j ∈ Finset.range (N * 2 ^ n),
          if ENNReal.ofReal (((j : ℝ) + 1) / (2 : ℝ) ^ n) < y
          then ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ else 0) +
        ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set M : ℕ := N * 2 ^ n; set δ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹
  set P : ℕ → Prop := fun j => ENNReal.ofReal (((j : ℝ) + 1) / (2 : ℝ) ^ n) < y
  by_cases hall : ∀ j < M, P j
  · rw [Finset.sum_congr rfl fun j hj => ite_eq_left_iff.mpr fun h =>
        absurd (hall j (Finset.mem_range.1 hj)) h, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, show (M : ℝ≥0∞) = ENNReal.ofReal ((N : ℝ) * (2 : ℝ) ^ n) by
        simp [M, ENNReal.ofReal_mul, ENNReal.ofReal_pow],
      ← ENNReal.ofReal_mul (by positivity),
      show (N : ℝ) * (2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ = (N : ℝ) by field_simp,
      ENNReal.ofReal_natCast]
    exact (min_le_left _ _).trans le_self_add
  push Not at hall
  let r : ℕ := Nat.find hall; have hr := Nat.find_spec hall
  have hr_lt : ∀ j < r, P j := fun j hj => by
    by_contra hnot; exact Nat.find_min hall hj ⟨lt_trans hj hr.1, hnot⟩
  have hsum_ge : ENNReal.ofReal ((r : ℝ) / (2 : ℝ) ^ n) ≤
      ∑ j ∈ Finset.range M, if P j then δ else 0 :=
    calc ENNReal.ofReal ((r : ℝ) / (2 : ℝ) ^ n) = ∑ _ ∈ Finset.range r, δ := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg r), ENNReal.ofReal_natCast,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ j ∈ Finset.range r, if P j then δ else 0 :=
          Finset.sum_congr rfl fun j hj =>
            (ite_eq_left_iff.mpr fun h => absurd (hr_lt j (Finset.mem_range.1 hj)) h).symm
      _ ≤ ∑ j ∈ Finset.range M, if P j then δ else 0 :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hr.1.le)
  have hy_le : y ≤ ENNReal.ofReal ((r : ℝ) / (2 : ℝ) ^ n) + δ := by
    dsimp only [δ]; rw [← one_div, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
    exact le_of_not_gt hr.2
  exact (min_le_right _ _).trans (hy_le.trans (by gcongr))

/-- Schmeidler's equivalence: for any normalized monotone capacity `ν : Set α → ℝ≥0∞`,
the Choquet integral is subadditive if and only if `ν` is submodular. This holds unconditionally
without continuity or finiteness assumptions on `ν`. -/
theorem choquetIntegral_subadditive_iff_submodular {α : Type u} {ν : Set α → ℝ≥0∞}
    (hν : IsMonotoneCapacity ν) :
    (∀ f g : α → ℝ≥0∞,
      ennrealChoquetIntegral ν (fun x => f x + g x) ≤
        ennrealChoquetIntegral ν f + ennrealChoquetIntegral ν g) ↔
      IsSubmodularCapacity ν := by
  constructor
  · intro hsubadd A B
    set f : α → ℝ≥0∞ := A.indicator (fun _ => 1); set g : α → ℝ≥0∞ := B.indicator (fun _ => 1)
    have hfg := hsubadd f g
    rw [show ennrealChoquetIntegral ν f = ν A by
          simpa using ennrealChoquetIntegral_indicator_const hν.empty A 1,
        show ennrealChoquetIntegral ν g = ν B by
          simpa using ennrealChoquetIntegral_indicator_const hν.empty B 1] at hfg
    have h1 : (∫⁻ t in Ioo (0 : ℝ) 1, ν {x | ENNReal.ofReal t < f x + g x}) = ν (A ∪ B) := by
      have hfn : ∀ t ∈ Ioo (0 : ℝ) 1, ν {x | ENNReal.ofReal t < f x + g x} = ν (A ∪ B) :=
        fun t ht => by
          congr 1; ext x; simp only [f, g, mem_ofPred_eq, mem_union]
          have ht1 : ENNReal.ofReal t < 1 := by
            rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 ht.2
          by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
            simp [hA, hB, ht1, lt_of_lt_of_le ht1 le_self_add]
      rw [setLIntegral_congr_fun measurableSet_Ioo hfn, setLIntegral_const, Real.volume_Ioo,
        sub_zero, ENNReal.ofReal_one, mul_one]
    have h2 : (∫⁻ t in Ioo (1 : ℝ) 2, ν {x | ENNReal.ofReal t < f x + g x}) = ν (A ∩ B) := by
      have hfn : ∀ t ∈ Ioo (1 : ℝ) 2, ν {x | ENNReal.ofReal t < f x + g x} = ν (A ∩ B) :=
        fun t ht => by
          congr 1; ext x; simp only [f, g, mem_ofPred_eq, mem_inter_iff]
          have ht1 : (1 : ℝ≥0∞) < ENNReal.ofReal t := by
            rw [← ENNReal.ofReal_one]
            exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ht.1])).2 ht.1
          have ht2 : ENNReal.ofReal t < 2 := by
            rw [← ENNReal.ofReal_ofNat]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ht.2
          by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
            simp [hA, hB, show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ht2, not_lt.2 ht1.le]
      rw [setLIntegral_congr_fun measurableSet_Ioo hfn, setLIntegral_const, Real.volume_Ioo,
        show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, mul_one]
    calc ν (A ∪ B) + ν (A ∩ B)
        = ∫⁻ t in Ioo (0 : ℝ) 1 ∪ Ioo (1 : ℝ) 2, ν {x | ENNReal.ofReal t < f x + g x} := by
          rw [lintegral_union measurableSet_Ioo (Set.disjoint_left.2 fun _ h1' h2' => by
            linarith [h1'.2, h2'.1]), h1, h2]
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ν {x | ENNReal.ofReal t < f x + g x} :=
          lintegral_mono_set fun _ ht => ht.elim (fun h => h.1) (fun h => lt_trans zero_lt_one h.1)
      _ ≤ ν A + ν B := hfg
  intro hsub f g
  set U : ℕ → Set ℝ := fun k => Ioo (1 / ((k : ℝ) + 1)) (((k : ℝ) + 1) + 1 / ((k : ℝ) + 1))
  have hU_mono : Monotone U := fun i j hij _ ht => by
    have hleft : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    have hright : ((i : ℝ) + 1) + 1 / ((i : ℝ) + 1) ≤ ((j : ℝ) + 1) + 1 / ((j : ℝ) + 1) := by
      rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
      have : 1 / ((i : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity)
      have : (i : ℝ) + 1 + 1 ≤ (j : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hlt) 1
      linarith [show (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) by positivity]
    exact ⟨lt_of_le_of_lt hleft ht.1, lt_of_lt_of_le ht.2 hright⟩
  have hU_iUnion : (⋃ k : ℕ, U k) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_iUnion, mem_Ioi, U, mem_Ioo]
    refine ⟨fun ⟨_, hk1, _⟩ => lt_trans (by positivity) hk1, fun ht => ?_⟩
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt ht; obtain ⟨k₂, hk₂⟩ := exists_nat_gt t
    refine ⟨max k₁ k₂, lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (le_max_left k₁ k₂) 1)) hk₁, ?_⟩
    have : (k₂ : ℝ) ≤ ((max k₁ k₂ : ℕ) : ℝ) := Nat.cast_le.2 (le_max_right k₁ k₂)
    linarith [show (0 : ℝ) < 1 / (((max k₁ k₂ : ℕ) : ℝ) + 1) by positivity]
  rw [ennrealChoquetIntegral_def, ← hU_iUnion,
    setLIntegral_iUnion_of_directed _ hU_mono.directed_le]
  refine iSup_le fun k => ?_
  set ε : ℝ := 1 / ((k : ℝ) + 1); set M : ℝ := (k : ℝ) + 1
  set n : ℕ := k + 1; set N : ℕ := k + 2
  have hε : 0 < ε := by positivity
  have hδ_lt_ε : ((2 : ℝ) ^ n)⁻¹ < ε := by
    change ((2 : ℝ) ^ n)⁻¹ < 1 / ((k : ℝ) + 1); rw [one_div]
    exact inv_strictAnti₀ (by positivity) (by exact_mod_cast Nat.lt_two_pow_self (n := k + 1))
  set B : ℕ → Set α := fun j => {x | ENNReal.ofReal (((j : ℝ) + 1) / (2 : ℝ) ^ n) < g x}
  set δ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹
  set gn : α → ℝ≥0∞ := fun x => ∑ j ∈ Finset.range (N * 2 ^ n), (B j).indicator (fun _ => δ) x
  have hfin_add : ∀ m : ℕ, ennrealChoquetIntegral ν
      (fun x => f x + ∑ j ∈ Finset.range m, (B j).indicator (fun _ => δ) x) ≤
      ennrealChoquetIntegral ν f + ∑ j ∈ Finset.range m, δ * ν (B j) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show (fun x => f x + ∑ j ∈ Finset.range (m + 1), (B j).indicator (fun _ => δ) x) =
          fun x => (f x + ∑ j ∈ Finset.range m, (B j).indicator (fun _ => δ) x) +
            (B m).indicator (fun _ => δ) x by ext x; rw [Finset.sum_range_succ, add_assoc],
        Finset.sum_range_succ, ← add_assoc]
      exact (ennrealChoquetIntegral_add_indicator_le hν hsub _ (B m) δ).trans (by gcongr)
  have hdyad : (∑ j ∈ Finset.range (N * 2 ^ n), δ * ν (B j)) ≤ ennrealChoquetIntegral ν g := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    set I : ℕ → Set ℝ := fun j => Ioo ((j : ℝ) / (2 : ℝ) ^ n) (((j : ℝ) + 1) / (2 : ℝ) ^ n)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (N * 2 ^ n)) : Set ℕ) I := by
      intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro _ hti htj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · linarith [hti.2, htj.1, div_le_div_of_nonneg_right
          (show (i : ℝ) + 1 ≤ j from by exact_mod_cast Nat.succ_le_of_lt hlt) h2pos.le]
      · linarith [htj.2, hti.1, div_le_div_of_nonneg_right
          (show (j : ℝ) + 1 ≤ i from by exact_mod_cast Nat.succ_le_of_lt hgt) h2pos.le]
    have hterm : ∀ j ∈ Finset.range (N * 2 ^ n), δ * ν (B j) ≤
        ∫⁻ t in I j, ν {x | ENNReal.ofReal t < g x} := fun j _ => by
      have hvol : volume (I j) = δ := by rw [Real.volume_Ioo]; congr 1; field_simp; ring
      rw [mul_comm, ← hvol, ← setLIntegral_const]
      exact setLIntegral_mono' measurableSet_Ioo fun _ ht =>
        hν.mono fun _ hx => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht.2.le) hx
    exact (Finset.sum_le_sum hterm).trans ((lintegral_biUnion_finset hdisj
      (fun _ _ => measurableSet_Ioo) _).symm.trans_le (lintegral_mono_set fun _ ht => by
        rcases mem_iUnion₂.1 ht with ⟨j, _, htj⟩
        exact lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg j) h2pos.le) htj.1))
  have hshift : ∀ t ∈ Ioo (0 : ℝ) M,
      {x | ENNReal.ofReal (t + ε) < f x + g x} ⊆ {x | ENNReal.ofReal t < f x + gn x} := by
    intro t ht x hx
    have happrox := dyadic_step_approx_bound (g x) n N
    rw [← show gn x = ∑ j ∈ Finset.range (N * 2 ^ n),
        if ENNReal.ofReal (((j : ℝ) + 1) / (2 : ℝ) ^ n) < g x then δ else 0 from
        Finset.sum_congr rfl fun j _ => by
          by_cases hxj : ENNReal.ofReal (((j : ℝ) + 1) / (2 : ℝ) ^ n) < g x <;>
            simp [Set.indicator, B, hxj]] at happrox
    rcases le_or_gt (g x) (N : ℝ≥0∞) with hgle | hggt
    · rw [min_eq_right hgle] at happrox; by_contra hnot
      have hlt_s : ENNReal.ofReal t + ENNReal.ofReal ε < f x + gn x + δ := by
        rw [← ENNReal.ofReal_add ht.1.le hε.le]; exact lt_of_lt_of_le hx (by rw [add_assoc]; gcongr)
      exact not_lt.2 (add_le_add (le_of_not_gt hnot)
        (le_of_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 hδ_lt_ε))) hlt_s
    · rw [min_eq_left hggt.le] at happrox
      have hN_le : ENNReal.ofReal t + δ < (N : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_add ht.1.le (by positivity), ← ENNReal.ofReal_natCast N]
        refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
        have h1 : ε ≤ 1 := div_le_one_of_le₀
          (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
        linarith [ht.2, hδ_lt_ε, h1, show (N : ℝ) = M + 1 by simp [N, M]; ring]
      have hgn : ENNReal.ofReal t < gn x := by
        by_contra hnot; exact not_lt.2 (happrox.trans (by gcongr; exact le_of_not_gt hnot)) hN_le
      exact lt_of_lt_of_le hgn le_add_self
  calc (∫⁻ s in U k, ν {x | ENNReal.ofReal s < f x + g x})
      = ∫⁻ t in Ioo (0 : ℝ) M, ν {x | ENNReal.ofReal (t + ε) < f x + g x} := by
        rw [show U k = Ioo (0 + ε) (M + ε) by simp [U, ε, M],
          ← setLIntegral_Ioo_comp_add_right _ 0 M ε]
    _ ≤ ennrealChoquetIntegral ν (fun x => f x + gn x) :=
        (setLIntegral_mono' measurableSet_Ioo fun t ht => hν.mono (hshift t ht)).trans
          (lintegral_mono_set fun _ ht => ht.1)
    _ ≤ ennrealChoquetIntegral ν f + ∑ j ∈ Finset.range (N * 2 ^ n), δ * ν (B j) :=
        hfin_add (N * 2 ^ n)
    _ ≤ ennrealChoquetIntegral ν f + ennrealChoquetIntegral ν g := by gcongr

/-! ### Part 4: Discrete/Countable `ℝ≥0∞` Decreasing Rearrangement & Hardy–Littlewood Inequality -/

/-- The discrete decreasing rearrangement `f* : ℕ → ℝ≥0∞` of an arbitrary family
`f : ι → ℝ≥0∞`, defined via superlevel cardinalities in `ℕ∞`. -/
noncomputable def ennrealDecreasingRearrangement {ι : Type u} (f : ι → ℝ≥0∞)
    (k : ℕ) : ℝ≥0∞ :=
  ⨆ (t : ℝ≥0∞) (_ : (k : ℕ∞) < {i : ι | t < f i}.encard), t

/-- Unfolding equation for `ennrealDecreasingRearrangement`. -/
theorem ennrealDecreasingRearrangement_def {ι : Type u} (f : ι → ℝ≥0∞) (k : ℕ) :
    ennrealDecreasingRearrangement f k =
      ⨆ (t : ℝ≥0∞) (_ : (k : ℕ∞) < {i : ι | t < f i}.encard), t := by rfl

/-- The decreasing rearrangement of the zero function is identically zero. -/
@[simp]
theorem ennrealDecreasingRearrangement_zero {ι : Type u} (k : ℕ) :
    ennrealDecreasingRearrangement (0 : ι → ℝ≥0∞) k = 0 := by
  rw [ennrealDecreasingRearrangement_def]
  refine le_antisymm (iSup₂_le fun t ht => ?_) zero_le
  rw [show {i : ι | t < (0 : ι → ℝ≥0∞) i} = ∅ by ext i; simp, encard_empty] at ht
  exact absurd ht (not_lt.2 zero_le)

/-- `ennrealDecreasingRearrangement f` is antitone on `ℕ`. -/
theorem ennrealDecreasingRearrangement_antitone {ι : Type u} (f : ι → ℝ≥0∞) :
    Antitone (ennrealDecreasingRearrangement f) := fun _ _ hmn =>
  iSup₂_le fun t ht => le_iSup₂_of_le t (lt_of_le_of_lt (Nat.cast_le.2 hmn) ht) le_rfl

/-- `ennrealDecreasingRearrangement` is monotone in `f`. -/
theorem ennrealDecreasingRearrangement_mono {ι : Type u} {f g : ι → ℝ≥0∞}
    (hfg : f ≤ g) (k : ℕ) :
    ennrealDecreasingRearrangement f k ≤ ennrealDecreasingRearrangement g k :=
  iSup₂_le fun t ht => le_iSup₂_of_le t
    (lt_of_lt_of_le ht (encard_le_encard fun i hi => lt_of_lt_of_le hi (hfg i))) le_rfl

/-- Invariance of `ennrealDecreasingRearrangement` under reindexing by an equivalence. -/
theorem ennrealDecreasingRearrangement_comp_equiv {ι ι' : Type u} (e : ι' ≃ ι)
    (f : ι → ℝ≥0∞) (k : ℕ) :
    ennrealDecreasingRearrangement (f ∘ e) k = ennrealDecreasingRearrangement f k := by
  rw [ennrealDecreasingRearrangement_def, ennrealDecreasingRearrangement_def]; congr 1; ext t
  rw [show {i' : ι' | t < (f ∘ e) i'}.encard = {i : ι | t < f i}.encard by
    rw [show {i' : ι' | t < (f ∘ e) i'} = e.symm '' {i : ι | t < f i} by
      ext i'; simp only [mem_ofPred_eq, Function.comp_apply, mem_image]
      exact ⟨fun h => ⟨e i', h, e.symm_apply_apply i'⟩,
        fun ⟨_, hi, heq⟩ => by rw [← heq, e.apply_symm_apply]; exact hi⟩,
      e.symm.injective.encard_image]]

/-- Strict superlevel characterization of `ennrealDecreasingRearrangement`:
`t < f* k` if and only if strictly more than `k` indices satisfy `t < f i`. -/
theorem lt_ennrealDecreasingRearrangement_iff {ι : Type u} {f : ι → ℝ≥0∞}
    {t : ℝ≥0∞} {k : ℕ} :
    t < ennrealDecreasingRearrangement f k ↔ (k : ℕ∞) < {i : ι | t < f i}.encard := by
  constructor
  · intro hlt; rw [ennrealDecreasingRearrangement_def, lt_iSup_iff] at hlt
    rcases hlt with ⟨_, hs⟩; rw [lt_iSup_iff] at hs; rcases hs with ⟨hc, hts⟩
    exact lt_of_lt_of_le hc (encard_le_encard fun _ hi => lt_trans hts hi)
  intro hcard
  obtain ⟨S, hSsub, hSc⟩ : ∃ S : Finset ι, (S : Set ι) ⊆ {i : ι | t < f i} ∧ S.card = k + 1 := by
    by_cases hfin : {i : ι | t < f i}.Finite
    · have hle : k + 1 ≤ hfin.toFinset.card := by
        rw [hfin.encard_eq_coe_toFinset_card] at hcard
        exact_mod_cast ENat.natCast_lt_natCast.1 hcard
      obtain ⟨S, hSsub, hSc⟩ := Finset.exists_subset_card_eq hle
      exact ⟨S, fun _ hi => hfin.mem_toFinset.1 (hSsub hi), hSc⟩
    exact Set.Infinite.exists_subset_card_eq hfin (k + 1)
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have htm : t < S.inf' hSne f := (Finset.lt_inf'_iff hSne).2 fun i hi => hSsub hi
  obtain ⟨s, hts, hsm⟩ := exists_between htm
  exact lt_of_lt_of_le hts (le_iSup₂_of_le s
    ((by exact_mod_cast Nat.lt_succ_self k : (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞)).trans_le
      (by rw [← hSc, ← Set.encard_coe_eq_coe_finsetCard]
          exact encard_le_encard fun _ hi => lt_of_lt_of_le hsm (Finset.inf'_le f hi))) le_rfl)

/-- Equimeasurability of `ennrealDecreasingRearrangement`: for every `t : ℝ≥0∞`,
`{k : ℕ | t < f* k}` and `{i : ι | t < f i}` have equal `encard`. -/
theorem ennrealDecreasingRearrangement_encard_superlevel {ι : Type u} (f : ι → ℝ≥0∞)
    (t : ℝ≥0∞) :
    {k : ℕ | t < ennrealDecreasingRearrangement f k}.encard = {i : ι | t < f i}.encard := by
  set c : ℕ∞ := {i : ι | t < f i}.encard
  rw [show {k : ℕ | t < ennrealDecreasingRearrangement f k} = {k : ℕ | (k : ℕ∞) < c} by
    ext k; exact lt_ennrealDecreasingRearrangement_iff]
  cases c with
  | top =>
    rw [show {k : ℕ | (k : ℕ∞) < ⊤} = Set.univ by ext k; simp,
      Set.encard_univ, ENat.card_eq_top_of_infinite]
  | coe n =>
    rw [show {k : ℕ | (k : ℕ∞) < (n : ℕ∞)} = (Finset.range n : Set ℕ) by ext k; simp,
      Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

private lemma setLIntegral_finset_filter_card {ι : Type u} (S : Finset ι) (f : ι → ℝ≥0∞) :
    (∫⁻ t in Ioi (0 : ℝ), ((S.filter fun i => ENNReal.ofReal t < f i).card : ℝ≥0∞)) =
      ∑ i ∈ S, f i := by
  rw [show (fun t : ℝ => ((S.filter fun i => ENNReal.ofReal t < f i).card : ℝ≥0∞)) = fun t =>
        ∑ i ∈ S, ({t : ℝ | ENNReal.ofReal t < f i}).indicator (fun _ => (1 : ℝ≥0∞)) t by
      ext t; rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases h : ENNReal.ofReal t < f i <;> simp [Set.indicator, h],
    setLIntegral_finset_sum S fun _ _ =>
      measurable_const.indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
  exact Finset.sum_congr rfl fun i _ => setLIntegral_indicator_ofReal_lt (f i)

/-- The Choquet integral with respect to counting cardinality `S ↦ S.encard.toENNReal`
equals `∑' i, f i` for every index type `ι : Type u`. -/
theorem ennrealChoquetIntegral_encard {ι : Type u} (f : ι → ℝ≥0∞) :
    ennrealChoquetIntegral (fun S : Set ι => S.encard.toENNReal) f = ∑' i : ι, f i := by
  refine le_antisymm ?_ (by
    rw [tsum_eq_iSup_sum]; refine iSup_le fun S => ?_
    rw [← setLIntegral_finset_filter_card S f, ennrealChoquetIntegral_def]
    refine lintegral_mono fun t => ?_
    rw [← ENat.toENNReal_coe, ← Set.encard_coe_eq_coe_finsetCard]
    exact ENat.toENNReal_mono (encard_le_encard fun _ hi => (Finset.mem_filter.1 hi).2))
  rcases eq_or_ne (∑' i : ι, f i) ⊤ with htop | hfin_sum; · rw [htop]; exact le_top
  have hfin_lv : ∀ n : ℕ, {i : ι | ENNReal.ofReal (1 / ((n : ℝ) + 1)) < f i}.Finite := by
    intro n; by_contra hinf; set a : ℝ := 1 / ((n : ℝ) + 1); have ha : 0 < a := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt ((∑' i : ι, f i).toReal / a)
    obtain ⟨T, hTsub, hTc⟩ := Set.Infinite.exists_subset_card_eq hinf M
    have hM0 : (0 : ℝ) < (M : ℝ) :=
      lt_of_le_of_lt (div_nonneg ENNReal.toReal_nonneg ha.le) hM
    exact not_lt.2 ((by rw [Finset.sum_const, hTc, nsmul_eq_mul] :
        (M : ℝ≥0∞) * ENNReal.ofReal a = ∑ _ ∈ T, ENNReal.ofReal a).trans_le
        ((Finset.sum_le_sum fun _ hi => (hTsub hi).le).trans (sum_le_tsum T))) (by
      rw [← ENNReal.ofReal_toReal hfin_sum, ← ENNReal.ofReal_natCast M,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hM0 ha)).2 ((div_lt_iff₀ ha).1 hM))
  set F : ℕ → Finset ι := fun n => (hfin_lv n).toFinset
  have hF_mono : Monotone F := fun _ _ hmn _ hi => by
    rw [Set.Finite.mem_toFinset] at hi ⊢
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1))) hi
  have hpt : ∀ t ∈ Ioi (0 : ℝ), {i : ι | ENNReal.ofReal t < f i}.encard.toENNReal =
      ⨆ n : ℕ, (((F n).filter fun i => ENNReal.ofReal t < f i).card : ℝ≥0∞) := fun t ht =>
    le_antisymm (by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
      rw [show {i : ι | ENNReal.ofReal t < f i} =
          (((F n).filter fun i => ENNReal.ofReal t < f i) : Set ι) by
            ext i; simp only [Finset.mem_coe, Finset.mem_filter, mem_ofPred_eq, F,
              Set.Finite.mem_toFinset]
            exact ⟨fun hi => ⟨lt_trans ((ENNReal.ofReal_lt_ofReal_iff ht).2 hn) hi, hi⟩,
              fun hi => hi.2⟩, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      exact le_iSup (fun n : ℕ => (((F n).filter fun i => ENNReal.ofReal t < f i).card : ℝ≥0∞)) n)
    (iSup_le fun _ => by
      rw [← ENat.toENNReal_coe, ← Set.encard_coe_eq_coe_finsetCard]
      exact ENat.toENNReal_mono (encard_le_encard fun _ hi => (Finset.mem_filter.1 hi).2))
  rw [ennrealChoquetIntegral_def, setLIntegral_congr_fun measurableSet_Ioi hpt,
    lintegral_iSup (f := fun n (t : ℝ) =>
        (((F n).filter fun i => ENNReal.ofReal t < f i).card : ℝ≥0∞))
      (fun n => Antitone.measurable fun a b (hab : a ≤ b) => Nat.cast_le.2
        (Finset.card_le_card fun _ hi => by
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hab) hi.2⟩))
      (fun _ _ hmn _ => Nat.cast_le.2 (Finset.card_le_card
        (Finset.filter_subset_filter _ (hF_mono hmn))))]
  exact iSup_le fun n => by rw [setLIntegral_finset_filter_card (F n) f]; exact sum_le_tsum (F n)

/-- The discrete decreasing rearrangement preserves the total `tsum` over any `ι : Type u`. -/
theorem ennrealDecreasingRearrangement_tsum_eq {ι : Type u} (f : ι → ℝ≥0∞) :
    (∑' k : ℕ, ennrealDecreasingRearrangement f k) = ∑' i : ι, f i := by
  rw [← ennrealChoquetIntegral_encard, ← ennrealChoquetIntegral_encard,
    ennrealChoquetIntegral_def, ennrealChoquetIntegral_def]
  congr 1; ext t; rw [ennrealDecreasingRearrangement_encard_superlevel]

/-- For a finite index type `ι`, `f* k = 0` for all `k ≥ Fintype.card ι`. -/
theorem ennrealDecreasingRearrangement_eq_zero_of_card_le {ι : Type u} [Fintype ι]
    (f : ι → ℝ≥0∞) {k : ℕ} (hk : Fintype.card ι ≤ k) :
    ennrealDecreasingRearrangement f k = 0 := by
  rw [ennrealDecreasingRearrangement_def]
  refine le_antisymm (iSup₂_le fun _ ht => ?_) zero_le
  exact absurd ht (not_lt.2 ((encard_le_encard (subset_univ _)).trans
    (by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]; exact Nat.cast_le.2 hk)))

private lemma measurable_double_lt_v (a b : ℝ≥0∞) (u : ℝ) :
    Measurable fun v : ℝ =>
      if ENNReal.ofReal u < a ∧ ENNReal.ofReal v < b then (1 : ℝ≥0∞) else 0 := by
  by_cases hu : ENNReal.ofReal u < a
  · simp only [hu, true_and]
    exact measurable_const.ite (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
      measurable_const
  · simp [hu]

private lemma setLIntegral_double_lt_inner (a b : ℝ≥0∞) (u : ℝ) :
    (∫⁻ v in Ioi (0 : ℝ),
        if ENNReal.ofReal u < a ∧ ENNReal.ofReal v < b then (1 : ℝ≥0∞) else 0) =
      ({u : ℝ | ENNReal.ofReal u < a}).indicator (fun _ => (1 : ℝ≥0∞)) u * b := by
  by_cases hu : ENNReal.ofReal u < a
  · simp only [hu, true_and, Set.indicator_of_mem (show u ∈ {u | ENNReal.ofReal u < a} from hu),
      one_mul]
    conv_rhs => rw [← setLIntegral_indicator_ofReal_lt b]
    congr 1; ext v; by_cases hv : ENNReal.ofReal v < b <;> simp [Set.indicator, hv]
  · simp [hu, Set.indicator]

private lemma measurable_double_lt_outer (a b : ℝ≥0∞) :
    Measurable fun u : ℝ => ∫⁻ v in Ioi (0 : ℝ),
      if ENNReal.ofReal u < a ∧ ENNReal.ofReal v < b then (1 : ℝ≥0∞) else 0 := by
  simp_rw [setLIntegral_double_lt_inner]
  exact (measurable_const.indicator
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const)).mul_const b

/-- The discrete Hardy–Littlewood rearrangement inequality for arbitrary index types `ι : Type u`:
`∑' i, f i * g i ≤ ∑' k : ℕ, f* k * g* k`. -/
theorem ennreal_decreasingRearrangement_hardyLittlewood {ι : Type u} (f g : ι → ℝ≥0∞) :
    (∑' i : ι, f i * g i) ≤
      ∑' k : ℕ, ennrealDecreasingRearrangement f k * ennrealDecreasingRearrangement g k := by
  have hmul : ∀ a b : ℝ≥0∞, (∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
      if ENNReal.ofReal u < a ∧ ENNReal.ofReal v < b then (1 : ℝ≥0∞) else 0) = a * b :=
    fun a b => by simp_rw [setLIntegral_double_lt_inner]; rw [lintegral_mul_const _
      (measurable_const.indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const)),
      setLIntegral_indicator_ofReal_lt a]
  rw [tsum_eq_iSup_sum]; refine iSup_le fun S => ?_
  have hLHS : (∑ i ∈ S, f i * g i) = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
      ((S.filter fun i => ENNReal.ofReal u < f i ∧ ENNReal.ofReal v < g i).card : ℝ≥0∞) := by
    rw [Finset.sum_congr rfl fun i _ => (hmul (f i) (g i)).symm,
      ← setLIntegral_finset_sum S fun i _ => measurable_double_lt_outer (f i) (g i)]
    congr 1; ext u
    rw [← setLIntegral_finset_sum S fun i _ => measurable_double_lt_v (f i) (g i) u]
    congr 1; ext v; rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases h : ENNReal.ofReal u < f i ∧ ENNReal.ofReal v < g i <;> simp [h]
  have hpt : ∀ u v : ℝ,
      ((S.filter fun i => ENNReal.ofReal u < f i ∧ ENNReal.ofReal v < g i).card : ℝ≥0∞) ≤
        ∑' k : ℕ, if ENNReal.ofReal u < ennrealDecreasingRearrangement f k ∧
            ENNReal.ofReal v < ennrealDecreasingRearrangement g k
          then (1 : ℝ≥0∞) else 0 := by
    intro u v
    set A : Set ℕ := {k : ℕ | ENNReal.ofReal u < ennrealDecreasingRearrangement f k}
    set B : Set ℕ := {k : ℕ | ENNReal.ofReal v < ennrealDecreasingRearrangement g k}
    have hcomp : A ⊆ B ∨ B ⊆ A := by
      by_contra hnot; simp only [not_or, Set.not_subset] at hnot
      rcases hnot with ⟨⟨k₁, hk₁A, hk₁B⟩, ⟨k₂, hk₂B, hk₂A⟩⟩
      rcases le_total k₁ k₂ with hle | hle
      · exact hk₁B (lt_of_lt_of_le hk₂B (ennrealDecreasingRearrangement_antitone g hle))
      · exact hk₂A (lt_of_lt_of_le hk₁A (ennrealDecreasingRearrangement_antitone f hle))
    have hcard_le :
        ((S.filter fun i => ENNReal.ofReal u < f i ∧ ENNReal.ofReal v < g i).card : ℕ∞) ≤
          (A ∩ B).encard := by
      have hsub : ∀ {h : ι → ℝ≥0∞} {w : ℝ} {C : Set ℕ}
          (_ : C = {k : ℕ | ENNReal.ofReal w < ennrealDecreasingRearrangement h k})
          (_ : ∀ i ∈ S.filter fun i => ENNReal.ofReal u < f i ∧ ENNReal.ofReal v < g i,
            ENNReal.ofReal w < h i),
          ((S.filter fun i => ENNReal.ofReal u < f i ∧ ENNReal.ofReal v < g i).card : ℕ∞) ≤
            C.encard := fun {h w C} hC hi => by
        rw [hC, ennrealDecreasingRearrangement_encard_superlevel,
          ← Set.encard_coe_eq_coe_finsetCard]
        exact encard_le_encard fun i his => hi i his
      rcases hcomp with hs | hs
      · rw [inter_eq_left.2 hs]; exact hsub rfl fun _ hi => (Finset.mem_filter.1 hi).2.1
      · rw [inter_eq_right.2 hs]; exact hsub rfl fun _ hi => (Finset.mem_filter.1 hi).2.2
    rw [← ENat.toENNReal_coe, show (fun k : ℕ =>
          if ENNReal.ofReal u < ennrealDecreasingRearrangement f k ∧
              ENNReal.ofReal v < ennrealDecreasingRearrangement g k
          then (1 : ℝ≥0∞) else 0) = (A ∩ B).indicator (fun _ => (1 : ℝ≥0∞)) by
        ext k; by_cases hk : ENNReal.ofReal u < ennrealDecreasingRearrangement f k ∧
          ENNReal.ofReal v < ennrealDecreasingRearrangement g k <;> simp [Set.indicator, A, B, hk],
      tsum_indicator_one_eq_encard]
    exact ENat.toENNReal_mono hcard_le
  calc (∑ i ∈ S, f i * g i)
      ≤ ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), ∑' k : ℕ,
          if ENNReal.ofReal u < ennrealDecreasingRearrangement f k ∧
              ENNReal.ofReal v < ennrealDecreasingRearrangement g k
          then (1 : ℝ≥0∞) else 0 := by
        rw [hLHS]; exact lintegral_mono fun u => lintegral_mono fun v => hpt u v
    _ = ∑' k : ℕ, ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
          if ENNReal.ofReal u < ennrealDecreasingRearrangement f k ∧
              ENNReal.ofReal v < ennrealDecreasingRearrangement g k
          then (1 : ℝ≥0∞) else 0 := by
        simp_rw [lintegral_tsum fun k => (measurable_double_lt_v _ _ _).aemeasurable]
        exact lintegral_tsum fun k => (measurable_double_lt_outer _ _).aemeasurable
    _ = ∑' k : ℕ, ennrealDecreasingRearrangement f k * ennrealDecreasingRearrangement g k := by
        congr 1; ext k; exact hmul _ _

/-- Finite `Fin n` specialization of the discrete Hardy–Littlewood rearrangement inequality. -/
theorem ennreal_decreasingRearrangement_hardyLittlewood_fin {n : ℕ} (f g : Fin n → ℝ≥0∞) :
    (∑ i : Fin n, f i * g i) ≤
      ∑ k ∈ Finset.range n,
        ennrealDecreasingRearrangement f k * ennrealDecreasingRearrangement g k := by
  have h := ennreal_decreasingRearrangement_hardyLittlewood f g
  rwa [tsum_fintype, tsum_eq_sum (s := Finset.range n) fun k hk => by
    rw [ennrealDecreasingRearrangement_eq_zero_of_card_le f
      (by simpa [Fintype.card_fin] using not_lt.1 (Finset.mem_range.not.1 hk)), zero_mul]] at h

/-- `Finset` specialization of the discrete Hardy–Littlewood rearrangement inequality. -/
theorem ennreal_decreasingRearrangement_hardyLittlewood_finset {ι : Type u}
    (S : Finset ι) (f g : ι → ℝ≥0∞) :
    (∑ i ∈ S, f i * g i) ≤
      ∑ k ∈ Finset.range S.card,
        ennrealDecreasingRearrangement (fun i : S => f i) k *
          ennrealDecreasingRearrangement (fun i : S => g i) k := by
  have h := ennreal_decreasingRearrangement_hardyLittlewood (fun i : S => f i) (fun i : S => g i)
  rwa [tsum_fintype, Finset.univ_eq_attach, Finset.sum_attach S (fun i => f i * g i),
    tsum_eq_sum (s := Finset.range S.card) fun k hk => by
      rw [ennrealDecreasingRearrangement_eq_zero_of_card_le (fun i : S => f i)
        (by simpa [Fintype.card_coe] using not_lt.1 (Finset.mem_range.not.1 hk)), zero_mul]] at h

/-! ### Part 5: Concrete Non-Vacuity & Sharpness Witnesses -/

private lemma boolSymCap_isMonotone {a b : ℝ≥0∞} :
    IsMonotoneCapacity fun S : Set Bool =>
      (⨆ (_ : false ∈ S ∧ true ∈ S), a) ⊔ (⨆ (_ : false ∈ S ∨ true ∈ S), b) := by
  refine ⟨by simp, fun A B hAB => sup_le_sup (iSup_le fun ⟨hf, ht⟩ =>
    le_iSup_of_le ⟨hAB hf, hAB ht⟩ le_rfl) (iSup_le fun h =>
    le_iSup_of_le (h.imp (fun hf => hAB hf) (fun ht => hAB ht)) le_rfl)⟩

private lemma boolSymCap_eval {ν : Set Bool → ℝ≥0∞} {a b : ℝ≥0∞} (hab : b ≤ a)
    (hν : ∀ S, ν S = (⨆ (_ : false ∈ S ∧ true ∈ S), a) ⊔ (⨆ (_ : false ∈ S ∨ true ∈ S), b)) :
    let f : Bool → ℝ≥0∞ := ({false} : Set Bool).indicator (fun _ => 1)
    let g : Bool → ℝ≥0∞ := ({true} : Set Bool).indicator (fun _ => 1)
    ennrealChoquetIntegral ν f = b ∧ ennrealChoquetIntegral ν g = b ∧
      ennrealChoquetIntegral ν (fun x => f x + g x) = a := by
  intro f g
  have h0 : ν ∅ = 0 := by simp [hν]
  have hf : ν {false} = b := by simp [hν]
  have hg : ν {true} = b := by simp [hν]
  have hu : ν Set.univ = a := by simp [hν, hab]
  refine ⟨by rw [ennrealChoquetIntegral_indicator_const h0, one_mul, hf],
    by rw [ennrealChoquetIntegral_indicator_const h0, one_mul, hg], ?_⟩
  rw [show (fun x => f x + g x) = fun _ => (1 : ℝ≥0∞) by ext x; cases x <;> simp [f, g],
    ennrealChoquetIntegral_const h0, one_mul, hu]

/-- Concrete submodular non-additive capacity on `Bool`: `ν ∅ = 0`, `ν {b} = 2`, `ν univ = 3`. -/
noncomputable def boolSubmodularCap (S : Set Bool) : ℝ≥0∞ :=
  (⨆ (_ : false ∈ S ∧ true ∈ S), (3 : ℝ≥0∞)) ⊔ (⨆ (_ : false ∈ S ∨ true ∈ S), (2 : ℝ≥0∞))

/-- Unfolding equation for `boolSubmodularCap`. -/
theorem boolSubmodularCap_def (S : Set Bool) : boolSubmodularCap S =
    (⨆ (_ : false ∈ S ∧ true ∈ S), (3 : ℝ≥0∞)) ⊔ (⨆ (_ : false ∈ S ∨ true ∈ S), (2 : ℝ≥0∞)) := by
  rfl

/-- `boolSubmodularCap` is a normalized monotone capacity. -/
theorem boolSubmodularCap_isMonotoneCapacity : IsMonotoneCapacity boolSubmodularCap :=
  boolSymCap_isMonotone

/-- `boolSubmodularCap` is submodular. -/
theorem boolSubmodularCap_isSubmodularCapacity : IsSubmodularCapacity boolSubmodularCap := by
  intro A B
  rw [boolSubmodularCap_def, boolSubmodularCap_def, boolSubmodularCap_def, boolSubmodularCap_def]
  by_cases hAf : false ∈ A <;> by_cases hAt : true ∈ A <;>
    by_cases hBf : false ∈ B <;> by_cases hBt : true ∈ B <;>
    simp [hAf, hAt, hBf, hBt] <;> norm_num

/-- Strict subadditivity witness for `boolSubmodularCap`: `3 < 4`. -/
theorem boolSubmodularCap_strict_subadditive :
    let f : Bool → ℝ≥0∞ := ({false} : Set Bool).indicator (fun _ => 1)
    let g : Bool → ℝ≥0∞ := ({true} : Set Bool).indicator (fun _ => 1)
    ennrealChoquetIntegral boolSubmodularCap (fun b => f b + g b) = 3 ∧
      ennrealChoquetIntegral boolSubmodularCap f +
        ennrealChoquetIntegral boolSubmodularCap g = 4 ∧
      ennrealChoquetIntegral boolSubmodularCap (fun b => f b + g b) <
        ennrealChoquetIntegral boolSubmodularCap f +
          ennrealChoquetIntegral boolSubmodularCap g := by
  rcases boolSymCap_eval (by norm_num) boolSubmodularCap_def with ⟨hf, hg, hfg⟩
  exact ⟨hfg, by rw [hf, hg]; norm_num, by rw [hfg, hf, hg]; norm_num⟩

/-- Comonotonic additivity witness for `boolSubmodularCap`. -/
theorem boolSubmodularCap_comonotonic_additive :
    let f : Bool → ℝ≥0∞ := ({false} : Set Bool).indicator (fun _ => 1)
    let g : Bool → ℝ≥0∞ := ({false} : Set Bool).indicator (fun _ => 2)
    IsComonotonic f g ∧
      ennrealChoquetIntegral boolSubmodularCap (fun b => f b + g b) =
        ennrealChoquetIntegral boolSubmodularCap f +
          ennrealChoquetIntegral boolSubmodularCap g := by
  intro f g
  have hcom : IsComonotonic f g := fun x y => by cases x <;> cases y <;> simp [f, g]
  exact ⟨hcom, ennrealChoquetIntegral_add_of_comonotonic
    boolSubmodularCap_isMonotoneCapacity.mono hcom⟩

/-- Concrete monotone non-submodular capacity on `Bool`: `ν ∅ = 0`, `ν {b} = 1`, `ν univ = 3`. -/
noncomputable def boolNonSubmodularCap (S : Set Bool) : ℝ≥0∞ :=
  (⨆ (_ : false ∈ S ∧ true ∈ S), (3 : ℝ≥0∞)) ⊔ (⨆ (_ : false ∈ S ∨ true ∈ S), (1 : ℝ≥0∞))

/-- Unfolding equation for `boolNonSubmodularCap`. -/
theorem boolNonSubmodularCap_def (S : Set Bool) : boolNonSubmodularCap S =
    (⨆ (_ : false ∈ S ∧ true ∈ S), (3 : ℝ≥0∞)) ⊔ (⨆ (_ : false ∈ S ∨ true ∈ S), (1 : ℝ≥0∞)) := by
  rfl

/-- `boolNonSubmodularCap` is a normalized monotone capacity. -/
theorem boolNonSubmodularCap_isMonotoneCapacity : IsMonotoneCapacity boolNonSubmodularCap :=
  boolSymCap_isMonotone

/-- `boolNonSubmodularCap` fails submodularity. -/
theorem boolNonSubmodularCap_not_isSubmodularCapacity :
    ¬ IsSubmodularCapacity boolNonSubmodularCap := fun hsub => by
  have h := hsub {false} {true}; simp [boolNonSubmodularCap_def] at h; norm_num at h

/-- Explicit failure of subadditivity of `ennrealChoquetIntegral` for `boolNonSubmodularCap`. -/
theorem boolNonSubmodularCap_not_subadditive :
    let f : Bool → ℝ≥0∞ := ({false} : Set Bool).indicator (fun _ => 1)
    let g : Bool → ℝ≥0∞ := ({true} : Set Bool).indicator (fun _ => 1)
    ennrealChoquetIntegral boolNonSubmodularCap f +
        ennrealChoquetIntegral boolNonSubmodularCap g <
      ennrealChoquetIntegral boolNonSubmodularCap (fun b => f b + g b) := by
  rcases boolSymCap_eval (by norm_num) boolNonSubmodularCap_def with ⟨hf, hg, hfg⟩
  dsimp only; rw [hf, hg, hfg]; norm_num

/-- The `{0, 1}`-valued infinite-set capacity on `ℕ`, witnessing sharpness of `c ≠ ⊤` in
`ennrealChoquetIntegral_const_mul`. -/
noncomputable def natInfiniteCap (S : Set ℕ) : ℝ≥0∞ := ⨆ (_ : S.Infinite), (1 : ℝ≥0∞)

/-- Unfolding equation for `natInfiniteCap`. -/
theorem natInfiniteCap_def (S : Set ℕ) :
    natInfiniteCap S = ⨆ (_ : S.Infinite), (1 : ℝ≥0∞) := by rfl

/-- `natInfiniteCap` is a normalized monotone capacity. -/
theorem natInfiniteCap_isMonotoneCapacity : IsMonotoneCapacity natInfiniteCap := by
  refine ⟨by simp [natInfiniteCap_def], fun A B hAB => ?_⟩
  rw [natInfiniteCap_def, natInfiniteCap_def]
  exact iSup_le fun hA => le_iSup_of_le (hA.mono hAB) le_rfl

/-- Sharpness witness for `c ≠ ⊤` in `ennrealChoquetIntegral_const_mul`:
`∫^C (⊤ * f) = ⊤ ≠ 0 = ⊤ * ∫^C f` for `f n = ENNReal.ofReal (1 / (n + 1))`. -/
theorem natInfiniteCap_top_mul_ne :
    let f : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1))
    ennrealChoquetIntegral natInfiniteCap (fun n => ⊤ * f n) = ⊤ ∧
      ⊤ * ennrealChoquetIntegral natInfiniteCap f = 0 ∧
      ennrealChoquetIntegral natInfiniteCap (fun n => ⊤ * f n) ≠
        ⊤ * ennrealChoquetIntegral natInfiniteCap f := by
  intro f
  have htop : ennrealChoquetIntegral natInfiniteCap (fun n => ⊤ * f n) = ⊤ := by
    have hc1 : ∀ t ∈ Ioi (0 : ℝ), natInfiniteCap {n : ℕ | ENNReal.ofReal t < ⊤ * f n} = 1 :=
      fun t _ => by
        rw [show {n : ℕ | ENNReal.ofReal t < ⊤ * f n} = Set.univ by
              ext n; have hp : f n ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.2 (by positivity))
              simp [ENNReal.top_mul hp], natInfiniteCap_def]
        exact ciSup_pos Set.infinite_univ
    rw [ennrealChoquetIntegral_def, setLIntegral_congr_fun measurableSet_Ioi hc1,
      setLIntegral_const, one_mul, Real.volume_Ioi]
  have hzero : ennrealChoquetIntegral natInfiniteCap f = 0 := by
    have hc0 : ∀ t ∈ Ioi (0 : ℝ), natInfiniteCap {n : ℕ | ENNReal.ofReal t < f n} = 0 :=
      fun t ht => by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht
        have hfin : {n : ℕ | ENNReal.ofReal t < f n}.Finite :=
          (Set.finite_lt_nat N).subset fun n hn => by
            by_contra hge
            exact not_lt.2 (ENNReal.ofReal_le_ofReal ((one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right (le_of_not_gt hge) 1)).trans hN.le)) hn
        rw [natInfiniteCap_def]; simp [hfin.not_infinite]
    rw [ennrealChoquetIntegral_def, setLIntegral_congr_fun measurableSet_Ioi hc0, lintegral_zero]
  exact ⟨htop, by rw [hzero, mul_zero], by rw [htop, hzero, mul_zero]; exact ENNReal.top_ne_zero⟩

/-- First concrete `Fin 3` test vector `(1, 2, 3)` for the Hardy–Littlewood witness. -/
def hardyLittlewoodFin3F (i : Fin 3) : ℝ≥0∞ := ((i.1 + 1 : ℕ) : ℝ≥0∞)

/-- Second concrete `Fin 3` test vector `(3, 1, 2)` for the Hardy–Littlewood witness. -/
def hardyLittlewoodFin3G : Fin 3 → ℝ≥0∞
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2

private lemma hardyLittlewoodFin3F_rearr :
    ennrealDecreasingRearrangement hardyLittlewoodFin3F 0 = 3 ∧
      ennrealDecreasingRearrangement hardyLittlewoodFin3F 1 = 2 ∧
      ennrealDecreasingRearrangement hardyLittlewoodFin3F 2 = 1 := by
  classical
  have hcard : ∀ t : ℝ≥0∞, {i : Fin 3 | t < hardyLittlewoodFin3F i}.encard =
      (((if t < 1 then 1 else 0) + (if t < 2 then 1 else 0) +
          (if t < 3 then 1 else 0) : ℕ) : ℕ∞) := fun t => by
    rw [Set.encard_eq_coe_toFinset_card]; congr 1
    rw [Set.toFinset_ofPred, Finset.card_filter, Fin.sum_univ_three]; simp [hardyLittlewoodFin3F]
  have hval : ∀ (k : ℕ) (v : ℝ≥0∞),
      (∀ t : ℝ≥0∞, (k : ℕ∞) < {i : Fin 3 | t < hardyLittlewoodFin3F i}.encard ↔ t < v) →
      ennrealDecreasingRearrangement hardyLittlewoodFin3F k = v := fun k v hiff =>
    le_antisymm (by rw [ennrealDecreasingRearrangement_def]
                    exact iSup₂_le fun t ht => le_of_lt ((hiff t).1 ht))
      (le_of_forall_lt fun t ht => lt_ennrealDecreasingRearrangement_iff.2 ((hiff t).2 ht))
  have h12 : (1 : ℝ≥0∞) < 2 := by norm_num
  have h23 : (2 : ℝ≥0∞) < 3 := by norm_num
  refine ⟨hval 0 3 fun t => ?_, hval 1 2 fun t => ?_, hval 2 1 fun t => ?_⟩
  all_goals rw [hcard t, ENat.natCast_lt_natCast]
  all_goals by_cases h1 : t < 1 <;> by_cases h2 : t < 2 <;> by_cases h3 : t < 3
  all_goals simp only [h1, h2, h3, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, iff_true, iff_false,
    Nat.lt_irrefl, not_lt_zero]
  all_goals first | exact absurd (lt_trans h1 h12) h2 | exact absurd (lt_trans h2 h23) h3

/-- Concrete strict Hardy–Littlewood rearrangement inequality witness on `Fin 3`:
for `f = (1, 2, 3)` and `g = (3, 1, 2)`, `∑ f i * g i = 11 < 14 = ∑' k, f* k * g* k`. -/
theorem hardyLittlewoodFin3_strict_ineq :
    (∑ i : Fin 3, hardyLittlewoodFin3F i * hardyLittlewoodFin3G i) = 11 ∧
      (∑' k : ℕ, ennrealDecreasingRearrangement hardyLittlewoodFin3F k *
          ennrealDecreasingRearrangement hardyLittlewoodFin3G k) = 14 ∧
      (∑ i : Fin 3, hardyLittlewoodFin3F i * hardyLittlewoodFin3G i) <
        ∑' k : ℕ, ennrealDecreasingRearrangement hardyLittlewoodFin3F k *
          ennrealDecreasingRearrangement hardyLittlewoodFin3G k := by
  let σ : Fin 3 ≃ Fin 3 :=
    { toFun := fun | ⟨0, _⟩ => ⟨2, by omega⟩ | ⟨1, _⟩ => ⟨0, by omega⟩ | ⟨2, _⟩ => ⟨1, by omega⟩
      invFun := fun | ⟨0, _⟩ => ⟨1, by omega⟩ | ⟨1, _⟩ => ⟨2, by omega⟩ | ⟨2, _⟩ => ⟨0, by omega⟩
      left_inv := fun ⟨i, _⟩ => by interval_cases i <;> rfl
      right_inv := fun ⟨i, _⟩ => by interval_cases i <;> rfl }
  have hG : ∀ k, ennrealDecreasingRearrangement hardyLittlewoodFin3G k =
      ennrealDecreasingRearrangement hardyLittlewoodFin3F k := fun k => by
    rw [show hardyLittlewoodFin3G = hardyLittlewoodFin3F ∘ σ by
      ext ⟨i, _⟩; interval_cases i <;> simp [hardyLittlewoodFin3F, hardyLittlewoodFin3G, σ]]
    exact ennrealDecreasingRearrangement_comp_equiv σ hardyLittlewoodFin3F k
  have hLHS : (∑ i : Fin 3, hardyLittlewoodFin3F i * hardyLittlewoodFin3G i) = 11 := by
    rw [Fin.sum_univ_three]; simp [hardyLittlewoodFin3F, hardyLittlewoodFin3G]; norm_num
  have hRHS : (∑' k : ℕ, ennrealDecreasingRearrangement hardyLittlewoodFin3F k *
        ennrealDecreasingRearrangement hardyLittlewoodFin3G k) = 14 := by
    rw [tsum_eq_sum (s := Finset.range 3) fun k hk => by
      rw [ennrealDecreasingRearrangement_eq_zero_of_card_le hardyLittlewoodFin3F
        (by simpa [Fintype.card_fin] using not_lt.1 (Finset.mem_range.not.1 hk)), zero_mul],
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp_rw [hG]; rcases hardyLittlewoodFin3F_rearr with ⟨h0, h1, h2⟩; rw [h0, h1, h2]; norm_num
  exact ⟨hLHS, hRHS, by rw [hLHS, hRHS]; norm_num⟩

end Data.ChordalCountableChoquet
