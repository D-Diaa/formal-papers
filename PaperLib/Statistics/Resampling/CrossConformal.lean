/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Resampling.ConformalPrediction

/-!
# Leave-One-Out Cross-Conformal Prediction and the $1 - 2\alpha$ Theorem

This module develops distribution-free finite-sample coverage theory for leave-one-out
cross-conformal prediction (Jackknife+ type $1 - 2\alpha$ coverage) via the pairwise leave-two-out
tournament inequality under exchangeability. All definitions and theorems are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ProbabilityTheory.looCrossConformalPValue`: leave-one-out cross-conformal $p$-value comparing
  the leave-one-out score of a candidate response against leave-one-out training residuals.
* `ProbabilityTheory.looCrossConformalRegion`: leave-one-out cross-conformal prediction region at
  level $\alpha$.
* `ProbabilityTheory.sampleMeanPredictor`: permutation-symmetric response sample-mean predictor on
  `Fin k → ℝ × ℝ`.

## Main results

* `ProbabilityTheory.one_div_le_looCrossConformalPValue`,
  `ProbabilityTheory.looCrossConformalPValue_pos`,
  `ProbabilityTheory.looCrossConformalPValue_le_one`: unit-interval and $(m + 2)^{-1}$ bounds for
  the leave-one-out $p$-value.
* `ProbabilityTheory.looCrossConformalRegion_of_nonpos`,
  `ProbabilityTheory.looCrossConformalRegion_of_one_le`,
  `ProbabilityTheory.looCrossConformalRegion_anti`: boundary cases and antitonicity of the
  leave-one-out prediction region.
* `ProbabilityTheory.measureReal_mem_looCrossConformalRegion_ge_sub_div_natFloor`,
  `ProbabilityTheory.measureReal_mem_looCrossConformalRegion_ge`: finite-sample
  $1 - \lfloor 2\alpha(m + 2)\rfloor / (m + 2)$ and $1 - 2\alpha$ marginal coverage bounds under any
  $\mathfrak{S}_{m+2}$-invariant probability measure.
* `ProbabilityTheory.measureReal_mem_looCrossConformalRegion_ge_of_exchangeableFamily`,
  `ProbabilityTheory.measureReal_mem_looCrossConformalRegion_ge_of_exchangeable`: exchangeable
  random family and prefix-law coverage corollaries.
* `ProbabilityTheory.isPermSymmetric_sampleMeanPredictor`,
  `ProbabilityTheory.conformalUniformSampleMean_coverage`: continuous non-vacuity witness on
  product uniform data establishing both full conformal $1 - \alpha$ and LOO cross-conformal
  $1 - 2\alpha$ coverage.

## References

* R. F. Barber, E. J. Candès, A. Ramdas, and R. J. Tibshirani (2021), *Predictive inference with
  the jackknife+*, Ann. Statist. **49**, no. 1, 486–507, doi:10.1214/20-aos1965.
* V. Vovk (2012), *Cross-conformal predictors*, Ann. Math. Artif. Intell. **74** (2015), 9–28,
  arXiv:1208.0806.
* V. Vovk, A. Gammerman, and G. Shafer (2022), *Algorithmic Learning in a Random World*, 2nd ed.,
  Springer, doi:10.1007/978-3-031-06649-8.

## Tags

conformal prediction, cross-conformal prediction, jackknife+, exchangeability, coverage bounds
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Leave-one-out cross-conformal definitions and basic properties -/

section LooCrossConformal
variable {X Y U : Type*} {m : ℕ}
variable (s : Y → U → ℝ) (A_loo : (Fin m → X × Y) → (X → U))
  (D : Fin (m + 1) → X × Y) (x_new : X)

/-- Leave-one-out cross-conformal $p$-value on a training sample `D : Fin (m + 1) → X × Y` using
an `m`-sample training rule `A_loo : (Fin m → X × Y) → (X → U)`. -/
@[expose] noncomputable def looCrossConformalPValue (y : Y) : ℝ := by
  classical
  exact ((1 : ℝ) + ((Finset.univ.filter fun i : Fin (m + 1) ↦
    s y (A_loo (i.removeNth D) x_new) ≤
      s (D i).2 (A_loo (i.removeNth D) (D i).1)).card : ℝ)) / ((m + 2 : ℕ) : ℝ)

/-- Definitional equation for `looCrossConformalPValue`. -/
theorem looCrossConformalPValue_def (y : Y) :
    looCrossConformalPValue s A_loo D x_new y = (by classical
      exact ((1 : ℝ) + ((Finset.univ.filter fun i : Fin (m + 1) ↦
        s y (A_loo (i.removeNth D) x_new) ≤
          s (D i).2 (A_loo (i.removeNth D) (D i).1)).card : ℝ)) / ((m + 2 : ℕ) : ℝ)) := rfl

/-- Lower bound `(m + 2)⁻¹ ≤ looCrossConformalPValue`. -/
theorem one_div_le_looCrossConformalPValue (y : Y) :
    1 / ((m + 2 : ℕ) : ℝ) ≤ looCrossConformalPValue s A_loo D x_new y := by
  classical rw [looCrossConformalPValue_def]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity)

/-- `looCrossConformalPValue` is strictly positive. -/
theorem looCrossConformalPValue_pos (y : Y) : 0 < looCrossConformalPValue s A_loo D x_new y :=
  lt_of_lt_of_le (by positivity) (one_div_le_looCrossConformalPValue s A_loo D x_new y)

/-- Upper bound `looCrossConformalPValue ≤ 1`. -/
theorem looCrossConformalPValue_le_one (y : Y) : looCrossConformalPValue s A_loo D x_new y ≤ 1 := by
  classical rw [looCrossConformalPValue_def, div_le_one (by positivity)]
  have hle : (Finset.univ.filter fun i : Fin (m + 1) ↦ s y (A_loo (i.removeNth D) x_new) ≤
      s (D i).2 (A_loo (i.removeNth D) (D i).1)).card ≤ m + 1 := by
    simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin (m + 1))) _
  exact (add_le_add_right (Nat.cast_le.2 hle) 1).trans_eq (by push_cast; ring)

/-- The leave-one-out cross-conformal prediction region
$\{y \in Y : \alpha < p_{\mathrm{loo}}(s, \mathcal{A}_{\mathrm{loo}}; D, x, y)\}$. -/
@[expose] def looCrossConformalRegion (α : ℝ) : Set Y :=
  {y : Y | α < looCrossConformalPValue s A_loo D x_new y}

/-- Definitional equation for `looCrossConformalRegion`. -/
theorem looCrossConformalRegion_def (α : ℝ) :
    looCrossConformalRegion s A_loo D x_new α =
      {y : Y | α < looCrossConformalPValue s A_loo D x_new y} := rfl

/-- Membership characterization for `looCrossConformalRegion`. -/
@[simp, grind =] theorem mem_looCrossConformalRegion_iff (α : ℝ) (y : Y) :
    y ∈ looCrossConformalRegion s A_loo D x_new α ↔
      α < looCrossConformalPValue s A_loo D x_new y := Iff.rfl

/-- For `α ≤ 0`, `looCrossConformalRegion` is all of `Set.univ`. -/
theorem looCrossConformalRegion_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    looCrossConformalRegion s A_loo D x_new α = Set.univ := by
  ext y; simp [lt_of_le_of_lt hα (looCrossConformalPValue_pos s A_loo D x_new y)]

/-- For `1 ≤ α`, `looCrossConformalRegion` is empty. -/
theorem looCrossConformalRegion_of_one_le {α : ℝ} (hα : 1 ≤ α) :
    looCrossConformalRegion s A_loo D x_new α = ∅ := by
  ext y; simp [not_lt_of_ge ((looCrossConformalPValue_le_one s A_loo D x_new y).trans hα)]

/-- Leave-one-out cross-conformal prediction regions are antitone in `α`. -/
theorem looCrossConformalRegion_anti : Antitone (looCrossConformalRegion s A_loo D x_new) :=
  fun _ _ h _ hy ↦ lt_of_le_of_lt h hy
end LooCrossConformal

/-! ### Private permutation-averaging and leave-two-out tournament engines -/

section LooPrivateHelpers
private lemma measurable_card_filter_fin {α : Type*} [MeasurableSpace α] {k : ℕ}
    {P : α → Fin k → Prop} (hP : ∀ i, MeasurableSet {a : α | P a i}) :
    Measurable fun a : α ↦
      (by classical exact (Finset.univ.filter fun i : Fin k ↦ P a i).card) := by
  classical
  rw [show (fun a : α ↦ (Finset.univ.filter fun i : Fin k ↦ P a i).card) =
      fun a ↦ ∑ i : Fin k, if P a i then 1 else 0 by ext a; simp [Finset.sum_boole]]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite (hP i) measurable_const measurable_const

private lemma perm_swap_integral_eq {α : Type*} {k : ℕ} [MeasurableSpace α]
    {P : Measure (Fin (k + 1) → α)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (k + 1)))) P)
    {E : Set (Fin (k + 1) → α)} (hE : MeasurableSet E) :
    ((k + 1 : ℕ) : ℝ) * P.real E =
      ∫ z, ((by classical exact (Finset.univ.filter fun i : Fin (k + 1) ↦
        z ∘ Equiv.swap i (Fin.last k) ∈ E).card : ℕ) : ℝ) ∂P := by
  classical
  let Φ : Fin (k + 1) → (Fin (k + 1) → α) → (Fin (k + 1) → α) :=
    fun i z ↦ DomMulAct.mk (Equiv.swap i (Fin.last k)) • z
  have hΦm : ∀ i, Measurable (Φ i) := fun _ ↦ measurable_const_smul _
  have hΦr : ∀ i, P.real (Φ i ⁻¹' E) = P.real E := fun i ↦
    hP.measureReal_preimage_smul (DomMulAct.mk (Equiv.swap i (Fin.last k))) E
  calc ((k + 1 : ℕ) : ℝ) * P.real E = ∑ i : Fin (k + 1), P.real (Φ i ⁻¹' E) := by simp [hΦr]
    _ = ∑ i : Fin (k + 1), ∫ z, (Φ i ⁻¹' E).indicator (1 : (Fin (k + 1) → α) → ℝ) z ∂P :=
        Finset.sum_congr rfl fun i _ ↦ (integral_indicator_one (hE.preimage (hΦm i))).symm
    _ = ∫ z, (∑ i : Fin (k + 1), (Φ i ⁻¹' E).indicator (1 : (Fin (k + 1) → α) → ℝ) z) ∂P :=
        (integral_finsetSum Finset.univ fun i _ ↦
          (integrable_const (1 : ℝ)).indicator (hE.preimage (hΦm i))).symm
    _ = _ := by congr 1; ext z; simp [Φ, Set.indicator_apply, Finset.sum_boole]; rfl

private lemma measureReal_le_of_perm_bound {α : Type*} {k : ℕ} [MeasurableSpace α]
    {P : Measure (Fin (k + 1) → α)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (k + 1)))) P)
    {E : Set (Fin (k + 1) → α)} (hE : MeasurableSet E) {K : ℝ}
    (hpt : ∀ z : Fin (k + 1) → α, ((by classical exact (Finset.univ.filter fun i : Fin (k + 1) ↦
        z ∘ Equiv.swap i (Fin.last k) ∈ E).card : ℕ) : ℝ) ≤ K) :
    P.real E ≤ K / ((k + 1 : ℕ) : ℝ) := by
  classical
  have hm : Measurable fun z : Fin (k + 1) → α ↦
      ((Finset.univ.filter fun i : Fin (k + 1) ↦ z ∘ Equiv.swap i (Fin.last k) ∈ E).card : ℝ) :=
    (measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp (measurable_card_filter_fin fun i ↦
      hE.preimage (measurable_const_smul (DomMulAct.mk (Equiv.swap i (Fin.last k)))))
  have hint : Integrable (fun z : Fin (k + 1) → α ↦ ((Finset.univ.filter fun i : Fin (k + 1) ↦
      z ∘ Equiv.swap i (Fin.last k) ∈ E).card : ℝ)) P :=
    Integrable.of_bound hm.aestronglyMeasurable ((k + 1 : ℕ) : ℝ) (Filter.Eventually.of_forall
      fun z ↦ by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (by
        simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin (k + 1))) _
        : _ ≤ k + 1))
  have hle := integral_mono hint (integrable_const K) hpt
  rw [← perm_swap_integral_eq hP hE, integral_const, probReal_univ, one_smul] at hle
  rw [le_div_iff₀ (by positivity), mul_comm]; exact hle

private lemma isProbabilityMeasure_prefixLaw_of_ae {Ω α : Type*} {k : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → α} :
    IsProbabilityMeasure (TauCeti.Probability.prefixLaw μ Z k) := by
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
  infer_instance

private lemma measureReal_prefixLaw_setOf {Ω α : Type*} {k : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} {Z : ℕ → Ω → α}
    (hZ : ∀ j : Fin k, AEMeasurable (Z j.val) μ) {P : (Fin k → α) → Prop}
    (hP : MeasurableSet {z : Fin k → α | P z}) :
    (TauCeti.Probability.prefixLaw μ Z k).real {z | P z} =
      μ.real {ω | P (fun j : Fin k ↦ Z j.val ω)} := by
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
  exact map_measureReal_apply_of_aemeasurable (AEMeasurable.of_eval hZ) hP

variable {m : ℕ}

private lemma exists_perm_comp_eq_of_range_eq {ι : Type*} {f g : Fin m → ι}
    (hf : Function.Injective f) (hrange : Set.range f = Set.range g) :
    ∃ σ : Equiv.Perm (Fin m), f = g ∘ σ := by
  have hex : ∀ r : Fin m, ∃ s : Fin m, g s = f r := fun r ↦ by
    rw [← Set.mem_range, ← hrange]; exact Set.mem_range_self r
  let φ : Fin m → Fin m := fun r ↦ Classical.choose (hex r)
  have hφ : ∀ r : Fin m, g (φ r) = f r := fun r ↦ Classical.choose_spec (hex r)
  exact ⟨Equiv.ofBijective φ (Finite.injective_iff_bijective.1 fun r₁ r₂ h ↦
    hf (by rw [← hφ r₁, h, hφ r₂])), funext fun r ↦ (hφ r).symm⟩

private noncomputable def leaveTwoOutIdx (j q : Fin (m + 2)) (hqj : q ≠ j) :
    Fin m → Fin (m + 2) :=
  let idx : Fin (m + 1) := Classical.choose ((Fin.eq_self_or_eq_succAbove j q).resolve_left hqj)
  fun r ↦ j.succAbove (idx.succAbove r)

private noncomputable def leaveTwoOut {α : Type*} (Z : Fin (m + 2) → α)
    (j q : Fin (m + 2)) (hqj : q ≠ j) : Fin m → α := Z ∘ leaveTwoOutIdx j q hqj

private lemma leaveTwoOutIdx_injective_range {j q : Fin (m + 2)} (hqj : q ≠ j) :
    Function.Injective (leaveTwoOutIdx j q hqj) ∧
      Set.range (leaveTwoOutIdx j q hqj) = ({j, q} : Set (Fin (m + 2)))ᶜ := by
  let idx : Fin (m + 1) := Classical.choose ((Fin.eq_self_or_eq_succAbove j q).resolve_left hqj)
  have hidx : j.succAbove idx = q :=
    (Classical.choose_spec ((Fin.eq_self_or_eq_succAbove j q).resolve_left hqj)).symm
  refine ⟨j.succAbove_right_injective.comp idx.succAbove_right_injective, ?_⟩
  ext u; simp only [leaveTwoOutIdx, Set.mem_range, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨hr ▸ Fin.succAbove_ne j _, fun hq ↦
      Fin.succAbove_ne idx r (j.succAbove_right_injective ((hr.trans hq).trans hidx.symm))⟩,
    fun ⟨huj, huq⟩ ↦ ?_⟩
  obtain ⟨t, ht⟩ := (Fin.eq_self_or_eq_succAbove j u).resolve_left huj
  obtain ⟨r, hr⟩ := (Fin.eq_self_or_eq_succAbove idx t).resolve_left fun h ↦
    huq (by rw [ht, h, hidx])
  exact ⟨r, by rw [← hr, ← ht]⟩

private lemma isPermSymmetric_leaveTwoOut_comm {α F : Type*} {A : (Fin m → α) → F}
    (hA : IsPermSymmetric A) (Z : Fin (m + 2) → α) {j q : Fin (m + 2)} (hqj : q ≠ j) :
    A (leaveTwoOut Z j q hqj) = A (leaveTwoOut Z q j hqj.symm) := by
  have h1 := leaveTwoOutIdx_injective_range hqj
  have hr : Set.range (leaveTwoOutIdx j q hqj) = Set.range (leaveTwoOutIdx q j hqj.symm) := by
    rw [h1.2, (leaveTwoOutIdx_injective_range hqj.symm).2, Set.pair_comm]
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_range_eq h1.1 hr
  rw [show leaveTwoOut Z j q hqj = (leaveTwoOut Z q j hqj.symm) ∘ σ from
    funext fun r ↦ congrArg Z (congrFun hσ r), hA σ]

private lemma isPermSymmetric_removeNth_swap_eq_leaveTwoOut {α F : Type*} {A : (Fin m → α) → F}
    (hA : IsPermSymmetric A) (Z : Fin (m + 2) → α) (j : Fin (m + 2)) (i : Fin (m + 1))
    {q : Fin (m + 2)} (hq : Equiv.swap j (Fin.last (m + 1)) i.castSucc = q) (hqj : q ≠ j) :
    A (i.removeNth (fun t : Fin (m + 1) ↦ (Z ∘ Equiv.swap j (Fin.last (m + 1))) t.castSucc)) =
      A (leaveTwoOut Z j q hqj) := by
  let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap j (Fin.last (m + 1))
  let f : Fin m → Fin (m + 2) := fun r ↦ τ (i.succAbove r).castSucc
  have hf_range : Set.range f = ({j, q} : Set (Fin (m + 2)))ᶜ := by
    ext u; simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨fun hj ↦ (Fin.castSucc_lt_last _).ne (τ.injective (by
        simpa [τ] using hr.trans hj)),
      fun hqu ↦ Fin.succAbove_ne i r
        (Fin.castSucc_injective (m + 1) (τ.injective ((hr.trans hqu).trans hq.symm)))⟩,
      fun ⟨huj, huq⟩ ↦ ?_⟩
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 (show τ.symm u ≠ Fin.last (m + 1) from fun h ↦
      huj (by have := congrArg τ h; simpa [τ] using this))
    obtain ⟨r, hr⟩ := (Fin.eq_self_or_eq_succAbove i t).resolve_left fun h ↦ huq (by
      have h1 : τ t.castSucc = u := by rw [ht]; exact τ.apply_symm_apply u
      rw [← h1, h]; exact hq)
    exact ⟨r, by dsimp [f]; rw [← hr, ht, τ.apply_symm_apply]⟩
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_range_eq
    (τ.injective.comp ((Fin.castSucc_injective (m + 1)).comp i.succAbove_right_injective))
    (hf_range.trans (leaveTwoOutIdx_injective_range hqj).2.symm)
  rw [show i.removeNth (fun t : Fin (m + 1) ↦ (Z ∘ τ) t.castSucc) = (leaveTwoOut Z j q hqj) ∘ σ
    from funext fun r ↦ congrArg Z (congrFun hσ r), hA σ]

private lemma card_tournament_losers_le_natFloor {N : ℕ} (L : Fin N → Fin N → Prop)
    (hasym : ∀ a b, ¬ (L a b ∧ L b a)) {α : ℝ} (hα : 0 ≤ α) {S : Finset (Fin N)}
    (hS : ∀ j ∈ S, (1 - α) * (N : ℝ) ≤
      (by classical exact ((Finset.univ.filter fun q : Fin N ↦ L j q).card : ℝ))) :
    S.card ≤ ⌊2 * α * (N : ℝ)⌋₊ := by
  classical
  refine Nat.le_floor ?_; change (S.card : ℝ) ≤ 2 * α * (N : ℝ)
  rcases Nat.eq_zero_or_pos S.card with hk0 | hkpos
  · rw [hk0, Nat.cast_zero]; positivity
  · set k : ℕ := S.card
    have hcard_split : ∀ j ∈ S, (Finset.univ.filter fun q : Fin N ↦ L j q).card ≤
        (S.filter fun q ↦ L j q).card + (N - k) := fun j _ ↦ by
      have hsub : (Finset.univ.filter fun q : Fin N ↦ L j q) ⊆
          (S.filter fun q ↦ L j q) ∪ (Finset.univ \ S) := fun q hq ↦ by
        by_cases hqS : q ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hqS, (Finset.mem_filter.1 hq).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hqS⟩)
      have hsdiff : (Finset.univ \ S).card = N - k := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      linarith [(Finset.card_le_card hsub).trans (Finset.card_union_le _ _)]
    have hinner : 2 * ∑ j ∈ S, (S.filter fun q ↦ L j q).card ≤ k * (k - 1) := by
      have hsum_symm : 2 * ∑ j ∈ S, (S.filter fun q ↦ L j q).card =
          ∑ p ∈ S ×ˢ S, ((if L p.1 p.2 then 1 else 0) + (if L p.2 p.1 then 1 else 0)) := by
        rw [two_mul]; nth_rw 2 [show ∑ j ∈ S, (S.filter fun q ↦ L j q).card =
          ∑ j ∈ S, (S.filter fun q ↦ L q j).card by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm]
        rw [Finset.sum_add_distrib]; simp_rw [Finset.card_filter, Finset.sum_product]
      rw [hsum_symm]
      refine (Finset.sum_le_sum fun ⟨a, b⟩ _ ↦ ?_).trans_eq (by
        have h1 : (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2) = S.offDiag := by
          ext ⟨a, b⟩; simp [Finset.mem_offDiag, and_assoc]
        rw [← Finset.card_filter, h1, Finset.offDiag_card]
        calc k * k - k = k * k - k * 1 := by ring_nf
          _ = k * (k - 1) := (Nat.mul_sub_left_distrib k k 1).symm)
      dsimp only
      by_cases heq : a = b
      · subst heq; simp [show ¬ L a a from fun h ↦ hasym a a ⟨h, h⟩]
      · by_cases h1 : L a b
        · simp [heq, h1, show ¬ L b a from fun h ↦ hasym a b ⟨h1, h⟩]
        · by_cases h2 : L b a <;> simp [heq, h1, h2]
    have hsum_lb : (k : ℝ) * ((1 - α) * (N : ℝ)) ≤
        ∑ j ∈ S, ((Finset.univ.filter fun q : Fin N ↦ L j q).card : ℝ) := by
      calc (k : ℝ) * ((1 - α) * (N : ℝ)) = ∑ _j ∈ S, ((1 - α) * (N : ℝ)) := by simp [k]
        _ ≤ _ := Finset.sum_le_sum fun j hj ↦ hS j hj
    have hsum_ub : ∑ j ∈ S, ((Finset.univ.filter fun q : Fin N ↦ L j q).card : ℝ) ≤
        (∑ j ∈ S, ((S.filter fun q ↦ L j q).card : ℝ)) + (k : ℝ) * ((N - k : ℕ) : ℝ) := by
      calc _ ≤ ∑ j ∈ S, (((S.filter fun q ↦ L j q).card : ℝ) + ((N - k : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun j hj ↦ by exact_mod_cast hcard_split j hj
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hk_le_N : k ≤ N := by simpa [k, Fintype.card_fin] using Finset.card_le_univ S
    have hinner_real : 2 * ∑ j ∈ S, ((S.filter fun q ↦ L j q).card : ℝ) ≤
        (k : ℝ) * ((k : ℝ) - 1) := by
      have hcast : ((2 * ∑ j ∈ S, (S.filter fun q ↦ L j q).card : ℕ) : ℝ) ≤
          ((k * (k - 1) : ℕ) : ℝ) := Nat.cast_le.2 hinner
      push_cast [Nat.cast_sub hkpos] at hcast; exact hcast
    have hineq : (k : ℝ) * (2 * (1 - α) * (N : ℝ)) ≤
        (k : ℝ) * (2 * (N : ℝ) - (k : ℝ) - 1) := by rw [Nat.cast_sub hk_le_N] at hsum_ub; linarith
    linarith [le_of_mul_le_mul_left hineq (Nat.cast_pos.2 hkpos : (0 : ℝ) < (k : ℝ))]

private lemma card_leaveTwoOut_losers_ge_of_miscoverage {X Y U : Type*}
    {s : Y → U → ℝ} {A_loo : (Fin m → X × Y) → (X → U)} (hA : IsPermSymmetric A_loo)
    (Z : Fin (m + 2) → X × Y) (j : Fin (m + 2)) {α : ℝ}
    (hj' : looCrossConformalPValue s A_loo
      (fun t : Fin (m + 1) ↦ (Z ∘ Equiv.swap j (Fin.last (m + 1))) t.castSucc)
      ((Z ∘ Equiv.swap j (Fin.last (m + 1))) (Fin.last (m + 1))).1
      ((Z ∘ Equiv.swap j (Fin.last (m + 1))) (Fin.last (m + 1))).2 ≤ α) :
    (1 - α) * ((m + 2 : ℕ) : ℝ) ≤ (by classical exact ((Finset.univ.filter fun q : Fin (m + 2) ↦
      ∃ hqj : q ≠ j, s (Z q).2 (A_loo (leaveTwoOut Z j q hqj) (Z q).1) <
        s (Z j).2 (A_loo (leaveTwoOut Z j q hqj) (Z j).1)).card : ℝ)) := by
  classical
  let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap j (Fin.last (m + 1))
  let Dτ : Fin (m + 1) → X × Y := fun t ↦ (Z ∘ τ) t.castSucc
  let L : Fin (m + 2) → Fin (m + 2) → Prop := fun a b ↦
    ∃ hba : b ≠ a, s (Z b).2 (A_loo (leaveTwoOut Z a b hba) (Z b).1) <
      s (Z a).2 (A_loo (leaveTwoOut Z a b hba) (Z a).1)
  have hlt_bij : (Finset.univ.filter fun q : Fin (m + 2) ↦ L j q).card =
      (Finset.univ.filter fun i : Fin (m + 1) ↦
        ¬ (s (Z j).2 (A_loo (i.removeNth Dτ) (Z j).1) ≤
          s (Dτ i).2 (A_loo (i.removeNth Dτ) (Dτ i).1))).card := by
    symm
    refine Finset.card_bij (fun (i : Fin (m + 1)) _ ↦ τ i.castSucc)
      (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.castSucc_injective (m + 1) (τ.injective h))
      (fun q hq ↦ ?_)
    · have hqj : τ i.castSucc ≠ j := fun h ↦
        (Fin.castSucc_lt_last i).ne (τ.injective (by simpa [τ] using h))
      have hAeq := isPermSymmetric_removeNth_swap_eq_leaveTwoOut hA Z j i rfl hqj
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hqj, ?_⟩⟩
      have hlt := lt_of_not_ge (Finset.mem_filter.1 hi).2
      change s (Z (τ i.castSucc)).2 (A_loo (i.removeNth Dτ) (Z (τ i.castSucc)).1) <
        s (Z j).2 (A_loo (i.removeNth Dτ) (Z j).1) at hlt
      rwa [hAeq] at hlt
    · rcases (Finset.mem_filter.1 hq).2 with ⟨hqj, hlt⟩
      obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 (show τ.symm q ≠ Fin.last (m + 1) from
        fun h ↦ hqj (by have := congrArg τ h; simpa [τ] using this))
      have hτi : τ i.castSucc = q := by rw [hi, τ.apply_symm_apply]
      have hAeq := isPermSymmetric_removeNth_swap_eq_leaveTwoOut hA Z j i hτi hqj
      refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.2 ?_⟩, hτi⟩
      change s (Z (τ i.castSucc)).2 (A_loo (i.removeNth Dτ) (Z (τ i.castSucc)).1) <
        s (Z j).2 (A_loo (i.removeNth Dτ) (Z j).1)
      rw [hτi, hAeq]; exact hlt
  have hcard_eq : (Finset.univ.filter fun i : Fin (m + 1) ↦
        s (Z j).2 (A_loo (i.removeNth Dτ) (Z j).1) ≤
          s (Dτ i).2 (A_loo (i.removeNth Dτ) (Dτ i).1)).card +
      (Finset.univ.filter fun q : Fin (m + 2) ↦ L j q).card = m + 1 := by
    rw [hlt_bij, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  rw [looCrossConformalPValue_def, div_le_iff₀ hpos,
    show (Z ∘ τ) (Fin.last (m + 1)) = Z j by simp [τ]] at hj'
  have hcast : ((Finset.univ.filter fun i : Fin (m + 1) ↦
        s (Z j).2 (A_loo (i.removeNth Dτ) (Z j).1) ≤
          s (Dτ i).2 (A_loo (i.removeNth Dτ) (Dτ i).1)).card : ℝ) +
      ((Finset.univ.filter fun q : Fin (m + 2) ↦ L j q).card : ℝ) = ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard_eq
  have hm2 : ((m + 2 : ℕ) : ℝ) = 1 + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  have hgoal : (1 - α) * ((m + 2 : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun q : Fin (m + 2) ↦ L j q).card : ℝ) := by linarith
  convert hgoal
end LooPrivateHelpers

/-! ### Distribution-free `1 - 2α` coverage theorems -/

section LooCoverage
variable {X Y U : Type*} {m : ℕ} [MeasurableSpace X] [MeasurableSpace Y]
variable {s : Y → U → ℝ} {A_loo : (Fin m → X × Y) → (X → U)}

private lemma measurable_looCrossConformalPValue_eval
    (hscore : Measurable fun p : (Fin m → X × Y) × (X × Y) ↦ s p.2.2 (A_loo p.1 p.2.1)) :
    Measurable fun Z : Fin (m + 2) → X × Y ↦
      looCrossConformalPValue s A_loo (fun i : Fin (m + 1) ↦ Z i.castSucc)
        (Z (Fin.last (m + 1))).1 (Z (Fin.last (m + 1))).2 := by
  classical
  have hrem : ∀ i : Fin (m + 1),
      Measurable fun Z : Fin (m + 2) → X × Y ↦ i.removeNth (fun t : Fin (m + 1) ↦ Z t.castSucc) :=
    fun i ↦ measurable_pi_iff.2 fun r ↦ measurable_pi_apply (i.succAbove r).castSucc
  refine (measurable_const.add ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
    (measurable_card_filter_fin fun i ↦ measurableSet_le
      (hscore.comp ((hrem i).prodMk (measurable_pi_apply (Fin.last (m + 1)))))
      (hscore.comp ((hrem i).prodMk (measurable_pi_apply i.castSucc)))))).div_const _

/-- **Grid `1 - 2α` coverage of leave-one-out cross-conformal prediction**:
under any `DomMulAct (Equiv.Perm (Fin (m + 2)))`-invariant probability measure `P`,
permutation-symmetric `m`-sample learner `A_loo`, jointly measurable LOO nonconformity score,
and `0 ≤ α`, marginal coverage is at least `1 - ⌊2 * α * (m + 2)⌋₊ / (m + 2)`. -/
theorem measureReal_mem_looCrossConformalRegion_ge_sub_div_natFloor
    {P : Measure (Fin (m + 2) → X × Y)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (m + 2)))) P)
    (hA : IsPermSymmetric A_loo)
    (hscore : Measurable fun p : (Fin m → X × Y) × (X × Y) ↦ s p.2.2 (A_loo p.1 p.2.1))
    {α : ℝ} (hα : 0 ≤ α) :
    1 - (⌊2 * α * ((m + 2 : ℕ) : ℝ)⌋₊ : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
      P.real {Z : Fin (m + 2) → X × Y | (Z (Fin.last (m + 1))).2 ∈
        looCrossConformalRegion s A_loo (fun i : Fin (m + 1) ↦ Z i.castSucc)
          (Z (Fin.last (m + 1))).1 α} := by
  classical
  -- Step 1: express coverage as the complement of the measurable miscoverage event `E_fail`.
  let E_fail : Set (Fin (m + 2) → X × Y) := {Z | looCrossConformalPValue s A_loo
    (fun i : Fin (m + 1) ↦ Z i.castSucc) (Z (Fin.last (m + 1))).1 (Z (Fin.last (m + 1))).2 ≤ α}
  have hE_fail : MeasurableSet E_fail :=
    measurableSet_le (measurable_looCrossConformalPValue_eval hscore) measurable_const
  have hcompl : {Z : Fin (m + 2) → X × Y | (Z (Fin.last (m + 1))).2 ∈
      looCrossConformalRegion s A_loo (fun i : Fin (m + 1) ↦ Z i.castSucc)
        (Z (Fin.last (m + 1))).1 α} = E_failᶜ := by ext Z; simp [E_fail, not_le]
  -- Step 2: average over transpositions `Z ∘ Equiv.swap j (Fin.last (m + 1))` and apply the
  -- asymmetric leave-two-out comparison tournament bound on every deterministic sample `Z`.
  have hfail : P.real E_fail ≤ (⌊2 * α * ((m + 2 : ℕ) : ℝ)⌋₊ : ℝ) / ((m + 2 : ℕ) : ℝ) := by
    refine measureReal_le_of_perm_bound hP hE_fail fun Z ↦ ?_
    let L : Fin (m + 2) → Fin (m + 2) → Prop := fun j q ↦
      ∃ hqj : q ≠ j, s (Z q).2 (A_loo (leaveTwoOut Z j q hqj) (Z q).1) <
        s (Z j).2 (A_loo (leaveTwoOut Z j q hqj) (Z j).1)
    have hLasym : ∀ j q, ¬ (L j q ∧ L q j) := by
      rintro j q ⟨⟨hqj, h1⟩, ⟨hjq, h2⟩⟩
      rw [isPermSymmetric_leaveTwoOut_comm hA Z hjq] at h2; exact lt_asymm h1 h2
    refine Nat.cast_le.2 (card_tournament_losers_le_natFloor L hLasym hα fun j hj ↦ ?_)
    convert card_leaveTwoOut_losers_ge_of_miscoverage hA Z j (Finset.mem_filter.1 hj).2
  -- Step 3: pass from the miscoverage upper bound to the `1 - ⌊2α(m + 2)⌋₊ / (m + 2)` lower bound.
  rw [hcompl, probReal_compl_eq_one_sub hE_fail]; linarith

/-- **Distribution-free `1 - 2α` coverage of leave-one-out cross-conformal prediction**
(Vovk 2015; Barber–Candès–Ramdas–Tibshirani 2021). -/
theorem measureReal_mem_looCrossConformalRegion_ge
    {P : Measure (Fin (m + 2) → X × Y)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (m + 2)))) P)
    (hA : IsPermSymmetric A_loo)
    (hscore : Measurable fun p : (Fin m → X × Y) × (X × Y) ↦ s p.2.2 (A_loo p.1 p.2.1))
    {α : ℝ} (hα : 0 ≤ α) :
    1 - 2 * α ≤ P.real {Z : Fin (m + 2) → X × Y | (Z (Fin.last (m + 1))).2 ∈
      looCrossConformalRegion s A_loo (fun i : Fin (m + 1) ↦ Z i.castSucc)
        (Z (Fin.last (m + 1))).1 α} := by
  have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hfl : (⌊2 * α * ((m + 2 : ℕ) : ℝ)⌋₊ : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 2 * α :=
    (div_le_iff₀ hpos).2 (Nat.floor_le (mul_nonneg (mul_nonneg zero_le_two hα) hpos.le))
  linarith [measureReal_mem_looCrossConformalRegion_ge_sub_div_natFloor hP hA hscore hα]

/-- Random-variable corollary of `measureReal_mem_looCrossConformalRegion_ge` for an exchangeable
family `Z : Fin (m + 2) → Ω → X × Y`. -/
theorem measureReal_mem_looCrossConformalRegion_ge_of_exchangeableFamily
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin (m + 2) → Ω → X × Y} (hexch : TauCeti.Probability.ExchangeableFamily μ Z)
    (hZ : ∀ j : Fin (m + 2), AEMeasurable (Z j) μ) (hA : IsPermSymmetric A_loo)
    (hscore : Measurable fun p : (Fin m → X × Y) × (X × Y) ↦ s p.2.2 (A_loo p.1 p.2.1))
    {α : ℝ} (hα : 0 ≤ α) :
    1 - 2 * α ≤ μ.real {ω : Ω | (Z (Fin.last (m + 1)) ω).2 ∈
      looCrossConformalRegion s A_loo (fun i : Fin (m + 1) ↦ Z i.castSucc ω)
        (Z (Fin.last (m + 1)) ω).1 α} := by
  have hmap := AEMeasurable.of_eval hZ
  have heq : (μ.map fun ω j ↦ Z j ω).real {z : Fin (m + 2) → X × Y |
      (z (Fin.last (m + 1))).2 ∈ looCrossConformalRegion s A_loo
        (fun i : Fin (m + 1) ↦ z i.castSucc) (z (Fin.last (m + 1))).1 α} =
      μ.real {ω : Ω | (Z (Fin.last (m + 1)) ω).2 ∈
        looCrossConformalRegion s A_loo (fun i : Fin (m + 1) ↦ Z i.castSucc ω)
          (Z (Fin.last (m + 1)) ω).1 α} :=
    map_measureReal_apply_of_aemeasurable hmap
      (measurableSet_lt measurable_const (measurable_looCrossConformalPValue_eval hscore))
  rw [← heq]
  exact measureReal_mem_looCrossConformalRegion_ge
    (isGroupInvariantLaw_domMulAct_map_of_exchangeableFamily hexch hZ) hA hscore hα

/-- Prefix-law corollary of `measureReal_mem_looCrossConformalRegion_ge` for a sequence
`Z : ℕ → Ω → X × Y` satisfying `TauCeti.Probability.ExchangeableAt μ Z (m + 2)`. -/
theorem measureReal_mem_looCrossConformalRegion_ge_of_exchangeable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → X × Y} (hexch : TauCeti.Probability.ExchangeableAt μ Z (m + 2))
    (hZ : ∀ j : Fin (m + 2), AEMeasurable (Z j.val) μ) (hA : IsPermSymmetric A_loo)
    (hscore : Measurable fun p : (Fin m → X × Y) × (X × Y) ↦ s p.2.2 (A_loo p.1 p.2.1))
    {α : ℝ} (hα : 0 ≤ α) :
    1 - 2 * α ≤ μ.real {ω : Ω | (Z (m + 1) ω).2 ∈
      looCrossConformalRegion s A_loo (fun i : Fin (m + 1) ↦ Z i.val ω) (Z (m + 1) ω).1 α} := by
  have := isProbabilityMeasure_prefixLaw_of_ae (Z := Z) (k := m + 2) μ
  exact (measureReal_mem_looCrossConformalRegion_ge
    (isGroupInvariantLaw_domMulAct_prefixLaw hexch hZ) hA hscore hα).trans_eq
    (measureReal_prefixLaw_setOf hZ (P := fun z : Fin (m + 2) → X × Y ↦
        (z (Fin.last (m + 1))).2 ∈ looCrossConformalRegion s A_loo
          (fun i : Fin (m + 1) ↦ z i.castSucc) (z (Fin.last (m + 1))).1 α)
      (measurableSet_lt measurable_const (measurable_looCrossConformalPValue_eval hscore)))
end LooCoverage

/-! ### Continuous data-dependent permutation-symmetric witness -/

section SampleMeanWitness

/-- Response sample-mean predictor `D ↦ (fun _ ↦ (∑ i, (D i).2) / k)` on `Fin k → ℝ × ℝ`. -/
@[expose] noncomputable def sampleMeanPredictor {k : ℕ} (D : Fin k → ℝ × ℝ) (_ : ℝ) : ℝ :=
  (∑ i : Fin k, (D i).2) / (k : ℝ)

/-- Definitional equation for `sampleMeanPredictor`. -/
theorem sampleMeanPredictor_def {k : ℕ} (D : Fin k → ℝ × ℝ) (x : ℝ) :
    sampleMeanPredictor D x = (∑ i : Fin k, (D i).2) / (k : ℝ) := rfl

/-- Pointwise evaluation of `sampleMeanPredictor`. -/
@[simp, grind =] theorem sampleMeanPredictor_apply {k : ℕ} (D : Fin k → ℝ × ℝ) (x : ℝ) :
    sampleMeanPredictor D x = (∑ i : Fin k, (D i).2) / (k : ℝ) := rfl

/-- `sampleMeanPredictor` is permutation-symmetric at every sample size `k`. -/
theorem isPermSymmetric_sampleMeanPredictor {k : ℕ} :
    IsPermSymmetric (sampleMeanPredictor (k := k)) :=
  (isPermSymmetric_sum fun p : ℝ × ℝ ↦ p.2).comp fun s _ ↦ s / (k : ℝ)

/-- **Positive continuous non-vacuity witness**: under the product uniform law
`((uniformMeasure 0 1)^⊗2)^⊗(m + 2)` with absolute-residual score `|y - u|` and
`sampleMeanPredictor`, both full conformal `1 - α` and LOO cross-conformal `1 - 2α` coverage hold
for every `m : ℕ` and `0 ≤ α`. -/
theorem conformalUniformSampleMean_coverage (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    let μ₀ := (TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)
    let P := Measure.pi fun _ : Fin (m + 2) ↦ μ₀
    let s : ℝ → ℝ → ℝ := fun y u ↦ |y - u|
    1 - α ≤ P.real {Z : Fin (m + 2) → ℝ × ℝ | (Z (Fin.last (m + 1))).2 ∈
        fullConformalRegion s sampleMeanPredictor (fun i : Fin (m + 1) ↦ Z i.castSucc)
          (Z (Fin.last (m + 1))).1 α} ∧
      1 - 2 * α ≤ P.real {Z : Fin (m + 2) → ℝ × ℝ | (Z (Fin.last (m + 1))).2 ∈
        looCrossConformalRegion s (sampleMeanPredictor (k := m))
          (fun i : Fin (m + 1) ↦ Z i.castSucc) (Z (Fin.last (m + 1))).1 α} := by
  intro μ₀ P s; have hP := isGroupInvariantLaw_domMulAct_pi (n := m + 2) μ₀
  have hfull_meas : ∀ j : Fin (m + 2),
      Measurable fun Z : Fin (m + 2) → ℝ × ℝ ↦ s (Z j).2 (sampleMeanPredictor Z (Z j).1) := fun j ↦
    continuous_abs.measurable.comp ((measurable_snd.comp (measurable_pi_apply j)).sub
      ((Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_snd.comp (measurable_pi_apply i)).div_const _))
  have hloo_meas : Measurable fun p : (Fin m → ℝ × ℝ) × (ℝ × ℝ) ↦
      s p.2.2 (sampleMeanPredictor p.1 p.2.1) :=
    continuous_abs.measurable.comp ((measurable_snd.comp measurable_snd).sub
      ((Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)).div_const _))
  exact ⟨measureReal_mem_fullConformalRegion_ge hP isPermSymmetric_sampleMeanPredictor
      hfull_meas hα,
    measureReal_mem_looCrossConformalRegion_ge hP isPermSymmetric_sampleMeanPredictor hloo_meas hα⟩
end SampleMeanWitness

end ProbabilityTheory
