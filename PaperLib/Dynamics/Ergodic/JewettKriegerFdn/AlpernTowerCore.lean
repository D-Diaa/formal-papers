module

public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.BlockConcatenation
public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Dynamics.Ergodic.RokhlinAlpern.InducedMap
import PaperLib.MeasureTheory.Constructions.StandardBorelProbability

/-!
# Bounded-Return Tower Stages, Induced Base Systems, and Frobenius Block Families

This module provides the core infrastructure for nested bounded-return Alpern tower constructions
on standard Borel probability spaces: the `TowerStage` structure, column-concatenation covering,
the level-`0` base stage `stageZero`, the exact induced first-return automorphism `inducedEquiv`
and normalized probability measure `baseProbMeasure` on `S.base` (with measure preservation,
ergodicity, and aperiodicity), cumulative return times `retSum`, Frobenius coprime good-block
families, and high-probability uniformly frequency-controlled base sets. All results are proved
under standard Lean axioms.

## Main definitions

- `TowerStage`, `TowerStage.columnSet`: bounded-return Kakutani tower stage and its column word
  family.
- `stageZero`: the level-`0` base tower stage with return time identically `1`.
- `TowerStage.inducedEquiv`, `TowerStage.baseProbMeasure`: induced first-return measurable
  equivalence and normalized base probability measure.
- `TowerStage.retSum`, `TowerStage.goodBaseSet`: cumulative return times along `S.inducedEquiv`
  and base points with uniformly controlled length-`M` and length-`(M + 1)` itineraries.

## Main results

- `TowerStage.columnSet_bounds`, `TowerStage.columnSet_uniform`,
  `TowerStage.eq_of_ret_columns_eq`, `TowerStage.itineraryWord_subword_of_isConcatOf`:
  column disjointness, length and uniformity bounds, and orbit subword covering.
- `TowerStage.isProbabilityMeasure_baseProbMeasure`,
  `TowerStage.measurePreserving_inducedEquiv`, `TowerStage.ergodic_inducedEquiv`,
  `TowerStage.isAperiodic_inducedEquiv`: ergodic-theoretic properties of the induced base system.
- `TowerStage.exists_frobWord_family`, `TowerStage.exists_good_alpern_height`: Frobenius family
  of coprime good blocks and choice of high-probability base height.

## References

- S. Alpern, *Generic properties of measure preserving homeomorphisms*, Lecture Notes in
  Mathematics 729 (1979), 16–27.
- S. Alpern, *Return times and conjugates of an antiperiodic transformation*, Ergodic Theory
  and Dynamical Systems 1 (1981), 135–143.
- W. Krieger, *On unique ergodicity*, Proc. Sixth Berkeley Symp. Math. Statist. Probab., Vol. II
  (1972), 327–346.
- K. E. Petersen, *Ergodic Theory*, Cambridge University Press (1983).
- B. Weiss, *Strictly ergodic models for dynamical systems*, Bull. Amer. Math. Soc. 13 (1985),
  143–147.
-/

public section

namespace PaperLib.Dynamics.Ergodic.JewettKriegerFdn.NestedAlpernTowers

open Filter Function MeasureTheory Set
open scoped Topology ENNReal
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions
  (itineraryWord wordCylinder wordFreq subwordFreq abs_wordFreq_sub_subwordFreq_le
   ae_tendsto_wordFreq measure_singleton_eq_zero_of_isAperiodic measure_iUnion_future_eq_one)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.BlockConcatenation
  (concatWords itineraryBlocks totalLen_itineraryBlocks itineraryWord_concat_columns
   IsConcatOf exists_frobenius_word_of_coprime_good_blocks)

/-! ### 1. Bounded-return tower stages and column concatenations -/

section TowerStageDef

variable {X : Type*} [MeasurableSpace X]

/-- A bounded-return Kakutani tower stage at level `n` for a measurable equivalence `e : X ≃ᵐ X`
and measure `μ`, equipped with a measurable `(n + 1)`-coordinate binary partition whose tower
columns have uniformly controlled subword frequencies and setwise-coprime positive-measure
return times. -/
structure TowerStage (e : X ≃ᵐ X) (μ : Measure X) (n : ℕ) where
  /-- Full-measure two-sided `e`-invariant domain of the tower. -/
  dom : Set X
  /-- Measurability of the tower domain. -/
  measurableSet_dom : MeasurableSet dom
  /-- Forward invariance of the domain under `e`. -/
  mapsTo_dom : MapsTo e dom dom
  /-- Backward invariance of the domain under `e.symm`. -/
  mapsTo_symm_dom : MapsTo e.symm dom dom
  /-- The complement of `dom` has measure zero. -/
  measure_dom_compl : μ domᶜ = 0
  /-- Measurable tower base inside `dom`. -/
  base : Set X
  /-- Measurability of the base. -/
  measurableSet_base : MeasurableSet base
  /-- Inclusion of the base in the tower domain. -/
  base_subset_dom : base ⊆ dom
  /-- Positivity of the base measure. -/
  measure_base_pos : 0 < μ base
  /-- Lower bound on return times. -/
  hMin : ℕ
  /-- Upper bound on return times. -/
  hMax : ℕ
  /-- Positivity of the lower height bound. -/
  hMin_pos : 0 < hMin
  /-- Compatibility of the height bounds. -/
  hMin_le_hMax : hMin ≤ hMax
  /-- First-return time function on `base`. -/
  ret : X → ℕ
  /-- Measurability of the return time. -/
  measurable_ret : Measurable ret
  /-- Uniform bounds on return times over `base`. -/
  ret_bounds : ∀ x ∈ base, hMin ≤ ret x ∧ ret x ≤ hMax
  /-- First-return specification on `base`. -/
  ret_spec : ∀ x ∈ base,
    e^[ret x] x ∈ base ∧ ∀ k, 0 < k → k < ret x → e^[k] x ∉ base
  /-- Exhaustive covering of `dom` by forward tower columns over `base`. -/
  dom_covered : ∀ x ∈ dom, ∃ b ∈ base, ∃ k < ret b, e^[k] b = x
  /-- Setwise coprimality of positive-measure return times. -/
  gcd_pos_ret : ∀ d : ℕ, (∀ r : ℕ, 0 < μ (base ∩ ret ⁻¹' {r}) → d ∣ r) → d = 1
  /-- Measurable `(n + 1)`-coordinate binary coding map. -/
  part : X → (Fin (n + 1) → Bool)
  /-- Measurability of the coding map. -/
  measurable_part : Measurable part
  /-- Target subword frequencies for all lengths and words. -/
  targetFreq : ∀ L : ℕ, (Fin L → (Fin (n + 1) → Bool)) → ℝ
  /-- Target frequencies lie in `[0, 1]`. -/
  targetFreq_bounds : ∀ L w, 0 ≤ targetFreq L w ∧ targetFreq L w ≤ 1
  /-- Uniform subword-frequency error bound across all tower columns. -/
  errBound : ℝ
  /-- Positivity of the error bound. -/
  errBound_pos : 0 < errBound
  /-- Uniform subword-frequency control for all columns over `base` and all lengths `L ≤ n + 1`. -/
  column_uniform : ∀ b ∈ base, ∀ L ≤ n + 1, ∀ w : Fin L → (Fin (n + 1) → Bool),
    |subwordFreq (itineraryWord e part (ret b) b) w - targetFreq L w| ≤ errBound

/-- The family of finite column itinerary words occurring over `S.base`. -/
@[expose] def TowerStage.columnSet {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) : Set (Σ d : ℕ, Fin d → (Fin (n + 1) → Bool)) :=
  {p | ∃ b ∈ S.base, p = ⟨S.ret b, itineraryWord e S.part (S.ret b) b⟩}

/-- Every column word in `S.columnSet` has length in `[S.hMin, S.hMax]`. -/
theorem TowerStage.columnSet_bounds {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) {p : Σ d : ℕ, Fin d → (Fin (n + 1) → Bool)}
    (hp : p ∈ S.columnSet) : S.hMin ≤ p.1 ∧ p.1 ≤ S.hMax := by
  rcases hp with ⟨b, hb, rfl⟩
  exact S.ret_bounds b hb

/-- Every column word in `S.columnSet` has subword frequency within `S.errBound` of
`S.targetFreq L w` for all `L ≤ n + 1`. -/
theorem TowerStage.columnSet_uniform {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) {p : Σ d : ℕ, Fin d → (Fin (n + 1) → Bool)}
    (hp : p ∈ S.columnSet) {L : ℕ} (hL : L ≤ n + 1)
    (w : Fin L → (Fin (n + 1) → Bool)) :
    |subwordFreq p.2 w - S.targetFreq L w| ≤ S.errBound := by
  rcases hp with ⟨b, hb, rfl⟩
  exact S.column_uniform b hb L hL w

private lemma iterate_symm_iterate_cancel (e : X ≃ᵐ X) :
    ∀ k : ℕ, ∀ x : X, e.symm^[k] (e^[k] x) = x
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      iterate_symm_iterate_cancel e k (e x), e.symm_apply_apply]

private lemma iterate_iterate_symm_cancel (e : X ≃ᵐ X) :
    ∀ k : ℕ, ∀ x : X, e^[k] (e.symm^[k] x) = x :=
  iterate_symm_iterate_cancel e.symm

private lemma iterate_sub_of_le (e : X ≃ᵐ X) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (x : X) :
    e.symm^[k₁] (e^[k₂] x) = e^[k₂ - k₁] x := by
  have hk : k₁ + (k₂ - k₁) = k₂ := Nat.add_sub_of_le h
  conv_lhs => rw [← hk]
  rw [Function.iterate_add_apply, iterate_symm_iterate_cancel]

/-- Pairwise disjointness of tower columns for any `(base, ret)` satisfying the first-return
specification under `e`. -/
theorem TowerStage.eq_of_ret_columns_eq (e : X ≃ᵐ X) (base : Set X) (ret : X → ℕ)
    (hspec : ∀ x ∈ base, e^[ret x] x ∈ base ∧ ∀ k, 0 < k → k < ret x → e^[k] x ∉ base)
    {b₁ b₂ : X} (hb₁ : b₁ ∈ base) (hb₂ : b₂ ∈ base)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < ret b₁) (hk₂ : k₂ < ret b₂)
    (heq : e^[k₁] b₁ = e^[k₂] b₂) : b₁ = b₂ ∧ k₁ = k₂ := by
  rcases le_total k₁ k₂ with hle | hle
  · have h1 : b₁ = e^[k₂ - k₁] b₂ := by
      have := congrArg (e.symm^[k₁]) heq
      rw [iterate_symm_iterate_cancel, iterate_sub_of_le e hle] at this
      exact this
    have hk : k₂ - k₁ = 0 := by
      by_contra hne
      exact (hspec b₂ hb₂).2 (k₂ - k₁) (Nat.pos_of_ne_zero hne) (by omega) (h1 ▸ hb₁)
    have hkeq : k₁ = k₂ := by omega
    rw [hk] at h1
    exact ⟨h1, hkeq⟩
  · have h1 : b₂ = e^[k₁ - k₂] b₁ := by
      have := congrArg (e.symm^[k₂]) heq.symm
      rw [iterate_symm_iterate_cancel, iterate_sub_of_le e hle] at this
      exact this
    have hk : k₁ - k₂ = 0 := by
      by_contra hne
      exact (hspec b₁ hb₁).2 (k₁ - k₂) (Nat.pos_of_ne_zero hne) (by omega) (h1 ▸ hb₂)
    have hkeq : k₁ = k₂ := by omega
    rw [hk] at h1
    exact ⟨h1.symm, hkeq⟩

private def TowerStage.retStepList {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) : ℕ → S.base → List ℕ
  | 0, _ => []
  | m + 1, b => S.ret b.1 :: S.retStepList m ⟨e^[S.ret b.1] b.1, (S.ret_spec b.1 b.2).1⟩

private lemma TowerStage.le_sum_retStepList {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) :
    ∀ (m : ℕ) (b : S.base), m * S.hMin ≤ (S.retStepList m b).sum
  | 0, _ => by simp [TowerStage.retStepList]
  | m + 1, b => by
    simp only [TowerStage.retStepList, List.sum_cons]
    have h1 := (S.ret_bounds b.1 b.2).1
    have h2 := S.le_sum_retStepList m ⟨e^[S.ret b.1] b.1, (S.ret_spec b.1 b.2).1⟩
    calc (m + 1) * S.hMin = S.hMin + m * S.hMin := by ring
      _ ≤ S.ret b.1 + (S.retStepList m ⟨e^[S.ret b.1] b.1, (S.ret_spec b.1 b.2).1⟩).sum :=
        Nat.add_le_add h1 h2

private lemma TowerStage.mem_columnSet_itineraryBlocks_retStepList {e : X ≃ᵐ X}
    {μ : Measure X} {n : ℕ} (S : TowerStage e μ n) :
    ∀ (m : ℕ) (b : S.base) (p : Σ d : ℕ, Fin d → (Fin (n + 1) → Bool)),
      p ∈ itineraryBlocks e S.part b.1 (S.retStepList m b) → p ∈ S.columnSet
  | 0, _, _, hp => by simp [TowerStage.retStepList, itineraryBlocks] at hp
  | m + 1, b, p, hp => by
    simp only [TowerStage.retStepList, itineraryBlocks, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨b.1, b.2, rfl⟩
    · exact S.mem_columnSet_itineraryBlocks_retStepList m
        ⟨e^[S.ret b.1] b.1, (S.ret_spec b.1 b.2).1⟩ p hp'

private lemma itineraryWord_apply {α : Type*} (e : X ≃ᵐ X) (π : X → α) (L : ℕ) (x : X)
    (i : Fin L) : itineraryWord e π L x i = π (e^[i.1] x) := rfl

/-- Every finite orbit itinerary word starting from a point `x ∈ S.dom` occurs as a contiguous
subword of a finite concatenation of columns from `S.columnSet`. -/
theorem TowerStage.itineraryWord_subword_of_isConcatOf {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) {x : X} (hx : x ∈ S.dom) (W : ℕ) :
    ∃ (R off : ℕ) (u : Fin R → (Fin (n + 1) → Bool)),
      IsConcatOf S.columnSet u ∧
      ∃ hle : off + W ≤ R,
        ∀ i : Fin W, itineraryWord e S.part W x i = u ⟨off + i.1, by omega⟩ := by
  obtain ⟨b₀, hb₀, off, _, rfl⟩ := S.dom_covered x hx
  let ds := S.retStepList (off + W) ⟨b₀, hb₀⟩
  let R := ds.sum
  have hR : off + W ≤ R := le_trans (Nat.le_mul_of_pos_right (off + W) S.hMin_pos)
    (S.le_sum_retStepList (off + W) ⟨b₀, hb₀⟩)
  refine ⟨R, off, itineraryWord e S.part R b₀, ?_, hR, fun i => ?_⟩
  · refine ⟨itineraryBlocks e S.part b₀ ds,
      fun p hp => S.mem_columnSet_itineraryBlocks_retStepList (off + W) ⟨b₀, hb₀⟩ p hp,
      totalLen_itineraryBlocks e S.part b₀ ds, fun i => ?_⟩
    exact itineraryWord_concat_columns e S.part b₀ ds i
  · rw [itineraryWord_apply, itineraryWord_apply, ← Function.iterate_add_apply, add_comm i.1 off]

private lemma subwordFreq_eq {α : Type*} [DecidableEq α] {N L : ℕ}
    (u : Fin N → α) (w : Fin L → α) :
    subwordFreq u w =
      (((Finset.univ : Finset (Fin N)).filter fun k =>
          ∃ h : k.1 + L ≤ N, ∀ i : Fin L, u ⟨k.1 + i.1, by omega⟩ = w i).card : ℝ) / (N : ℝ) :=
  rfl

private lemma subwordFreq_nonneg {α : Type*} [DecidableEq α] {N L : ℕ}
    (u : Fin N → α) (w : Fin L → α) : 0 ≤ subwordFreq u w := by
  rw [subwordFreq_eq]; positivity

private lemma subwordFreq_le_one {α : Type*} [DecidableEq α] {N L : ℕ}
    (u : Fin N → α) (w : Fin L → α) : subwordFreq u w ≤ 1 := by
  rw [subwordFreq_eq]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hN)]
    have hcard := Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun k =>
      ∃ h : k.1 + L ≤ N, ∀ i : Fin L, u ⟨k.1 + i.1, by omega⟩ = w i)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    exact Nat.cast_le.mpr hcard

private lemma measureReal_le_one_prob {μ : Measure X} [IsProbabilityMeasure μ] (s : Set X) :
    μ.real s ≤ 1 := by
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one, ← measure_univ (μ := μ)]; exact measure_mono (subset_univ s))

/-- The level-`0` base tower stage built from a measurable binary map `A₀ : X → Bool`, with
domain `Set.univ`, base `Set.univ`, constant return time `1`, cylinder target frequencies, and
error bound `1`. -/
noncomputable def stageZero (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (A₀ : X → Bool) (hA₀ : Measurable A₀) : TowerStage e μ 0 where
  dom := Set.univ
  measurableSet_dom := MeasurableSet.univ
  mapsTo_dom := mapsTo_univ _ _
  mapsTo_symm_dom := mapsTo_univ _ _
  measure_dom_compl := by simp
  base := Set.univ
  measurableSet_base := MeasurableSet.univ
  base_subset_dom := Subset.rfl
  measure_base_pos := by simp
  hMin := 1
  hMax := 1
  hMin_pos := Nat.one_pos
  hMin_le_hMax := le_rfl
  ret := fun _ => 1
  measurable_ret := measurable_const
  ret_bounds := fun _ _ => ⟨le_rfl, le_rfl⟩
  ret_spec := fun _ _ => ⟨trivial, fun k hk1 hk2 => by omega⟩
  dom_covered := fun x _ => ⟨x, trivial, 0, Nat.one_pos, rfl⟩
  gcd_pos_ret := fun d hd => by
    have hpos : 0 < μ (Set.univ ∩ (fun _ : X => (1 : ℕ)) ⁻¹' {1}) := by simp
    exact Nat.eq_one_of_dvd_one (hd 1 hpos)
  part := fun x _ => A₀ x
  measurable_part := Measurable.of_eval fun _ => hA₀
  targetFreq := fun L w => μ.real (wordCylinder e (fun x _ => A₀ x) L w)
  targetFreq_bounds := fun L w => ⟨measureReal_nonneg, measureReal_le_one_prob _⟩
  errBound := 1
  errBound_pos := zero_lt_one
  column_uniform := fun b _ L _ w => by
    have h0 := subwordFreq_nonneg (itineraryWord e (fun x _ => A₀ x) 1 b) w
    have h1 := subwordFreq_le_one (itineraryWord e (fun x _ => A₀ x) 1 b) w
    have hc0 : 0 ≤ μ.real (wordCylinder e (fun x _ => A₀ x) L w) := measureReal_nonneg
    have hc1 : μ.real (wordCylinder e (fun x _ => A₀ x) L w) ≤ 1 := measureReal_le_one_prob _
    rw [abs_le]; constructor <;> linarith

/-- Evaluation of the coding partition of `stageZero`. -/
@[simp]
theorem stageZero_part (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (A₀ : X → Bool) (hA₀ : Measurable A₀) (x : X) (i : Fin 1) :
    (stageZero e μ A₀ hA₀).part x i = A₀ x := by
  unfold stageZero; rfl

end TowerStageDef

/-! ### 2. Induced transformation on the tower base -/

section InducedSystem

variable {X : Type*} [MeasurableSpace X]

private lemma measurableEmbedding_base {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) : MeasurableEmbedding (Subtype.val : S.base → X) :=
  MeasurableEmbedding.subtype_coe S.measurableSet_base

private lemma standardBorelSpace_base [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X}
    {n : ℕ} (S : TowerStage e μ n) : StandardBorelSpace S.base :=
  (measurableEmbedding_base S).standardBorel

private lemma measurable_iterate_equiv (e : X ≃ᵐ X) : ∀ k : ℕ, Measurable (e^[k])
  | 0 => measurable_id
  | k + 1 => by
    rw [Function.iterate_succ]
    exact (measurable_iterate_equiv e k).comp e.measurable

private lemma iterate_image_eq_symm_preimage (e : X ≃ᵐ X) (k : ℕ) (A : Set X) :
    e^[k] '' A = e.symm^[k] ⁻¹' A := by
  ext y
  simp only [mem_image, mem_preimage]
  exact ⟨fun ⟨z, hz, hy⟩ => hy ▸ by rwa [iterate_symm_iterate_cancel],
    fun hy => ⟨e.symm^[k] y, hy, iterate_iterate_symm_cancel e k y⟩⟩

private lemma measurableSet_iterate_image (e : X ≃ᵐ X) (k : ℕ) {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet (e^[k] '' A) := by
  rw [iterate_image_eq_symm_preimage]
  exact (measurable_iterate_equiv e.symm k) hA

private lemma measurable_inducedFun {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) :
    Measurable (fun b : S.base =>
      (⟨e^[S.ret b.1] b.1, (S.ret_spec b.1 b.2).1⟩ : S.base)) := by
  refine Measurable.subtype_mk ?_
  intro s hs
  have hpre :
      (fun b : S.base => e^[S.ret b.1] b.1) ⁻¹' s =
        ⋃ r ∈ Finset.Icc S.hMin S.hMax,
          {b : S.base | S.ret b.1 = r} ∩ {b : S.base | e^[r] b.1 ∈ s} := by
    ext b
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, Finset.mem_Icc]
    exact ⟨fun hb => ⟨S.ret b.1, S.ret_bounds b.1 b.2, rfl, hb⟩,
      fun ⟨_, _, hr, hb⟩ => hr ▸ hb⟩
  rw [hpre]
  refine Finset.measurableSet_biUnion _ fun r _ => MeasurableSet.inter ?_ ?_
  · exact (S.measurable_ret.comp measurable_subtype_coe) (measurableSet_singleton r)
  · exact ((measurable_iterate_equiv e r).comp measurable_subtype_coe) hs

private lemma bijective_inducedFun {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) :
    Bijective (fun b : S.base =>
      (⟨e^[S.ret b.1] b.1, (S.ret_spec b.1 b.2).1⟩ : S.base)) := by
  constructor
  · intro b₁ b₂ heq
    have hval : e^[S.ret b₁.1] b₁.1 = e^[S.ret b₂.1] b₂.1 := congrArg Subtype.val heq
    have hpos₁ : 0 < S.ret b₁.1 := lt_of_lt_of_le S.hMin_pos (S.ret_bounds b₁.1 b₁.2).1
    have hpos₂ : 0 < S.ret b₂.1 := lt_of_lt_of_le S.hMin_pos (S.ret_bounds b₂.1 b₂.2).1
    rcases le_total (S.ret b₁.1) (S.ret b₂.1) with hle | hle
    · have h1 : b₁.1 = e^[S.ret b₂.1 - S.ret b₁.1] b₂.1 := by
        have := congrArg (e.symm^[S.ret b₁.1]) hval
        rw [iterate_symm_iterate_cancel, iterate_sub_of_le e hle] at this
        exact this
      have hk : S.ret b₂.1 - S.ret b₁.1 = 0 := by
        by_contra hne
        exact (S.ret_spec b₂.1 b₂.2).2 _ (Nat.pos_of_ne_zero hne) (by omega) (h1 ▸ b₁.2)
      rw [hk] at h1; exact Subtype.ext h1
    · have h1 : b₂.1 = e^[S.ret b₁.1 - S.ret b₂.1] b₁.1 := by
        have := congrArg (e.symm^[S.ret b₂.1]) hval.symm
        rw [iterate_symm_iterate_cancel, iterate_sub_of_le e hle] at this
        exact this
      have hk : S.ret b₁.1 - S.ret b₂.1 = 0 := by
        by_contra hne
        exact (S.ret_spec b₁.1 b₁.2).2 _ (Nat.pos_of_ne_zero hne) (by omega) (h1 ▸ b₂.2)
      rw [hk] at h1; exact Subtype.ext h1.symm
  · intro y
    have hy_dom : e.symm y.1 ∈ S.dom := S.mapsTo_symm_dom (S.base_subset_dom y.2)
    obtain ⟨b, hb, k, hk, hkb⟩ := S.dom_covered (e.symm y.1) hy_dom
    have hsucc : e^[k + 1] b = y.1 := by
      rw [Function.iterate_succ_apply', hkb, e.apply_symm_apply]
    have hkeq : k + 1 = S.ret b := by
      by_contra hne
      exact (S.ret_spec b hb).2 (k + 1) (Nat.succ_pos k) (by omega) (hsucc ▸ y.2)
    refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
    simpa only [← hkeq] using hsucc

/-- The induced first-return measurable equivalence `S.base ≃ᵐ S.base` of a bounded-return tower
stage on a standard Borel space. -/
noncomputable def TowerStage.inducedEquiv [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X}
    {n : ℕ} (S : TowerStage e μ n) : S.base ≃ᵐ S.base :=
  have : StandardBorelSpace S.base := standardBorelSpace_base S
  (measurable_inducedFun S).measurableEquivOfBijective (bijective_inducedFun S)

/-- Pointwise evaluation of `TowerStage.inducedEquiv`. -/
@[simp]
theorem TowerStage.inducedEquiv_apply [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X}
    {n : ℕ} (S : TowerStage e μ n) (b : S.base) :
    (S.inducedEquiv b).1 = e^[S.ret b.1] b.1 := by
  unfold TowerStage.inducedEquiv
  rfl

/-- The normalized probability measure on `S.base` obtained by pulling back `μ` along the
inclusion `S.base ↪ X` and scaling by `(μ S.base)⁻¹`. -/
@[expose] noncomputable def TowerStage.baseProbMeasure {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) : Measure S.base :=
  (μ S.base)⁻¹ • (μ.comap Subtype.val)

/-- Evaluation of `S.baseProbMeasure` on a measurable subset `A ⊆ S.base`. -/
theorem TowerStage.baseProbMeasure_apply {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) {A : Set S.base} (hA : MeasurableSet A) :
    S.baseProbMeasure A = (μ S.base)⁻¹ * μ (Subtype.val '' A) := by
  simp only [TowerStage.baseProbMeasure, smul_apply, smul_eq_mul]
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun s hs => (measurableEmbedding_base S).measurableSet_image.mpr hs) μ hA]

/-- Measure of the image in `X` of a measurable subset of `S.base`. -/
theorem TowerStage.measure_image_val_eq {e : X ≃ᵐ X} {μ : Measure X} [IsFiniteMeasure μ] {n : ℕ}
    (S : TowerStage e μ n) {A : Set S.base} (hA : MeasurableSet A) :
    μ (Subtype.val '' A) = μ S.base * S.baseProbMeasure A := by
  rw [S.baseProbMeasure_apply hA, ← mul_assoc,
    ENNReal.mul_inv_cancel S.measure_base_pos.ne' (measure_ne_top μ S.base), one_mul]

/-- The normalized base measure `S.baseProbMeasure` is a probability measure whenever `μ` is a
finite measure. -/
theorem TowerStage.isProbabilityMeasure_baseProbMeasure {e : X ≃ᵐ X} {μ : Measure X}
    [IsFiniteMeasure μ] {n : ℕ} (S : TowerStage e μ n) :
    IsProbabilityMeasure S.baseProbMeasure := by
  refine ⟨?_⟩
  rw [S.baseProbMeasure_apply MeasurableSet.univ, Subtype.coe_image_univ,
    ENNReal.inv_mul_cancel S.measure_base_pos.ne' (measure_ne_top μ S.base)]

private lemma measure_image_iterate_eq {e : X ≃ᵐ X} {μ : Measure X}
    (hmp : MeasurePreserving e μ μ) (k : ℕ) {A : Set X} (hA : MeasurableSet A) :
    μ (e^[k] '' A) = μ A := by
  rw [iterate_image_eq_symm_preimage]
  exact ((hmp.symm e).iterate k).measure_preimage hA.nullMeasurableSet

/-- If `e` preserves `μ`, then the induced automorphism `S.inducedEquiv` preserves
`S.baseProbMeasure`. -/
theorem TowerStage.measurePreserving_inducedEquiv [StandardBorelSpace X] {e : X ≃ᵐ X}
    {μ : Measure X} (hmp : MeasurePreserving e μ μ) {n : ℕ} (S : TowerStage e μ n) :
    MeasurePreserving S.inducedEquiv S.baseProbMeasure S.baseProbMeasure := by
  refine ⟨S.inducedEquiv.measurable, ?_⟩
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply S.inducedEquiv.measurable hA]
  set B : Set S.base := S.inducedEquiv ⁻¹' A
  have hB : MeasurableSet B := S.inducedEquiv.measurable hA
  have hAeq : A = S.inducedEquiv '' B := (S.inducedEquiv.image_preimage A).symm
  rw [hAeq, S.baseProbMeasure_apply (S.inducedEquiv.measurableEmbedding.measurableSet_image.mpr hB),
    S.baseProbMeasure_apply hB]
  congr 1
  let slice : ℕ → Set S.base := fun r => B ∩ {b : S.base | S.ret b.1 = r}
  have hslice_m : ∀ r, MeasurableSet (slice r) := fun r =>
    hB.inter ((S.measurable_ret.comp measurable_subtype_coe) (measurableSet_singleton r))
  have hB_eq : B = ⋃ r ∈ Finset.Icc S.hMin S.hMax, slice r := by
    ext b
    simp only [slice, mem_iUnion, mem_inter_iff, mem_ofPred_eq, Finset.mem_Icc]
    exact ⟨fun hb => ⟨S.ret b.1, S.ret_bounds b.1 b.2, hb, rfl⟩, fun ⟨_, _, hb, _⟩ => hb⟩
  have hdisj : (Finset.Icc S.hMin S.hMax : Set ℕ).PairwiseDisjoint
      (fun r => Subtype.val '' slice r) := by
    intro r₁ _ r₂ _ hne
    change Disjoint (Subtype.val '' slice r₁) (Subtype.val '' slice r₂)
    rw [disjoint_left]
    rintro x ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, heq⟩
    have := Subtype.ext heq; subst this
    exact hne (hb₁.2.symm.trans hb₂.2)
  have himg_eq : Subtype.val '' (S.inducedEquiv '' B) =
      ⋃ r ∈ Finset.Icc S.hMin S.hMax, e^[r] '' (Subtype.val '' slice r) := by
    rw [hB_eq, image_iUnion₂, image_iUnion₂]
    refine iUnion₂_congr fun r _ => ?_
    ext x
    simp only [mem_image, slice, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨b, ⟨hb, hr⟩, rfl⟩, rfl⟩
      exact ⟨b.1, ⟨b, ⟨hb, hr⟩, rfl⟩, by simp [hr]⟩
    · rintro ⟨_, ⟨b, ⟨hb, hr⟩, rfl⟩, rfl⟩
      exact ⟨S.inducedEquiv b, ⟨b, ⟨hb, hr⟩, rfl⟩, by simp [hr]⟩
  have hdisj_img : (Finset.Icc S.hMin S.hMax : Set ℕ).PairwiseDisjoint
      (fun r => e^[r] '' (Subtype.val '' slice r)) := by
    intro r₁ _ r₂ _ hne
    change Disjoint (e^[r₁] '' (Subtype.val '' slice r₁)) (e^[r₂] '' (Subtype.val '' slice r₂))
    rw [disjoint_left]
    rintro x ⟨_, ⟨b₁, ⟨_, hr₁⟩, rfl⟩, rfl⟩ ⟨_, ⟨b₂, ⟨_, hr₂⟩, rfl⟩, heq⟩
    have hTb : S.inducedEquiv b₁ = S.inducedEquiv b₂ := Subtype.ext (by
      rw [TowerStage.inducedEquiv_apply, TowerStage.inducedEquiv_apply, hr₁, hr₂]
      exact heq.symm)
    have hb : b₁ = b₂ := S.inducedEquiv.injective hTb
    subst hb
    exact hne (hr₁.symm.trans hr₂)
  have hval_eq : Subtype.val '' B = ⋃ r ∈ Finset.Icc S.hMin S.hMax, Subtype.val '' slice r := by
    rw [hB_eq, image_iUnion₂]
  rw [himg_eq, hval_eq,
    measure_biUnion_finset hdisj_img (fun r _ =>
      measurableSet_iterate_image e r
        ((measurableEmbedding_base S).measurableSet_image.mpr (hslice_m r))),
    measure_biUnion_finset hdisj (fun r _ =>
      (measurableEmbedding_base S).measurableSet_image.mpr (hslice_m r))]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact (measure_image_iterate_eq hmp r
    ((measurableEmbedding_base S).measurableSet_image.mpr (hslice_m r))).symm

/-- If `e` is ergodic for `μ`, then the induced automorphism `S.inducedEquiv` is ergodic for
`S.baseProbMeasure`. -/
theorem TowerStage.ergodic_inducedEquiv [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X}
    [IsProbabilityMeasure μ] (herg : Ergodic e μ) {n : ℕ} (S : TowerStage e μ n) :
    Ergodic S.inducedEquiv S.baseProbMeasure := by
  have hTB_mp := S.measurePreserving_inducedEquiv herg.toMeasurePreserving
  refine ⟨hTB_mp, ⟨fun A hA hAinv => ?_⟩⟩
  obtain ⟨A₀, _, hA₀_m, hA₀_ae⟩ := hA.exists_measurable_subset_ae_eq
  have hA₀_inv : S.inducedEquiv ⁻¹' A₀ =ᵐ[S.baseProbMeasure] A₀ :=
    (hTB_mp.quasiMeasurePreserving.preimage_ae_eq hA₀_ae).trans (hAinv.trans hA₀_ae.symm)
  let N : Set S.base := symmDiff (S.inducedEquiv ⁻¹' A₀) A₀
  have hN_m : MeasurableSet N := (S.inducedEquiv.measurable hA₀_m).symmDiff hA₀_m
  have hN_zero : S.baseProbMeasure N = 0 :=
    measure_union_null (MeasureTheory.ae_eq_set.mp hA₀_inv).1 (MeasureTheory.ae_eq_set.mp hA₀_inv).2
  let lift : Set X :=
    ⋃ r ∈ Finset.Icc S.hMin S.hMax,
      ⋃ k ∈ Finset.range r, e^[k] '' (Subtype.val '' A₀ ∩ S.ret ⁻¹' {r})
  have hlift_m : MeasurableSet lift :=
    Finset.measurableSet_biUnion _ fun r _ => Finset.measurableSet_biUnion _ fun k _ =>
      measurableSet_iterate_image e k
        (((measurableEmbedding_base S).measurableSet_image.mpr hA₀_m).inter
          (S.measurable_ret (measurableSet_singleton r)))
  have hmem_lift : ∀ x : X, x ∈ lift ↔ ∃ b ∈ A₀, ∃ k < S.ret b.1, e^[k] b.1 = x := by
    intro x
    simp only [lift, mem_iUnion, mem_image, mem_inter_iff, mem_preimage, mem_singleton_iff,
      Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨r, _, k, hk, _, ⟨⟨b, hb, rfl⟩, rfl⟩, rfl⟩; exact ⟨b, hb, k, hk, rfl⟩
    · rintro ⟨b, hb, k, hk, rfl⟩
      exact ⟨S.ret b.1, S.ret_bounds b.1 b.2, k, hk, b.1, ⟨⟨b, hb, rfl⟩, rfl⟩, rfl⟩
  have hcol_iff : ∀ (b : S.base) {k : ℕ}, k < S.ret b.1 → (e^[k] b.1 ∈ lift ↔ b ∈ A₀) := by
    intro b k hk
    rw [hmem_lift]
    constructor
    · rintro ⟨b', hb', k', hk', hEq⟩
      have ⟨hbeq, _⟩ := TowerStage.eq_of_ret_columns_eq e S.base S.ret S.ret_spec
        b'.2 b.2 hk' hk hEq
      exact (Subtype.ext hbeq : b' = b) ▸ hb'
    · intro hb; exact ⟨b, hb, k, hk, rfl⟩
  let badX : Set X := S.domᶜ ∪ ⋃ r ∈ Finset.Icc S.hMin S.hMax, e^[r - 1] '' (Subtype.val '' N)
  have hbadX_zero : μ badX = 0 := by
    refine measure_union_null S.measure_dom_compl
      ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun r _ => ?_)
    rw [measure_image_iterate_eq herg.toMeasurePreserving (r - 1)
      ((measurableEmbedding_base S).measurableSet_image.mpr hN_m),
      S.measure_image_val_eq hN_m, hN_zero, mul_zero]
  have hsymm_sub : symmDiff (e ⁻¹' lift) lift ⊆ badX := by
    intro x hx
    by_cases hdom : x ∈ S.dom
    · right
      obtain ⟨b₀, hb₀, k, hk, rfl⟩ := S.dom_covered x hdom
      let b : S.base := ⟨b₀, hb₀⟩
      have hk' : k < S.ret b.1 := hk
      have hx_iff : e^[k] b.1 ∈ lift ↔ b ∈ A₀ := hcol_iff b hk'
      by_cases hlt : k + 1 < S.ret b.1
      · have hex_iff : e (e^[k] b.1) ∈ lift ↔ b ∈ A₀ := by
          rw [← Function.iterate_succ_apply' e k b.1]; exact hcol_iff b hlt
        exact False.elim (by
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2 (hx_iff.mpr (hex_iff.mp h1))
          · exact h2 (hex_iff.mpr (hx_iff.mp h1)))
      · have heq : k + 1 = S.ret b.1 := by omega
        have hex_iff : e (e^[k] b.1) ∈ lift ↔ S.inducedEquiv b ∈ A₀ := by
          have h1 : e (e^[k] b.1) = e^[0] (S.inducedEquiv b).1 := by
            simp only [Function.iterate_zero_apply, TowerStage.inducedEquiv_apply, ← heq,
              Function.iterate_succ_apply']
          rw [h1]
          exact hcol_iff (S.inducedEquiv b)
            (lt_of_lt_of_le S.hMin_pos (S.ret_bounds _ (S.inducedEquiv b).2).1)
        have hbN : b ∈ N := by
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hex_iff.mp h1, fun hb => h2 (hx_iff.mpr hb)⟩
          · exact Or.inr ⟨hx_iff.mp h1, fun hb => h2 (hex_iff.mpr hb)⟩
        refine mem_iUnion₂.mpr ⟨S.ret b.1, Finset.mem_Icc.mpr (S.ret_bounds b.1 b.2),
          b.1, ⟨b, hbN, rfl⟩, by rw [show S.ret b.1 - 1 = k by omega]⟩
    · exact Or.inl hdom
  have hlift_ae_inv : e ⁻¹' lift =ᵐ[μ] lift := by
    have h0 : μ (symmDiff (e ⁻¹' lift) lift) = 0 := measure_mono_null hsymm_sub hbadX_zero
    exact MeasureTheory.ae_eq_set.mpr
      ⟨measure_mono_null subset_union_left h0, measure_mono_null subset_union_right h0⟩
  have hA₀_sub : Subtype.val '' A₀ ⊆ lift := by
    rintro _ ⟨b, hb, rfl⟩
    exact (hcol_iff b (lt_of_lt_of_le S.hMin_pos (S.ret_bounds b.1 b.2).1)).mpr hb
  have hA₀c_sub : Subtype.val '' A₀ᶜ ⊆ liftᶜ := by
    rintro _ ⟨b, hb, rfl⟩ hmem
    exact hb ((hcol_iff b (lt_of_lt_of_le S.hMin_pos (S.ret_bounds b.1 b.2).1)).mp hmem)
  rw [Filter.eventuallyEmptyOrUniv_iff]
  rcases herg.toPreErgodic.ae_empty_or_univ hlift_m.nullMeasurableSet hlift_ae_inv with h0 | h1
  · right
    have hμ0 : μ lift = 0 := by simpa using h0
    have hB0 : S.baseProbMeasure A₀ = 0 := by
      rw [S.baseProbMeasure_apply hA₀_m, measure_mono_null hA₀_sub hμ0, mul_zero]
    have hae0 : ∀ᵐ b ∂S.baseProbMeasure, b ∉ A₀ := measure_eq_zero_iff_ae_notMem.mp hB0
    filter_upwards [hae0, hA₀_ae] with b hb0 heq
    exact fun hb => hb0 (heq.mpr hb)
  · left
    have hμ1 : μ liftᶜ = 0 := by simpa [MeasureTheory.ae_eq_univ] using h1
    have hB1 : S.baseProbMeasure A₀ᶜ = 0 := by
      rw [S.baseProbMeasure_apply hA₀_m.compl, measure_mono_null hA₀c_sub hμ1, mul_zero]
    have hae1 : ∀ᵐ b ∂S.baseProbMeasure, b ∈ A₀ := by
      rw [ae_iff]; exact hB1
    filter_upwards [hae1, hA₀_ae] with b hb1 heq
    exact heq.mp hb1

/-- If `e` is ergodic and aperiodic for `μ` on a standard Borel probability space, then the
induced automorphism `S.inducedEquiv` is aperiodic (`MeasureTheory.IsAperiodic`) for
`S.baseProbMeasure`. -/
theorem TowerStage.isAperiodic_inducedEquiv [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X}
    [IsProbabilityMeasure μ] (herg : Ergodic e μ)
    (hap : RokhlinTowerUniformPartitions.IsAperiodic e μ) {n : ℕ}
    (S : TowerStage e μ n) :
    MeasureTheory.IsAperiodic S.inducedEquiv S.baseProbMeasure := by
  have : StandardBorelSpace S.base := standardBorelSpace_base S
  have : IsProbabilityMeasure S.baseProbMeasure := S.isProbabilityMeasure_baseProbMeasure
  have hnull : NullSingletonClass S.baseProbMeasure := ⟨fun b => by
    rw [S.baseProbMeasure_apply (measurableSet_singleton b), image_singleton,
      measure_singleton_eq_zero_of_isAperiodic e μ herg.toMeasurePreserving hap b.1, mul_zero]⟩
  have : IsAtomless S.baseProbMeasure := isAtomless_iff_nullSingletonClass.mpr hnull
  exact Ergodic.isAperiodic (S.ergodic_inducedEquiv herg)

end InducedSystem

/-! ### 3. Cumulative return times, Frobenius block families, and good base sets -/

section CumulativeAndFrobenius

variable {X : Type*} [MeasurableSpace X]

/-- The `m`-step cumulative return time along the induced base automorphism `S.inducedEquiv`. -/
@[expose] noncomputable def TowerStage.retSum [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X}
    {n : ℕ} (S : TowerStage e μ n) (m : ℕ) (b : S.base) : ℕ :=
  ∑ j ∈ Finset.range m, S.ret ((S.inducedEquiv^[j] b).1)

/-- The `0`-step cumulative return time is `0`. -/
theorem TowerStage.retSum_zero [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) (b : S.base) : S.retSum 0 b = 0 := by
  simp [TowerStage.retSum]

/-- Recurrence relation for the `(m + 1)`-step cumulative return time. -/
theorem TowerStage.retSum_succ [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) (m : ℕ) (b : S.base) :
    S.retSum (m + 1) b = S.retSum m b + S.ret ((S.inducedEquiv^[m] b).1) :=
  Finset.sum_range_succ _ m

private lemma retSum_succ' [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) (m : ℕ) (b : S.base) :
    S.retSum (m + 1) b = S.ret b.1 + S.retSum m (S.inducedEquiv b) := by
  unfold TowerStage.retSum
  rw [Finset.sum_range_succ', add_comm]
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply]

/-- Iterating `e` by `S.retSum m b` equals the `m`-th iterate of `S.inducedEquiv`. -/
theorem TowerStage.iterate_retSum [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) :
    ∀ (m : ℕ) (b : S.base), e^[S.retSum m b] b.1 = (S.inducedEquiv^[m] b).1
  | 0, b => by simp [TowerStage.retSum]
  | m + 1, b => by
    rw [S.retSum_succ, add_comm, Function.iterate_add_apply, S.iterate_retSum m b,
      ← TowerStage.inducedEquiv_apply, Function.iterate_succ_apply' S.inducedEquiv m b]

/-- Uniform linear bounds `m * S.hMin ≤ S.retSum m b ≤ m * S.hMax`. -/
theorem TowerStage.retSum_bounds [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) (m : ℕ) (b : S.base) :
    m * S.hMin ≤ S.retSum m b ∧ S.retSum m b ≤ m * S.hMax := by
  induction m with
  | zero => simp [TowerStage.retSum]
  | succ m ih =>
    rw [S.retSum_succ]
    have hb := S.ret_bounds _ (S.inducedEquiv^[m] b).2
    constructor <;> nlinarith

/-- Monotonicity of `S.retSum m b` in `m`. -/
theorem TowerStage.retSum_mono [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (b : S.base) :
    S.retSum m₁ b ≤ S.retSum m₂ b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- Measurability of the `m`-step cumulative return time `S.retSum m`. -/
theorem TowerStage.measurable_retSum [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) (m : ℕ) : Measurable (S.retSum m) := by
  unfold TowerStage.retSum
  exact Finset.measurable_sum _ fun j _ =>
    S.measurable_ret.comp (measurable_subtype_coe.comp (measurable_iterate_equiv S.inducedEquiv j))

private noncomputable def retList [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) : ℕ → S.base → List ℕ
  | 0, _ => []
  | m + 1, b => S.ret b.1 :: retList S m (S.inducedEquiv b)

private lemma retList_sum [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) :
    ∀ (m : ℕ) (b : S.base), (retList S m b).sum = S.retSum m b
  | 0, b => by simp [retList, TowerStage.retSum]
  | m + 1, b => by
    rw [retList, List.sum_cons, retList_sum S m (S.inducedEquiv b), retSum_succ']

private lemma mem_columnSet_itineraryBlocks_retList [StandardBorelSpace X] {e : X ≃ᵐ X}
    {μ : Measure X} {n : ℕ} (S : TowerStage e μ n) :
    ∀ (m : ℕ) (b : S.base) (p : Σ d : ℕ, Fin d → (Fin (n + 1) → Bool)),
      p ∈ itineraryBlocks e S.part b.1 (retList S m b) → p ∈ S.columnSet
  | 0, _, _, hp => by simp [retList, itineraryBlocks] at hp
  | m + 1, b, p, hp => by
    simp only [retList, itineraryBlocks, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨b.1, b.2, rfl⟩
    · rw [← TowerStage.inducedEquiv_apply] at hp'
      exact mem_columnSet_itineraryBlocks_retList S m (S.inducedEquiv b) p hp'

/-- Dropping the appended coordinate from a cumulative-return itinerary word produces a word in
the concatenation monoid generated by `S.columnSet`. -/
theorem TowerStage.isConcatOf_init_itineraryWord_retSum [StandardBorelSpace X] {e : X ≃ᵐ X}
    {μ : Measure X} {n : ℕ} (S : TowerStage e μ n) (A : X → Bool) (m : ℕ) (b : S.base) :
    IsConcatOf S.columnSet
      (fun i : Fin (S.retSum m b) =>
        Fin.init (itineraryWord e
          (fun x => (Fin.snoc (S.part x) (A x) : Fin (n + 2) → Bool))
          (S.retSum m b) b.1 i)) := by
  let ds := retList S m b
  have hsum : ds.sum = S.retSum m b := retList_sum S m b
  refine ⟨itineraryBlocks e S.part b.1 ds,
    fun p hp => mem_columnSet_itineraryBlocks_retList S m b p hp,
    (totalLen_itineraryBlocks e S.part b.1 ds).trans hsum, fun i => ?_⟩
  dsimp only
  have hinit : Fin.init (itineraryWord e
      (fun x => (Fin.snoc (S.part x) (A x) : Fin (n + 2) → Bool))
      (S.retSum m b) b.1 i) = itineraryWord e S.part ds.sum b.1 ⟨i.1, hsum.symm ▸ i.2⟩ := by
    rw [itineraryWord_apply, itineraryWord_apply, Fin.init_snoc]
  rw [hinit, itineraryWord_concat_columns]

private lemma measurable_snoc_part {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) {A : X → Bool} (hA : Measurable A) :
    Measurable (fun x => (Fin.snoc (S.part x) (A x) : Fin (n + 2) → Bool)) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using hA
  · have hfun : (fun x => (Fin.snoc (S.part x) (A x) : Fin (n + 2) → Bool) j.castSucc) =
        (fun f : Fin (n + 1) → Bool => f j) ∘ S.part := by
      funext x; simp [Fin.snoc_castSucc]
    rw [hfun]
    exact (measurable_pi_apply j).comp S.measurable_part

private lemma ae_base_of_ae {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ b ∂S.baseProbMeasure, P b.1 := by
  rw [ae_iff] at hP ⊢
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null hP
  refine measure_mono_null (t := Subtype.val ⁻¹' N) (fun b hb => hNsub hb) ?_
  rw [S.baseProbMeasure_apply (measurable_subtype_coe hNm)]
  rw [measure_mono_null (image_preimage_subset _ _) hN0, mul_zero]

private lemma ae_tendsto_subwordFreq_retSum [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X}
    [IsProbabilityMeasure μ] (herg : Ergodic e μ) {n : ℕ} (S : TowerStage e μ n)
    (π_tilde : X → (Fin (n + 2) → Bool)) (hπ : Measurable π_tilde)
    (L : ℕ) (w : Fin L → (Fin (n + 2) → Bool)) :
    ∀ᵐ b ∂S.baseProbMeasure,
      Tendsto (fun m => subwordFreq (itineraryWord e π_tilde (S.retSum m b) b.1) w)
        atTop (𝓝 (μ.real (wordCylinder e π_tilde L w))) := by
  have hae := ae_base_of_ae S (ae_tendsto_wordFreq e μ herg π_tilde hπ L w)
  filter_upwards [hae] with b hb
  have hret_inf : Tendsto (fun m => S.retSum m b) atTop atTop :=
    tendsto_atTop_mono (fun m => le_trans (Nat.le_mul_of_pos_right m S.hMin_pos)
      (S.retSum_bounds m b).1) tendsto_id
  have hwf : Tendsto (fun m => wordFreq e π_tilde L w (S.retSum m b) b.1)
      atTop (𝓝 (μ.real (wordCylinder e π_tilde L w))) := hb.comp hret_inf
  have hdiff : Tendsto (fun m => subwordFreq (itineraryWord e π_tilde (S.retSum m b) b.1) w -
      wordFreq e π_tilde L w (S.retSum m b) b.1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun m : ℕ => (L : ℝ) / (m : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      rw [Real.norm_eq_abs, abs_sub_comm]
      have hpos : 0 < S.retSum m b :=
        lt_of_lt_of_le (Nat.mul_pos hm S.hMin_pos) (S.retSum_bounds m b).1
      have hle : (m : ℝ) ≤ (S.retSum m b : ℝ) := by
        exact_mod_cast le_trans (Nat.le_mul_of_pos_right m S.hMin_pos) (S.retSum_bounds m b).1
      exact le_trans (abs_wordFreq_sub_subwordFreq_le e π_tilde L w (S.retSum m b) hpos b.1)
        (div_le_div_of_nonneg_left (Nat.cast_nonneg L) (Nat.cast_pos.mpr hm) hle)
    · simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
        (tendsto_const_nhds (x := (L : ℝ))).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa only [sub_add_cancel, zero_add] using hdiff.add hwf

private lemma ae_frequently_ret [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X}
    [IsProbabilityMeasure μ] (herg : Ergodic e μ) {n : ℕ} (S : TowerStage e μ n)
    (r : ℕ) (hr : 0 < μ (S.base ∩ S.ret ⁻¹' {r})) :
    ∀ᵐ b ∂S.baseProbMeasure, ∀ q : ℕ, ∃ m ≥ q, S.ret ((S.inducedEquiv^[m] b).1) = r := by
  have : IsProbabilityMeasure S.baseProbMeasure := S.isProbabilityMeasure_baseProbMeasure
  let Er : Set S.base := {b : S.base | S.ret b.1 = r}
  have hEr_m : MeasurableSet Er :=
    (S.measurable_ret.comp measurable_subtype_coe) (measurableSet_singleton r)
  have hEr_pos : 0 < S.baseProbMeasure Er := by
    rw [S.baseProbMeasure_apply hEr_m]
    have himg : Subtype.val '' Er = S.base ∩ S.ret ⁻¹' {r} := by
      ext x; simp only [Er, mem_image, mem_ofPred_eq, mem_inter_iff, mem_preimage,
        mem_singleton_iff]
      exact ⟨fun ⟨b, hb, hx⟩ => hx ▸ ⟨b.2, hb⟩, fun ⟨hx, hr'⟩ => ⟨⟨x, hx⟩, hr', rfl⟩⟩
    rw [himg]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top μ S.base)) hr.ne'
  have hfut : S.baseProbMeasure (⋃ k : ℕ, (S.inducedEquiv^[k + 1]) ⁻¹' Er) = 1 :=
    measure_iUnion_future_eq_one S.inducedEquiv S.baseProbMeasure (S.ergodic_inducedEquiv herg)
      Er hEr_m hEr_pos
  have hfut_m : MeasurableSet (⋃ k : ℕ, (S.inducedEquiv^[k + 1]) ⁻¹' Er) :=
    MeasurableSet.iUnion fun k => (measurable_iterate_equiv S.inducedEquiv (k + 1)) hEr_m
  rw [ae_all_iff]
  intro q
  have hpre : S.baseProbMeasure
      ((S.inducedEquiv^[q]) ⁻¹' (⋃ k : ℕ, (S.inducedEquiv^[k + 1]) ⁻¹' Er)) = 1 := by
    rw [((S.measurePreserving_inducedEquiv herg.toMeasurePreserving).iterate q).measure_preimage
      hfut_m.nullMeasurableSet, hfut]
  have hcompl : S.baseProbMeasure
      (((S.inducedEquiv^[q]) ⁻¹' (⋃ k : ℕ, (S.inducedEquiv^[k + 1]) ⁻¹' Er))ᶜ) = 0 := by
    rw [prob_compl_eq_zero_iff (measurable_iterate_equiv S.inducedEquiv q hfut_m)]
    exact hpre
  filter_upwards [compl_mem_ae_iff.mpr hcompl] with b hb
  rw [compl_compl, mem_preimage, mem_iUnion] at hb
  obtain ⟨k, hk⟩ := hb
  refine ⟨k + 1 + q, by omega, ?_⟩
  simpa only [Er, mem_preimage, mem_ofPred_eq, Function.iterate_add_apply] using hk

/-- **Frobenius coprime good-block family**: for an ergodic automorphism `e`, a stage `S`, and a
measurable binary map `A`, there exists `F ≥ 1` such that every length `R ≥ F` is realized by a
word `v : Fin R → (Fin (n + 2) → Bool)` whose projection `Fin.init ∘ v` lies in the concatenation
monoid generated by `S.columnSet` and whose subword frequencies approximate cylinder measures of
`π_tilde x := Fin.snoc (S.part x) (A x)` within `δ` for all lengths `L ≤ n + 2`. -/
theorem TowerStage.exists_frobWord_family [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X}
    [IsProbabilityMeasure μ] (herg : Ergodic e μ) {n : ℕ} (S : TowerStage e μ n)
    (A : X → Bool) (hA : Measurable A) (δ : ℝ) (hδ : 0 < δ) :
    let π_tilde : X → (Fin (n + 2) → Bool) := fun x => Fin.snoc (S.part x) (A x)
    ∃ F : ℕ, 1 ≤ F ∧ ∀ R : ℕ, F ≤ R →
      ∃ v : Fin R → (Fin (n + 2) → Bool),
        IsConcatOf S.columnSet (fun i : Fin R => Fin.init (v i)) ∧
        ∀ L ≤ n + 2, ∀ w : Fin L → (Fin (n + 2) → Bool),
          |subwordFreq v w - μ.real (wordCylinder e π_tilde L w)| ≤ δ := by
  intro π_tilde
  have : IsProbabilityMeasure S.baseProbMeasure := S.isProbabilityMeasure_baseProbMeasure
  have hπ : Measurable π_tilde := measurable_snoc_part S hA
  classical
  let posRet : Finset ℕ :=
    (Finset.Icc S.hMin S.hMax).filter fun r => 0 < μ (S.base ∩ S.ret ⁻¹' {r})
  have hposRet_gcd : posRet.gcd id = 1 := by
    refine S.gcd_pos_ret (posRet.gcd id) fun r hr => ?_
    have hne : (S.base ∩ S.ret ⁻¹' {r}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hr
      exact lt_irrefl 0 hr
    obtain ⟨x, hx, hxr⟩ := hne
    exact Finset.gcd_dvd (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr (hxr ▸ S.ret_bounds x hx), hr⟩)
  have hae_freq : ∀ᵐ b ∂S.baseProbMeasure,
      ∀ (L : Fin (n + 3)) (w : Fin L.1 → (Fin (n + 2) → Bool)),
        Tendsto (fun m => subwordFreq (itineraryWord e π_tilde (S.retSum m b) b.1) w)
          atTop (𝓝 (μ.real (wordCylinder e π_tilde L.1 w))) := by
    rw [ae_all_iff]; intro L; rw [ae_all_iff]; intro w
    exact ae_tendsto_subwordFreq_retSum herg S π_tilde hπ L.1 w
  have hae_ret : ∀ᵐ b ∂S.baseProbMeasure,
      ∀ r ∈ posRet, ∀ q : ℕ, ∃ m ≥ q, S.ret ((S.inducedEquiv^[m] b).1) = r := by
    have h1 : ∀ᵐ b ∂S.baseProbMeasure,
        ∀ r ∈ (posRet : Set ℕ), ∀ q : ℕ, ∃ m ≥ q, S.ret ((S.inducedEquiv^[m] b).1) = r := by
      rw [ae_ball_iff posRet.countable_toSet]
      intro r hr
      exact ae_frequently_ret herg S r (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
    filter_upwards [h1] with b hb r hr using hb r (Finset.mem_coe.mpr hr)
  obtain ⟨y, hy_freq, hy_ret⟩ := (hae_freq.and hae_ret).exists
  obtain ⟨q₁, hq₁⟩ := exists_nat_gt ((n + 2 : ℝ) / ((δ / 2) * (S.hMin : ℝ)))
  have hfreq_ev : ∀ᶠ m in atTop,
      ∀ (L : Fin (n + 3)) (w : Fin L.1 → (Fin (n + 2) → Bool)),
        |subwordFreq (itineraryWord e π_tilde (S.retSum m y) y.1) w -
          μ.real (wordCylinder e π_tilde L.1 w)| ≤ δ / 2 := by
    rw [eventually_all]; intro L; rw [eventually_all]; intro w
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp (hy_freq L w)) (δ / 2) (half_pos hδ)
    exact eventually_atTop.mpr ⟨M₀, fun m hm => le_of_lt (by
      simpa only [Real.dist_eq] using hM₀ m hm)⟩
  obtain ⟨q₂, hq₂⟩ := eventually_atTop.mp hfreq_ev
  let q : ℕ := max 1 (max q₁ q₂)
  have hq1 : 1 ≤ q := le_max_left _ _
  have hq_err : (n + 2 : ℝ) / ((q * S.hMin : ℕ) : ℝ) ≤ δ / 2 := by
    have hq_gt : (n + 2 : ℝ) / ((δ / 2) * (S.hMin : ℝ)) < (q : ℝ) :=
      lt_of_lt_of_le hq₁ (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hMin_pos : (0 : ℝ) < (S.hMin : ℝ) := Nat.cast_pos.mpr S.hMin_pos
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    rw [Nat.cast_mul, div_le_iff₀ (mul_pos hq_pos hMin_pos)]
    rw [div_lt_iff₀ (mul_pos (half_pos hδ) hMin_pos)] at hq_gt
    nlinarith
  have hm_ex : ∀ r ∈ posRet, ∃ m ≥ q, S.ret ((S.inducedEquiv^[m] y).1) = r :=
    fun r hr => hy_ret r hr q
  let mOf : ℕ → ℕ := fun r =>
    if hr : r ∈ posRet then Classical.choose (hm_ex r hr) else q
  have hmOf_ge : ∀ r ∈ posRet, q ≤ mOf r := fun r hr => by
    simp only [mOf, dite_eq_left, hr]; exact (Classical.choose_spec (hm_ex r hr)).1
  have hmOf_eq : ∀ r ∈ posRet, S.ret ((S.inducedEquiv^[mOf r] y).1) = r := fun r hr => by
    simp only [mOf, dite_eq_left, hr]; exact (Classical.choose_spec (hm_ex r hr)).2
  let I : Finset ℕ := posRet.biUnion fun r => {mOf r, mOf r + 1}
  let u : ℕ → Σ d : ℕ, Fin d → (Fin (n + 2) → Bool) :=
    fun m => ⟨S.retSum m y, itineraryWord e π_tilde (S.retSum m y) y.1⟩
  have hI_ge : ∀ m ∈ I, q ≤ m := by
    intro m hm
    obtain ⟨r, hr, hmr⟩ := Finset.mem_biUnion.mp hm
    rw [Finset.mem_insert, Finset.mem_singleton] at hmr
    have := hmOf_ge r hr
    omega
  have hI_gcd : I.gcd (fun m => (u m).1) = 1 := by
    have hdvd_pos : ∀ r ∈ posRet, I.gcd (fun m => (u m).1) ∣ r := by
      intro r hr
      have hd1 : I.gcd (fun m => (u m).1) ∣ S.retSum (mOf r) y :=
        Finset.gcd_dvd (Finset.mem_biUnion.mpr ⟨r, hr, by simp⟩)
      have hd2 : I.gcd (fun m => (u m).1) ∣ S.retSum (mOf r + 1) y :=
        Finset.gcd_dvd (Finset.mem_biUnion.mpr ⟨r, hr, by simp⟩)
      rw [S.retSum_succ, hmOf_eq r hr] at hd2
      exact (Nat.dvd_add_right hd1).mp hd2
    have hdvd1 : I.gcd (fun m => (u m).1) ∣ posRet.gcd id := Finset.dvd_gcd hdvd_pos
    rw [hposRet_gcd] at hdvd1
    exact Nat.eq_one_of_dvd_one hdvd1
  obtain ⟨F, hF1, hF⟩ := exists_frobenius_word_of_coprime_good_blocks I u (n + 2) (q * S.hMin)
    (fun L w => μ.real (wordCylinder e π_tilde L w)) (δ / 2)
    (Nat.mul_pos hq1 S.hMin_pos) (half_pos hδ).le
    (fun L _ w => ⟨measureReal_nonneg, measureReal_le_one_prob _⟩)
    (fun m hm => le_trans (Nat.mul_le_mul_right S.hMin (hI_ge m hm)) (S.retSum_bounds m y).1)
    hI_gcd
    (fun m hm L hL w => hq₂ m (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (hI_ge m hm)) ⟨L, Nat.lt_succ_of_le hL⟩ w)
  refine ⟨F, hF1, fun R hR => ?_⟩
  obtain ⟨v, hv_cat, hv_freq⟩ := hF R hR
  refine ⟨v, ?_, fun L hL w => ?_⟩
  · refine (hv_cat.map_letter Fin.init).trans ?_
    rintro _ ⟨_, ⟨m, _, rfl⟩, rfl⟩
    exact S.isConcatOf_init_itineraryWord_retSum A m y
  · have := hv_freq L hL w
    push_cast at hq_err this ⊢
    linarith

/-- Base points whose length-`S.retSum M b` and length-`S.retSum (M + 1) b` itineraries under
`π_tilde` both approximate cylinder measures within `δ` for all lengths `L ≤ n + 2`. -/
@[expose] def TowerStage.goodBaseSet [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : TowerStage e μ n) (π_tilde : X → (Fin (n + 2) → Bool)) (δ : ℝ) (M : ℕ) :
    Set S.base :=
  {b : S.base | ∀ (L : Fin (n + 3)) (w : Fin L.1 → (Fin (n + 2) → Bool)),
    |subwordFreq (itineraryWord e π_tilde (S.retSum M b) b.1) w -
      μ.real (wordCylinder e π_tilde L.1 w)| ≤ δ ∧
    |subwordFreq (itineraryWord e π_tilde (S.retSum (M + 1) b) b.1) w -
      μ.real (wordCylinder e π_tilde L.1 w)| ≤ δ}

private lemma measurableSet_subwordFreq_retSum_le [StandardBorelSpace X] {e : X ≃ᵐ X}
    {μ : Measure X} {n : ℕ} (S : TowerStage e μ n)
    (π_tilde : X → (Fin (n + 2) → Bool)) (hπ : Measurable π_tilde)
    (m L : ℕ) (w : Fin L → (Fin (n + 2) → Bool)) (c δ : ℝ) :
    MeasurableSet {b : S.base |
      |subwordFreq (itineraryWord e π_tilde (S.retSum m b) b.1) w - c| ≤ δ} := by
  have heq :
      {b : S.base | |subwordFreq (itineraryWord e π_tilde (S.retSum m b) b.1) w - c| ≤ δ} =
        ⋃ R ∈ Finset.Icc (m * S.hMin) (m * S.hMax),
          {b : S.base | S.retSum m b = R} ∩
          {b : S.base | |subwordFreq (itineraryWord e π_tilde R b.1) w - c| ≤ δ} := by
    ext b
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, Finset.mem_Icc]
    exact ⟨fun hb => ⟨S.retSum m b, S.retSum_bounds m b, rfl, hb⟩,
      fun ⟨_, _, hR, hb⟩ => hR ▸ hb⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun R _ => MeasurableSet.inter ?_ ?_
  · exact S.measurable_retSum m (measurableSet_singleton R)
  · have hword : Measurable (fun b : S.base => itineraryWord e π_tilde R b.1) :=
      Measurable.of_eval fun i : Fin R =>
        hπ.comp ((measurable_iterate_equiv e i.1).comp measurable_subtype_coe)
    exact hword (MeasurableSet.of_discrete (s := {u : Fin R → (Fin (n + 2) → Bool) |
      |subwordFreq u w - c| ≤ δ}))

/-- Measurability of `S.goodBaseSet π_tilde δ M`. -/
theorem TowerStage.measurableSet_goodBaseSet [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X}
    {n : ℕ} (S : TowerStage e μ n) (π_tilde : X → (Fin (n + 2) → Bool))
    (hπ : Measurable π_tilde) (δ : ℝ) (M : ℕ) :
    MeasurableSet (S.goodBaseSet π_tilde δ M) := by
  have heq : S.goodBaseSet π_tilde δ M =
      ⋂ L : Fin (n + 3), ⋂ w : Fin L.1 → (Fin (n + 2) → Bool),
        ({b : S.base | |subwordFreq (itineraryWord e π_tilde (S.retSum M b) b.1) w -
            μ.real (wordCylinder e π_tilde L.1 w)| ≤ δ} ∩
         {b : S.base | |subwordFreq (itineraryWord e π_tilde (S.retSum (M + 1) b) b.1) w -
            μ.real (wordCylinder e π_tilde L.1 w)| ≤ δ}) := by
    ext b; simp [TowerStage.goodBaseSet]
  rw [heq]
  refine MeasurableSet.iInter fun L => MeasurableSet.iInter fun w => MeasurableSet.inter ?_ ?_
  · exact measurableSet_subwordFreq_retSum_le S π_tilde hπ M L.1 w _ δ
  · exact measurableSet_subwordFreq_retSum_le S π_tilde hπ (M + 1) L.1 w _ δ

/-- For any threshold `Mmin` and tolerances `δ, η > 0`, there exists `M ≥ max 1 Mmin` such that
`(S.goodBaseSet π_tilde δ M)ᶜ` has `S.baseProbMeasure`-measure strictly less than `η`. -/
theorem TowerStage.exists_good_alpern_height [StandardBorelSpace X] {e : X ≃ᵐ X} {μ : Measure X}
    [IsProbabilityMeasure μ] (herg : Ergodic e μ) {n : ℕ} (S : TowerStage e μ n)
    (π_tilde : X → (Fin (n + 2) → Bool)) (hπ : Measurable π_tilde)
    (Mmin : ℕ) (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ M : ℕ, max 1 Mmin ≤ M ∧ S.baseProbMeasure.real (S.goodBaseSet π_tilde δ M)ᶜ < η := by
  have : IsProbabilityMeasure S.baseProbMeasure := S.isProbabilityMeasure_baseProbMeasure
  let tail : ℕ → Set S.base := fun M =>
    ⋂ m ≥ M, ⋂ L : Fin (n + 3), ⋂ w : Fin L.1 → (Fin (n + 2) → Bool),
      {b : S.base | |subwordFreq (itineraryWord e π_tilde (S.retSum m b) b.1) w -
        μ.real (wordCylinder e π_tilde L.1 w)| ≤ δ}
  have htail_m : ∀ M, MeasurableSet (tail M) := fun M =>
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun L => MeasurableSet.iInter fun w =>
        measurableSet_subwordFreq_retSum_le S π_tilde hπ m L.1 w _ δ
  have htail_sub : ∀ M, tail M ⊆ S.goodBaseSet π_tilde δ M := fun M b hb L w => by
    simp only [tail, mem_iInter, mem_ofPred_eq] at hb
    exact ⟨hb M le_rfl L w, hb (M + 1) (Nat.le_succ M) L w⟩
  have hanti : Antitone (fun M => (tail M)ᶜ) := fun M₁ M₂ hle =>
    compl_subset_compl.mpr fun b hb => by
      simp only [tail, mem_iInter, mem_ofPred_eq] at hb ⊢
      exact fun m hm L w => hb m (le_trans hle hm) L w
  have hae_all : ∀ᵐ b ∂S.baseProbMeasure,
      ∀ (L : Fin (n + 3)) (w : Fin L.1 → (Fin (n + 2) → Bool)),
        Tendsto (fun m => subwordFreq (itineraryWord e π_tilde (S.retSum m b) b.1) w)
          atTop (𝓝 (μ.real (wordCylinder e π_tilde L.1 w))) := by
    rw [ae_all_iff]; intro L; rw [ae_all_iff]; intro w
    exact ae_tendsto_subwordFreq_retSum herg S π_tilde hπ L.1 w
  have hiInter_zero : S.baseProbMeasure (⋂ M, (tail M)ᶜ) = 0 := by
    rw [← compl_iUnion]
    have hae_mem : ∀ᵐ b ∂S.baseProbMeasure, b ∈ ⋃ M, tail M := by
      filter_upwards [hae_all] with b hb
      have hev : ∀ᶠ m in atTop, ∀ (L : Fin (n + 3)) (w : Fin L.1 → (Fin (n + 2) → Bool)),
          |subwordFreq (itineraryWord e π_tilde (S.retSum m b) b.1) w -
            μ.real (wordCylinder e π_tilde L.1 w)| ≤ δ := by
        rw [eventually_all]; intro L; rw [eventually_all]; intro w
        obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp (hb L w)) δ hδ
        exact eventually_atTop.mpr ⟨M₀, fun m hm => le_of_lt (by
          simpa only [Real.dist_eq] using hM₀ m hm)⟩
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
      refine mem_iUnion.mpr ⟨M₀, ?_⟩
      simp only [tail, mem_iInter, mem_ofPred_eq]
      exact fun m hm L w => hM₀ m hm L w
    exact ae_iff.mp hae_mem
  have htend : Tendsto (fun M => S.baseProbMeasure (tail M)ᶜ) atTop (𝓝 0) := by
    rw [← hiInter_zero]
    exact tendsto_measure_iInter_atTop (fun M => (htail_m M).compl.nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη)))
  refine ⟨max M₀ (max 1 Mmin), le_max_right _ _, ?_⟩
  have hlt : S.baseProbMeasure (S.goodBaseSet π_tilde δ (max M₀ (max 1 Mmin)))ᶜ <
      ENNReal.ofReal η :=
    lt_of_le_of_lt (measure_mono (compl_subset_compl.mpr (htail_sub _)))
      (hM₀ _ (le_max_left _ _))
  rw [Measure.real, ← ENNReal.toReal_ofReal hη.le]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hlt

end CumulativeAndFrobenius

/-! ### 4. Non-vacuity witness -/

section NonVacuityWitness

private example :
    let e : Bool ≃ᵐ Bool :=
      { toFun := Bool.not
        invFun := Bool.not
        left_inv := Bool.not_not
        right_inv := Bool.not_not
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    have : IsProbabilityMeasure μ := ⟨by
      change ((2 : ℝ≥0∞)⁻¹ • Measure.count) Set.univ = 1
      rw [smul_apply, smul_eq_mul, Measure.count_apply_finite _ Set.finite_univ,
        show ((Set.finite_univ (α := Bool)).toFinset.card : ℝ≥0∞) = 2 by simp,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
    let S := stageZero e μ id measurable_id
    ∃ R off : ℕ, ∃ u : Fin R → (Fin 1 → Bool),
      IsConcatOf S.columnSet u ∧ ∃ hle : off + 3 ≤ R,
      ∀ i : Fin 3, itineraryWord e S.part 3 true i = u ⟨off + i.1, by omega⟩ := by
  intro e μ _ S
  exact S.itineraryWord_subword_of_isConcatOf trivial 3

end NonVacuityWitness

end PaperLib.Dynamics.Ergodic.JewettKriegerFdn.NestedAlpernTowers
