module

public import PaperLib.Probability.RandomAssignment.Wastlund.WeibullSplit
public import PaperLib.Probability.RandomAssignment.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Walkup-Style Sparse-Graph Perfect Matching Bound for Weibull Matrices

This module proves an explicit high-probability perfect-matching upper bound for an `N × N` i.i.d.
unit-scale `Weibull(d, 1)` matrix (`d ≥ 1`), with both a `O(N ^ (1 - 1 / d))` total-cost bound and
a `((48 * log N) / N) ^ (1 / d)` maximum-edge bound (`walkup_matching_exists_prob_lt`).

## Structure
1. Splitting `weibullMatrixMeasure d N` into two independent `Exp(1/2)` (`weibullMeasure 1 2`)
   matrices `E₁, E₂` via `Y i j = (min (E₁ i j) (E₂ i j)) ^ (1 / d)`.
2. Equivariant top-`6` cheapest column sets (`topSet`), `S_N`-symmetry probability bound
   `P(topSet 6 r ⊆ S) ≤ (|S| / N) ^ 6`, and Hall-marriage union bound `P(no matching) ≤ 12288 / N`.
3. Deterministic 6-block partition (`sixBlock`) giving simultaneous Markov cost control
   (`E[S] ≤ 288`) and logarithmic maximum-edge control (`P(max > 48 log N / N) ≤ 12 / N`).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal

namespace ProbabilityTheory

public section

/-! ### 1. `Exp(1/2)` matrix measure and splitting `weibullMatrixMeasure d N` -/

/-- Row measure of `N` i.i.d. `Exp(1/2)` (`weibullMeasure 1 2`) variables. -/
noncomputable abbrev exp2RowMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi (fun _ : Fin N ↦ TauCeti.Probability.weibullMeasure 1 2)

/-- Matrix measure of `N × N` i.i.d. `Exp(1/2)` (`weibullMeasure 1 2`) variables. -/
noncomputable abbrev exp2MatrixMeasure (N : ℕ) : Measure (Fin N → Fin N → ℝ) :=
  Measure.pi (fun _ : Fin N ↦ exp2RowMeasure N)

lemma isProbabilityMeasure_exp2RowMeasure (N : ℕ) :
    IsProbabilityMeasure (exp2RowMeasure N) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure 1 2) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure one_pos two_pos
  infer_instance

lemma isProbabilityMeasure_exp2MatrixMeasure (N : ℕ) :
    IsProbabilityMeasure (exp2MatrixMeasure N) := by
  let _ : IsProbabilityMeasure (exp2RowMeasure N) := isProbabilityMeasure_exp2RowMeasure N
  infer_instance

/-- Pointwise combination `(E₁, E₂) ↦ (min E₁ E₂) ^ (1 / d)` producing a `Weibull(d, 1)` matrix. -/
noncomputable def combineExp2 (d : ℝ) (N : ℕ)
    (p : (Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ)) (i j : Fin N) : ℝ :=
  (min (p.1 i j) (p.2 i j)) ^ (1 / d)

@[simp] lemma combineExp2_apply (d : ℝ) (N : ℕ)
    (p : (Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ)) (i j : Fin N) :
    combineExp2 d N p i j = (min (p.1 i j) (p.2 i j)) ^ (1 / d) := by
  unfold combineExp2; rfl

lemma measurable_combineExp2 (d : ℝ) (N : ℕ) : Measurable (combineExp2 d N) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  have h1 : Measurable (fun p : (Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ) ↦ p.1 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
  have h2 : Measurable (fun p : (Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ) ↦ p.2 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
  exact (h1.min h2).pow_const (1 / d)

/-- Combining two independent `exp2MatrixMeasure N` matrices via `(min E₁ E₂) ^ (1 / d)` yields
`weibullMatrixMeasure d N`. -/
lemma measurePreserving_combineExp2 {d : ℝ} (hd : 0 < d) (N : ℕ) :
    MeasurePreserving (combineExp2 d N)
      ((exp2MatrixMeasure N).prod (exp2MatrixMeasure N))
      (weibullMatrixMeasure d N) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure 1 2) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure one_pos two_pos
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd one_pos
  let _ : IsProbabilityMeasure (exp2RowMeasure N) := isProbabilityMeasure_exp2RowMeasure N
  let _ : IsProbabilityMeasure (weibullRowMeasure d N) :=
    isProbabilityMeasure_weibullRowMeasure hd N
  have hscalar : ((TauCeti.Probability.weibullMeasure 1 2).prod
        (TauCeti.Probability.weibullMeasure 1 2)).map
      (fun p : ℝ × ℝ ↦ (min p.1 p.2) ^ (1 / d)) =
      TauCeti.Probability.weibullMeasure d 1 := by
    have hmin := map_min_weibullMeasure (d := 1) (s₁ := 2) (s₂ := 2) (s := 1)
      one_pos two_pos two_pos one_pos (by norm_num)
    have hpow := map_rpow_inv_weibullMeasure_one hd
    have hmpow : Measurable (fun x : ℝ ↦ x ^ (1 / d)) := measurable_id.pow_const _
    rw [← hpow, ← hmin, Measure.map_map hmpow (measurable_fst.min measurable_snd)]
    rfl
  have hrow_meas : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ fun j : Fin N ↦
      (min (p.1 j) (p.2 j)) ^ (1 / d)) :=
    Measurable.of_eval fun j ↦
      (((measurable_pi_apply j).comp measurable_fst).min
        ((measurable_pi_apply j).comp measurable_snd)).pow_const _
  have hrow_map : ((exp2RowMeasure N).prod (exp2RowMeasure N)).map
      (fun p j ↦ (min (p.1 j) (p.2 j)) ^ (1 / d)) = weibullRowMeasure d N :=
    map_pi_prod_pointwise (ι := Fin N)
      (TauCeti.Probability.weibullMeasure 1 2) (TauCeti.Probability.weibullMeasure 1 2)
      (TauCeti.Probability.weibullMeasure d 1)
      ((measurable_fst.min measurable_snd).pow_const _) hscalar
  refine ⟨measurable_combineExp2 d N, ?_⟩
  exact map_pi_prod_pointwise (ι := Fin N) (exp2RowMeasure N) (exp2RowMeasure N)
    (weibullRowMeasure d N) hrow_meas hrow_map

/-- Matrix transposition preserves `exp2MatrixMeasure N`. -/
lemma measurePreserving_transpose_exp2MatrixMeasure (N : ℕ) :
    MeasurePreserving (fun (E : Fin N → Fin N → ℝ) i j ↦ E j i)
      (exp2MatrixMeasure N) (exp2MatrixMeasure N) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure 1 2) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure one_pos two_pos
  exact measurePreserving_transpose_pi (TauCeti.Probability.weibullMeasure 1 2) N

lemma ae_pos_exp2RowMeasure (N : ℕ) :
    ∀ᵐ r ∂exp2RowMeasure N, ∀ j : Fin N, 0 < r j := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure 1 2) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure one_pos two_pos
  rw [ae_all_iff]
  intro j
  exact (measurePreserving_eval (fun _ : Fin N ↦ TauCeti.Probability.weibullMeasure 1 2) j)
    |>.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_weibullMeasure 1 2)

lemma ae_pos_exp2MatrixMeasure (N : ℕ) :
    ∀ᵐ E ∂exp2MatrixMeasure N, ∀ i j : Fin N, 0 < E i j := by
  let _ : IsProbabilityMeasure (exp2RowMeasure N) := isProbabilityMeasure_exp2RowMeasure N
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin N ↦ exp2RowMeasure N) i)
    |>.quasiMeasurePreserving.ae (ae_pos_exp2RowMeasure N)

/-! ### 2. Equivariant top-`k` cheapest columns and `S_N`-symmetry probability bound -/

/-- Strict rank of coordinate `j` in a vector `r : Fin N → ℝ`. -/
noncomputable def rankOf {N : ℕ} (r : Fin N → ℝ) (j : Fin N) : ℕ :=
  (Finset.univ.filter fun l : Fin N ↦ r l < r j).card

/-- Set of coordinates in `Fin N` with strict rank `< k`. -/
noncomputable def topSet {N : ℕ} (k : ℕ) (r : Fin N → ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N ↦ rankOf r j < k

lemma mem_topSet_iff {N : ℕ} (k : ℕ) (r : Fin N → ℝ) (j : Fin N) :
    j ∈ topSet k r ↔ rankOf r j < k := by
  unfold topSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma rankOf_comp_perm {N : ℕ} (r : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (j : Fin N) :
    rankOf (r ∘ σ) j = rankOf r (σ j) := by
  unfold rankOf
  refine Finset.card_bij (fun l _ ↦ σ l) (fun l hl ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun m hm ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hl ⊢
    exact hl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    refine ⟨σ.symm m, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply]
    exact hm

lemma topSet_comp_perm {N : ℕ} (k : ℕ) (r : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    (T : Finset (Fin N)) :
    topSet k (r ∘ σ) = T ↔ topSet k r = T.map σ.toEmbedding := by
  constructor
  · intro h
    ext m
    simp only [mem_topSet_iff, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hm
      refine ⟨σ.symm m, ?_, by simp⟩
      rw [← h, mem_topSet_iff, rankOf_comp_perm, Equiv.apply_symm_apply]
      exact hm
    · rintro ⟨j, hj, rfl⟩
      rw [← h, mem_topSet_iff, rankOf_comp_perm] at hj
      exact hj
  · intro h
    ext j
    rw [mem_topSet_iff, rankOf_comp_perm, ← mem_topSet_iff, h]
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨a, ha, hσ⟩ ↦ σ.injective hσ ▸ ha, fun hj ↦ ⟨j, hj, rfl⟩⟩

lemma measurable_rankOf {N : ℕ} (j : Fin N) :
    Measurable (fun r : Fin N → ℝ ↦ rankOf r j) := by
  have heq : (fun r : Fin N → ℝ ↦ rankOf r j) =
      fun r ↦ ∑ l : Fin N, if r l < r j then (1 : ℕ) else 0 := by
    funext r
    unfold rankOf
    simp [Finset.sum_boole]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply l) (measurable_pi_apply j))
    measurable_const measurable_const

lemma measurableSet_topSet_eq {N : ℕ} (k : ℕ) (T : Finset (Fin N)) :
    MeasurableSet {r : Fin N → ℝ | topSet k r = T} := by
  have heq : {r : Fin N → ℝ | topSet k r = T} =
      ⋂ j : Fin N, if j ∈ T then {r | rankOf r j < k} else {r | k ≤ rankOf r j} := by
    ext r
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h j
      split_ifs with hj
      · rw [← h, mem_topSet_iff] at hj; exact hj
      · rw [← h, mem_topSet_iff, not_lt] at hj; exact hj
    · intro h
      ext j
      rw [mem_topSet_iff]
      have hj := h j
      split_ifs at hj with hmem
      · exact ⟨fun _ ↦ hmem, fun _ ↦ hj⟩
      · exact ⟨fun hlt ↦ absurd hlt (not_lt.mpr hj), fun h' ↦ absurd h' hmem⟩
  rw [heq]
  refine MeasurableSet.iInter fun j ↦ ?_
  split_ifs
  · exact measurableSet_lt (measurable_rankOf j) measurable_const
  · exact measurableSet_le measurable_const (measurable_rankOf j)

lemma measurableSet_topSet_subset {N : ℕ} (k : ℕ) (S : Finset (Fin N)) :
    MeasurableSet {r : Fin N → ℝ | topSet k r ⊆ S} := by
  have heq : {r : Fin N → ℝ | topSet k r ⊆ S} =
      ⋂ j ∈ (Finset.univ \ S), {r | k ≤ rankOf r j} := by
    ext r
    simp only [mem_ofPred_eq, mem_iInter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.subset_iff, mem_topSet_iff]
    constructor
    · intro h j hj
      exact not_lt.mp fun hlt ↦ hj (h hlt)
    · intro h j hlt
      by_contra hj
      exact absurd hlt (not_lt.mpr (h j hj))
  rw [heq]
  exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ ↦
    measurableSet_le measurable_const (measurable_rankOf j)

/-- For an injective vector `r : Fin N → ℝ`, `(topSet k r).card = k` whenever `k ≤ N`. -/
lemma card_topSet_of_injective {N k : ℕ} (hk : k ≤ N) {r : Fin N → ℝ}
    (hinj : Function.Injective r) : (topSet k r).card = k := by
  have hmono : ∀ a b : Fin N, r a < r b → rankOf r a < rankOf r b := by
    intro a b hab
    unfold rankOf
    refine Finset.card_lt_card ⟨fun l hl ↦ ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact hl.trans hab
    · intro hsub
      have ha : a ∈ Finset.univ.filter (fun l : Fin N ↦ r l < r b) := by simp [hab]
      have ha' := hsub ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl] at ha'
  have hrank_inj : Function.Injective (rankOf r) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (hinj h)) with hlt | hgt
    · exact (hmono a b hlt).ne hab
    · exact (hmono b a hgt).ne hab.symm
  have hrank_lt : ∀ j : Fin N, rankOf r j < N := fun j ↦ by
    unfold rankOf
    have hsub : (Finset.univ.filter fun l : Fin N ↦ r l < r j) ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro hall
      have hj : j ∈ Finset.univ.filter (fun l : Fin N ↦ r l < r j) := by
        rw [hall]; exact Finset.mem_univ j
      simp at hj
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hsub
  have himg : Finset.univ.image (rankOf r) = Finset.range N := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro m hm
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_range.mpr (hrank_lt j)
    · rw [Finset.card_image_of_injective _ hrank_inj, Finset.card_univ, Fintype.card_fin,
        Finset.card_range]
  have himg_top : (topSet k r).image (rankOf r) = Finset.range k := by
    ext m
    simp only [Finset.mem_image, mem_topSet_iff, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hm
      have hmN : m ∈ Finset.univ.image (rankOf r) := by
        rw [himg]; exact Finset.mem_range.mpr (hm.trans_le hk)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmN
      exact ⟨j, hm, rfl⟩
  rw [← Finset.card_image_of_injective (topSet k r) hrank_inj, himg_top, Finset.card_range]

/-- Almost surely under `exp2RowMeasure N`, all entries of a row are pairwise distinct. -/
lemma ae_injective_exp2RowMeasure (N : ℕ) :
    ∀ᵐ r ∂exp2RowMeasure N, Function.Injective r := by
  let μ := TauCeti.Probability.weibullMeasure 1 2
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure one_pos two_pos
  suffices hpair : ∀ i j : Fin N, i ≠ j → ∀ᵐ r ∂exp2RowMeasure N, r i ≠ r j by
    have hall : ∀ᵐ r ∂exp2RowMeasure N, ∀ i j : Fin N, i ≠ j → r i ≠ r j := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
      by_cases hij : i = j
      · exact ae_of_all _ fun _ h ↦ absurd hij h
      · exact (hpair i j hij).mono fun _ hr _ ↦ hr
    exact hall.mono fun r hr a b hab ↦ by
      by_contra hne
      exact hr a b hne hab
  intro i j hij
  rw [ae_iff]
  let S : Set (Fin N → ℝ) := {r | r i = r j}
  have hS_meas : MeasurableSet S :=
    measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
  have hzero : exp2RowMeasure N S = 0 := by
    let p : Fin N → Prop := fun l ↦ l = i
    have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N ↦ μ) p
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ ℝ) p
    have hsymm := hmp.symm e
    rw [← hsymm.measure_preimage hS_meas.nullMeasurableSet,
      Measure.prod_apply_symm (hsymm.measurable hS_meas)]
    refine lintegral_eq_zero_iff
      (measurable_measure_prodMk_right (hsymm.measurable hS_meas))
      |>.mpr (ae_of_all _ fun y ↦ ?_)
    have hsec : (fun x : Subtype p → ℝ ↦ (x, y)) ⁻¹' (e.symm ⁻¹' S) =
        (Function.eval (⟨i, rfl⟩ : Subtype p) : (Subtype p → ℝ) → ℝ) ⁻¹' {y ⟨j, hij.symm⟩} := by
      ext x
      simp only [mem_preimage, S, mem_ofPred_eq, mem_singleton_iff, e,
        MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, p, dite_true, hij.symm, dite_false,
        Function.eval]
    dsimp only
    rw [hsec, Pi.zero_apply]
    have hev := measurePreserving_eval (fun _ : Subtype p ↦ μ) ⟨i, rfl⟩
    convert (hev.measure_preimage (measurableSet_singleton _).nullMeasurableSet).trans
      (weibullMeasure_singleton_zero 1 2 (y ⟨j, hij.symm⟩))
  simpa only [not_not] using hzero

/-- Exact ratio bound `C(s, k) / C(N, k) ≤ (s / N) ^ k` for `s ≤ N` and `k ≤ N`. -/
lemma choose_div_choose_le_pow {N s k : ℕ} (hs : s ≤ N) (hk : k ≤ N) :
    (Nat.choose s k : ℝ) / (Nat.choose N k : ℝ) ≤ ((s : ℝ) / (N : ℝ)) ^ k := by
  by_cases hsk : s < k
  · rw [Nat.choose_eq_zero_of_lt hsk, Nat.cast_zero, zero_div]
    exact pow_nonneg (div_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg N)) k
  · push Not at hsk
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      simp
    have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hdesc : ∀ m : ℕ, k ≤ m → (Nat.factorial k : ℝ) * (Nat.choose m k : ℝ) =
        ∏ j ∈ Finset.range k, ((m : ℝ) - (j : ℝ)) := fun m hm ↦ by
      have hnat := Nat.descFactorial_eq_factorial_mul_choose m k
      have hcast : ((Nat.factorial k : ℝ) * (Nat.choose m k : ℝ)) =
          (Nat.descFactorial m k : ℝ) := by exact_mod_cast hnat.symm
      rw [hcast, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      exact Finset.prod_congr rfl fun j hj ↦
        Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hm)
    have hmul : (Nat.choose s k : ℝ) / (Nat.choose N k : ℝ) =
        ∏ j ∈ Finset.range k, (((s : ℝ) - (j : ℝ)) / ((N : ℝ) - (j : ℝ))) := by
      rw [← mul_div_mul_left _ _ hfact_pos.ne', hdesc s hsk, hdesc N hk, Finset.prod_div_distrib]
    rw [hmul]
    have hprod_le : ∏ j ∈ Finset.range k, (((s : ℝ) - (j : ℝ)) / ((N : ℝ) - (j : ℝ))) ≤
        ∏ _j ∈ Finset.range k, ((s : ℝ) / (N : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · have hj_lt : j < k := Finset.mem_range.mp hj
        have h1 : (0 : ℝ) ≤ (s : ℝ) - (j : ℝ) := by
          linarith [(Nat.cast_le.mpr (hj_lt.le.trans hsk) : (j : ℝ) ≤ (s : ℝ))]
        have h2 : (0 : ℝ) < (N : ℝ) - (j : ℝ) := by
          linarith [(Nat.cast_lt.mpr (hj_lt.trans_le hk) : (j : ℝ) < (N : ℝ))]
        exact div_nonneg h1 h2.le
      · have hj_lt : j < k := Finset.mem_range.mp hj
        have h2 : (0 : ℝ) < (N : ℝ) - (j : ℝ) := by
          linarith [(Nat.cast_lt.mpr (hj_lt.trans_le hk) : (j : ℝ) < (N : ℝ))]
        rw [div_le_div_iff₀ h2 hN_pos_r]
        have hsN : (s : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hs
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        nlinarith
    simpa only [Finset.prod_const, Finset.card_range] using hprod_le

/-- Under `exp2RowMeasure N`, the probability that the `k` cheapest entries all fall inside `S`
is at most `(|S| / N) ^ k`. -/
lemma prob_topSet_subset_le {N k : ℕ} (hk : k ≤ N) (S : Finset (Fin N)) :
    (exp2RowMeasure N).real {r | topSet k r ⊆ S} ≤ ((S.card : ℝ) / (N : ℝ)) ^ k := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure 1 2) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure one_pos two_pos
  let _ : IsProbabilityMeasure (exp2RowMeasure N) := isProbabilityMeasure_exp2RowMeasure N
  have hsymm : ∀ T₁ T₂ : Finset (Fin N), T₁.card = k → T₂.card = k →
      (exp2RowMeasure N).real {r | topSet k r = T₁} =
        (exp2RowMeasure N).real {r | topSet k r = T₂} := by
    intro T₁ T₂ h1 h2
    have hc1 : Fintype.card {x : Fin N // x ∈ T₁} = Fintype.card {x : Fin N // x ∈ T₂} := by
      simp [h1, h2]
    have hc2 : Fintype.card {x : Fin N // x ∉ T₁} = Fintype.card {x : Fin N // x ∉ T₂} := by
      simp [Fintype.card_subtype_compl, h1, h2]
    let e1 := Fintype.equivOfCardEq hc1
    let e2 := Fintype.equivOfCardEq hc2
    let σ : Equiv.Perm (Fin N) :=
      (Equiv.sumCompl (· ∈ T₁)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T₂)))
    have hσ_img : T₁.map σ.toEmbedding = T₂ := by
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' : σ x = (e1 ⟨x, hx⟩).1 := by
          simp [σ, Equiv.sumCompl_symm_apply_of_pos hx]
        rw [hx']
        exact (e1 ⟨x, hx⟩).2
      · intro hy
        refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
        simp [σ, Equiv.sumCompl_symm_apply_of_pos (e1.symm ⟨y, hy⟩).2]
    have hmp := measurePreserving_piCongrLeft
      (fun _ : Fin N ↦ TauCeti.Probability.weibullMeasure 1 2) σ.symm
    have hpre : (fun r : Fin N → ℝ ↦ r ∘ σ) ⁻¹' {r | topSet k r = T₁} =
        {r | topSet k r = T₂} := by
      ext r
      simp only [mem_preimage, mem_ofPred_eq, topSet_comp_perm, hσ_img]
    have hfn : (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ.symm :
        (Fin N → ℝ) → (Fin N → ℝ)) = fun r ↦ r ∘ σ := by
      funext r j
      simpa [MeasurableEquiv.piCongrLeft] using
        Equiv.piCongrLeft_apply (fun _ : Fin N ↦ ℝ) σ.symm r j
    have hmeas1 := (measurableSet_topSet_eq k T₁).nullMeasurableSet (μ := exp2RowMeasure N)
    rw [measureReal_def, measureReal_def, ← hmp.measure_preimage hmeas1, hfn, hpre]
  have hdisj : Pairwise (Function.onFun Disjoint
      fun T : Finset (Fin N) ↦ {r : Fin N → ℝ | topSet k r = T}) :=
    fun T₁ T₂ hne ↦ Set.disjoint_left.mpr fun r h1 h2 ↦ hne (h1.symm.trans h2)
  have hsum_all : ∑ T ∈ Finset.univ.powersetCard k,
      (exp2RowMeasure N).real {r | topSet k r = T} = 1 := by
    have hunion : (⋃ T ∈ Finset.univ.powersetCard k, {r : Fin N → ℝ | topSet k r = T}) =ᵐ[
        exp2RowMeasure N] Set.univ := by
      filter_upwards [ae_injective_exp2RowMeasure N] with r hr
      simp only [mem_iUnion, mem_ofPred_eq, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, mem_univ, iff_true]
      exact ⟨topSet k r, card_topSet_of_injective hk hr, rfl⟩
    rw [← measureReal_biUnion_finset (hdisj.set_pairwise _)
        (fun T _ ↦ measurableSet_topSet_eq k T),
      measureReal_congr hunion, probReal_univ]
  have hconst : ∀ T ∈ Finset.univ.powersetCard k,
      (exp2RowMeasure N).real {r | topSet k r = T} = 1 / (Nat.choose N k : ℝ) := by
    intro T hT
    have hcardT : T.card = k := (Finset.mem_powersetCard.mp hT).2
    have hall_eq : ∑ T' ∈ Finset.univ.powersetCard k,
        (exp2RowMeasure N).real {r | topSet k r = T'} =
        (Nat.choose N k : ℝ) * (exp2RowMeasure N).real {r | topSet k r = T} := by
      rw [Finset.sum_congr rfl fun T' hT' ↦ hsymm T' T (Finset.mem_powersetCard.mp hT').2 hcardT,
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hchoose_pos : (0 : ℝ) < (Nat.choose N k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
    rw [eq_div_iff hchoose_pos.ne', mul_comm, ← hall_eq, hsum_all]
  have hsub_ae : ({r : Fin N → ℝ | topSet k r ⊆ S} : Set (Fin N → ℝ)) =ᵐ[exp2RowMeasure N]
      ⋃ T ∈ S.powersetCard k, {r : Fin N → ℝ | topSet k r = T} := by
    filter_upwards [ae_injective_exp2RowMeasure N] with r hr
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_powersetCard]
    exact ⟨fun hsub ↦ ⟨topSet k r, ⟨hsub, card_topSet_of_injective hk hr⟩, rfl⟩,
      fun ⟨_, ⟨hsub, _⟩, heq⟩ ↦ heq.symm ▸ hsub⟩
  rw [measureReal_congr hsub_ae,
    measureReal_biUnion_finset (hdisj.set_pairwise _) (fun T _ ↦ measurableSet_topSet_eq k T)]
  have heq_sum : ∑ T ∈ S.powersetCard k, (exp2RowMeasure N).real {r | topSet k r = T} =
      (Nat.choose S.card k : ℝ) / (Nat.choose N k : ℝ) := by
    rw [Finset.sum_congr rfl fun T hT ↦
        hconst T (Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hT).2⟩),
      Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one_div]
  rw [heq_sum]
  have hScard : S.card ≤ N := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
  exact choose_div_choose_le_pow hScard hk

/-! ### 3. Walkup 6-out bipartite graph and Hall marriage bound -/

/-- Bipartite adjacency neighborhood of row `i` in the Walkup `6`-out graph built from `E₁, E₂`. -/
noncomputable def walkupAdj {N : ℕ} (E₁ E₂ : Fin N → Fin N → ℝ) (i : Fin N) : Finset (Fin N) :=
  topSet 6 (E₁ i) ∪ Finset.univ.filter fun j : Fin N ↦ i ∈ topSet 6 (fun r ↦ E₂ r j)

/-- Elementary Stirling upper bound `C(N, a) ≤ (3 * N / a) ^ a` for `1 ≤ a`. -/
private lemma choose_le_three_mul_div_pow {N a : ℕ} (ha : 1 ≤ a) :
    (Nat.choose N a : ℝ) ≤ (3 * (N : ℝ) / (a : ℝ)) ^ a := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hfact_pos : (0 : ℝ) < (Nat.factorial a : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
  have h1 : (Nat.choose N a : ℝ) ≤ (N : ℝ) ^ a / (Nat.factorial a : ℝ) := by
    rw [le_div_iff₀ hfact_pos]
    have hnat : Nat.choose N a * Nat.factorial a ≤ N ^ a := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow N a
    exact_mod_cast hnat
  have h2 : (a : ℝ) ^ a / (Nat.factorial a : ℝ) ≤ exp (a : ℝ) :=
    Real.pow_div_factorial_le_exp (a : ℝ) ha_pos.le a
  have h3 : exp (a : ℝ) ≤ (3 : ℝ) ^ a := by
    have he3 : exp 1 ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
    calc exp (a : ℝ) = exp ((a : ℕ) * (1 : ℝ)) := by simp
      _ = (exp 1) ^ a := Real.exp_nat_mul 1 a
      _ ≤ 3 ^ a := pow_le_pow_left₀ (Real.exp_pos 1).le he3 a
  have h4 : (1 : ℝ) / (Nat.factorial a : ℝ) ≤ (3 / (a : ℝ)) ^ a := by
    rw [div_pow, div_le_div_iff₀ hfact_pos (pow_pos ha_pos a), one_mul]
    calc (a : ℝ) ^ a = (a : ℝ) ^ a / (Nat.factorial a : ℝ) * (Nat.factorial a : ℝ) := by
          field_simp [hfact_pos.ne']
      _ ≤ 3 ^ a * (Nat.factorial a : ℝ) :=
          mul_le_mul_of_nonneg_right (h2.trans h3) hfact_pos.le
  calc (Nat.choose N a : ℝ) ≤ (N : ℝ) ^ a * (1 / (Nat.factorial a : ℝ)) := by
        simpa only [mul_one_div] using h1
    _ ≤ (N : ℝ) ^ a * (3 / (a : ℝ)) ^ a :=
        mul_le_mul_of_nonneg_left h4 (pow_nonneg (Nat.cast_nonneg N) a)
    _ = (3 * (N : ℝ) / (a : ℝ)) ^ a := by
        rw [← mul_pow]; congr 1; ring

/-- Per-size Hall union-bound estimate: for `N ≥ 20`, `1 ≤ a`, and `2 * a ≤ N + 1`,
`C(N, a) * C(N, N + 1 - a) * (a / N) ^ (6 * a) ≤ 6144 / N ^ 2`. -/
private lemma walkup_hall_term_le {N a : ℕ} (hN : 20 ≤ N) (ha : 1 ≤ a) (h2a : 2 * a ≤ N + 1) :
    (Nat.choose N a : ℝ) * (Nat.choose N (N + 1 - a) : ℝ) *
        ((a : ℝ) / (N : ℝ)) ^ (6 * a) ≤
      6144 / (N : ℝ) ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hsymm_ch : Nat.choose N (N + 1 - a) = Nat.choose N (a - 1) := by
    have hsub : N - (a - 1) = N + 1 - a := by omega
    rw [← hsub, Nat.choose_symm (by omega : a - 1 ≤ N)]
  have hch_le : Nat.choose N (a - 1) ≤ Nat.choose N a := by
    have hsucc : Nat.choose N (a - 1) * (N + 1 - a) = Nat.choose N a * a := by
      have h := Nat.choose_succ_right_eq N (a - 1)
      have h1 : a - 1 + 1 = a := by omega
      have h2 : N - (a - 1) = N + 1 - a := by omega
      rw [h1, h2] at h
      linarith
    have hge : a ≤ N + 1 - a := by omega
    nlinarith
  have hch1 : (Nat.choose N a : ℝ) ≤ (3 * (N : ℝ) / (a : ℝ)) ^ a :=
    choose_le_three_mul_div_pow ha
  have hch2 : (Nat.choose N (N + 1 - a) : ℝ) ≤ (3 * (N : ℝ) / (a : ℝ)) ^ a := by
    rw [hsymm_ch]
    exact (Nat.cast_le.mpr hch_le).trans hch1
  have hcomb : (Nat.choose N a : ℝ) * (Nat.choose N (N + 1 - a) : ℝ) *
        ((a : ℝ) / (N : ℝ)) ^ (6 * a) ≤
      (9 * ((a : ℝ) / (N : ℝ)) ^ 4) ^ a := by
    have hmul := mul_le_mul hch1 hch2 (Nat.cast_nonneg _)
      (pow_nonneg (by positivity) a)
    refine (mul_le_mul_of_nonneg_right hmul (pow_nonneg (by positivity) _)).trans_eq ?_
    have hpow6 : ((a : ℝ) / (N : ℝ)) ^ (6 * a) = (((a : ℝ) / (N : ℝ)) ^ 6) ^ a := by
      rw [pow_mul]
    rw [hpow6, ← mul_pow, ← mul_pow]
    congr 1
    field_simp [hN_pos.ne', ha_pos.ne']
    ring
  refine hcomb.trans ?_
  by_cases hsq : a * a ≤ N
  · have hbase : 9 * ((a : ℝ) / (N : ℝ)) ^ 4 ≤ 9 / (N : ℝ) ^ 2 := by
      have ha2 : (a : ℝ) ^ 2 ≤ (N : ℝ) := by
        have hcast : ((a * a : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hsq
        simpa only [Nat.cast_mul, sq] using hcast
      have h1 : ((a : ℝ) / (N : ℝ)) ^ 2 ≤ 1 / (N : ℝ) := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hN_pos) hN_pos]
        nlinarith
      have h2 : ((a : ℝ) / (N : ℝ)) ^ 4 ≤ 1 / (N : ℝ) ^ 2 := by
        calc ((a : ℝ) / (N : ℝ)) ^ 4 = (((a : ℝ) / (N : ℝ)) ^ 2) ^ 2 := by ring
          _ ≤ (1 / (N : ℝ)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
          _ = 1 / (N : ℝ) ^ 2 := by ring
      calc 9 * ((a : ℝ) / (N : ℝ)) ^ 4 ≤ 9 * (1 / (N : ℝ) ^ 2) := by linarith
        _ = 9 / (N : ℝ) ^ 2 := by ring
    have hle1 : 9 / (N : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hN_pos)]
      have hN20 : (20 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      nlinarith
    have hpow : (9 * ((a : ℝ) / (N : ℝ)) ^ 4) ^ a ≤ (9 / (N : ℝ) ^ 2) ^ 1 := by
      calc (9 * ((a : ℝ) / (N : ℝ)) ^ 4) ^ a ≤ (9 / (N : ℝ) ^ 2) ^ a :=
            pow_le_pow_left₀ (by positivity) hbase a
        _ ≤ (9 / (N : ℝ) ^ 2) ^ 1 := pow_le_pow_of_le_one (by positivity) hle1 ha
    rw [pow_one] at hpow
    exact hpow.trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  · push Not at hsq
    have hN20 : (20 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    have hratio : (a : ℝ) / (N : ℝ) ≤ 21 / 40 := by
      rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 40)]
      have h2a_r : 2 * (a : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast h2a
      nlinarith
    have hbase : 9 * ((a : ℝ) / (N : ℝ)) ^ 4 ≤ exp (-(1 / 4 : ℝ)) := by
      have h1 : 9 * ((a : ℝ) / (N : ℝ)) ^ 4 ≤ 9 * (21 / 40 : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 4) (by norm_num)
      have h2 : (9 : ℝ) * (21 / 40 : ℝ) ^ 4 ≤ 3 / 4 := by norm_num
      have h3 : (3 / 4 : ℝ) ≤ exp (-(1 / 4 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      exact h1.trans (h2.trans h3)
    have hexp : (9 * ((a : ℝ) / (N : ℝ)) ^ 4) ^ a ≤ exp (-((a : ℝ) / 4)) := by
      calc (9 * ((a : ℝ) / (N : ℝ)) ^ 4) ^ a ≤ (exp (-(1 / 4 : ℝ))) ^ a :=
            pow_le_pow_left₀ (by positivity) hbase a
        _ = exp ((a : ℕ) * (-(1 / 4 : ℝ))) := (Real.exp_nat_mul _ a).symm
        _ = exp (-((a : ℝ) / 4)) := by congr 1; ring
    have hpoly : ((a : ℝ) / 4) ^ 4 / 24 ≤ exp ((a : ℝ) / 4) := by
      have h4 := Real.pow_div_factorial_le_exp ((a : ℝ) / 4) (by positivity) 4
      simpa [Nat.factorial] using h4
    have hexp_inv : exp (-((a : ℝ) / 4)) ≤ 6144 / (a : ℝ) ^ 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      calc ((6144 : ℝ) / (a : ℝ) ^ 4)⁻¹ = ((a : ℝ) / 4) ^ 4 / 24 := by
            field_simp [ha_pos.ne']; ring
        _ ≤ exp ((a : ℝ) / 4) := hpoly
    have ha4 : (N : ℝ) ^ 2 ≤ (a : ℝ) ^ 4 := by
      have hcast : (N : ℝ) < (a : ℝ) ^ 2 := by
        have hlt : (N : ℝ) < ((a * a : ℕ) : ℝ) := Nat.cast_lt.mpr hsq
        simpa only [Nat.cast_mul, sq] using hlt
      have : (N : ℝ) ^ 2 ≤ ((a : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hN_pos.le hcast.le 2
      linarith
    exact hexp.trans (hexp_inv.trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hN_pos) ha4))

/-- Half-side union bound for a single `exp2MatrixMeasure N`: the probability that there exist
`A, B ⊆ Fin N` with `|A| + |B| = N + 1`, `2 |A| ≤ N + 1`, and `∀ i ∈ A, topSet 6 (E i) ⊆ univ \ B`
is at most `6144 / N`. -/
private lemma prob_hall_one_side_le {N : ℕ} (hN : 20 ≤ N) :
    (exp2MatrixMeasure N).real
      {E | ∃ A B : Finset (Fin N), A.card + B.card = N + 1 ∧ 2 * A.card ≤ N + 1 ∧
        ∀ i ∈ A, topSet 6 (E i) ⊆ Finset.univ \ B} ≤ 6144 / (N : ℝ) := by
  let _ : IsProbabilityMeasure (exp2RowMeasure N) := isProbabilityMeasure_exp2RowMeasure N
  let _ : IsProbabilityMeasure (exp2MatrixMeasure N) := isProbabilityMeasure_exp2MatrixMeasure N
  have h6 : 6 ≤ N := by omega
  let bad : Finset (Fin N) → Finset (Fin N) → Set (Fin N → Fin N → ℝ) :=
    fun A B ↦ {E | ∀ i ∈ A, topSet 6 (E i) ⊆ Finset.univ \ B}
  let idx : Finset (Finset (Fin N) × Finset (Fin N)) :=
    (Finset.univ ×ˢ Finset.univ).filter fun AB ↦
      AB.1.card + AB.2.card = N + 1 ∧ 2 * AB.1.card ≤ N + 1
  have hcover : {E : Fin N → Fin N → ℝ | ∃ A B : Finset (Fin N),
        A.card + B.card = N + 1 ∧ 2 * A.card ≤ N + 1 ∧
        ∀ i ∈ A, topSet 6 (E i) ⊆ Finset.univ \ B} ⊆
      ⋃ AB ∈ idx, bad AB.1 AB.2 := by
    rintro E ⟨A, B, hsum, hhalf, hsub⟩
    exact mem_biUnion (x := (A, B)) (Finset.mem_filter.mpr ⟨by simp, hsum, hhalf⟩) hsub
  have hbad_bound : ∀ A B : Finset (Fin N),
      (exp2MatrixMeasure N).real (bad A B) ≤
        (((Finset.univ \ B).card : ℝ) / (N : ℝ)) ^ (6 * A.card) := by
    intro A B
    have hpre : bad A B =
        Set.univ.pi fun i : Fin N ↦ if i ∈ A then {r | topSet 6 r ⊆ Finset.univ \ B}
          else Set.univ := by
      ext E
      simp only [bad, mem_ofPred_eq, mem_univ_pi]
      constructor
      · intro h i; split_ifs with hi <;> [exact h i hi; trivial]
      · intro h i hi; have := h i; rwa [ite_eq_left hi] at this
    rw [hpre, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    have hprod : ∏ i : Fin N, ((exp2RowMeasure N)
        (if i ∈ A then {r | topSet 6 r ⊆ Finset.univ \ B} else Set.univ)).toReal =
        ((exp2RowMeasure N).real {r | topSet 6 r ⊆ Finset.univ \ B}) ^ A.card := by
      have hite : ∀ i : Fin N, ((exp2RowMeasure N)
          (if i ∈ A then {r | topSet 6 r ⊆ Finset.univ \ B} else Set.univ)).toReal =
          if i ∈ A then (exp2RowMeasure N).real {r | topSet 6 r ⊆ Finset.univ \ B} else 1 := by
        intro i; split_ifs
        · rw [measureReal_def]
        · rw [measure_univ, ENNReal.toReal_one]
      simp_rw [hite, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    rw [hprod, pow_mul]
    exact pow_le_pow_left₀ measureReal_nonneg (prob_topSet_subset_le h6 (Finset.univ \ B)) A.card
  let P_a : ℕ → Finset (Finset (Fin N) × Finset (Fin N)) := fun a ↦
    Finset.univ.powersetCard a ×ˢ Finset.univ.powersetCard (N + 1 - a)
  have hsub_idx : idx ⊆ (Finset.Icc 1 ((N + 1) / 2)).biUnion P_a := by
    intro ⟨A, B⟩ hAB
    simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hAB
    refine Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · have hB_le : B.card ≤ N := by
        simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ B
      omega
    · omega
    · refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩
      dsimp only; omega
  refine (measureReal_mono hcover (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le idx (fun AB ↦ bad AB.1 AB.2)).trans ?_
  have hle1 := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun AB ↦ (exp2MatrixMeasure N).real (bad AB.1 AB.2)) hsub_idx
    (fun _ _ _ ↦ measureReal_nonneg)
  have hle2 : ∑ AB ∈ (Finset.Icc 1 ((N + 1) / 2)).biUnion P_a,
        (exp2MatrixMeasure N).real (bad AB.1 AB.2) =
      ∑ a ∈ Finset.Icc 1 ((N + 1) / 2), ∑ AB ∈ P_a a,
        (exp2MatrixMeasure N).real (bad AB.1 AB.2) := by
    refine Finset.sum_biUnion fun a₁ _ a₂ _ hne ↦ Finset.disjoint_left.mpr fun AB h1 h2 ↦ ?_
    have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp h1).1).2
    have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp h2).1).2
    exact hne (hc1.symm.trans hc2)
  refine (hle1.trans hle2.le).trans ?_
  have hterm : ∀ a ∈ Finset.Icc 1 ((N + 1) / 2),
      ∑ AB ∈ P_a a, (exp2MatrixMeasure N).real (bad AB.1 AB.2) ≤ 6144 / (N : ℝ) ^ 2 := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have h2a : 2 * a ≤ N + 1 := by have := (Finset.mem_Icc.mp ha).2; omega
    have hbd : ∀ AB ∈ P_a a,
        (exp2MatrixMeasure N).real (bad AB.1 AB.2) ≤ ((a : ℝ) / (N : ℝ)) ^ (6 * a) := by
      rintro ⟨A, B⟩ hAB
      simp only [P_a, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hAB
      refine (hbad_bound A B).trans ?_
      rw [hAB.1]
      have hcs : (Finset.univ \ B).card ≤ a := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hAB.2]
        omega
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcs) (Nat.cast_nonneg N)) (6 * a)
    refine (Finset.sum_le_sum hbd).trans ?_
    rw [Finset.sum_const, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    exact walkup_hall_term_le hN ha1 h2a
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hcnt : (((N + 1) / 2 + 1 - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (by omega : (N + 1) / 2 + 1 - 1 ≤ N)
  calc (((N + 1) / 2 + 1 - 1 : ℕ) : ℝ) * (6144 / (N : ℝ) ^ 2) ≤
        (N : ℝ) * (6144 / (N : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hcnt (by positivity)
    _ = 6144 / (N : ℝ) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      field_simp [hN_pos.ne']

/-- **Walkup Hall-marriage failure bound**: for `N ≥ 20`, under two independent `Exp(1/2)` matrices
`E₁, E₂`, the probability that the 6-out bipartite graph `walkupAdj E₁ E₂` lacks a perfect matching
is at most `12288 / N`. -/
lemma prob_walkup_no_matching_le {N : ℕ} (hN : 20 ≤ N) :
    ((exp2MatrixMeasure N).prod (exp2MatrixMeasure N)).real
      {p | ¬ ∃ σ : Equiv.Perm (Fin N), ∀ i, σ i ∈ walkupAdj p.1 p.2 i} ≤
      12288 / (N : ℝ) := by
  let _ : IsProbabilityMeasure (exp2RowMeasure N) := isProbabilityMeasure_exp2RowMeasure N
  let _ : IsProbabilityMeasure (exp2MatrixMeasure N) := isProbabilityMeasure_exp2MatrixMeasure N
  let P := (exp2MatrixMeasure N).prod (exp2MatrixMeasure N)
  let _ : IsProbabilityMeasure P := inferInstance
  let S : Set (Fin N → Fin N → ℝ) :=
    {E | ∃ A B : Finset (Fin N), A.card + B.card = N + 1 ∧ 2 * A.card ≤ N + 1 ∧
      ∀ i ∈ A, topSet 6 (E i) ⊆ Finset.univ \ B}
  have hS_meas : MeasurableSet S := by
    let idx : Finset (Finset (Fin N) × Finset (Fin N)) :=
      (Finset.univ ×ˢ Finset.univ).filter fun AB ↦
        AB.1.card + AB.2.card = N + 1 ∧ 2 * AB.1.card ≤ N + 1
    have heq : S = ⋃ AB ∈ idx, ⋂ i ∈ AB.1,
        (fun E : Fin N → Fin N → ℝ ↦ E i) ⁻¹' {r | topSet 6 r ⊆ Finset.univ \ AB.2} := by
      ext E
      simp only [S, idx, mem_ofPred_eq, mem_iUnion, mem_iInter, mem_preimage, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
      exact ⟨fun ⟨A, B, h1, h2, h3⟩ ↦ ⟨A, B, ⟨h1, h2⟩, h3⟩,
        fun ⟨A, B, ⟨h1, h2⟩, h3⟩ ↦ ⟨A, B, h1, h2, h3⟩⟩
    rw [heq]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun AB _ ↦
      MeasurableSet.biInter (Finset.countable_toSet _) fun i _ ↦
        (measurableSet_topSet_subset 6 (Finset.univ \ AB.2)).preimage (measurable_pi_apply i)
  have hcover : {p : (Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ) |
        ¬ ∃ σ : Equiv.Perm (Fin N), ∀ i, σ i ∈ walkupAdj p.1 p.2 i} ⊆
      ((fun p ↦ p.1) ⁻¹' S) ∪ ((fun p ↦ (fun i j ↦ p.2 j i)) ⁻¹' S) := by
    intro ⟨E₁, E₂⟩ hno
    have hno_inj : ¬ ∃ f : Fin N → Fin N, Function.Injective f ∧ ∀ i, f i ∈ walkupAdj E₁ E₂ i := by
      rintro ⟨f, hinj, hf⟩
      exact hno ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩
    rw [← Finset.all_card_le_biUnion_card_iff_exists_injective] at hno_inj
    push Not at hno_inj
    obtain ⟨A, hA⟩ := hno_inj
    let U := A.biUnion (walkupAdj E₁ E₂)
    have hU_lt : U.card < A.card := hA
    have hcompl_ge : N + 1 - A.card ≤ (Finset.univ \ U).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hcompl_ge
    have hA_le : A.card ≤ N := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ A
    have hsumAB : A.card + B.card = N + 1 := by omega
    have hdisj : ∀ i ∈ A, ∀ j ∈ B, j ∉ walkupAdj E₁ E₂ i := by
      intro i hi j hj hmem
      exact (Finset.mem_sdiff.mp (hB_sub hj)).2 (Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩)
    by_cases hhalf : 2 * A.card ≤ N + 1
    · refine Or.inl ⟨A, B, hsumAB, hhalf, fun i hi j hj ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjB ↦
          hdisj i hi j hjB (Finset.mem_union_left _ hj)⟩⟩
    · refine Or.inr ⟨B, A, by omega, by omega, fun j hj i hi ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiA ↦
          hdisj i hiA j hj (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi⟩))⟩⟩
  have h1 : P.real ((fun p ↦ p.1) ⁻¹' S) ≤ 6144 / (N : ℝ) := by
    have hmp := measurePreserving_fst (μ := exp2MatrixMeasure N) (ν := exp2MatrixMeasure N)
    rw [measureReal_def, hmp.measure_preimage hS_meas.nullMeasurableSet, ← measureReal_def]
    exact prob_hall_one_side_le hN
  have h2 : P.real ((fun p ↦ (fun i j ↦ p.2 j i)) ⁻¹' S) ≤ 6144 / (N : ℝ) := by
    have hmp := (measurePreserving_transpose_exp2MatrixMeasure N).comp
      (measurePreserving_snd (μ := exp2MatrixMeasure N) (ν := exp2MatrixMeasure N))
    rw [measureReal_def]
    change (P (((fun E i j ↦ E j i) ∘ Prod.snd) ⁻¹' S)).toReal ≤ 6144 / (N : ℝ)
    rw [hmp.measure_preimage hS_meas.nullMeasurableSet, ← measureReal_def]
    exact prob_hall_one_side_le hN
  change P.real _ ≤ _
  have hu := (measureReal_mono hcover).trans (measureReal_union_le (μ := P) _ _)
  have hadd : (6144 : ℝ) / (N : ℝ) + 6144 / (N : ℝ) = 12288 / (N : ℝ) := by ring
  linarith

/-! ### 4. 6-block partition for simultaneous cost and max-edge bounds -/

/-- Six pairwise-disjoint blocks of size `N / 6` inside `Fin N` (for `12 ≤ N`). -/
def sixBlock (N : ℕ) (s : Fin 6) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N ↦ s.val * (N / 6) ≤ j.val ∧ j.val < (s.val + 1) * (N / 6)

lemma sixBlock_card {N : ℕ} (_hN : 12 ≤ N) (s : Fin 6) :
    (sixBlock N s).card = N / 6 := by
  have hlt : (s.val + 1) * (N / 6) ≤ N := by
    have hs : s.val + 1 ≤ 6 := s.isLt
    calc (s.val + 1) * (N / 6) ≤ 6 * (N / 6) := Nat.mul_le_mul_right _ hs
      _ ≤ N := Nat.mul_div_le N 6
  rw [← Fintype.card_fin (N / 6)]
  refine (Finset.card_bij
    (fun (t : Fin (N / 6)) _ ↦ (⟨s.val * (N / 6) + t.val, by nlinarith [t.isLt]⟩ : Fin N))
    (fun t _ ↦ ?_) (fun t₁ _ t₂ _ h ↦ ?_) (fun j hj ↦ ?_)).symm
  · simp only [sixBlock, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> [omega; nlinarith [t.isLt]]
  · exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
  · simp only [sixBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hlt_sub : j.val - s.val * (N / 6) < N / 6 := by
      have hmul : (s.val + 1) * (N / 6) = s.val * (N / 6) + N / 6 := by ring
      omega
    refine ⟨⟨j.val - s.val * (N / 6), hlt_sub⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext (by dsimp only; omega)

lemma sixBlock_nonempty {N : ℕ} (hN : 12 ≤ N) (s : Fin 6) :
    (sixBlock N s).Nonempty := by
  rw [← Finset.card_pos, sixBlock_card hN s]
  omega

lemma sixBlock_disjoint {N : ℕ} {s₁ s₂ : Fin 6} (hne : s₁ ≠ s₂) :
    Disjoint (sixBlock N s₁) (sixBlock N s₂) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  simp only [sixBlock, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  have hval : s₁.val ≠ s₂.val := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have : (s₁.val + 1) * (N / 6) ≤ s₂.val * (N / 6) :=
      Nat.mul_le_mul_right (N / 6) hlt
    omega
  · have : (s₂.val + 1) * (N / 6) ≤ s₁.val * (N / 6) :=
      Nat.mul_le_mul_right (N / 6) hgt
    omega

/-- Block minimum of row `r` on block `s : Fin 6`. -/
def blockMin {N : ℕ} (hN : 12 ≤ N) (r : Fin N → ℝ) (s : Fin 6) : ℝ :=
  (sixBlock N s).inf' (sixBlock_nonempty hN s) r

/-- Upper bound `max_{s : Fin 6} blockMin r s` dominating every `j ∈ topSet 6 r`. -/
def sixBlockBound {N : ℕ} (hN : 12 ≤ N) (r : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (blockMin hN r)

lemma continuous_blockMin {N : ℕ} (hN : 12 ≤ N) (s : Fin 6) :
    Continuous (fun r : Fin N → ℝ ↦ blockMin hN r s) :=
  continuous_finset_inf' (sixBlock_nonempty hN s) (f := fun (r : Fin N → ℝ) (j : Fin N) ↦ r j)
    fun j _ ↦ continuous_apply j

lemma continuous_sixBlockBound {N : ℕ} (hN : 12 ≤ N) :
    Continuous (fun r : Fin N → ℝ ↦ sixBlockBound hN r) :=
  continuous_finset_sup' Finset.univ_nonempty (f := fun r s ↦ blockMin hN r s)
    fun s _ ↦ continuous_blockMin hN s

/-- Every element in `topSet 6 r` has value at most `sixBlockBound hN r`. -/
lemma entry_le_sixBlockBound {N : ℕ} (hN : 12 ≤ N) (r : Fin N → ℝ) {j : Fin N}
    (hj : j ∈ topSet 6 r) : r j ≤ sixBlockBound hN r := by
  by_contra hlt
  push Not at hlt
  have hpick : ∀ s : Fin 6, ∃ b ∈ sixBlock N s, r b < r j := by
    intro s
    obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_inf' (sixBlock_nonempty hN s) r
    have hle : blockMin hN r s ≤ sixBlockBound hN r :=
      Finset.le_sup' (blockMin hN r) (Finset.mem_univ s)
    exact ⟨b, hb, by unfold blockMin at hle; linarith⟩
  choose b hb_mem hb_lt using hpick
  have hb_inj : Function.Injective b := by
    intro s₁ s₂ heq
    by_contra hne
    exact Finset.disjoint_left.mp (sixBlock_disjoint hne) (hb_mem s₁) (heq ▸ hb_mem s₂)
  have hsub : Finset.univ.image b ⊆ Finset.univ.filter (fun l : Fin N ↦ r l < r j) := by
    intro l hl
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_lt s⟩
  have hcard : 6 ≤ rankOf r j := by
    have h6 : (Finset.univ.image b).card = 6 := by
      rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
    unfold rankOf
    exact h6 ▸ Finset.card_le_card hsub
  rw [mem_topSet_iff] at hj
  omega

lemma sixBlockBound_le_sum {N : ℕ} (hN : 12 ≤ N) {r : Fin N → ℝ} (hr : ∀ j, 0 ≤ r j) :
    0 ≤ sixBlockBound hN r ∧ sixBlockBound hN r ≤ ∑ s : Fin 6, blockMin hN r s := by
  have hbm_nonneg : ∀ s : Fin 6, 0 ≤ blockMin hN r s := fun s ↦
    (Finset.le_inf'_iff _ _).mpr fun j _ ↦ hr j
  refine ⟨(hbm_nonneg 0).trans (Finset.le_sup' (blockMin hN r) (Finset.mem_univ 0)), ?_⟩
  refine Finset.sup'_le _ _ fun s _ ↦ ?_
  exact Finset.single_le_sum (fun t _ ↦ hbm_nonneg t) (Finset.mem_univ s)

/-- Integrability and `144 / N` expectation upper bound for `sixBlockBound`. -/
lemma integral_sixBlockBound_le {N : ℕ} (hN : 12 ≤ N) :
    Integrable (sixBlockBound hN) (exp2RowMeasure N) ∧
      ∫ r, sixBlockBound hN r ∂exp2RowMeasure N ≤ 144 / (N : ℝ) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure 1 2) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure one_pos two_pos
  let _ : IsProbabilityMeasure (exp2RowMeasure N) := isProbabilityMeasure_exp2RowMeasure N
  have hm0_pos : (0 : ℝ) < ((N / 6 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_le : (N : ℝ) ≤ 12 * ((N / 6 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 12 * (N / 6))
  have hbm : ∀ s : Fin 6, Integrable (fun r ↦ blockMin hN r s) (exp2RowMeasure N) ∧
      ∫ r, blockMin hN r s ∂exp2RowMeasure N = 2 / ((N / 6 : ℕ) : ℝ) := by
    intro s
    have hmap : (exp2RowMeasure N).map (fun r ↦ blockMin hN r s) =
        TauCeti.Probability.weibullMeasure 1 (2 / ((N / 6 : ℕ) : ℝ)) := by
      simpa only [blockMin, sixBlock_card hN s, div_one, rpow_one] using
        map_inf_weibullMeasure (d := 1) (s := 2) one_pos two_pos (sixBlock_nonempty hN s)
    have hint_id : Integrable (fun y : ℝ ↦ y)
        (TauCeti.Probability.weibullMeasure 1 (2 / ((N / 6 : ℕ) : ℝ))) := by
      simpa only [pow_one] using
        TauCeti.Probability.integrable_pow_weibullMeasure 1 (2 / ((N / 6 : ℕ) : ℝ)) 1
    have hmeas := (continuous_blockMin hN s).measurable
    have hmp_bm : MeasurePreserving (fun r ↦ blockMin hN r s) (exp2RowMeasure N)
        (TauCeti.Probability.weibullMeasure 1 (2 / ((N / 6 : ℕ) : ℝ))) := ⟨hmeas, hmap⟩
    have hint : Integrable (fun r ↦ blockMin hN r s) (exp2RowMeasure N) :=
      hmp_bm.integrable_comp_of_integrable hint_id
    have hval : ∫ r, blockMin hN r s ∂exp2RowMeasure N = 2 / ((N / 6 : ℕ) : ℝ) := by
      have h1 := integral_map hmeas.aemeasurable
        (f := fun y : ℝ ↦ y) (by rw [hmap]; exact hint_id.aestronglyMeasurable)
      rw [hmap, TauCeti.Probability.integral_id_weibullMeasure one_pos (by positivity)] at h1
      have hg : Real.Gamma (1 + 1 / (1 : ℝ)) = 1 := by
        rw [div_one, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
      simpa only [hg, mul_one] using h1.symm
    exact ⟨hint, hval⟩
  have hsum_int : Integrable (fun r ↦ ∑ s : Fin 6, blockMin hN r s) (exp2RowMeasure N) :=
    integrable_finsetSum Finset.univ fun s _ ↦ (hbm s).1
  have hbound_int : Integrable (sixBlockBound hN) (exp2RowMeasure N) := by
    refine hsum_int.mono' (continuous_sixBlockBound hN).measurable.aestronglyMeasurable ?_
    filter_upwards [ae_pos_exp2RowMeasure N] with r hr
    have hle := sixBlockBound_le_sum hN fun j ↦ (hr j).le
    rw [Real.norm_eq_abs, abs_of_nonneg hle.1]
    exact hle.2
  refine ⟨hbound_int, ?_⟩
  have hle_int : ∫ r, sixBlockBound hN r ∂exp2RowMeasure N ≤
      ∫ r, (∑ s : Fin 6, blockMin hN r s) ∂exp2RowMeasure N :=
    integral_mono_ae hbound_int hsum_int
      ((ae_pos_exp2RowMeasure N).mono fun r hr ↦ (sixBlockBound_le_sum hN fun j ↦ (hr j).le).2)
  rw [integral_finsetSum Finset.univ fun s _ ↦ (hbm s).1] at hle_int
  simp_rw [(hbm _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle_int
  refine hle_int.trans ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [Nat.cast_ofNat, show (6 : ℝ) * (2 / ((N / 6 : ℕ) : ℝ)) = 12 / ((N / 6 : ℕ) : ℝ) by ring,
    div_le_div_iff₀ hm0_pos hN_pos]
  linarith

/-- Logarithmic upper tail of `sixBlockBound` under `exp2RowMeasure N`. -/
lemma prob_sixBlockBound_gt_log_le {N : ℕ} (hN : 12 ≤ N) :
    (exp2RowMeasure N).real {r | 48 * Real.log (N : ℝ) / (N : ℝ) < sixBlockBound hN r} ≤
      6 / (N : ℝ) ^ 2 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure 1 2) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure one_pos two_pos
  let _ : IsProbabilityMeasure (exp2RowMeasure N) := isProbabilityMeasure_exp2RowMeasure N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  set t : ℝ := 48 * Real.log (N : ℝ) / (N : ℝ)
  have ht_pos : 0 < t := by positivity
  have hsub : {r : Fin N → ℝ | t < sixBlockBound hN r} ⊆
      ⋃ s ∈ (Finset.univ : Finset (Fin 6)), {r : Fin N → ℝ | t < blockMin hN r s} := by
    intro r hr
    simp only [mem_ofPred_eq, sixBlockBound, Finset.lt_sup'_iff] at hr
    obtain ⟨s, _, hs⟩ := hr
    exact mem_biUnion (Finset.mem_univ s) hs
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
  have hterm : ∀ s : Fin 6,
      (exp2RowMeasure N).real {r : Fin N → ℝ | t < blockMin hN r s} ≤ 1 / (N : ℝ) ^ 2 := by
    intro s
    have hmap : (exp2RowMeasure N).map (fun r ↦ blockMin hN r s) =
        TauCeti.Probability.weibullMeasure 1 (2 / ((N / 6 : ℕ) : ℝ)) := by
      simpa only [blockMin, sixBlock_card hN s, div_one, rpow_one] using
        map_inf_weibullMeasure (d := 1) (s := 2) one_pos two_pos (sixBlock_nonempty hN s)
    have hmeas := (continuous_blockMin hN s).measurable
    have hm0_pos : (0 : ℝ) < ((N / 6 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpre : {r : Fin N → ℝ | t < blockMin hN r s} = (fun r ↦ blockMin hN r s) ⁻¹' Ioi t := rfl
    rw [hpre, ← map_measureReal_apply hmeas measurableSet_Ioi, hmap,
      TauCeti.Probability.measureReal_Ioi_weibullMeasure one_pos (by positivity) ht_pos, rpow_one]
    have hN_le : (N : ℝ) ≤ 12 * ((N / 6 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N ≤ 12 * (N / 6))
    have hexp_le : 2 * Real.log (N : ℝ) ≤ t / (2 / ((N / 6 : ℕ) : ℝ)) := by
      have heq : t / (2 / ((N / 6 : ℕ) : ℝ)) =
          24 * ((N / 6 : ℕ) : ℝ) / (N : ℝ) * Real.log (N : ℝ) := by
        dsimp only [t]; field_simp [hN_pos.ne', hm0_pos.ne']; ring
      rw [heq]
      have hge2 : (2 : ℝ) ≤ 24 * ((N / 6 : ℕ) : ℝ) / (N : ℝ) := by
        rw [le_div_iff₀ hN_pos]; linarith
      exact mul_le_mul_of_nonneg_right hge2 hlog_pos.le
    calc exp (-(t / (2 / ((N / 6 : ℕ) : ℝ)))) ≤ exp (-(2 * Real.log (N : ℝ))) :=
          Real.exp_le_exp.mpr (neg_le_neg hexp_le)
      _ = 1 / (N : ℝ) ^ 2 := by
          rw [Real.exp_neg, show (2 : ℝ) * Real.log (N : ℝ) = ((2 : ℕ) : ℝ) * Real.log (N : ℝ)
            by norm_num, Real.exp_nat_mul, Real.exp_log hN_pos, one_div]
  refine (Finset.sum_le_sum fun s _ ↦ hterm s).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  norm_num

/-! ### 5. Main Walkup high-probability perfect-matching theorem -/

/-- **Walkup high-probability perfect-matching bound for `weibullMatrixMeasure d N`**:
for every `d ≥ 1` and target failure probability `δ_w > 0`, there exist a universal cost constant
`C_cost > 0` and threshold `N₀ ≥ 20` such that for all `N ≥ N₀`, with probability `> 1 - δ_w`,
there exists a perfect matching `σ` whose every edge is `≤ (48 * log N / N) ^ (1 / d)` and whose
total cost is `≤ C_cost * N ^ (1 - 1 / d)`. -/
theorem walkup_matching_exists_prob_lt {d δ_w : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ_w) :
    ∃ C_cost : ℝ, 0 < C_cost ∧ ∃ N₀ : ℕ, 20 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (weibullMatrixMeasure d N).real
        {Y : Fin N → Fin N → ℝ | ¬ ∃ σ : Equiv.Perm (Fin N),
          (∀ i, Y i (σ i) ≤ (48 * Real.log (N : ℝ) / (N : ℝ)) ^ (1 / d)) ∧
          matchingCost Y σ ≤ C_cost * (N : ℝ) ^ (1 - 1 / d)} < δ_w := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  set C_sum : ℝ := 1152 / δ_w
  have hC_sum_pos : 0 < C_sum := by positivity
  set C_cost : ℝ := C_sum ^ (1 / d) + 1
  have hC_cost_pos : 0 < C_cost := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (24600 / δ_w)
  refine ⟨C_cost, hC_cost_pos, max 20 N₁, le_max_left _ _, fun N hN ↦ ?_⟩
  have hN20 : 20 ≤ N := (le_max_left 20 N₁).trans hN
  have hN12 : 12 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let _ : IsProbabilityMeasure (exp2RowMeasure N) := isProbabilityMeasure_exp2RowMeasure N
  let _ : IsProbabilityMeasure (exp2MatrixMeasure N) := isProbabilityMeasure_exp2MatrixMeasure N
  let _ : IsProbabilityMeasure (weibullMatrixMeasure d N) :=
    isProbabilityMeasure_weibullMatrixMeasure hd_pos N
  let P := (exp2MatrixMeasure N).prod (exp2MatrixMeasure N)
  let _ : IsProbabilityMeasure P := inferInstance
  set t : ℝ := 48 * Real.log (N : ℝ) / (N : ℝ)
  set BadY : Set (Fin N → Fin N → ℝ) :=
    {Y | ¬ ∃ σ : Equiv.Perm (Fin N),
      (∀ i, Y i (σ i) ≤ t ^ (1 / d)) ∧
      matchingCost Y σ ≤ C_cost * (N : ℝ) ^ (1 - 1 / d)}
  have hBadY_meas : MeasurableSet BadY := by
    have heq : BadY = (⋃ σ : Equiv.Perm (Fin N),
        (⋂ i : Fin N, {Y : Fin N → Fin N → ℝ | Y i (σ i) ≤ t ^ (1 / d)}) ∩
          {Y : Fin N → Fin N → ℝ |
            matchingCost Y σ ≤ C_cost * (N : ℝ) ^ (1 - 1 / d)})ᶜ := by
      ext Y
      simp only [BadY, mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_inter_iff, mem_iInter]
    rw [heq]
    refine (MeasurableSet.iUnion fun σ ↦ (MeasurableSet.iInter fun i ↦ ?_).inter ?_).compl
    · exact measurableSet_le ((measurable_pi_apply (σ i)).comp (measurable_pi_apply i))
        measurable_const
    · have hm : Measurable (fun Y : Fin N → Fin N → ℝ ↦ matchingCost Y σ) :=
        Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_pi_apply (σ i)).comp (measurable_pi_apply i)
      exact measurableSet_le hm measurable_const
  have hmp := measurePreserving_combineExp2 hd_pos N
  rw [measureReal_def, ← hmp.measure_preimage hBadY_meas.nullMeasurableSet, ← measureReal_def]
  change P.real (combineExp2 d N ⁻¹' BadY) < δ_w
  let Sfn : (Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ) → ℝ := fun p ↦
    (∑ i : Fin N, sixBlockBound hN12 (p.1 i)) +
      ∑ j : Fin N, sixBlockBound hN12 (fun r ↦ p.2 r j)
  set E_no : Set ((Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ)) :=
    {p | ¬ ∃ σ : Equiv.Perm (Fin N), ∀ i, σ i ∈ walkupAdj p.1 p.2 i}
  set E_max : Set ((Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ)) :=
    (⋃ i ∈ (Finset.univ : Finset (Fin N)), {p | t < sixBlockBound hN12 (p.1 i)}) ∪
      (⋃ j ∈ (Finset.univ : Finset (Fin N)), {p | t < sixBlockBound hN12 (fun r ↦ p.2 r j)})
  set E_cost : Set ((Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ)) := {p | C_sum ≤ Sfn p}
  set E_pos : Set ((Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ)) :=
    {p | (∀ i j : Fin N, 0 < p.1 i j) ∧ ∀ i j : Fin N, 0 < p.2 i j}
  have hE_pos_ae : ∀ᵐ p ∂P, p ∈ E_pos := by
    have h1 : ∀ᵐ p ∂P, ∀ i j : Fin N, 0 < p.1 i j :=
      (measurePreserving_fst (μ := exp2MatrixMeasure N) (ν := exp2MatrixMeasure N))
        |>.quasiMeasurePreserving.ae (ae_pos_exp2MatrixMeasure N)
    have h2 : ∀ᵐ p ∂P, ∀ i j : Fin N, 0 < p.2 i j :=
      (measurePreserving_snd (μ := exp2MatrixMeasure N) (ν := exp2MatrixMeasure N))
        |>.quasiMeasurePreserving.ae (ae_pos_exp2MatrixMeasure N)
    filter_upwards [h1, h2] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  have hsub_ae : (combineExp2 d N ⁻¹' BadY) ⊆ E_no ∪ E_max ∪ E_cost ∪ E_posᶜ := by
    rintro ⟨E₁, E₂⟩ hbad
    by_contra hnot
    simp only [mem_union, not_or, mem_compl_iff, not_not] at hnot
    obtain ⟨⟨⟨hno, hmax⟩, hcost⟩, hpos⟩ := hnot
    simp only [E_no, mem_ofPred_eq, not_not] at hno
    obtain ⟨σ, hσ⟩ := hno
    simp only [E_max, mem_union, not_or, mem_iUnion, not_exists, Finset.mem_univ,
      mem_ofPred_eq, not_lt, true_imp_iff] at hmax
    simp only [E_cost, mem_ofPred_eq, not_le] at hcost
    have hedge_le : ∀ i : Fin N,
        min (E₁ i (σ i)) (E₂ i (σ i)) ≤
          max (sixBlockBound hN12 (E₁ i)) (sixBlockBound hN12 (fun r ↦ E₂ r (σ i))) := by
      intro i
      have hi := hσ i
      unfold walkupAdj at hi
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact (min_le_left _ _).trans
          ((entry_le_sixBlockBound hN12 (E₁ i) h1).trans (le_max_left _ _))
      · have h2' : i ∈ topSet 6 (fun r ↦ E₂ r (σ i)) := (Finset.mem_filter.mp h2).2
        exact (min_le_right _ _).trans
          ((entry_le_sixBlockBound hN12 (fun r ↦ E₂ r (σ i)) h2').trans (le_max_right _ _))
    have hgood1 : ∀ i : Fin N, combineExp2 d N (E₁, E₂) i (σ i) ≤ t ^ (1 / d) := by
      intro i
      rw [combineExp2_apply]
      exact rpow_le_rpow (le_min (hpos.1 i (σ i)).le (hpos.2 i (σ i)).le)
        ((hedge_le i).trans (max_le (hmax.1 i) (hmax.2 (σ i)))) (by positivity)
    have hgood2 : matchingCost (combineExp2 d N (E₁, E₂)) σ ≤ C_cost * (N : ℝ) ^ (1 - 1 / d) := by
      have hsum_min : ∑ i : Fin N, min (E₁ i (σ i)) (E₂ i (σ i)) ≤ Sfn (E₁, E₂) := by
        have hstep : ∀ i : Fin N,
            min (E₁ i (σ i)) (E₂ i (σ i)) ≤
              sixBlockBound hN12 (E₁ i) + sixBlockBound hN12 (fun r ↦ E₂ r (σ i)) := fun i ↦ by
          have hb1 : 0 ≤ sixBlockBound hN12 (E₁ i) :=
            (sixBlockBound_le_sum hN12 fun j ↦ (hpos.1 i j).le).1
          have hb2 : 0 ≤ sixBlockBound hN12 (fun r ↦ E₂ r (σ i)) :=
            (sixBlockBound_le_sum hN12 fun r ↦ (hpos.2 r (σ i)).le).1
          exact (hedge_le i).trans (max_le (by linarith) (by linarith))
        refine (Finset.sum_le_sum fun i _ ↦ hstep i).trans_eq ?_
        rw [Finset.sum_add_distrib]
        congr 1
        exact Equiv.sum_comp σ (fun j : Fin N ↦ sixBlockBound hN12 (fun r ↦ E₂ r j))
      have hw1 : ∑ _i : Fin N, (1 / (N : ℝ)) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']
      have hjensen := Real.arith_mean_le_rpow_mean (Finset.univ : Finset (Fin N))
        (fun _ ↦ 1 / (N : ℝ)) (fun i ↦ combineExp2 d N (E₁, E₂) i (σ i))
        (fun _ _ ↦ by positivity) hw1
        (fun i _ ↦ by
          rw [combineExp2_apply]
          exact rpow_nonneg (le_min (hpos.1 i (σ i)).le (hpos.2 i (σ i)).le) _)
        hd
      have hlhs : ∑ i : Fin N, (1 / (N : ℝ)) * combineExp2 d N (E₁, E₂) i (σ i) =
          matchingCost (combineExp2 d N (E₁, E₂)) σ / (N : ℝ) := by
        rw [matchingCost_apply, ← Finset.mul_sum, one_div_mul_eq_div]
      have hrhs : ∑ i : Fin N, (1 / (N : ℝ)) * (combineExp2 d N (E₁, E₂) i (σ i)) ^ d =
          (∑ i : Fin N, min (E₁ i (σ i)) (E₂ i (σ i))) / (N : ℝ) := by
        rw [← Finset.mul_sum, one_div_mul_eq_div]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [combineExp2_apply, ← rpow_mul (le_min (hpos.1 i (σ i)).le (hpos.2 i (σ i)).le),
          one_div_mul_cancel hd_pos.ne', rpow_one]
      rw [hlhs, hrhs] at hjensen
      have hdiv_le : matchingCost (combineExp2 d N (E₁, E₂)) σ / (N : ℝ) ≤
          (C_sum / (N : ℝ)) ^ (1 / d) :=
        hjensen.trans (rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun i _ ↦
          le_min (hpos.1 i (σ i)).le (hpos.2 i (σ i)).le) hN_pos.le)
          (div_le_div_of_nonneg_right (hsum_min.trans hcost.le) hN_pos.le) (by positivity))
      have hmul := (div_le_iff₀ hN_pos).mp hdiv_le
      have hpow_eq : (C_sum / (N : ℝ)) ^ (1 / d) * (N : ℝ) =
          C_sum ^ (1 / d) * (N : ℝ) ^ (1 - 1 / d) := by
        rw [div_rpow hC_sum_pos.le hN_pos.le, rpow_sub hN_pos, rpow_one]
        ring
      rw [hpow_eq] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_cost]; linarith)
        (rpow_nonneg hN_pos.le _))
    exact hbad ⟨σ, hgood1, hgood2⟩
  have hP_pos_compl : P.real E_posᶜ = 0 := by
    rw [measureReal_def, Set.compl_def, ae_iff.mp hE_pos_ae, ENNReal.toReal_zero]
  have hP_no : P.real E_no ≤ 12288 / (N : ℝ) := prob_walkup_no_matching_le hN20
  have hmp_row1 : ∀ i : Fin N, MeasurePreserving
      (fun p : (Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ) ↦ p.1 i) P (exp2RowMeasure N) :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ exp2RowMeasure N) i).comp
      (measurePreserving_fst (μ := exp2MatrixMeasure N) (ν := exp2MatrixMeasure N))
  have hmp_row2 : ∀ j : Fin N, MeasurePreserving
      (fun p : (Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ) ↦ (fun r ↦ p.2 r j))
      P (exp2RowMeasure N) :=
    fun j ↦ (measurePreserving_eval (fun _ : Fin N ↦ exp2RowMeasure N) j).comp
      ((measurePreserving_transpose_exp2MatrixMeasure N).comp
        (measurePreserving_snd (μ := exp2MatrixMeasure N) (ν := exp2MatrixMeasure N)))
  have hP_max : P.real E_max ≤ 12 / (N : ℝ) := by
    have hmeas : MeasurableSet {r : Fin N → ℝ | t < sixBlockBound hN12 r} :=
      measurableSet_lt measurable_const (continuous_sixBlockBound hN12).measurable
    have hside : ∀ (g : Fin N → ((Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ)) → Fin N → ℝ),
        (∀ k, MeasurePreserving (g k) P (exp2RowMeasure N)) →
        P.real (⋃ k ∈ (Finset.univ : Finset (Fin N)), {p | t < sixBlockBound hN12 (g k p)}) ≤
          6 / (N : ℝ) := by
      intro g hg
      refine (measureReal_biUnion_finset_le (μ := P) Finset.univ _).trans ?_
      have hterm : ∀ k : Fin N,
          P.real {p | t < sixBlockBound hN12 (g k p)} ≤ 6 / (N : ℝ) ^ 2 := fun k ↦ by
        rw [measureReal_def,
          show {p | t < sixBlockBound hN12 (g k p)} = g k ⁻¹' {r | t < sixBlockBound hN12 r}
            from rfl,
          (hg k).measure_preimage hmeas.nullMeasurableSet, ← measureReal_def]
        exact prob_sixBlockBound_gt_log_le hN12
      refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_pos.ne']
    have hs1 := hside (fun i p ↦ p.1 i) hmp_row1
    have hs2 := hside (fun j p r ↦ p.2 r j) hmp_row2
    have hadd : (6 : ℝ) / (N : ℝ) + 6 / (N : ℝ) = 12 / (N : ℝ) := by ring
    exact (measureReal_union_le (μ := P) _ _).trans (by linarith)
  have hP_cost : P.real E_cost ≤ δ_w / 4 := by
    have hrow := integral_sixBlockBound_le hN12
    have hside_int : ∀ (g : Fin N → ((Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ)) → Fin N → ℝ),
        (∀ k, MeasurePreserving (g k) P (exp2RowMeasure N)) →
        Integrable (fun p ↦ ∑ k : Fin N, sixBlockBound hN12 (g k p)) P ∧
          ∫ p, (∑ k : Fin N, sixBlockBound hN12 (g k p)) ∂P ≤ 144 := by
      intro g hg
      have hk : ∀ k : Fin N, Integrable (fun p ↦ sixBlockBound hN12 (g k p)) P ∧
          ∫ p, sixBlockBound hN12 (g k p) ∂P ≤ 144 / (N : ℝ) := fun k ↦ by
        refine ⟨(hg k).integrable_comp_of_integrable hrow.1, ?_⟩
        have hmap_eq : P.map (g k) = exp2RowMeasure N := (hg k).map_eq
        have heq := integral_map (hg k).measurable.aemeasurable (f := sixBlockBound hN12)
          (by rw [hmap_eq]; exact hrow.1.aestronglyMeasurable)
        rw [hmap_eq] at heq
        rw [← heq]
        exact hrow.2
      refine ⟨integrable_finsetSum Finset.univ fun k _ ↦ (hk k).1, ?_⟩
      rw [integral_finsetSum Finset.univ fun k _ ↦ (hk k).1]
      refine (Finset.sum_le_sum fun k _ ↦ (hk k).2).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_pos.ne']
    have hs1 := hside_int (fun i p ↦ p.1 i) hmp_row1
    have hs2 := hside_int (fun j p r ↦ p.2 r j) hmp_row2
    have hS_int : Integrable Sfn P := hs1.1.add hs2.1
    have hS_nonneg : 0 ≤ᵐ[P] Sfn := hE_pos_ae.mono fun p hp ↦
      add_nonneg (Finset.sum_nonneg fun i _ ↦ (sixBlockBound_le_sum hN12 fun j ↦ (hp.1 i j).le).1)
        (Finset.sum_nonneg fun j _ ↦ (sixBlockBound_le_sum hN12 fun r ↦ (hp.2 r j).le).1)
    have hS_exp : ∫ p, Sfn p ∂P ≤ 288 := by
      change ∫ p, ((∑ i : Fin N, sixBlockBound hN12 (p.1 i)) +
          ∑ j : Fin N, sixBlockBound hN12 (fun r ↦ p.2 r j)) ∂P ≤ 288
      rw [integral_add hs1.1 hs2.1]
      linarith [hs1.2, hs2.2]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hS_nonneg hS_int C_sum
    have hdiv : P.real E_cost ≤ 288 / C_sum := by
      rw [le_div_iff₀ hC_sum_pos, mul_comm]
      exact hmarkov.trans hS_exp
    refine hdiv.trans_eq ?_
    dsimp only [C_sum]
    field_simp [hδ.ne']
    norm_num
  have htotal : P.real (combineExp2 d N ⁻¹' BadY) ≤
      P.real E_no + P.real E_max + P.real E_cost + P.real E_posᶜ := by
    have h1 := measureReal_mono (μ := P) hsub_ae
    have h2 := measureReal_union_le (μ := P) (E_no ∪ E_max ∪ E_cost) E_posᶜ
    have h3 := measureReal_union_le (μ := P) (E_no ∪ E_max) E_cost
    have h4 := measureReal_union_le (μ := P) E_no E_max
    linarith
  have hN_big : 12300 / (N : ℝ) < δ_w / 2 := by
    have hN1_le : (N₁ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_right 20 N₁).trans hN)
    have hgt : 24600 / δ_w < (N : ℝ) := hN₁.trans_le hN1_le
    rw [div_lt_iff₀ hN_pos]
    have hmul := (div_lt_iff₀ hδ).mp hgt
    linarith
  have hadd_N : (12288 : ℝ) / (N : ℝ) + 12 / (N : ℝ) = 12300 / (N : ℝ) := by ring
  linarith

end

end ProbabilityTheory
