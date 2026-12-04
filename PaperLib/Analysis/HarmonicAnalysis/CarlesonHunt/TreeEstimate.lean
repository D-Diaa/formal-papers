module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt.TreeProjection
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Constructive Whitney Decomposition and Single-Tree Estimate

This module proves the fundamental Carleson–Hunt single-tree estimate `norm_carlesonForm_tree_le`:

`‖carlesonForm N T f g‖ ≤ treeConst M * E * μ * (2 : ℝ) ^ kTop`

for any finite tree `T` with top `(kTop, nTop, ξTop)`, energy bound `E`, and mass bound `μ`
(at decay exponent `M ≥ 2`).

The proof decomposes `ℝ` into the exterior `(fiveDyadic kTop nTop)ᶜ` plus a constructive finite
Whitney partition `whitneySplit` of `fiveDyadic kTop nTop`:
* The exterior and the small tiles (`P.k ≤ k_J`) on each Whitney interval `J` are bounded via
  `integral_tile_term_le_of_dist`, geometric scale decay, and inverse-square spatial decay.
* Large `1`-tiles (`P.k > k_J`, `ξTop ∈ P.freqLeft`) have pairwise disjoint `tileSet` across
  scales and are bounded pointwise by `8 * phiDecayConst 2 * E` on a mass-controlled set `E_J`.
* Large `2`-tiles (`P.k > k_J`, `ξTop ∈ P.freqRight`) reduce to a scale-interval truncation
  controlled by `enorm_twoTree_range_le_maximalFunction`, averaged over `y ∈ J`, and summed via
  Cauchy–Schwarz, `TauCeti.lintegral_rpow_maximalFunction_le`, and
  `integral_norm_sq_sum_twoTree_le`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set
open scoped ContDiff ENNReal Finset FourierTransform NNReal SchwartzMap Topology

namespace CarlesonHunt

/-! ### 1. Constructive Finite Whitney Decomposition -/

/-- The five-fold dyadic neighborhood `⋃_{r ∈ {-2,-1,0,1,2}} dyadicInt k (n + r)`. -/
def fiveDyadic (k n : ℤ) : Set ℝ :=
  Set.Ico (((n - 2 : ℤ) : ℝ) * (2 : ℝ) ^ k) (((n + 3 : ℤ) : ℝ) * (2 : ℝ) ^ k)

lemma fiveDyadic_def (k n : ℤ) :
    fiveDyadic k n =
      Set.Ico (((n - 2 : ℤ) : ℝ) * (2 : ℝ) ^ k) (((n + 3 : ℤ) : ℝ) * (2 : ℝ) ^ k) := by rfl

lemma measurableSet_fiveDyadic (k n : ℤ) : MeasurableSet (fiveDyadic k n) := by
  rw [fiveDyadic_def]
  exact measurableSet_Ico

lemma volume_fiveDyadic (k n : ℤ) :
    volume (fiveDyadic k n) = ENNReal.ofReal (5 * (2 : ℝ) ^ k) := by
  rw [fiveDyadic_def, Real.volume_Ico]
  congr 1
  push_cast
  ring

/-- The 5 dyadic indices covering `fiveDyadic k n`. -/
def fiveOffsets : Finset ℤ := {-2, -1, 0, 1, 2}

lemma fiveDyadic_eq_biUnion (k n : ℤ) :
    fiveDyadic k n = ⋃ r ∈ fiveOffsets, dyadicInt k (n + r) := by
  ext x
  simp only [fiveDyadic_def, fiveOffsets, Set.mem_Ico, Set.mem_iUnion, Finset.mem_insert,
    Finset.mem_singleton, dyadicInt_def]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
  constructor
  · rintro ⟨hl, hu⟩
    by_cases h1 : x < ((n - 1 : ℤ) : ℝ) * (2 : ℝ) ^ k
    · exact ⟨-2, Or.inl rfl, by push_cast at hl ⊢; linarith, by push_cast at h1 ⊢; linarith⟩
    · by_cases h2' : x < (n : ℝ) * (2 : ℝ) ^ k
      · exact ⟨-1, Or.inr (Or.inl rfl), by push_cast at h1 ⊢; linarith,
          by push_cast at h2' ⊢; linarith⟩
      · by_cases h3 : x < ((n + 1 : ℤ) : ℝ) * (2 : ℝ) ^ k
        · exact ⟨0, Or.inr (Or.inr (Or.inl rfl)), by push_cast at h2' ⊢; linarith,
            by push_cast at h3 ⊢; linarith⟩
        · by_cases h4 : x < ((n + 2 : ℤ) : ℝ) * (2 : ℝ) ^ k
          · exact ⟨1, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by push_cast at h3 ⊢; linarith,
              by push_cast at h4 ⊢; linarith⟩
          · exact ⟨2, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by push_cast at h4 ⊢; linarith,
              by push_cast at hu ⊢; linarith⟩
  · rintro ⟨r, hr, hl, hu⟩
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      · push_cast at hl hu ⊢; constructor <;> nlinarith

/-- A dyadic interval `(k, n)` is Whitney-admissible for `T` if no tile `P ∈ T` with `P.k ≤ k`
has its scale-`k` ancestor within `{n - 1, n, n + 1}`. -/
def isGoodDyadic (T : Finset Tile) (k n : ℤ) : Prop :=
  ∀ P ∈ T, P.k ≤ k →
    ¬ (n - 1 ≤ dyadicAncestorIdx P.k k P.n ∧ dyadicAncestorIdx P.k k P.n ≤ n + 1)

lemma isGoodDyadic_iff (T : Finset Tile) (k n : ℤ) :
    isGoodDyadic T k n ↔
      ∀ P ∈ T, P.k ≤ k →
        ¬ (n - 1 ≤ dyadicAncestorIdx P.k k P.n ∧ dyadicAncestorIdx P.k k P.n ≤ n + 1) := by
  rfl

instance decidableIsGoodDyadic (T : Finset Tile) (k n : ℤ) : Decidable (isGoodDyadic T k n) :=
  decidable_of_iff _ (isGoodDyadic_iff T k n).symm

/-- Constructive finite Whitney splitting of `dyadicInt k n` up to depth `d`. -/
def whitneySplit (T : Finset Tile) : ℕ → ℤ → ℤ → Finset (ℤ × ℤ)
  | 0, k, n => {(k, n)}
  | d + 1, k, n =>
      if isGoodDyadic T k n then {(k, n)}
      else whitneySplit T d (k - 1) (2 * n) ∪ whitneySplit T d (k - 1) (2 * n + 1)

@[simp]
lemma whitneySplit_zero (T : Finset Tile) (k n : ℤ) :
    whitneySplit T 0 k n = {(k, n)} := by rfl

lemma whitneySplit_scale_le (T : Finset Tile) :
    ∀ (d : ℕ) (k n : ℤ) (q : ℤ × ℤ), q ∈ whitneySplit T d k n →
      k - (d : ℤ) ≤ q.1 ∧ q.1 ≤ k
  | 0, k, n, q, hq => by
      simp only [whitneySplit, Finset.mem_singleton] at hq
      subst hq; omega
  | d + 1, k, n, q, hq => by
      simp only [whitneySplit] at hq
      split_ifs at hq with hg
      · simp only [Finset.mem_singleton] at hq
        subst hq; omega
      · rcases Finset.mem_union.mp hq with hl | hr
        · have := whitneySplit_scale_le T d (k - 1) (2 * n) q hl; omega
        · have := whitneySplit_scale_le T d (k - 1) (2 * n + 1) q hr; omega

lemma whitneySplit_subset (T : Finset Tile) :
    ∀ (d : ℕ) (k n : ℤ) (q : ℤ × ℤ), q ∈ whitneySplit T d k n →
      dyadicInt q.1 q.2 ⊆ dyadicInt k n
  | 0, k, n, q, hq => by
      simp only [whitneySplit, Finset.mem_singleton] at hq
      subst hq; exact Subset.rfl
  | d + 1, k, n, q, hq => by
      simp only [whitneySplit] at hq
      split_ifs at hq with hg
      · simp only [Finset.mem_singleton] at hq
        subst hq; exact Subset.rfl
      · rcases Finset.mem_union.mp hq with hl | hr
        · exact (whitneySplit_subset T d (k - 1) (2 * n) q hl).trans
            (by rw [dyadicInt_split k n]; exact subset_union_left)
        · exact (whitneySplit_subset T d (k - 1) (2 * n + 1) q hr).trans
            (by rw [dyadicInt_split k n]; exact subset_union_right)

lemma whitneySplit_biUnion (T : Finset Tile) :
    ∀ (d : ℕ) (k n : ℤ),
      (⋃ q ∈ whitneySplit T d k n, dyadicInt q.1 q.2) = dyadicInt k n
  | 0, k, n => by simp [whitneySplit]
  | d + 1, k, n => by
      simp only [whitneySplit]
      split_ifs with hg
      · simp
      · rw [Finset.set_biUnion_union, whitneySplit_biUnion T d (k - 1) (2 * n),
          whitneySplit_biUnion T d (k - 1) (2 * n + 1), ← dyadicInt_split k n]

lemma whitneySplit_pairwiseDisjoint (T : Finset Tile) :
    ∀ (d : ℕ) (k n : ℤ),
      (whitneySplit T d k n : Set (ℤ × ℤ)).PairwiseDisjoint
        (fun q => dyadicInt q.1 q.2)
  | 0, k, n => by simp [whitneySplit]
  | d + 1, k, n => by
      simp only [whitneySplit]
      split_ifs with hg
      · simp
      · intro q₁ hq₁ q₂ hq₂ hne
        simp only [Finset.mem_coe, Finset.mem_union] at hq₁ hq₂
        rcases hq₁ with h1 | h1 <;> rcases hq₂ with h2 | h2
        · exact whitneySplit_pairwiseDisjoint T d (k - 1) (2 * n) h1 h2 hne
        · exact (dyadicInt_left_disjoint_right k n).mono
            (whitneySplit_subset T d (k - 1) (2 * n) q₁ h1)
            (whitneySplit_subset T d (k - 1) (2 * n + 1) q₂ h2)
        · exact (dyadicInt_left_disjoint_right k n).symm.mono
            (whitneySplit_subset T d (k - 1) (2 * n + 1) q₁ h1)
            (whitneySplit_subset T d (k - 1) (2 * n) q₂ h2)
        · exact whitneySplit_pairwiseDisjoint T d (k - 1) (2 * n + 1) h1 h2 hne

lemma whitneySplit_good (T : Finset Tile) :
    ∀ (d : ℕ) (k n : ℤ), (∀ P ∈ T, k - (d : ℤ) < P.k) →
      ∀ q ∈ whitneySplit T d k n, isGoodDyadic T q.1 q.2
  | 0, k, n, hmin, q, hq => by
      simp only [whitneySplit, Finset.mem_singleton] at hq
      subst hq
      intro P hP hle
      have := hmin P hP
      omega
  | d + 1, k, n, hmin, q, hq => by
      simp only [whitneySplit] at hq
      split_ifs at hq with hg
      · simp only [Finset.mem_singleton] at hq
        subst hq; exact hg
      · rcases Finset.mem_union.mp hq with hl | hr
        · exact whitneySplit_good T d (k - 1) (2 * n) (fun P hP => by have := hmin P hP; omega)
            q hl
        · exact whitneySplit_good T d (k - 1) (2 * n + 1)
            (fun P hP => by have := hmin P hP; omega) q hr

lemma whitneySplit_parent_not_good (T : Finset Tile) :
    ∀ (d : ℕ) (k n : ℤ) (q : ℤ × ℤ), q ∈ whitneySplit T d k n → q.1 < k →
      ¬ isGoodDyadic T (q.1 + 1) (q.2 / 2)
  | 0, k, n, q, hq, hlt => by
      simp only [whitneySplit, Finset.mem_singleton] at hq
      subst hq; omega
  | d + 1, k, n, q, hq, hlt => by
      simp only [whitneySplit] at hq
      split_ifs at hq with hg
      · simp only [Finset.mem_singleton] at hq
        subst hq; omega
      · have hbranch : ∀ m : ℤ, m / 2 = n → q ∈ whitneySplit T d (k - 1) m →
            ¬ isGoodDyadic T (q.1 + 1) (q.2 / 2) := fun m hm hq' => by
          have hle := (whitneySplit_scale_le T d (k - 1) m q hq').2
          by_cases heq : q.1 = k - 1
          · have hsub := whitneySplit_subset T d (k - 1) m q hq'
            rw [heq] at hsub
            have hq2 : q.2 = m :=
              (existsUnique_mem_dyadicInt (k - 1) (dyadicCenter (k - 1) q.2)).unique
                (dyadicCenter_mem_dyadicInt _ _) (hsub (dyadicCenter_mem_dyadicInt (k - 1) q.2))
            rw [show q.1 + 1 = k by omega, hq2, hm]; exact hg
          · exact whitneySplit_parent_not_good T d (k - 1) m q hq' (by omega)
        rcases Finset.mem_union.mp hq with hl | hr
        · exact hbranch (2 * n) (by omega) hl
        · exact hbranch (2 * n + 1) (by omega) hr

/-! ### 2. Finite Summation Helpers, Exterior Bound, and Small-Tile Bound -/

/-- Finite geometric series bound `∑ d ∈ D, (1/4)^d ≤ 4/3`. -/
lemma sum_inv_four_pow_le (D : Finset ℕ) :
    ∑ d ∈ D, (4 : ℝ)⁻¹ ^ d ≤ 4 / 3 := by
  let K := D.sup id + 1
  have hsub : D ⊆ Finset.range K := fun d hd =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hd))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  rw [geom_sum_eq (by norm_num : (4 : ℝ)⁻¹ ≠ 1)]
  have hpos : 0 ≤ (4 : ℝ)⁻¹ ^ K := by positivity
  have hden : ((4 : ℝ)⁻¹ - 1) = -(3 / 4 : ℝ) := by norm_num
  rw [hden]
  linarith

/-- Finite telescoping sum bound `∑_{n' ∈ S} 1 / |n' - n|^2 ≤ 2` when `|n' - n| ≥ 2`. -/
lemma sum_inv_sq_int_ge_two_le (n : ℤ) (S : Finset ℤ)
    (hS : ∀ n' ∈ S, 2 ≤ |n' - n|) :
    ∑ n' ∈ S, (1 : ℝ) / ((|n' - n| : ℤ) : ℝ) ^ 2 ≤ 2 := by
  have hnat : ∀ T : Finset ℕ, (∀ r ∈ T, 2 ≤ r) → ∑ r ∈ T, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 := by
    intro T hT
    let M := T.sup id + 1
    have hsub : T ⊆ (Finset.range M).filter (fun r => 2 ≤ r) := fun r hr =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hr)),
        hT r hr⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    have htel : ∀ m : ℕ,
        ∑ r ∈ (Finset.range m).filter (fun r => 2 ≤ r), (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        by_cases hm : 2 ≤ m
        · have hstep : ∑ r ∈ (Finset.range (m + 1)).filter (fun r => 2 ≤ r),
              (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 - 1 / (m : ℝ) := by
            clear ih
            induction m, hm using Nat.le_induction with
            | base =>
              have : (Finset.range 3).filter (fun r => 2 ≤ r) = {2} := by decide
              rw [this]; norm_num
            | succ k hk ihk =>
              have hfilt : (Finset.range (k + 1 + 1)).filter (fun r => 2 ≤ r) =
                  insert (k + 1) ((Finset.range (k + 1)).filter (fun r => 2 ≤ r)) := by
                rw [Finset.range_add_one, Finset.filter_insert]
                simp [show 2 ≤ k + 1 by omega]
              rw [hfilt, Finset.sum_insert (by simp)]
              have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
              have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              have hle : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
                have hsub' : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) =
                    1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
                  rw [div_sub_div _ _ hkpos.ne' hk1pos.ne']; ring
                rw [hsub']
                exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
              push_cast
              linarith
          have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
          linarith [one_div_pos.mpr hmpos]
        · simp only [Finset.range_add_one, Finset.filter_insert, hm, ↓reduceIte]
          exact ih
    exact htel M
  have hside : ∀ U : Finset ℤ, U ⊆ S → Set.InjOn (fun n' : ℤ => (n' - n).natAbs) ↑U →
      ∑ n' ∈ U, (1 : ℝ) / ((|n' - n| : ℤ) : ℝ) ^ 2 ≤ 1 := fun U hU hinj => by
    have hrew : ∑ n' ∈ U, (1 : ℝ) / ((|n' - n| : ℤ) : ℝ) ^ 2 =
        ∑ r ∈ U.image (fun n' : ℤ => (n' - n).natAbs), (1 : ℝ) / (r : ℝ) ^ 2 := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun n' _ => by simp
    rw [hrew]
    refine hnat _ fun r hr => ?_
    rcases Finset.mem_image.mp hr with ⟨n', hn', rfl⟩
    have h2 := hS n' (hU hn')
    have habs : ((n' - n).natAbs : ℤ) = |n' - n| := Int.natCast_natAbs (n' - n)
    omega
  rw [← Finset.sum_filter_add_sum_filter_not S (fun n' => n < n') _]
  have hpos_le := hside (S.filter (fun n' => n < n')) (Finset.filter_subset _ _)
    fun a ha b hb h => by
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      have hc : ((a - n).natAbs : ℤ) = ((b - n).natAbs : ℤ) := by exact_mod_cast h
      rw [Int.natAbs_of_nonneg (by omega), Int.natAbs_of_nonneg (by omega)] at hc; omega
  have hneg_le := hside (S.filter (fun n' => ¬ (n < n'))) (Finset.filter_subset _ _)
    fun a ha b hb h => by
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      have hc : ((a - n).natAbs : ℤ) = ((b - n).natAbs : ℤ) := by exact_mod_cast h
      rw [Int.ofNat_natAbs_of_nonpos (by omega), Int.ofNat_natAbs_of_nonpos (by omega)] at hc
      omega
  linarith

/-- Cardinality of tree tiles at scale `k - d` whose scale-`k` ancestor is `n'`. -/
lemma card_tree_fiber_le {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ}
    (hT : IsTree T kTop nTop ξTop) (k n' : ℤ) (d : ℕ) :
    (T.filter (fun P => P.k = k - (d : ℤ) ∧ dyadicAncestorIdx P.k k P.n = n')).card ≤ 2 ^ d := by
  let F := T.filter (fun P => P.k = k - (d : ℤ) ∧ dyadicAncestorIdx P.k k P.n = n')
  have hinj : Set.InjOn (fun P : Tile => P.n) ↑F := by
    intro P hP P' hP' hn
    simp only [F, Finset.mem_coe, Finset.mem_filter] at hP hP'
    have hk : P.k = P'.k := hP.2.1.trans hP'.2.1.symm
    have hm : P.m = P'.m := tree_m_eq_of_k_eq hT hP.1 hP'.1 hk
    exact Tile.ext hk hn hm
  have hmaps : F.image (fun P : Tile => P.n) ⊆
      Finset.Ico (n' * (2 : ℤ) ^ d) ((n' + 1) * (2 : ℤ) ^ d) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨P, hP, rfl⟩
    simp only [F, Finset.mem_filter] at hP
    have hanc : P.n / (2 : ℤ) ^ d = n' := by
      have := hP.2.2
      rw [dyadicAncestorIdx_def, hP.2.1] at this
      simpa using this
    have hpos : (0 : ℤ) < (2 : ℤ) ^ d := by positivity
    rw [Finset.mem_Ico]
    have hmod := Int.emod_nonneg P.n hpos.ne'
    have hmodlt := Int.emod_lt_of_pos P.n hpos
    have hdiv := Int.mul_ediv_add_emod P.n ((2 : ℤ) ^ d)
    rw [hanc] at hdiv
    constructor <;> nlinarith
  calc F.card = (F.image (fun P : Tile => P.n)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ico (n' * (2 : ℤ) ^ d) ((n' + 1) * (2 : ℤ) ^ d)).card := Finset.card_le_card hmaps
    _ = 2 ^ d := by
        rw [Int.card_Ico]
        have hsub : (n' + 1) * (2 : ℤ) ^ d - n' * (2 : ℤ) ^ d = (2 : ℤ) ^ d := by ring
        rw [hsub]
        exact_mod_cast Int.toNat_pow_of_nonneg (by norm_num : (0 : ℤ) ≤ 2) d

/-- Unified off-support tile bound: if every `x ∈ s` lies at distance at least `c * 2^{P.k}` from
`P.spatialCenter`, then integrating the `P`-term over `s` gains a factor `(c^2)⁻¹`. -/
private lemma integral_tile_term_le_of_dist {M : ℕ} (hM : 2 ≤ M) {N : ℝ → ℝ} (hN : Measurable N)
    {G' s : Set ℝ} (hG' : MeasurableSet G') (hs : MeasurableSet s)
    {T : Finset Tile} {f g : ℝ → ℂ} {E μ c : ℝ}
    (hE : HasEnergyBound T f E) (hμ : HasMassBound M N G' T μ)
    (hg_meas : Measurable g) (hg_supp : ∀ x, x ∉ G' → g x = 0) (hg_norm : ∀ x, ‖g x‖ ≤ 1)
    {P : Tile} (hP : P ∈ T) (hc : 0 < c)
    (hdist : ∀ x ∈ s, c * (2 : ℝ) ^ P.k ≤ |x - P.spatialCenter|) :
    ∫ x in s,
        ‖tileCoeff f P * wavePacket P x *
          (tileSet N P).indicator (fun _ => (1 : ℂ)) x * star (g x)‖ ≤
      (phiDecayConst (M + 2) * E * μ) * ((c ^ 2)⁻¹ * P.spatialLen) := by
  have hpt : ∀ x ∈ s,
      ‖tileCoeff f P * wavePacket P x *
        (tileSet N P).indicator (fun _ => (1 : ℂ)) x * star (g x)‖ ≤
      (tileFullSet N P ∩ G').indicator
        (fun x => (phiDecayConst (M + 2) * E * (c ^ 2)⁻¹) * P.weight M x) x := fun x hx => by
    by_cases hxG : x ∈ tileFullSet N P ∩ G'
    · rw [Set.indicator_of_mem hxG]
      have hw2 : P.weight 2 x ≤ (c ^ 2)⁻¹ := by
        rw [Tile.weight_eq, bumpWeight_def, Real.rpow_neg (by positivity), Nat.cast_ofNat,
          Real.rpow_two]
        have hbase : c ≤ 1 + |x - P.spatialCenter| / (2 : ℝ) ^ P.k := by
          have := (le_div_iff₀ (two_zpow_pos P.k)).mpr (hdist x hx)
          linarith
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hc.le hbase 2)
      have hce := norm_tileCoeff_le_of_energy hE hP
      have hw := norm_wavePacket_le (M + 2) P x
      have hsplit : P.weight (M + 2) x = P.weight M x * P.weight 2 x := by
        simp only [Tile.weight_eq]
        exact bumpWeight_mul_add M 2 P.k P.spatialCenter x
      have hind : ‖(tileSet N P).indicator (fun _ => (1 : ℂ)) x‖ ≤ 1 := by
        by_cases h1 : x ∈ tileSet N P <;> simp [h1]
      have hcancel : (2 : ℝ) ^ ((P.k : ℝ) / 2) * (2 : ℝ) ^ (-(P.k : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        ring_nf; simp
      calc ‖tileCoeff f P * wavePacket P x *
              (tileSet N P).indicator (fun _ => (1 : ℂ)) x * star (g x)‖
          = ‖tileCoeff f P‖ * ‖wavePacket P x‖ *
              ‖(tileSet N P).indicator (fun _ => (1 : ℂ)) x‖ * ‖g x‖ := by simp
        _ ≤ (E * (2 : ℝ) ^ ((P.k : ℝ) / 2)) *
              (phiDecayConst (M + 2) * (2 : ℝ) ^ (-(P.k : ℝ) / 2) * P.weight (M + 2) x) *
              1 * 1 := by
            have hE0 := hE.1
            have hphi0 := (phiDecayConst_pos (M + 2)).le
            have hw0 : 0 ≤ P.weight (M + 2) x := by
              rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le
            gcongr
            exact hg_norm x
        _ = phiDecayConst (M + 2) * E * P.weight 2 x * P.weight M x := by
            rw [hsplit]
            calc E * (2 : ℝ) ^ ((P.k : ℝ) / 2) *
                  (phiDecayConst (M + 2) * (2 : ℝ) ^ (-(P.k : ℝ) / 2) *
                    (P.weight M x * P.weight 2 x)) * 1 * 1
                = phiDecayConst (M + 2) * E *
                    ((2 : ℝ) ^ ((P.k : ℝ) / 2) * (2 : ℝ) ^ (-(P.k : ℝ) / 2)) *
                    P.weight 2 x * P.weight M x := by ring
              _ = _ := by rw [hcancel, mul_one]
        _ ≤ phiDecayConst (M + 2) * E * (c ^ 2)⁻¹ * P.weight M x := by
            have hE0 := hE.1
            have hphi0 := (phiDecayConst_pos (M + 2)).le
            have hw0 : 0 ≤ P.weight M x := by
              rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le
            gcongr
    · rw [Set.indicator_of_notMem hxG]
      by_cases hx1 : x ∈ tileSet N P
      · have hx2 : x ∉ G' := fun h => hxG ⟨tileSet_subset_tileFullSet N P hx1, h⟩
        simp [hg_supp x hx2]
      · simp [Set.indicator_of_notMem hx1]
  have hdom_int : Integrable (fun x => (tileFullSet N P ∩ G').indicator
      (fun x => (phiDecayConst (M + 2) * E * (c ^ 2)⁻¹) * P.weight M x) x) volume := by
    have hbw : Integrable (fun x => P.weight M x) volume := by
      simp_rw [Tile.weight_eq]
      exact integrable_bumpWeight hM P.k P.spatialCenter
    exact (hbw.const_mul _).indicator ((measurableSet_tileFullSet hN P).inter hG')
  calc ∫ x in s,
          ‖tileCoeff f P * wavePacket P x *
            (tileSet N P).indicator (fun _ => (1 : ℂ)) x * star (g x)‖
      ≤ ∫ x in s, (tileFullSet N P ∩ G').indicator
          (fun x => (phiDecayConst (M + 2) * E * (c ^ 2)⁻¹) * P.weight M x) x :=
        setIntegral_mono_on (integrable_tile_term hN f g hg_meas hg_norm P).norm.integrableOn
          hdom_int.integrableOn hs hpt
    _ ≤ ∫ x, (tileFullSet N P ∩ G').indicator
          (fun x => (phiDecayConst (M + 2) * E * (c ^ 2)⁻¹) * P.weight M x) x := by
        refine setIntegral_le_integral hdom_int (.of_forall fun x => ?_)
        refine Set.indicator_nonneg (fun y _ => ?_) x
        rw [Tile.weight_eq]
        positivity [phiDecayConst_pos (M + 2), hE.1, bumpWeight_pos M P.k P.spatialCenter y]
    _ = (phiDecayConst (M + 2) * E * (c ^ 2)⁻¹) *
          ∫ x in tileFullSet N P ∩ G', P.weight M x := by
        rw [integral_indicator ((measurableSet_tileFullSet hN P).inter hG'), integral_const_mul]
    _ ≤ (phiDecayConst (M + 2) * E * (c ^ 2)⁻¹) * (μ * P.spatialLen) := by
        have hE0 := hE.1
        have hphi0 := (phiDecayConst_pos (M + 2)).le
        gcongr
        exact hμ.2 P hP P le_rfl
    _ = (phiDecayConst (M + 2) * E * μ) * ((c ^ 2)⁻¹ * P.spatialLen) := by ring

/-- Exterior bound: the integral of the tree operator outside `fiveDyadic kTop nTop`. -/
lemma tree_exterior_le {M : ℕ} (hM : 2 ≤ M) {N : ℝ → ℝ} (hN : Measurable N)
    {G' : Set ℝ} (hG' : MeasurableSet G')
    {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ} (hT : IsTree T kTop nTop ξTop)
    {f g : ℝ → ℂ} {E μ : ℝ} (hE : HasEnergyBound T f E) (hμ : HasMassBound M N G' T μ)
    (hg_meas : Measurable g) (hg_supp : ∀ x, x ∉ G' → g x = 0) (hg_norm : ∀ x, ‖g x‖ ≤ 1) :
    ∫ x in (fiveDyadic kTop nTop)ᶜ, ‖carlesonModel N T f x * star (g x)‖ ≤
      (phiDecayConst (M + 2) / 3) * E * μ * (2 : ℝ) ^ kTop := by
  have hsum_bound : ∀ x ∈ (fiveDyadic kTop nTop)ᶜ,
      ‖carlesonModel N T f x * star (g x)‖ ≤
        ∑ P ∈ T, ‖tileCoeff f P * wavePacket P x *
          (tileSet N P).indicator (fun _ => (1 : ℂ)) x * star (g x)‖ := fun x _ => by
    rw [carlesonModel_def, Finset.sum_mul]
    exact norm_sum_le T _
  have hint_lhs : IntegrableOn (fun x => ‖carlesonModel N T f x * star (g x)‖)
      (fiveDyadic kTop nTop)ᶜ volume :=
    (integrable_carlesonModel_mul_conj hN T f g hg_meas hg_norm).norm.integrableOn
  have hint_rhs : IntegrableOn (fun x => ∑ P ∈ T, ‖tileCoeff f P * wavePacket P x *
        (tileSet N P).indicator (fun _ => (1 : ℂ)) x * star (g x)‖)
      (fiveDyadic kTop nTop)ᶜ volume :=
    MeasureTheory.integrable_finsetSum T fun P _ =>
      (integrable_tile_term hN f g hg_meas hg_norm P).norm.integrableOn
  refine (setIntegral_mono_on hint_lhs hint_rhs (measurableSet_fiveDyadic kTop nTop).compl
    hsum_bound).trans ?_
  rw [MeasureTheory.integral_finsetSum T fun P _ =>
    (integrable_tile_term hN f g hg_meas hg_norm P).norm.integrableOn]
  have htile : ∀ P ∈ T,
      ∫ x in (fiveDyadic kTop nTop)ᶜ,
          ‖tileCoeff f P * wavePacket P x *
            (tileSet N P).indicator (fun _ => (1 : ℂ)) x * star (g x)‖ ≤
        (phiDecayConst (M + 2) * E * μ * (2 : ℝ) ^ kTop) *
          ((1 / 4 : ℝ) * (8 : ℝ)⁻¹ ^ (kTop - P.k).toNat) := fun P hP => by
    have hk : P.k ≤ kTop := tree_scale_le hT hP
    let c : ℝ := 2 * (2 : ℝ) ^ (kTop - P.k).toNat
    have h2d : c * (2 : ℝ) ^ P.k = 2 * (2 : ℝ) ^ kTop := by
      simp only [c]
      rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ kTop - P.k),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2; omega
    have hdist : ∀ x ∈ (fiveDyadic kTop nTop)ᶜ, c * (2 : ℝ) ^ P.k ≤ |x - P.spatialCenter| := by
      intro x hx
      rw [h2d]
      have hc_mem : P.spatialCenter ∈ dyadicInt kTop nTop := by
        have h1 : P.spatialCenter ∈ P.spatialInt := by
          rw [Tile.spatialCenter_eq, Tile.spatialInt_eq]
          exact dyadicCenter_mem_dyadicInt P.k P.n
        exact (hT P hP).1 h1
      rw [dyadicInt_def, Set.mem_Ico] at hc_mem
      rw [Set.mem_compl_iff, fiveDyadic_def, Set.mem_Ico, not_and_or, not_le, not_lt] at hx
      push_cast at hx hc_mem
      rcases hx with hl | hu
      · have : 2 * (2 : ℝ) ^ kTop ≤ P.spatialCenter - x := by linarith
        calc 2 * (2 : ℝ) ^ kTop ≤ P.spatialCenter - x := this
          _ ≤ |P.spatialCenter - x| := le_abs_self _
          _ = |x - P.spatialCenter| := abs_sub_comm _ _
      · exact (by linarith : 2 * (2 : ℝ) ^ kTop ≤ x - P.spatialCenter).trans (le_abs_self _)
    refine (integral_tile_term_le_of_dist hM hN hG' (measurableSet_fiveDyadic kTop nTop).compl
      hE hμ hg_meas hg_supp hg_norm hP (by positivity) hdist).trans_eq ?_
    have hlen : P.spatialLen = (2 : ℝ) ^ kTop * (2 : ℝ)⁻¹ ^ (kTop - P.k).toNat := by
      rw [Tile.spatialLen_eq, inv_pow, ← zpow_natCast,
        Int.toNat_of_nonneg (by omega : 0 ≤ kTop - P.k),
        ← div_eq_mul_inv, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    have hc2 : (c ^ 2)⁻¹ = (1 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ (kTop - P.k).toNat := by
      simp only [c]
      rw [mul_pow, mul_inv, ← pow_mul, mul_comm _ 2, pow_mul, inv_pow]
      norm_num
    have hpow8 : (4 : ℝ)⁻¹ ^ (kTop - P.k).toNat * (2 : ℝ)⁻¹ ^ (kTop - P.k).toNat =
        (8 : ℝ)⁻¹ ^ (kTop - P.k).toNat := by
      rw [← mul_pow]; norm_num
    rw [hc2, hlen]
    calc phiDecayConst (M + 2) * E * μ *
          ((1 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ (kTop - P.k).toNat *
            ((2 : ℝ) ^ kTop * (2 : ℝ)⁻¹ ^ (kTop - P.k).toNat))
        = phiDecayConst (M + 2) * E * μ * (2 : ℝ) ^ kTop *
            ((1 / 4 : ℝ) * ((4 : ℝ)⁻¹ ^ (kTop - P.k).toNat * (2 : ℝ)⁻¹ ^ (kTop - P.k).toNat)) := by
          ring
      _ = _ := by rw [hpow8]
  refine (Finset.sum_le_sum htile).trans ?_
  rw [← Finset.mul_sum]
  have hsum_d : ∑ P ∈ T, (1 / 4 : ℝ) * (8 : ℝ)⁻¹ ^ (kTop - P.k).toNat ≤ 1 / 3 := by
    let D := T.image (fun P => (kTop - P.k).toNat)
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun P => (kTop - P.k).toNat) (t := D)
      (fun P hP => Finset.mem_image_of_mem _ hP)]
    have hfib : ∀ d ∈ D,
        ∑ P ∈ T.filter (fun P => (kTop - P.k).toNat = d),
            (1 / 4 : ℝ) * (8 : ℝ)⁻¹ ^ (kTop - P.k).toNat ≤
          (1 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ d := fun d _ => by
      have hsub : T.filter (fun P => (kTop - P.k).toNat = d) ⊆
          T.filter (fun P => P.k = kTop - (d : ℤ) ∧
            dyadicAncestorIdx P.k kTop P.n = nTop) := fun P hP => by
        simp only [Finset.mem_filter] at hP ⊢
        have hk : P.k ≤ kTop := tree_scale_le hT hP.1
        have hanc : dyadicAncestorIdx P.k kTop P.n = nTop := by
          have h1 : P.spatialCenter ∈ dyadicInt kTop (dyadicAncestorIdx P.k kTop P.n) := by
            rw [Tile.spatialCenter_eq]
            exact dyadicInt_subset_ancestor hk (dyadicCenter_mem_dyadicInt P.k P.n)
          have h2 : P.spatialCenter ∈ dyadicInt kTop nTop := by
            have h0 : P.spatialCenter ∈ P.spatialInt := by
              rw [Tile.spatialCenter_eq, Tile.spatialInt_eq]
              exact dyadicCenter_mem_dyadicInt P.k P.n
            exact (hT P hP.1).1 h0
          exact (existsUnique_mem_dyadicInt kTop P.spatialCenter).unique h1 h2
        exact ⟨hP.1, by omega, hanc⟩
      have hcard : ((T.filter (fun P => (kTop - P.k).toNat = d)).card : ℝ) ≤ (2 : ℝ) ^ d := by
        exact_mod_cast (Finset.card_le_card hsub).trans (card_tree_fiber_le hT kTop nTop d)
      calc ∑ P ∈ T.filter (fun P => (kTop - P.k).toNat = d),
              (1 / 4 : ℝ) * (8 : ℝ)⁻¹ ^ (kTop - P.k).toNat
          = ∑ _P ∈ T.filter (fun P => (kTop - P.k).toNat = d),
              (1 / 4 : ℝ) * (8 : ℝ)⁻¹ ^ d :=
            Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2]
        _ = ((T.filter (fun P => (kTop - P.k).toNat = d)).card : ℝ) *
              ((1 / 4 : ℝ) * (8 : ℝ)⁻¹ ^ d) := by simp
        _ ≤ (2 : ℝ) ^ d * ((1 / 4 : ℝ) * (8 : ℝ)⁻¹ ^ d) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (1 / 4 : ℝ) * ((2 : ℝ) ^ d * (8 : ℝ)⁻¹ ^ d) := by ring
        _ = (1 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ d := by
            congr 1; rw [← mul_pow]; norm_num
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum]
    linarith [sum_inv_four_pow_le D]
  have hpref : 0 ≤ phiDecayConst (M + 2) * E * μ * (2 : ℝ) ^ kTop :=
    by positivity [phiDecayConst_pos (M + 2), hE.1, hμ.1]
  calc (phiDecayConst (M + 2) * E * μ * (2 : ℝ) ^ kTop) *
        ∑ P ∈ T, (1 / 4 : ℝ) * (8 : ℝ)⁻¹ ^ (kTop - P.k).toNat
      ≤ (phiDecayConst (M + 2) * E * μ * (2 : ℝ) ^ kTop) * (1 / 3) :=
        mul_le_mul_of_nonneg_left hsum_d hpref
    _ = (phiDecayConst (M + 2) / 3) * E * μ * (2 : ℝ) ^ kTop := by ring

/-- Small-tiles bound on a single Whitney-admissible dyadic interval `(k, n)`. -/
lemma tree_small_tiles_on_whitney_le {M : ℕ} (hM : 2 ≤ M) {N : ℝ → ℝ} (hN : Measurable N)
    {G' : Set ℝ} (hG' : MeasurableSet G')
    {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ} (hT : IsTree T kTop nTop ξTop)
    {f g : ℝ → ℂ} {E μ : ℝ} (hE : HasEnergyBound T f E) (hμ : HasMassBound M N G' T μ)
    (hg_meas : Measurable g) (hg_supp : ∀ x, x ∉ G' → g x = 0) (hg_norm : ∀ x, ‖g x‖ ≤ 1)
    {k n : ℤ} (hgood : isGoodDyadic T k n) :
    ∫ x in dyadicInt k n,
        ‖carlesonModel N (T.filter (fun P => P.k ≤ k)) f x * star (g x)‖ ≤
      ((32 / 3 : ℝ) * phiDecayConst (M + 2)) * E * μ * (2 : ℝ) ^ k := by
  let S := T.filter (fun P => P.k ≤ k)
  have hsum_bound : ∀ x ∈ dyadicInt k n,
      ‖carlesonModel N S f x * star (g x)‖ ≤
        ∑ P ∈ S, ‖tileCoeff f P * wavePacket P x *
          (tileSet N P).indicator (fun _ => (1 : ℂ)) x * star (g x)‖ := fun x _ => by
    rw [carlesonModel_def, Finset.sum_mul]
    exact norm_sum_le S _
  refine (setIntegral_mono_on
    (integrable_carlesonModel_mul_conj hN S f g hg_meas hg_norm).norm.integrableOn
    (MeasureTheory.integrable_finsetSum S fun P _ =>
      (integrable_tile_term hN f g hg_meas hg_norm P).norm.integrableOn)
    (measurableSet_dyadicInt k n) hsum_bound).trans ?_
  rw [MeasureTheory.integral_finsetSum S fun P _ =>
    (integrable_tile_term hN f g hg_meas hg_norm P).norm.integrableOn]
  have htile : ∀ P ∈ S,
      ∫ x in dyadicInt k n,
          ‖tileCoeff f P * wavePacket P x *
            (tileSet N P).indicator (fun _ => (1 : ℂ)) x * star (g x)‖ ≤
        (phiDecayConst (M + 2) * E * μ * (2 : ℝ) ^ k) *
          (4 / ((|dyadicAncestorIdx P.k k P.n - n| : ℤ) : ℝ) ^ 2 *
            (8 : ℝ)⁻¹ ^ (k - P.k).toNat) := fun P hP => by
    have hPT : P ∈ T := (Finset.mem_filter.mp hP).1
    have hk : P.k ≤ k := (Finset.mem_filter.mp hP).2
    have hnot := hgood P hPT hk
    set n' := dyadicAncestorIdx P.k k P.n
    have hgap : 2 ≤ |n' - n| := by
      have hcases : n' < n - 1 ∨ n + 1 < n' := by omega
      rcases hcases with h1 | h2
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    have habs_pos : (0 : ℝ) < ((|n' - n| : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) < |n' - n|)
    let c : ℝ := (((|n' - n| : ℤ) : ℝ) / 2) * (2 : ℝ) ^ (k - P.k).toNat
    have h2d : c * (2 : ℝ) ^ P.k = (((|n' - n| : ℤ) : ℝ) / 2) * (2 : ℝ) ^ k := by
      simp only [c]
      rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ k - P.k),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2; omega
    have hdist : ∀ x ∈ dyadicInt k n, c * (2 : ℝ) ^ P.k ≤ |x - P.spatialCenter| := by
      intro x hx
      rw [h2d]
      have hc_mem : P.spatialCenter ∈ dyadicInt k n' := by
        rw [Tile.spatialCenter_eq]
        exact dyadicInt_subset_ancestor hk (dyadicCenter_mem_dyadicInt P.k P.n)
      rw [dyadicInt_def, Set.mem_Ico] at hx hc_mem
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
      by_cases hlt : n' ≤ n - 2
      · have habs : (|n' - n| : ℤ) = n - n' := by rw [abs_of_neg (by omega)]; omega
        have hhalf : ((n - n' : ℤ) : ℝ) / 2 ≤ ((n - n' - 1 : ℤ) : ℝ) := by
          push_cast
          linarith [show (2 : ℝ) ≤ (n : ℝ) - (n' : ℝ) by
            exact_mod_cast (by omega : (2 : ℤ) ≤ n - n')]
        have hsub : ((n - n' - 1 : ℤ) : ℝ) * (2 : ℝ) ^ k ≤ x - P.spatialCenter := by
          push_cast at hx hc_mem ⊢; nlinarith
        rw [habs]
        exact (mul_le_mul_of_nonneg_right hhalf h2k.le).trans (hsub.trans (le_abs_self _))
      · have hgt : n + 2 ≤ n' := by omega
        have habs : (|n' - n| : ℤ) = n' - n := by rw [abs_of_pos (by omega)]
        have hhalf : ((n' - n : ℤ) : ℝ) / 2 ≤ ((n' - n - 1 : ℤ) : ℝ) := by
          push_cast
          linarith [show (2 : ℝ) ≤ (n' : ℝ) - (n : ℝ) by
            exact_mod_cast (by omega : (2 : ℤ) ≤ n' - n)]
        have hsub : ((n' - n - 1 : ℤ) : ℝ) * (2 : ℝ) ^ k ≤ P.spatialCenter - x := by
          push_cast at hx hc_mem ⊢; nlinarith
        rw [habs, abs_sub_comm]
        exact (mul_le_mul_of_nonneg_right hhalf h2k.le).trans (hsub.trans (le_abs_self _))
    refine (integral_tile_term_le_of_dist hM hN hG' (measurableSet_dyadicInt k n)
      hE hμ hg_meas hg_supp hg_norm hPT (by positivity) hdist).trans_eq ?_
    have hlen : P.spatialLen = (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ (k - P.k).toNat := by
      rw [Tile.spatialLen_eq, inv_pow, ← zpow_natCast,
        Int.toNat_of_nonneg (by omega : 0 ≤ k - P.k),
        ← div_eq_mul_inv, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    have hc2 : (c ^ 2)⁻¹ = 4 / ((|n' - n| : ℤ) : ℝ) ^ 2 * (4 : ℝ)⁻¹ ^ (k - P.k).toNat := by
      simp only [c]
      rw [mul_pow, div_pow, mul_inv, inv_div, ← pow_mul, mul_comm _ 2, pow_mul, inv_pow]
      norm_num
    have hpow8 : (4 : ℝ)⁻¹ ^ (k - P.k).toNat * (2 : ℝ)⁻¹ ^ (k - P.k).toNat =
        (8 : ℝ)⁻¹ ^ (k - P.k).toNat := by
      rw [← mul_pow]; norm_num
    rw [hc2, hlen]
    calc phiDecayConst (M + 2) * E * μ *
          (4 / ((|n' - n| : ℤ) : ℝ) ^ 2 * (4 : ℝ)⁻¹ ^ (k - P.k).toNat *
            ((2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ (k - P.k).toNat))
        = phiDecayConst (M + 2) * E * μ * (2 : ℝ) ^ k *
            (4 / ((|n' - n| : ℤ) : ℝ) ^ 2 *
              ((4 : ℝ)⁻¹ ^ (k - P.k).toNat * (2 : ℝ)⁻¹ ^ (k - P.k).toNat)) := by ring
      _ = _ := by rw [hpow8]
  refine (Finset.sum_le_sum htile).trans ?_
  rw [← Finset.mul_sum]
  have hsum_pair : ∑ P ∈ S,
        4 / ((|dyadicAncestorIdx P.k k P.n - n| : ℤ) : ℝ) ^ 2 *
          (8 : ℝ)⁻¹ ^ (k - P.k).toNat ≤ 32 / 3 := by
    let φ : Tile → ℕ × ℤ := fun P => ((k - P.k).toNat, dyadicAncestorIdx P.k k P.n)
    let D := S.image (fun P => (k - P.k).toNat)
    let N' := S.image (fun P => dyadicAncestorIdx P.k k P.n)
    have hmaps : ∀ P ∈ S, φ P ∈ D ×ˢ N' := fun P hP =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hP, Finset.mem_image_of_mem _ hP⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := D ×ˢ N') hmaps]
    have hfib : ∀ q ∈ D ×ˢ N',
        ∑ P ∈ S.filter (fun P => φ P = q),
            4 / ((|dyadicAncestorIdx P.k k P.n - n| : ℤ) : ℝ) ^ 2 *
              (8 : ℝ)⁻¹ ^ (k - P.k).toNat ≤
          (4 : ℝ) * ((4 : ℝ)⁻¹ ^ q.1 * (1 / ((|q.2 - n| : ℤ) : ℝ) ^ 2)) := by
      rintro ⟨d, n'⟩ _
      have hsub : S.filter (fun P => φ P = (d, n')) ⊆
          T.filter (fun P => P.k = k - (d : ℤ) ∧
            dyadicAncestorIdx P.k k P.n = n') := fun P hP => by
        simp only [S, φ, Finset.mem_filter, Prod.mk.injEq] at hP ⊢
        exact ⟨hP.1.1, by omega, hP.2.2⟩
      have hcard : ((S.filter (fun P => φ P = (d, n'))).card : ℝ) ≤ (2 : ℝ) ^ d := by
        exact_mod_cast (Finset.card_le_card hsub).trans (card_tree_fiber_le hT k n' d)
      calc ∑ P ∈ S.filter (fun P => φ P = (d, n')),
              4 / ((|dyadicAncestorIdx P.k k P.n - n| : ℤ) : ℝ) ^ 2 *
                (8 : ℝ)⁻¹ ^ (k - P.k).toNat
          = ∑ _P ∈ S.filter (fun P => φ P = (d, n')),
              4 / ((|n' - n| : ℤ) : ℝ) ^ 2 * (8 : ℝ)⁻¹ ^ d :=
            Finset.sum_congr rfl fun P hP => by
              have hq := (Finset.mem_filter.mp hP).2
              simp only [φ, Prod.mk.injEq] at hq
              rw [hq.1, hq.2]
        _ = ((S.filter (fun P => φ P = (d, n'))).card : ℝ) *
              (4 / ((|n' - n| : ℤ) : ℝ) ^ 2 * (8 : ℝ)⁻¹ ^ d) := by simp
        _ ≤ (2 : ℝ) ^ d * (4 / ((|n' - n| : ℤ) : ℝ) ^ 2 * (8 : ℝ)⁻¹ ^ d) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 4 * (((2 : ℝ) ^ d * (8 : ℝ)⁻¹ ^ d) * (1 / ((|n' - n| : ℤ) : ℝ) ^ 2)) := by
            ring
        _ = 4 * ((4 : ℝ)⁻¹ ^ d * (1 / ((|n' - n| : ℤ) : ℝ) ^ 2)) := by
            congr 2; rw [← mul_pow]; norm_num
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]
    have hD := sum_inv_four_pow_le D
    have hN' : ∑ n' ∈ N', (1 : ℝ) / ((|n' - n| : ℤ) : ℝ) ^ 2 ≤ 2 := by
      refine sum_inv_sq_int_ge_two_le n N' fun n' hn' => ?_
      rcases Finset.mem_image.mp hn' with ⟨P, hP, rfl⟩
      have hnot := hgood P (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hP).2
      have hcases : dyadicAncestorIdx P.k k P.n < n - 1 ∨
          n + 1 < dyadicAncestorIdx P.k k P.n := by omega
      rcases hcases with h1 | h2
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    have hD_nonneg : 0 ≤ ∑ d ∈ D, (4 : ℝ)⁻¹ ^ d := Finset.sum_nonneg fun _ _ => by positivity
    have hN'_nonneg : 0 ≤ ∑ n' ∈ N', (1 : ℝ) / ((|n' - n| : ℤ) : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    nlinarith
  have hpref : 0 ≤ phiDecayConst (M + 2) * E * μ * (2 : ℝ) ^ k :=
    by positivity [phiDecayConst_pos (M + 2), hE.1, hμ.1]
  calc (phiDecayConst (M + 2) * E * μ * (2 : ℝ) ^ k) * _
      ≤ (phiDecayConst (M + 2) * E * μ * (2 : ℝ) ^ k) * (32 / 3) :=
        mul_le_mul_of_nonneg_left hsum_pair hpref
    _ = ((32 / 3 : ℝ) * phiDecayConst (M + 2)) * E * μ * (2 : ℝ) ^ k := by ring

/-! ### 3. Large-Tile Bounds on Whitney Intervals and Main Tree Estimate -/

/-- When the parent `(k + 1, n / 2)` fails `isGoodDyadic`, there is an ancestor tile `P*` at
scale `k + 1` covering all frequencies of tiles `P ∈ T` with `P.k ≥ k + 1` whose mass bounds
`volume (dyadicInt k n ∩ tileFullSet N P* ∩ G')`. -/
lemma whitney_mass_tile {M : ℕ} (hM : 2 ≤ M) {N : ℝ → ℝ} (hN : Measurable N)
    {G' : Set ℝ} (hG' : MeasurableSet G')
    {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ} (hT : IsTree T kTop nTop ξTop)
    {μ : ℝ} (hμ : HasMassBound M N G' T μ) {k n : ℤ}
    (hbad : ¬ isGoodDyadic T (k + 1) (n / 2)) :
    ∃ Pstar : Tile,
      (∀ P ∈ T, k + 1 ≤ P.k → P.freqInt ⊆ Pstar.freqInt) ∧
      volume (dyadicInt k n ∩ tileFullSet N Pstar ∩ G') ≤
        ENNReal.ofReal (2 * (5 / 2 : ℝ) ^ M * μ * (2 : ℝ) ^ k) := by
  simp only [isGoodDyadic_iff, not_forall, not_not] at hbad
  rcases hbad with ⟨PJ, hPJ, hPJk, hlo, hhi⟩
  obtain ⟨Pstar, hle, hks, hξs⟩ := PJ.exists_ge_of_scale_and_freq hPJk (hT PJ hPJ).2
  refine ⟨Pstar, ?_, ?_⟩
  · intro P hP hPk
    rw [Tile.freqInt_eq, Tile.freqInt_eq]
    have h1 : ξTop ∈ dyadicInt (-P.k) P.m := by simpa [Tile.freqInt_eq] using (hT P hP).2
    have h2 : ξTop ∈ dyadicInt (-Pstar.k) Pstar.m := by simpa [Tile.freqInt_eq] using hξs
    exact dyadicInt_subset_of_not_disjoint (by omega) (Set.not_disjoint_iff.mpr ⟨ξTop, h1, h2⟩)
  · have hPstar_n : Pstar.n = dyadicAncestorIdx PJ.k (k + 1) PJ.n := by
      have h1 : PJ.spatialCenter ∈ dyadicInt (k + 1) Pstar.n := by
        rw [← hks, ← Tile.spatialInt_eq]
        have h0 : PJ.spatialCenter ∈ PJ.spatialInt := by
          rw [Tile.spatialCenter_eq, Tile.spatialInt_eq]
          exact dyadicCenter_mem_dyadicInt PJ.k PJ.n
        exact ((Tile.le_def PJ Pstar).mp hle).1 h0
      have h2 : PJ.spatialCenter ∈ dyadicInt (k + 1) (dyadicAncestorIdx PJ.k (k + 1) PJ.n) := by
        rw [Tile.spatialCenter_eq]
        exact dyadicInt_subset_ancestor hPJk (dyadicCenter_mem_dyadicInt PJ.k PJ.n)
      exact (existsUnique_mem_dyadicInt (k + 1) PJ.spatialCenter).unique h1 h2
    have hw_lower : ∀ x ∈ dyadicInt k n, (2 / 5 : ℝ) ^ M ≤ Pstar.weight M x := fun x hx => by
      have hx_par : x ∈ dyadicInt (k + 1) (n / 2) := by
        have hpar := dyadicInt_subset_ancestor (k := k) (k' := k + 1) (n := n) (by omega) hx
        have hidx : dyadicAncestorIdx k (k + 1) n = n / 2 := by
          rw [dyadicAncestorIdx_def]; simp
        rwa [hidx] at hpar
      rw [dyadicInt_def, Set.mem_Ico] at hx_par
      have hc : Pstar.spatialCenter = ((Pstar.n : ℝ) + 1 / 2) * (2 : ℝ) ^ (k + 1) := by
        rw [Tile.spatialCenter_eq, dyadicCenter_def, hks]
      have h2k : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := two_zpow_pos (k + 1)
      have hdist : |x - Pstar.spatialCenter| / (2 : ℝ) ^ (k + 1) ≤ 3 / 2 := by
        rw [div_le_iff₀ h2k, abs_le]
        have hlo' : ((n / 2 : ℤ) : ℝ) - 1 ≤ (Pstar.n : ℝ) := by
          rw [hPstar_n]; exact_mod_cast hlo
        have hhi' : (Pstar.n : ℝ) ≤ ((n / 2 : ℤ) : ℝ) + 1 := by
          rw [hPstar_n]; exact_mod_cast hhi
        constructor <;> nlinarith
      rw [Tile.weight_eq, bumpWeight_def, hks, Real.rpow_neg (by positivity), Real.rpow_natCast]
      have hbase : 1 + |x - Pstar.spatialCenter| / (2 : ℝ) ^ (k + 1) ≤ 5 / 2 := by linarith
      have hpow : (1 + |x - Pstar.spatialCenter| / (2 : ℝ) ^ (k + 1)) ^ M ≤ (5 / 2 : ℝ) ^ M :=
        pow_le_pow_left₀ (by positivity) hbase M
      refine (inv_anti₀ (by positivity) hpow).trans_eq' ?_
      rw [div_pow, inv_div, ← div_pow]
    let E_J := dyadicInt k n ∩ tileFullSet N Pstar ∩ G'
    have hE_meas : MeasurableSet E_J :=
      ((measurableSet_dyadicInt k n).inter (measurableSet_tileFullSet hN Pstar)).inter hG'
    have hE_sub : E_J ⊆ tileFullSet N Pstar ∩ G' := fun _ hx => ⟨hx.1.2, hx.2⟩
    have hE_fin : volume E_J ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [volume_dyadicInt]; exact ENNReal.ofReal_ne_top)
        (measure_mono fun _ hx => hx.1.1)
    have hvol_real : (2 / 5 : ℝ) ^ M * volume.real E_J ≤
        ∫ x in tileFullSet N Pstar ∩ G', Pstar.weight M x := by
      have hint_const : IntegrableOn (fun _ : ℝ => (2 / 5 : ℝ) ^ M) E_J volume :=
        integrableOn_const hE_fin
      have hint_w : IntegrableOn (Pstar.weight M) (tileFullSet N Pstar ∩ G') volume := by
        have hbw : Integrable (fun x => Pstar.weight M x) volume := by
          simp_rw [Tile.weight_eq]
          exact integrable_bumpWeight hM Pstar.k Pstar.spatialCenter
        exact hbw.integrableOn
      calc (2 / 5 : ℝ) ^ M * volume.real E_J
          = ∫ _ in E_J, (2 / 5 : ℝ) ^ M := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in E_J, Pstar.weight M x :=
            setIntegral_mono_on hint_const (hint_w.mono_set hE_sub) hE_meas
              fun x hx => hw_lower x hx.1.1
        _ ≤ ∫ x in tileFullSet N Pstar ∩ G', Pstar.weight M x :=
            setIntegral_mono_set hint_w (.of_forall fun x => by
              rw [Tile.weight_eq]; exact (bumpWeight_pos M _ _ _).le) hE_sub.eventuallySubset
    have hmass := hμ.2 PJ hPJ Pstar hle
    have hlen : Pstar.spatialLen = 2 * (2 : ℝ) ^ k := by
      rw [Tile.spatialLen_eq, hks, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    rw [hlen] at hmass
    have hreal : volume.real E_J ≤ 2 * (5 / 2 : ℝ) ^ M * μ * (2 : ℝ) ^ k := by
      have hpos : (0 : ℝ) < (2 / 5 : ℝ) ^ M := by positivity
      have hinv : ((2 / 5 : ℝ) ^ M)⁻¹ = (5 / 2 : ℝ) ^ M := by rw [div_pow, inv_div, ← div_pow]
      calc volume.real E_J
          = ((2 / 5 : ℝ) ^ M)⁻¹ * ((2 / 5 : ℝ) ^ M * volume.real E_J) := by field_simp
        _ ≤ (5 / 2 : ℝ) ^ M * (μ * (2 * (2 : ℝ) ^ k)) := by
            rw [hinv]
            exact mul_le_mul_of_nonneg_left (hvol_real.trans hmass) (by positivity)
        _ = 2 * (5 / 2 : ℝ) ^ M * μ * (2 : ℝ) ^ k := by ring
    rw [← ENNReal.ofReal_toReal hE_fin]
    exact ENNReal.ofReal_le_ofReal (by simpa [Measure.real_def] using hreal)

/-- Large `1`-tiles bound on a Whitney interval `(k, n)` with `k < kTop`. -/
lemma tree_large_oneTree_on_whitney_le {M : ℕ} (hM : 2 ≤ M) {N : ℝ → ℝ} (hN : Measurable N)
    {G' : Set ℝ} (hG' : MeasurableSet G')
    {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ} (hT : IsOneTree T kTop nTop ξTop)
    {f g : ℝ → ℂ} {E μ : ℝ} (hE : HasEnergyBound T f E) (hμ : HasMassBound M N G' T μ)
    (hg_meas : Measurable g) (hg_supp : ∀ x, x ∉ G' → g x = 0) (hg_norm : ∀ x, ‖g x‖ ≤ 1)
    {k n : ℤ} (hbad : ¬ isGoodDyadic T (k + 1) (n / 2)) :
    ∫ x in dyadicInt k n,
        ‖carlesonModel N (T.filter (fun P => k + 1 ≤ P.k)) f x * star (g x)‖ ≤
      (16 * phiDecayConst 2 * (5 / 2 : ℝ) ^ M) * E * μ * (2 : ℝ) ^ k := by
  let S := T.filter (fun P => k + 1 ≤ P.k)
  obtain ⟨Pstar, hfreq, hvol⟩ := whitney_mass_tile hM hN hG' hT.1 hμ hbad
  let E_J := dyadicInt k n ∩ tileFullSet N Pstar ∩ G'
  have hE_meas : MeasurableSet E_J :=
    ((measurableSet_dyadicInt k n).inter (measurableSet_tileFullSet hN Pstar)).inter hG'
  have hE_fin : volume E_J ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  have hpt : ∀ x ∈ dyadicInt k n,
      ‖carlesonModel N S f x * star (g x)‖ ≤
        E_J.indicator (fun _ => 8 * phiDecayConst 2 * E) x := fun x hx => by
    by_cases hex : ∃ P ∈ S, x ∈ tileSet N P ∧ x ∈ G'
    · rcases hex with ⟨P0, hP0, hxP0, hxG⟩
      have hP0T : P0 ∈ T := (Finset.mem_filter.mp hP0).1
      have hP0k : k + 1 ≤ P0.k := (Finset.mem_filter.mp hP0).2
      have hxE : x ∈ E_J :=
        ⟨⟨hx, hfreq P0 hP0T hP0k (tileSet_subset_tileFullSet N P0 hxP0)⟩, hxG⟩
      rw [Set.indicator_of_mem hxE]
      have honly : ∀ P ∈ S,
          tileCoeff f P * wavePacket P x * (tileSet N P).indicator (fun _ => (1 : ℂ)) x =
            if P.k = P0.k then
              tileCoeff f P * wavePacket P x * (tileSet N P).indicator (fun _ => (1 : ℂ)) x
            else 0 := fun P hP => by
        by_cases hkeq : P.k = P0.k
        · simp [hkeq]
        · simp only [hkeq, ↓reduceIte]
          have hdisj := oneTree_freqRight_disjoint hT (Finset.mem_filter.mp hP).1 hP0T hkeq
          have hnot : x ∉ tileSet N P := fun hmem =>
            Set.disjoint_left.mp hdisj hmem hxP0
          simp [Set.indicator_of_notMem hnot]
      rw [carlesonModel_def, Finset.sum_congr rfl honly, ← Finset.sum_filter, norm_mul, norm_star]
      have hnorm_sum : ‖∑ P ∈ S.filter (fun P => P.k = P0.k),
            tileCoeff f P * wavePacket P x *
              (tileSet N P).indicator (fun _ => (1 : ℂ)) x‖ ≤
          8 * phiDecayConst 2 * E := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ P ∈ S.filter (fun P => P.k = P0.k),
            ‖tileCoeff f P * wavePacket P x *
              (tileSet N P).indicator (fun _ => (1 : ℂ)) x‖ ≤
            ‖tileCoeff f P‖ * ‖wavePacket P x‖ := fun P _ => by
          rw [norm_mul, norm_mul]
          have hind : ‖(tileSet N P).indicator (fun _ => (1 : ℂ)) x‖ ≤ 1 := by
            by_cases h1 : x ∈ tileSet N P <;> simp [h1]
          calc ‖tileCoeff f P‖ * ‖wavePacket P x‖ *
                  ‖(tileSet N P).indicator (fun _ => (1 : ℂ)) x‖
              ≤ ‖tileCoeff f P‖ * ‖wavePacket P x‖ * 1 := by gcongr
            _ = _ := mul_one _
        refine (Finset.sum_le_sum hterm).trans ?_
        have hsub : S.filter (fun P => P.k = P0.k) ⊆ T.filter (fun P => P.k = P0.k) :=
          fun P hP => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1, (Finset.mem_filter.mp hP).2⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (norm_sum_tree_scale_le hT.1 hE P0.k x)
      calc ‖∑ P ∈ S.filter (fun P => P.k = P0.k),
              tileCoeff f P * wavePacket P x *
                (tileSet N P).indicator (fun _ => (1 : ℂ)) x‖ * ‖g x‖
          ≤ (8 * phiDecayConst 2 * E) * 1 :=
            mul_le_mul hnorm_sum (hg_norm x) (norm_nonneg _)
              (by positivity [phiDecayConst_pos 2, hE.1])
        _ = 8 * phiDecayConst 2 * E := mul_one _
    · push Not at hex
      have hzero : carlesonModel N S f x * star (g x) = 0 := by
        by_cases hxG : x ∈ G'
        · rw [carlesonModel_def]
          have : ∑ P ∈ S, tileCoeff f P * wavePacket P x *
              (tileSet N P).indicator (fun _ => (1 : ℂ)) x = 0 :=
            Finset.sum_eq_zero fun P hP => by
              have hnot : x ∉ tileSet N P := fun h => hex P hP h hxG
              simp [Set.indicator_of_notMem hnot]
          rw [this, zero_mul]
        · simp [hg_supp x hxG]
      rw [hzero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity [phiDecayConst_pos 2, hE.1]) _
  have hdom_int : Integrable (E_J.indicator (fun _ => 8 * phiDecayConst 2 * E)) volume :=
    (integrableOn_const hE_fin).integrable_indicator hE_meas
  calc ∫ x in dyadicInt k n, ‖carlesonModel N S f x * star (g x)‖
      ≤ ∫ x in dyadicInt k n, E_J.indicator (fun _ => 8 * phiDecayConst 2 * E) x :=
        setIntegral_mono_on
          (integrable_carlesonModel_mul_conj hN S f g hg_meas hg_norm).norm.integrableOn
          hdom_int.integrableOn (measurableSet_dyadicInt k n) hpt
    _ ≤ ∫ x, E_J.indicator (fun _ => 8 * phiDecayConst 2 * E) x :=
        setIntegral_le_integral hdom_int (.of_forall fun x =>
          Set.indicator_nonneg (fun _ _ => by positivity [phiDecayConst_pos 2, hE.1]) _)
    _ = volume.real E_J * (8 * phiDecayConst 2 * E) := by
        rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul]
    _ ≤ (2 * (5 / 2 : ℝ) ^ M * μ * (2 : ℝ) ^ k) * (8 * phiDecayConst 2 * E) := by
        have hvol_real : volume.real E_J ≤ 2 * (5 / 2 : ℝ) ^ M * μ * (2 : ℝ) ^ k := by
          rw [Measure.real_def]
          exact ((ENNReal.toReal_le_toReal hE_fin ENNReal.ofReal_ne_top).mpr hvol).trans
            (ENNReal.toReal_ofReal (by positivity [hμ.1])).le
        exact mul_le_mul_of_nonneg_right hvol_real (by positivity [phiDecayConst_pos 2, hE.1])
    _ = (16 * phiDecayConst 2 * (5 / 2 : ℝ) ^ M) * E * μ * (2 : ℝ) ^ k := by ring

/-- Large `2`-tiles `lintegral` bound on a Whitney interval `(k, n)` with `k < kTop`, averaged
over `y ∈ dyadicInt k n`. -/
lemma tree_large_twoTree_on_whitney_le {M : ℕ} (hM : 2 ≤ M) {N : ℝ → ℝ} (hN : Measurable N)
    {G' : Set ℝ} (hG' : MeasurableSet G')
    {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ} (hT : IsTwoTree T kTop nTop ξTop)
    {f g : ℝ → ℂ} {E μ : ℝ} (hE : HasEnergyBound T f E) (hμ : HasMassBound M N G' T μ)
    (hg_supp : ∀ x, x ∉ G' → g x = 0) (hg_norm : ∀ x, ‖g x‖ ≤ 1)
    {k n : ℤ} (hbad : ¬ isGoodDyadic T (k + 1) (n / 2)) :
    ∫⁻ x in dyadicInt k n,
        ‖carlesonModel N (T.filter (fun P => k + 1 ≤ P.k)) f x * star (g x)‖ₑ ≤
      ENNReal.ofReal (2 * (5 / 2 : ℝ) ^ M * μ) *
        (ENNReal.ofReal (1620 * phiDecayConst 2) *
          (∫⁻ y in dyadicInt k n,
            TauCeti.maximalFunction volume (fun u => ∑ P ∈ T, tileCoeff f P * wavePacket P u) y) +
          volume (dyadicInt k n) * ENNReal.ofReal (lpBoundaryConst * E)) := by
  let S := T.filter (fun P => k + 1 ≤ P.k)
  let F : ℝ → ℂ := fun u => ∑ P ∈ T, tileCoeff f P * wavePacket P u
  obtain ⟨Pstar, hfreq, hvol⟩ := whitney_mass_tile hM hN hG' hT.1 hμ hbad
  let E_J := dyadicInt k n ∩ tileFullSet N Pstar ∩ G'
  have hE_meas : MeasurableSet E_J :=
    ((measurableSet_dyadicInt k n).inter (measurableSet_tileFullSet hN Pstar)).inter hG'
  have hpt : ∀ y ∈ dyadicInt k n, ∀ x ∈ dyadicInt k n,
      ‖carlesonModel N S f x * star (g x)‖ₑ ≤
        E_J.indicator (fun _ =>
          ENNReal.ofReal (1620 * phiDecayConst 2) * TauCeti.maximalFunction volume F y +
          ENNReal.ofReal (lpBoundaryConst * E)) x := by
    intro y hy x hx
    by_cases hex : ∃ P ∈ S, x ∈ tileSet N P ∧ x ∈ G'
    · rcases hex with ⟨P0, hP0, hxP0, hxG⟩
      have hP0T : P0 ∈ T := (Finset.mem_filter.mp hP0).1
      have hP0k : k + 1 ≤ P0.k := (Finset.mem_filter.mp hP0).2
      have hxE : x ∈ E_J :=
        ⟨⟨hx, hfreq P0 hP0T hP0k (tileSet_subset_tileFullSet N P0 hxP0)⟩, hxG⟩
      rw [Set.indicator_of_mem hxE]
      classical
      let Sx := S.filter (fun P => x ∈ tileSet N P)
      have hSx_ne : Sx.Nonempty := ⟨P0, Finset.mem_filter.mpr ⟨hP0, hxP0⟩⟩
      let k₂ : ℤ := (Sx.image (fun P => P.k)).max' (hSx_ne.image _)
      have hk₂_mem : k₂ ∈ Sx.image (fun P => P.k) := Finset.max'_mem _ _
      rcases Finset.mem_image.mp hk₂_mem with ⟨Pmax, hPmax, hPmax_k⟩
      have hPmax_S : Pmax ∈ S := (Finset.mem_filter.mp hPmax).1
      have hPmax_x : x ∈ tileSet N Pmax := (Finset.mem_filter.mp hPmax).2
      have hk_le : k + 1 ≤ k₂ := by
        rw [← hPmax_k]; exact (Finset.mem_filter.mp hPmax_S).2
      have hmodel : carlesonModel N S f x =
          ∑ P ∈ T.filter (fun P => k + 1 ≤ P.k ∧ P.k ≤ k₂), tileCoeff f P * wavePacket P x := by
        rw [carlesonModel_def]
        have hstep : ∀ P ∈ S,
            tileCoeff f P * wavePacket P x * (tileSet N P).indicator (fun _ => (1 : ℂ)) x =
              if P.k ≤ k₂ then tileCoeff f P * wavePacket P x else 0 := fun P hP => by
          by_cases hxP : x ∈ tileSet N P
          · have hle : P.k ≤ k₂ :=
              Finset.le_max' _ P.k (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hP, hxP⟩))
            simp [Set.indicator_of_mem hxP, hle]
          · have hnot : ¬ (P.k ≤ k₂) := fun hle => by
              have hsub := twoTree_freqRight_subset hT (Finset.mem_filter.mp hP).1
                (Finset.mem_filter.mp hPmax_S).1 (by omega)
              exact hxP (hsub hPmax_x)
            simp [Set.indicator_of_notMem hxP, hnot]
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
        congr 1
        ext P
        simp [S, and_assoc]
      have hxy : |x - y| ≤ (2 : ℝ) ^ ((k + 1) - 1) := by
        have hx' := abs_sub_dyadicCenter_le hx
        have hy' := abs_sub_dyadicCenter_le hy
        have : x - y = (x - dyadicCenter k n) - (y - dyadicCenter k n) := by ring
        rw [this, add_sub_cancel_right]
        exact (abs_sub _ _).trans (by linarith)
      rw [hmodel, eNorm_mul]
      have hgn : ‖star (g x)‖ₑ ≤ 1 := by
        rw [← ofReal_norm, norm_star]
        exact ENNReal.ofReal_le_one.mpr (hg_norm x)
      calc ‖∑ P ∈ T.filter (fun P => k + 1 ≤ P.k ∧ P.k ≤ k₂),
              tileCoeff f P * wavePacket P x‖ₑ * ‖star (g x)‖ₑ
          ≤ ‖∑ P ∈ T.filter (fun P => k + 1 ≤ P.k ∧ P.k ≤ k₂),
              tileCoeff f P * wavePacket P x‖ₑ * 1 := by gcongr
        _ = ‖∑ P ∈ T.filter (fun P => k + 1 ≤ P.k ∧ P.k ≤ k₂),
              tileCoeff f P * wavePacket P x‖ₑ := mul_one _
        _ ≤ ENNReal.ofReal (1620 * phiDecayConst 2) * TauCeti.maximalFunction volume F y +
              ENNReal.ofReal (lpBoundaryConst * E) :=
            enorm_twoTree_range_le_maximalFunction hT hE hk_le hxy
    · push Not at hex
      have hzero : carlesonModel N S f x * star (g x) = 0 := by
        by_cases hxG : x ∈ G'
        · rw [carlesonModel_def]
          have : ∑ P ∈ S, tileCoeff f P * wavePacket P x *
              (tileSet N P).indicator (fun _ => (1 : ℂ)) x = 0 :=
            Finset.sum_eq_zero fun P hP => by
              have hnot : x ∉ tileSet N P := fun h => hex P hP h hxG
              simp [Set.indicator_of_notMem hnot]
          rw [this, zero_mul]
        · simp [hg_supp x hxG]
      rw [hzero, eNorm_zero]
      exact bot_le
  have hfor_y : ∀ y ∈ dyadicInt k n,
      ∫⁻ x in dyadicInt k n, ‖carlesonModel N S f x * star (g x)‖ₑ ≤
        volume E_J *
          (ENNReal.ofReal (1620 * phiDecayConst 2) * TauCeti.maximalFunction volume F y +
            ENNReal.ofReal (lpBoundaryConst * E)) := fun y hy => by
    calc ∫⁻ x in dyadicInt k n, ‖carlesonModel N S f x * star (g x)‖ₑ
        ≤ ∫⁻ x in dyadicInt k n, E_J.indicator (fun _ =>
            ENNReal.ofReal (1620 * phiDecayConst 2) * TauCeti.maximalFunction volume F y +
            ENNReal.ofReal (lpBoundaryConst * E)) x :=
          setLIntegral_mono' (measurableSet_dyadicInt k n) (hpt y hy)
      _ ≤ ∫⁻ x, E_J.indicator (fun _ =>
            ENNReal.ofReal (1620 * phiDecayConst 2) * TauCeti.maximalFunction volume F y +
            ENNReal.ofReal (lpBoundaryConst * E)) x := setLIntegral_le_lintegral _ _
      _ = volume E_J *
            (ENNReal.ofReal (1620 * phiDecayConst 2) * TauCeti.maximalFunction volume F y +
              ENNReal.ofReal (lpBoundaryConst * E)) := by
          rw [lintegral_indicator hE_meas, setLIntegral_const, mul_comm]
  have havg : volume (dyadicInt k n) *
        (∫⁻ x in dyadicInt k n, ‖carlesonModel N S f x * star (g x)‖ₑ) ≤
      volume E_J *
        (ENNReal.ofReal (1620 * phiDecayConst 2) *
          (∫⁻ y in dyadicInt k n, TauCeti.maximalFunction volume F y) +
          volume (dyadicInt k n) * ENNReal.ofReal (lpBoundaryConst * E)) := by
    calc volume (dyadicInt k n) *
          (∫⁻ x in dyadicInt k n, ‖carlesonModel N S f x * star (g x)‖ₑ)
        = ∫⁻ _y in dyadicInt k n,
            (∫⁻ x in dyadicInt k n, ‖carlesonModel N S f x * star (g x)‖ₑ) := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in dyadicInt k n, volume E_J *
            (ENNReal.ofReal (1620 * phiDecayConst 2) * TauCeti.maximalFunction volume F y +
              ENNReal.ofReal (lpBoundaryConst * E)) :=
          setLIntegral_mono' (measurableSet_dyadicInt k n) hfor_y
      _ = volume E_J * ∫⁻ y in dyadicInt k n,
            (ENNReal.ofReal (1620 * phiDecayConst 2) * TauCeti.maximalFunction volume F y +
              ENNReal.ofReal (lpBoundaryConst * E)) :=
          lintegral_const_mul _
            ((measurable_const.mul (TauCeti.measurable_maximalFunction volume F)).add
              measurable_const)
      _ = volume E_J *
            (ENNReal.ofReal (1620 * phiDecayConst 2) *
              (∫⁻ y in dyadicInt k n, TauCeti.maximalFunction volume F y) +
              volume (dyadicInt k n) * ENNReal.ofReal (lpBoundaryConst * E)) := by
          rw [lintegral_add_right _ measurable_const,
            lintegral_const_mul _ (TauCeti.measurable_maximalFunction volume F),
            setLIntegral_const, mul_comm (ENNReal.ofReal (lpBoundaryConst * E))]
  have hvol_eq : volume (dyadicInt k n) = ENNReal.ofReal ((2 : ℝ) ^ k) := volume_dyadicInt k n
  have hvol_pos : volume (dyadicInt k n) ≠ 0 := by
    rw [hvol_eq]; exact (ENNReal.ofReal_pos.mpr (two_zpow_pos k)).ne'
  have hvol_top : volume (dyadicInt k n) ≠ ⊤ := by
    rw [hvol_eq]; exact ENNReal.ofReal_ne_top
  have hvol_fac : volume E_J ≤
      volume (dyadicInt k n) * ENNReal.ofReal (2 * (5 / 2 : ℝ) ^ M * μ) := by
    refine hvol.trans_eq ?_
    rw [hvol_eq, ← ENNReal.ofReal_mul (two_zpow_pos k).le]
    congr 1; ring
  have havg2 : volume (dyadicInt k n) *
        (∫⁻ x in dyadicInt k n, ‖carlesonModel N S f x * star (g x)‖ₑ) ≤
      volume (dyadicInt k n) * (ENNReal.ofReal (2 * (5 / 2 : ℝ) ^ M * μ) *
        (ENNReal.ofReal (1620 * phiDecayConst 2) *
          (∫⁻ y in dyadicInt k n, TauCeti.maximalFunction volume F y) +
          volume (dyadicInt k n) * ENNReal.ofReal (lpBoundaryConst * E))) := by
    refine havg.trans ?_
    rw [← mul_assoc]
    gcongr
  exact (ENNReal.mul_le_mul_iff_right hvol_pos hvol_top).mp havg2

/-- Explicit constant for the `1`-tree estimate. -/
def oneTreeConst (M : ℕ) : ℝ :=
  phiDecayConst (M + 2) / 3 +
    5 * ((32 / 3 : ℝ) * phiDecayConst (M + 2) + 16 * phiDecayConst 2 * (5 / 2 : ℝ) ^ M)

/-- Explicit constant for the `2`-tree estimate. -/
def twoTreeConst (M : ℕ) : ℝ :=
  phiDecayConst (M + 2) / 3 +
    5 * ((32 / 3 : ℝ) * phiDecayConst (M + 2)) +
    2 * (5 / 2 : ℝ) ^ M *
      (1620 * phiDecayConst 2 * Real.sqrt (160 * twoTreeBesselConst) + 5 * lpBoundaryConst)

/-- Explicit constant for the full tree estimate. -/
def treeConst (M : ℕ) : ℝ := oneTreeConst M + twoTreeConst M

lemma treeConst_pos (M : ℕ) : 0 < treeConst M := by
  have h1 : 0 < oneTreeConst M := by
    rw [oneTreeConst]; positivity [phiDecayConst_pos (M + 2), phiDecayConst_pos 2]
  have h2 : 0 < twoTreeConst M := by
    rw [twoTreeConst]
    positivity [phiDecayConst_pos (M + 2), phiDecayConst_pos 2, lpBoundaryConst_pos]
  rw [treeConst]; linarith

/-- Helper: build the finite Whitney partition of `fiveDyadic kTop nTop` relative to `T`. -/
private lemma exists_whitney_partition (T : Finset Tile) (kTop nTop : ℤ)
    (hT : ∀ P ∈ T, P.k ≤ kTop) :
    ∃ W : Finset (ℤ × ℤ),
      (W : Set (ℤ × ℤ)).PairwiseDisjoint (fun q => dyadicInt q.1 q.2) ∧
      (⋃ q ∈ W, dyadicInt q.1 q.2) = fiveDyadic kTop nTop ∧
      (∀ q ∈ W, q.1 ≤ kTop ∧ isGoodDyadic T q.1 q.2) ∧
      (∀ q ∈ W, q.1 < kTop → ¬ isGoodDyadic T (q.1 + 1) (q.2 / 2)) ∧
      (∑ q ∈ W, (2 : ℝ) ^ q.1 = 5 * (2 : ℝ) ^ kTop) := by
  let kMin : ℤ := if hne : T.Nonempty then T.inf' hne (fun P => P.k) else kTop
  have hkMin : ∀ P ∈ T, kMin ≤ P.k := fun P hP => by
    have hne : T.Nonempty := ⟨P, hP⟩
    simp only [kMin, hne, ↓reduceDIte]
    exact Finset.inf'_le (fun P => P.k) hP
  have hkMin_le : kMin ≤ kTop := by
    by_cases hne : T.Nonempty
    · rcases hne with ⟨P, hP⟩; exact (hkMin P hP).trans (hT P hP)
    · simp [kMin, hne]
  let d : ℕ := (kTop - kMin + 1).toNat
  have hkd : ∀ P ∈ T, kTop - (d : ℤ) < P.k := fun P hP => by have := hkMin P hP; omega
  let W : Finset (ℤ × ℤ) := fiveOffsets.biUnion (fun r => whitneySplit T d kTop (nTop + r))
  have hdisj : (W : Set (ℤ × ℤ)).PairwiseDisjoint (fun q => dyadicInt q.1 q.2) := by
    intro q₁ hq₁ q₂ hq₂ hne
    simp only [W, Finset.mem_coe, Finset.mem_biUnion] at hq₁ hq₂
    rcases hq₁ with ⟨r₁, _, hr₁⟩; rcases hq₂ with ⟨r₂, _, hr₂⟩
    by_cases hr : r₁ = r₂
    · subst hr; exact whitneySplit_pairwiseDisjoint T d kTop (nTop + r₁) hr₁ hr₂ hne
    · exact (dyadicInt_disjoint_of_ne (by omega : nTop + r₁ ≠ nTop + r₂)).mono
        (whitneySplit_subset T d kTop (nTop + r₁) q₁ hr₁)
        (whitneySplit_subset T d kTop (nTop + r₂) q₂ hr₂)
  have hunion : (⋃ q ∈ W, dyadicInt q.1 q.2) = fiveDyadic kTop nTop := by
    rw [fiveDyadic_eq_biUnion]; ext x
    simp only [W, Set.mem_iUnion, Finset.mem_biUnion, exists_prop]
    constructor
    · rintro ⟨q, ⟨r, hr, hqr⟩, hx⟩
      exact ⟨r, hr, whitneySplit_subset T d kTop (nTop + r) q hqr hx⟩
    · rintro ⟨r, hr, hx⟩
      rw [← whitneySplit_biUnion T d kTop (nTop + r)] at hx
      simp only [Set.mem_iUnion, exists_prop] at hx
      rcases hx with ⟨q, hqr, hxq⟩; exact ⟨q, ⟨r, hr, hqr⟩, hxq⟩
  have hsum : ∑ q ∈ W, (2 : ℝ) ^ q.1 = 5 * (2 : ℝ) ^ kTop := by
    have hvol_eq : ∑ q ∈ W, volume (dyadicInt q.1 q.2) = volume (fiveDyadic kTop nTop) := by
      rw [← hunion, measure_biUnion_finset hdisj (fun q _ => measurableSet_dyadicInt q.1 q.2)]
    simp_rw [volume_dyadicInt, volume_fiveDyadic] at hvol_eq
    rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => (two_zpow_pos q.1).le)] at hvol_eq
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun q _ => (two_zpow_pos q.1).le)
      (by positivity)).mp hvol_eq
  refine ⟨W, hdisj, hunion, ?_, ?_, hsum⟩
  · intro q hq; rcases Finset.mem_biUnion.mp hq with ⟨r, _, hqr⟩
    exact ⟨(whitneySplit_scale_le T d kTop (nTop + r) q hqr).2,
      whitneySplit_good T d kTop (nTop + r) hkd q hqr⟩
  · intro q hq hlt; rcases Finset.mem_biUnion.mp hq with ⟨r, _, hqr⟩
    exact whitneySplit_parent_not_good T d kTop (nTop + r) q hqr hlt

/-- Split the norm integral over `dyadicInt k n` into small (`P.k ≤ k`) and large (`k + 1 ≤ P.k`)
tiles. -/
private lemma integral_dyadicInt_split_le {N : ℝ → ℝ} (hN : Measurable N)
    (T : Finset Tile) (f g : ℝ → ℂ) (hg_meas : Measurable g) (hg_norm : ∀ x, ‖g x‖ ≤ 1)
    (k n : ℤ) :
    ∫ x in dyadicInt k n, ‖carlesonModel N T f x * star (g x)‖ ≤
      (∫ x in dyadicInt k n,
        ‖carlesonModel N (T.filter (fun P => P.k ≤ k)) f x * star (g x)‖) +
      (∫ x in dyadicInt k n,
        ‖carlesonModel N (T.filter (fun P => k + 1 ≤ P.k)) f x * star (g x)‖) := by
  have hint : IntegrableOn (fun x => ‖carlesonModel N T f x * star (g x)‖)
      (dyadicInt k n) volume :=
    (integrable_carlesonModel_mul_conj hN T f g hg_meas hg_norm).norm.integrableOn
  have hint1 : IntegrableOn (fun x => ‖carlesonModel N (T.filter (fun P => P.k ≤ k)) f x *
      star (g x)‖) (dyadicInt k n) volume :=
    (integrable_carlesonModel_mul_conj hN _ f g hg_meas hg_norm).norm.integrableOn
  have hint2 : IntegrableOn (fun x => ‖carlesonModel N (T.filter (fun P => k + 1 ≤ P.k)) f x *
      star (g x)‖) (dyadicInt k n) volume :=
    (integrable_carlesonModel_mul_conj hN _ f g hg_meas hg_norm).norm.integrableOn
  rw [← integral_add hint1 hint2]
  refine setIntegral_mono_on hint (hint1.add hint2) (measurableSet_dyadicInt k n) fun x _ => ?_
  have heq : carlesonModel N T f x = carlesonModel N (T.filter (fun P => P.k ≤ k)) f x +
      carlesonModel N (T.filter (fun P => k + 1 ≤ P.k)) f x := by
    simp only [carlesonModel_def]
    have hnot : T.filter (fun P => ¬ (P.k ≤ k)) = T.filter (fun P => k + 1 ≤ P.k) := by
      ext P; simp only [Finset.mem_filter]; constructor <;> rintro ⟨hP, h⟩ <;> exact ⟨hP, by omega⟩
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  rw [heq, add_mul]; exact norm_add_le _ _

/-- The `1`-tree estimate. -/
lemma norm_carlesonForm_oneTree_le {M : ℕ} (hM : 2 ≤ M) {N : ℝ → ℝ} (hN : Measurable N)
    {G' : Set ℝ} (hG' : MeasurableSet G')
    {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ} (hT : IsOneTree T kTop nTop ξTop)
    {f g : ℝ → ℂ} {E μ : ℝ} (hE : HasEnergyBound T f E) (hμ : HasMassBound M N G' T μ)
    (hg_meas : Measurable g) (hg_supp : ∀ x, x ∉ G' → g x = 0) (hg_norm : ∀ x, ‖g x‖ ≤ 1) :
    ‖carlesonForm N T f g‖ ≤ oneTreeConst M * E * μ * (2 : ℝ) ^ kTop := by
  have hint := (integrable_carlesonModel_mul_conj hN T f g hg_meas hg_norm).norm
  rw [carlesonForm_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_add_compl (measurableSet_fiveDyadic kTop nTop) hint]
  have hext := tree_exterior_le hM hN hG' hT.1 hE hμ hg_meas hg_supp hg_norm
  obtain ⟨W, hdisj, hunion, hgood, hbad, hsumW⟩ :=
    exists_whitney_partition T kTop nTop (fun P hP => tree_scale_le hT.1 hP)
  have hin : ∫ x in fiveDyadic kTop nTop, ‖carlesonModel N T f x * star (g x)‖ ≤
      5 * ((32 / 3 : ℝ) * phiDecayConst (M + 2) + 16 * phiDecayConst 2 * (5 / 2 : ℝ) ^ M) *
        E * μ * (2 : ℝ) ^ kTop := by
    rw [← hunion, integral_biUnion_finset W (fun q _ => measurableSet_dyadicInt q.1 q.2) hdisj
      (fun q _ => hint.integrableOn)]
    have hq_le : ∀ q ∈ W,
        ∫ x in dyadicInt q.1 q.2, ‖carlesonModel N T f x * star (g x)‖ ≤
          ((32 / 3 : ℝ) * phiDecayConst (M + 2) + 16 * phiDecayConst 2 * (5 / 2 : ℝ) ^ M) *
            E * μ * (2 : ℝ) ^ q.1 := fun q hq => by
      have hle := integral_dyadicInt_split_le hN T f g hg_meas hg_norm q.1 q.2
      have hsm := tree_small_tiles_on_whitney_le hM hN hG' hT.1 hE hμ hg_meas hg_supp hg_norm
        (hgood q hq).2
      have hlg : ∫ x in dyadicInt q.1 q.2,
            ‖carlesonModel N (T.filter (fun P => q.1 + 1 ≤ P.k)) f x * star (g x)‖ ≤
          (16 * phiDecayConst 2 * (5 / 2 : ℝ) ^ M) * E * μ * (2 : ℝ) ^ q.1 := by
        by_cases hlt : q.1 < kTop
        · exact tree_large_oneTree_on_whitney_le hM hN hG' hT hE hμ hg_meas hg_supp hg_norm
            (hbad q hq hlt)
        · have hS₂_empty : T.filter (fun P => q.1 + 1 ≤ P.k) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro P hP
            have := tree_scale_le hT.1 hP
            have := (hgood q hq).1
            omega
          rw [hS₂_empty]
          simp only [carlesonModel_empty, zero_mul, norm_zero, integral_zero]
          positivity [phiDecayConst_pos 2, hE.1, hμ.1]
      linarith
    refine (Finset.sum_le_sum hq_le).trans ?_
    rw [← Finset.mul_sum, hsumW]
    ring_nf; exact le_rfl
  rw [oneTreeConst]
  linarith

/-- The `2`-tree estimate. -/
lemma norm_carlesonForm_twoTree_le {M : ℕ} (hM : 2 ≤ M) {N : ℝ → ℝ} (hN : Measurable N)
    {G' : Set ℝ} (hG' : MeasurableSet G')
    {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ} (hT : IsTwoTree T kTop nTop ξTop)
    {f g : ℝ → ℂ} {E μ : ℝ} (hE : HasEnergyBound T f E) (hμ : HasMassBound M N G' T μ)
    (hg_meas : Measurable g) (hg_supp : ∀ x, x ∉ G' → g x = 0) (hg_norm : ∀ x, ‖g x‖ ≤ 1) :
    ‖carlesonForm N T f g‖ ≤ twoTreeConst M * E * μ * (2 : ℝ) ^ kTop := by
  have hint := (integrable_carlesonModel_mul_conj hN T f g hg_meas hg_norm).norm
  rw [carlesonForm_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_add_compl (measurableSet_fiveDyadic kTop nTop) hint]
  have hext := tree_exterior_le hM hN hG' hT.1 hE hμ hg_meas hg_supp hg_norm
  obtain ⟨W, hdisj, hunion, hgood, hbad, hsumW⟩ :=
    exists_whitney_partition T kTop nTop (fun P hP => tree_scale_le hT.1 hP)
  let F : ℝ → ℂ := fun u => ∑ P ∈ T, tileCoeff f P * wavePacket P u
  have hF_meas : Measurable F :=
    Finset.measurable_sum T fun P _ => measurable_const.mul (continuous_wavePacket P).measurable
  have hsmall_sum : ∑ q ∈ W, ∫ x in dyadicInt q.1 q.2,
        ‖carlesonModel N (T.filter (fun P => P.k ≤ q.1)) f x * star (g x)‖ ≤
      5 * ((32 / 3 : ℝ) * phiDecayConst (M + 2)) * E * μ * (2 : ℝ) ^ kTop := by
    calc ∑ q ∈ W, ∫ x in dyadicInt q.1 q.2,
            ‖carlesonModel N (T.filter (fun P => P.k ≤ q.1)) f x * star (g x)‖
        ≤ ∑ q ∈ W, ((32 / 3 : ℝ) * phiDecayConst (M + 2)) * E * μ * (2 : ℝ) ^ q.1 :=
          Finset.sum_le_sum fun q hq =>
            tree_small_tiles_on_whitney_le hM hN hG' hT.1 hE hμ hg_meas hg_supp hg_norm
              (hgood q hq).2
      _ = ((32 / 3 : ℝ) * phiDecayConst (M + 2)) * E * μ * (∑ q ∈ W, (2 : ℝ) ^ q.1) := by
          rw [Finset.mul_sum]
      _ = 5 * ((32 / 3 : ℝ) * phiDecayConst (M + 2)) * E * μ * (2 : ℝ) ^ kTop := by
          rw [hsumW]; ring
  have hlarge_e : ∑ q ∈ W, ∫⁻ x in dyadicInt q.1 q.2,
        ‖carlesonModel N (T.filter (fun P => q.1 + 1 ≤ P.k)) f x * star (g x)‖ₑ ≤
      ENNReal.ofReal (2 * (5 / 2 : ℝ) ^ M * μ *
        (1620 * phiDecayConst 2 * Real.sqrt (160 * twoTreeBesselConst) +
          5 * lpBoundaryConst) * E * (2 : ℝ) ^ kTop) := by
    have hq_e : ∀ q ∈ W,
        ∫⁻ x in dyadicInt q.1 q.2,
            ‖carlesonModel N (T.filter (fun P => q.1 + 1 ≤ P.k)) f x * star (g x)‖ₑ ≤
          ENNReal.ofReal (2 * (5 / 2 : ℝ) ^ M * μ) *
            (ENNReal.ofReal (1620 * phiDecayConst 2) *
              (∫⁻ y in dyadicInt q.1 q.2, TauCeti.maximalFunction volume F y) +
              volume (dyadicInt q.1 q.2) * ENNReal.ofReal (lpBoundaryConst * E)) := fun q hq => by
      by_cases hlt : q.1 < kTop
      · exact tree_large_twoTree_on_whitney_le hM hN hG' hT hE hμ hg_supp hg_norm
          (hbad q hq hlt)
      · have hS₂_empty : T.filter (fun P => q.1 + 1 ≤ P.k) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro P hP
          have := tree_scale_le hT.1 hP
          have := (hgood q hq).1
          omega
        rw [hS₂_empty]
        simp
    refine (Finset.sum_le_sum hq_e).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← lintegral_biUnion_finset hdisj (fun q _ => measurableSet_dyadicInt q.1 q.2),
      ← measure_biUnion_finset hdisj (fun q _ => measurableSet_dyadicInt q.1 q.2), hunion]
    have hCS : ∫⁻ y in fiveDyadic kTop nTop, TauCeti.maximalFunction volume F y ≤
        ENNReal.ofReal (Real.sqrt (160 * twoTreeBesselConst) * E * (2 : ℝ) ^ kTop) := by
      have hpq : Real.HolderConjugate 2 2 :=
        Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      have h1 : ∫⁻ y in fiveDyadic kTop nTop, TauCeti.maximalFunction volume F y =
          ∫⁻ y in fiveDyadic kTop nTop, (1 : ℝ≥0∞) * TauCeti.maximalFunction volume F y := by
        simp
      rw [h1]
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq
        (volume.restrict (fiveDyadic kTop nTop)) hpq (f := fun _ => (1 : ℝ≥0∞))
        aemeasurable_const (TauCeti.measurable_maximalFunction volume F).aemeasurable
      have hleft : (∫⁻ _ in fiveDyadic kTop nTop, (1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
          ENNReal.ofReal (Real.sqrt (5 * (2 : ℝ) ^ kTop)) := by
        simp only [ENNReal.one_rpow, setLIntegral_const, one_mul, volume_fiveDyadic]
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), Real.sqrt_eq_rpow]
      have hright : (∫⁻ y in fiveDyadic kTop nTop,
            TauCeti.maximalFunction volume F y ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
          ENNReal.ofReal (Real.sqrt (32 * twoTreeBesselConst) * E *
            Real.sqrt ((2 : ℝ) ^ kTop)) := by
        have hmax := TauCeti.lintegral_rpow_maximalFunction_le volume
          hF_meas.eNorm.aemeasurable (by norm_num : (1 : ℝ) < 2)
        have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
        have hconst32 : TauCeti.maximalFunctionConst 1 2 = ENNReal.ofReal 32 := by
          rw [TauCeti.maximalFunctionConst_def]; norm_num
        rw [hfin, hconst32] at hmax
        have hF_sq : ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal (twoTreeBesselConst * E ^ 2 * (2 : ℝ) ^ kTop) := by
          have hintF : Integrable (fun x => ‖F x‖ ^ 2) volume := by
            have hmem : MemLp F 2 volume := by
              have hgen : ∀ S : Finset Tile,
                  MemLp (fun u => ∑ P ∈ S, tileCoeff f P * wavePacket P u) 2 volume := by
                intro S; induction S using Finset.induction_on with
                | empty => simp
                | insert P S hPS ih =>
                  simp_rw [Finset.sum_insert hPS]
                  exact ((memLp_two_wavePacket P).const_mul (tileCoeff f P)).add ih
              exact hgen T
            simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
          have hlin : ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖F x‖ ^ 2) := by
            rw [ofReal_integral_eq_lintegral_ofReal hintF (.of_forall fun _ => sq_nonneg _)]
            refine lintegral_congr fun x => ?_
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
              Real.rpow_two]
          rw [hlin]
          refine ENNReal.ofReal_le_ofReal ?_
          have hbess := integral_norm_sq_sum_twoTree_le hT (tileCoeff f)
          have hener := hE.2 T kTop nTop ξTop Subset.rfl hT
          calc ∫ x, ‖F x‖ ^ 2 ≤ twoTreeBesselConst * ∑ P ∈ T, ‖tileCoeff f P‖ ^ 2 := hbess
            _ ≤ twoTreeBesselConst * (E ^ 2 * (2 : ℝ) ^ kTop) :=
                mul_le_mul_of_nonneg_left hener twoTreeBesselConst_pos.le
            _ = twoTreeBesselConst * E ^ 2 * (2 : ℝ) ^ kTop := by ring
        have htot : ∫⁻ y in fiveDyadic kTop nTop,
              TauCeti.maximalFunction volume F y ^ (2 : ℝ) ≤
            ENNReal.ofReal (32 * twoTreeBesselConst * E ^ 2 * (2 : ℝ) ^ kTop) := by
          calc ∫⁻ y in fiveDyadic kTop nTop, TauCeti.maximalFunction volume F y ^ (2 : ℝ)
              ≤ ∫⁻ y, TauCeti.maximalFunction volume F y ^ (2 : ℝ) := setLIntegral_le_lintegral _ _
            _ ≤ ENNReal.ofReal 32 * ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) := hmax
            _ ≤ ENNReal.ofReal 32 *
                  ENNReal.ofReal (twoTreeBesselConst * E ^ 2 * (2 : ℝ) ^ kTop) := by gcongr
            _ = ENNReal.ofReal (32 * twoTreeBesselConst * E ^ 2 * (2 : ℝ) ^ kTop) := by
                rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
        refine (ENNReal.rpow_le_rpow htot (by positivity)).trans_eq ?_
        have htb : 0 < twoTreeBesselConst := twoTreeBesselConst_pos
        have hE0 : 0 ≤ E := hE.1
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.sqrt_eq_rpow]
        congr 1
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hE0]
      refine hhold.trans ?_
      rw [hleft]
      calc ENNReal.ofReal (Real.sqrt (5 * (2 : ℝ) ^ kTop)) *
            (∫⁻ y in fiveDyadic kTop nTop,
              TauCeti.maximalFunction volume F y ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
          ≤ ENNReal.ofReal (Real.sqrt (5 * (2 : ℝ) ^ kTop)) *
              ENNReal.ofReal (Real.sqrt (32 * twoTreeBesselConst) * E *
                Real.sqrt ((2 : ℝ) ^ kTop)) := by gcongr
        _ = ENNReal.ofReal (Real.sqrt (160 * twoTreeBesselConst) * E * (2 : ℝ) ^ kTop) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [Real.sqrt_mul (by norm_num)]
            have h2sq : Real.sqrt ((2 : ℝ) ^ kTop) * Real.sqrt ((2 : ℝ) ^ kTop) = (2 : ℝ) ^ kTop :=
              Real.mul_self_sqrt (two_zpow_pos kTop).le
            have h160 : Real.sqrt 5 * Real.sqrt (32 * twoTreeBesselConst) =
                Real.sqrt (160 * twoTreeBesselConst) := by
              rw [← Real.sqrt_mul (by norm_num)]; ring_nf
            calc Real.sqrt 5 * Real.sqrt ((2 : ℝ) ^ kTop) *
                  (Real.sqrt (32 * twoTreeBesselConst) * E * Real.sqrt ((2 : ℝ) ^ kTop))
                = (Real.sqrt 5 * Real.sqrt (32 * twoTreeBesselConst)) * E *
                    (Real.sqrt ((2 : ℝ) ^ kTop) * Real.sqrt ((2 : ℝ) ^ kTop)) := by ring
              _ = Real.sqrt (160 * twoTreeBesselConst) * E * (2 : ℝ) ^ kTop := by rw [h160, h2sq]
    calc ENNReal.ofReal (2 * (5 / 2 : ℝ) ^ M * μ) *
          (ENNReal.ofReal (1620 * phiDecayConst 2) *
            (∫⁻ y in fiveDyadic kTop nTop, TauCeti.maximalFunction volume F y) +
            volume (fiveDyadic kTop nTop) * ENNReal.ofReal (lpBoundaryConst * E))
        ≤ ENNReal.ofReal (2 * (5 / 2 : ℝ) ^ M * μ) *
          (ENNReal.ofReal (1620 * phiDecayConst 2) *
            ENNReal.ofReal (Real.sqrt (160 * twoTreeBesselConst) * E * (2 : ℝ) ^ kTop) +
            ENNReal.ofReal (5 * (2 : ℝ) ^ kTop) * ENNReal.ofReal (lpBoundaryConst * E)) := by
          rw [volume_fiveDyadic]
          gcongr
      _ = ENNReal.ofReal (2 * (5 / 2 : ℝ) ^ M * μ *
            (1620 * phiDecayConst 2 * Real.sqrt (160 * twoTreeBesselConst) +
              5 * lpBoundaryConst) * E * (2 : ℝ) ^ kTop) := by
          rw [← ENNReal.ofReal_mul (by positivity [phiDecayConst_pos 2]),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity [phiDecayConst_pos 2, hE.1])
              (by positivity [lpBoundaryConst_pos, hE.1]),
            ← ENNReal.ofReal_mul (by positivity [hμ.1])]
          congr 1; ring
  have hlarge_sum : ∑ q ∈ W, ∫ x in dyadicInt q.1 q.2,
        ‖carlesonModel N (T.filter (fun P => q.1 + 1 ≤ P.k)) f x * star (g x)‖ ≤
      2 * (5 / 2 : ℝ) ^ M * μ *
        (1620 * phiDecayConst 2 * Real.sqrt (160 * twoTreeBesselConst) +
          5 * lpBoundaryConst) * E * (2 : ℝ) ^ kTop := by
    have hsum_ofReal : ENNReal.ofReal (∑ q ∈ W, ∫ x in dyadicInt q.1 q.2,
          ‖carlesonModel N (T.filter (fun P => q.1 + 1 ≤ P.k)) f x * star (g x)‖) ≤
        ENNReal.ofReal (2 * (5 / 2 : ℝ) ^ M * μ *
          (1620 * phiDecayConst 2 * Real.sqrt (160 * twoTreeBesselConst) +
            5 * lpBoundaryConst) * E * (2 : ℝ) ^ kTop) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun q _ =>
        setIntegral_nonneg (measurableSet_dyadicInt q.1 q.2) fun _ _ => norm_nonneg _)]
      refine (Finset.sum_congr rfl fun q _ => ?_).trans_le hlarge_e
      rw [ofReal_integral_eq_lintegral_ofReal
        (integrable_carlesonModel_mul_conj hN _ f g hg_meas hg_norm).norm.integrableOn
        (.of_forall fun _ => norm_nonneg _)]
      exact lintegral_congr fun _ => ofReal_norm _
    exact (ENNReal.ofReal_le_ofReal_iff
      (by positivity [hμ.1, hE.1, phiDecayConst_pos 2, lpBoundaryConst_pos])).mp hsum_ofReal
  have hin : ∫ x in fiveDyadic kTop nTop, ‖carlesonModel N T f x * star (g x)‖ ≤
      (∑ q ∈ W, ∫ x in dyadicInt q.1 q.2,
        ‖carlesonModel N (T.filter (fun P => P.k ≤ q.1)) f x * star (g x)‖) +
      (∑ q ∈ W, ∫ x in dyadicInt q.1 q.2,
        ‖carlesonModel N (T.filter (fun P => q.1 + 1 ≤ P.k)) f x * star (g x)‖) := by
    rw [← hunion, integral_biUnion_finset W (fun q _ => measurableSet_dyadicInt q.1 q.2) hdisj
      (fun q _ => hint.integrableOn), ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q _ => integral_dyadicInt_split_le hN T f g hg_meas hg_norm q.1 q.2
  rw [twoTreeConst]; linarith

/-- **Single-Tree Estimate**: for any finite tree `T` with top `(kTop, nTop, ξTop)`, energy bound
`E`, and mass bound `μ` (at weight decay exponent `M ≥ 2`), the Carleson bilinear form satisfies
`‖carlesonForm N T f g‖ ≤ treeConst M * E * μ * 2^kTop`. -/
theorem norm_carlesonForm_tree_le {M : ℕ} (hM : 2 ≤ M)
    {N : ℝ → ℝ} (hN : Measurable N) {G' : Set ℝ} (hG' : MeasurableSet G')
    {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ} (hT : IsTree T kTop nTop ξTop)
    {f g : ℝ → ℂ} {E μ : ℝ} (hE : HasEnergyBound T f E) (hμ : HasMassBound M N G' T μ)
    (hg_meas : Measurable g) (hg_supp : ∀ x, x ∉ G' → g x = 0) (hg_norm : ∀ x, ‖g x‖ ≤ 1) :
    ‖carlesonForm N T f g‖ ≤ treeConst M * E * μ * (2 : ℝ) ^ kTop := by
  classical
  let T₁ := T.filter (fun P => ξTop ∈ P.freqLeft)
  let T₂ := T.filter (fun P => ξTop ∈ P.freqRight)
  have hdisj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun P h1 h2 =>
    Set.disjoint_left.mp P.freqLeft_disjoint_freqRight
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : T₁ ∪ T₂ = T := by
    ext P; simp only [T₁, T₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hP => ?_⟩
    rcases (P.freqInt_eq_union ▸ (hT P hP).2) with h1 | h2
    · exact Or.inl ⟨hP, h1⟩
    · exact Or.inr ⟨hP, h2⟩
  have hT₁ : IsOneTree T₁ kTop nTop ξTop :=
    ⟨fun P h => hT P (Finset.mem_filter.mp h).1, fun P h => (Finset.mem_filter.mp h).2⟩
  have hT₂ : IsTwoTree T₂ kTop nTop ξTop :=
    ⟨fun P h => hT P (Finset.mem_filter.mp h).1, fun P h => (Finset.mem_filter.mp h).2⟩
  rw [← hunion, carlesonForm_union_disjoint hN hdisj f g hg_meas hg_norm]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_carlesonForm_oneTree_le hM hN hG' hT₁
    (hE.mono (Finset.filter_subset _ _)) (hμ.mono (Finset.filter_subset _ _))
    hg_meas hg_supp hg_norm
  have h2 := norm_carlesonForm_twoTree_le hM hN hG' hT₂
    (hE.mono (Finset.filter_subset _ _)) (hμ.mono (Finset.filter_subset _ _))
    hg_meas hg_supp hg_norm
  rw [treeConst]; linarith

end CarlesonHunt

end
