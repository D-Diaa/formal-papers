module

public import PaperLib.Analysis.DirectionalMaximal.Defs

import PaperLib.MeasureTheory.Covering.ClosedBallMaximal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import all PaperLib.Analysis.DirectionalMaximal.Defs

/-!
# Lacunary Sequences, Finite-Order Lacunary Sets, and Finitely Lacunary Sets

This module develops lacunary sequences, lacunary sets of finite order, and finitely lacunary sets
of real directions/slopes: concrete examples, monotonicity and closure properties, boundedness,
the obstruction showing that no nonempty open interval is finitely lacunary, stability of finite
lacunarity under the slope-to-angle map `slopeToAngle`, and unconditional `L^p(ℝ²)` boundedness
(`1 < p < ∞`) for singleton and finite sets of directions.

## Main declarations

* `MeasureTheory.IsLacunarySeq`, `MeasureTheory.IsLacunaryOfOrder`,
  `MeasureTheory.IsFinitelyLacunary`: lacunary sequences, lacunary sets of order `n`, and finitely
  lacunary sets in `ℝ`.
* `MeasureTheory.isLacunarySeq_geom_half`, `MeasureTheory.isLacunarySeq_inv_factorial`: canonical
  lacunary sequence examples.
* `MeasureTheory.isFinitelyLacunary_bounded`: every finitely lacunary subset of `ℝ` is bounded.
* `MeasureTheory.not_isFinitelyLacunary_Ioo`: no nonempty open interval `(a, b)` is finitely
  lacunary.
* `MeasureTheory.IsFinitelyLacunary.image_slopeToAngle`: the image of a finitely lacunary slope
  set under `slopeToAngle` is finitely lacunary.
* `MeasureTheory.not_isFinitelyLacunary_two_pow_and_image_slopeToAngle`: sharpness example showing
  that `{2 ^ k : k ∈ ℕ}` is not finitely lacunary whereas its angle image under `slopeToAngle` is.
* `MeasureTheory.isDirectionalMaximalAngleBounded_singleton`,
  `MeasureTheory.isDirectionalMaximalAngleBounded_of_finite`,
  `MeasureTheory.not_hasKakeyaBlowAngle_of_finite`,
  `MeasureTheory.isDirectionalMaximalBounded_of_finite_slopes`,
  `MeasureTheory.not_isDirectionalMaximalAngleBounded_singleton_one`: unconditional `L^p(ℝ²)`
  boundedness (`1 < p < ∞`) for finite direction sets and failure at `p = 1`.

## Formalization notes

None.
-/

public section

namespace MeasureTheory

open Set Filter Topology
open scoped ENNReal NNReal Real

/-! ### Lacunary sequences, lacunary sets of finite order, and finitely lacunary sets -/

/-- A real sequence `L` is lacunary with limit point `ℓ` if its distance to `ℓ` contracts by at
least a factor of `1 / 2` at every step. -/
def IsLacunarySeq (L : ℕ → ℝ) (ℓ : ℝ) : Prop :=
  ∀ k : ℕ, |ℓ - L (k + 1)| ≤ (1 / 2 : ℝ) * |ℓ - L k|

/-- A set `Ω ⊆ ℝ` is lacunary of order `n` if it is a subsingleton (for `n = 0`), or if there
exists a lacunary sequence `(L, ℓ)` such that on every connected component disjoint from
`{ℓ} ∪ range L`, `Ω` is lacunary of order `n - 1`. -/
def IsLacunaryOfOrder : ℕ → Set ℝ → Prop
  | 0, Ω => Ω.Subsingleton
  | n + 1, Ω =>
      ∃ (L : ℕ → ℝ) (ℓ : ℝ), IsLacunarySeq L ℓ ∧
        ∀ I : Set ℝ, IsConnected I → Disjoint I (insert ℓ (Set.range L)) →
          IsLacunaryOfOrder n (Ω ∩ I)

/-- A set `Ω ⊆ ℝ` is finitely lacunary if it is covered by finitely many sets each lacunary of
some finite order. -/
def IsFinitelyLacunary (Ω : Set ℝ) : Prop :=
  ∃ (M : ℕ) (S : Fin M → Set ℝ) (N : Fin M → ℕ),
    (∀ k, IsLacunaryOfOrder (N k) (S k)) ∧ Ω ⊆ ⋃ k, S k

@[simp, grind =]
lemma isLacunaryOfOrder_zero_iff (Ω : Set ℝ) :
    IsLacunaryOfOrder 0 Ω ↔ Ω.Subsingleton := by rfl

/-- Geometric decay along a lacunary sequence from index `k` to `k + d`. -/
private lemma IsLacunarySeq.dist_add_le {L : ℕ → ℝ} {ℓ : ℝ} (hL : IsLacunarySeq L ℓ)
    (k d : ℕ) : |ℓ - L (k + d)| ≤ (1 / 2 : ℝ) ^ d * |ℓ - L k| := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc |ℓ - L (k + (d + 1))|
        = |ℓ - L (k + d + 1)| := by rw [add_assoc]
      _ ≤ (1 / 2 : ℝ) * |ℓ - L (k + d)| := hL (k + d)
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ d * |ℓ - L k|) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (d + 1) * |ℓ - L k| := by ring

/-- The geometric sequence `k ↦ (1 / 2) ^ k` is lacunary with limit `0`. -/
lemma isLacunarySeq_geom_half : IsLacunarySeq (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 0 := by
  intro k
  dsimp only
  rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), pow_succ']

/-- The shifted inverse factorial sequence `k ↦ ((k + 1)!)⁻¹` is lacunary with limit `0`. -/
lemma isLacunarySeq_inv_factorial :
    IsLacunarySeq (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹) 0 := by
  intro k
  dsimp only
  rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have hfac : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (k + 1)
  rw [show k + 1 + 1 = k + 2 by omega, hfac, mul_inv]
  have h2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
  have hinv : (((k + 2 : ℕ) : ℝ))⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h2
  exact mul_le_mul_of_nonneg_right hinv (by positivity)

/-- `IsLacunaryOfOrder` is hereditary under taking subsets. -/
lemma isLacunaryOfOrder_mono_set {n : ℕ} {Ω₁ Ω₂ : Set ℝ} (hsub : Ω₁ ⊆ Ω₂)
    (h : IsLacunaryOfOrder n Ω₂) : IsLacunaryOfOrder n Ω₁ := by
  induction n generalizing Ω₁ Ω₂ with
  | zero => exact h.anti hsub
  | succ n ih =>
    rcases h with ⟨L, ℓ, hL, hI⟩
    exact ⟨L, ℓ, hL, fun I hIc hId ↦ ih (inter_subset_inter_left I hsub) (hI I hIc hId)⟩

/-- `IsLacunaryOfOrder` is monotone in the order parameter `n`. -/
lemma isLacunaryOfOrder_mono_order {n m : ℕ} (hnm : n ≤ m) {Ω : Set ℝ}
    (h : IsLacunaryOfOrder n Ω) : IsLacunaryOfOrder m Ω := by
  induction hnm with
  | refl => exact h
  | step _ ih =>
    refine ⟨fun _ ↦ 0, 0, fun _ ↦ by simp, fun I _ _ ↦ ?_⟩
    exact isLacunaryOfOrder_mono_set inter_subset_left ih

@[simp]
lemma isLacunaryOfOrder_empty (n : ℕ) : IsLacunaryOfOrder n ∅ :=
  isLacunaryOfOrder_mono_order (Nat.zero_le n) subsingleton_empty

@[simp]
lemma isLacunaryOfOrder_singleton (n : ℕ) (x : ℝ) : IsLacunaryOfOrder n {x} :=
  isLacunaryOfOrder_mono_order (Nat.zero_le n) subsingleton_singleton

/-- The closure `{ℓ} ∪ range L` of any lacunary sequence is lacunary of order `1`. -/
lemma isLacunaryOfOrder_one_of_isLacunarySeq {L : ℕ → ℝ} {ℓ : ℝ} (hL : IsLacunarySeq L ℓ) :
    IsLacunaryOfOrder 1 (insert ℓ (Set.range L)) := by
  refine ⟨L, ℓ, hL, fun I _ hdisj ↦ ?_⟩
  rw [hdisj.symm.inter_eq]
  exact subsingleton_empty

@[simp]
lemma isFinitelyLacunary_empty : IsFinitelyLacunary ∅ :=
  ⟨0, Fin.elim0, Fin.elim0, fun k ↦ Fin.elim0 k, empty_subset _⟩

@[simp]
lemma isFinitelyLacunary_singleton (x : ℝ) : IsFinitelyLacunary {x} :=
  ⟨1, fun _ ↦ {x}, fun _ ↦ 0, fun _ ↦ subsingleton_singleton,
    fun _ hy ↦ mem_iUnion.mpr ⟨0, hy⟩⟩

/-- Every set lacunary of finite order is finitely lacunary. -/
lemma isFinitelyLacunary_of_isLacunaryOfOrder {n : ℕ} {Ω : Set ℝ}
    (h : IsLacunaryOfOrder n Ω) : IsFinitelyLacunary Ω :=
  ⟨1, fun _ ↦ Ω, fun _ ↦ n, fun _ ↦ h, fun _ hy ↦ mem_iUnion.mpr ⟨0, hy⟩⟩

/-- `IsFinitelyLacunary` is hereditary under taking subsets. -/
lemma isFinitelyLacunary_mono {Ω₁ Ω₂ : Set ℝ} (hsub : Ω₁ ⊆ Ω₂)
    (h : IsFinitelyLacunary Ω₂) : IsFinitelyLacunary Ω₁ := by
  rcases h with ⟨M, S, N, hS, hcov⟩
  exact ⟨M, S, N, hS, hsub.trans hcov⟩

/-- The union of two finitely lacunary sets is finitely lacunary. -/
lemma isFinitelyLacunary_union {Ω₁ Ω₂ : Set ℝ}
    (h₁ : IsFinitelyLacunary Ω₁) (h₂ : IsFinitelyLacunary Ω₂) :
    IsFinitelyLacunary (Ω₁ ∪ Ω₂) := by
  rcases h₁ with ⟨M₁, S₁, N₁, hS₁, hcov₁⟩
  rcases h₂ with ⟨M₂, S₂, N₂, hS₂, hcov₂⟩
  refine ⟨M₁ + M₂, Fin.addCases S₁ S₂, Fin.addCases N₁ N₂, ?_, ?_⟩
  · intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa using hS₁ i
    · simpa using hS₂ j
  · intro x hx
    rcases hx with hx₁ | hx₂
    · rcases mem_iUnion.mp (hcov₁ hx₁) with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨Fin.castAdd M₂ i, by simpa using hi⟩
    · rcases mem_iUnion.mp (hcov₂ hx₂) with ⟨j, hj⟩
      exact mem_iUnion.mpr ⟨Fin.natAdd M₁ j, by simpa using hj⟩

/-- Every finite subset of `ℝ` is finitely lacunary. -/
lemma isFinitelyLacunary_of_finite {Ω : Set ℝ} (hΩ : Ω.Finite) : IsFinitelyLacunary Ω := by
  refine Set.Finite.induction_on Ω hΩ isFinitelyLacunary_empty fun {a s} _ _ ih ↦ ?_
  rw [insert_eq]
  exact isFinitelyLacunary_union (isFinitelyLacunary_singleton a) ih

/-! ### Boundedness and failure on nonempty open intervals -/

private lemma isLacunaryOfOrder_bounded {n : ℕ} {Ω : Set ℝ} (h : IsLacunaryOfOrder n Ω) :
    Bornology.IsBounded Ω := by
  induction n generalizing Ω with
  | zero => exact (Set.Subsingleton.finite h).isBounded
  | succ n ih =>
    rcases h with ⟨L, ℓ, hL, hI⟩
    set R : ℝ := |ℓ - L 0|
    have hmem_le : ∀ y ∈ insert ℓ (Set.range L), |ℓ - y| ≤ R := by
      rintro y (rfl | ⟨k, rfl⟩)
      · simp [R]
      · have hk := hL.dist_add_le 0 k
        rw [zero_add] at hk
        have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact hk.trans (mul_le_of_le_one_left (abs_nonneg _) hpow)
    have hdisj_hi : Disjoint (Set.Ioi (ℓ + R)) (insert ℓ (Set.range L)) := by
      rw [disjoint_left]
      intro y hy hmem
      have := (abs_le.mp (hmem_le y hmem)).1
      linarith [mem_Ioi.mp hy]
    have hdisj_lo : Disjoint (Set.Iio (ℓ - R)) (insert ℓ (Set.range L)) := by
      rw [disjoint_left]
      intro y hy hmem
      have := (abs_le.mp (hmem_le y hmem)).2
      linarith [mem_Iio.mp hy]
    have hbd_mid : Bornology.IsBounded (Ω ∩ Set.Icc (ℓ - R) (ℓ + R)) :=
      (Metric.isBounded_Icc (ℓ - R) (ℓ + R)).subset inter_subset_right
    have hbd_hi : Bornology.IsBounded (Ω ∩ Set.Ioi (ℓ + R)) :=
      ih (hI _ isConnected_Ioi hdisj_hi)
    have hbd_lo : Bornology.IsBounded (Ω ∩ Set.Iio (ℓ - R)) :=
      ih (hI _ isConnected_Iio hdisj_lo)
    have hsub : Ω ⊆ (Ω ∩ Set.Icc (ℓ - R) (ℓ + R)) ∪ (Ω ∩ Set.Ioi (ℓ + R)) ∪
        (Ω ∩ Set.Iio (ℓ - R)) := by
      intro x hx
      by_cases h1 : x < ℓ - R
      · exact Or.inr ⟨hx, h1⟩
      · by_cases h2 : ℓ + R < x
        · exact Or.inl (Or.inr ⟨hx, h2⟩)
        · exact Or.inl (Or.inl ⟨hx, not_lt.mp h1, not_lt.mp h2⟩)
    exact ((hbd_mid.union hbd_hi).union hbd_lo).subset hsub

/-- Every finitely lacunary subset of `ℝ` is bounded. -/
theorem isFinitelyLacunary_bounded {Ω : Set ℝ} (hΩ : IsFinitelyLacunary Ω) :
    Bornology.IsBounded Ω := by
  rcases hΩ with ⟨M, S, N, hS, hcov⟩
  exact (Bornology.isBounded_iUnion.mpr fun k ↦ isLacunaryOfOrder_bounded (hS k)).subset hcov

private lemma exists_Ioo_disjoint_finset (F : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ c d, a ≤ c ∧ c < d ∧ d ≤ b ∧ Disjoint (Set.Ioo c d) (F : Set ℝ) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨a, b, le_rfl, hab, le_rfl, by simp⟩
  | @insert p F _ ih =>
    rcases ih with ⟨c, d, hac, hcd, hdb, hdisj⟩
    set m : ℝ := (c + d) / 2 with hm
    by_cases hp : p ≤ m
    · refine ⟨m, d, by linarith, by linarith, hdb, ?_⟩
      rw [Finset.coe_insert, disjoint_insert_right]
      exact ⟨fun h ↦ by linarith [h.1],
        hdisj.mono_left (Ioo_subset_Ioo (by linarith) le_rfl)⟩
    · refine ⟨c, m, hac, by linarith, by linarith, ?_⟩
      rw [Finset.coe_insert, disjoint_insert_right]
      exact ⟨fun h ↦ by linarith [h.2],
        hdisj.mono_left (Ioo_subset_Ioo le_rfl (by linarith))⟩

private lemma exists_Ioo_disjoint_of_isLacunaryOfOrder {n : ℕ} {S : Set ℝ}
    (hS : IsLacunaryOfOrder n S) {a b : ℝ} (hab : a < b) :
    ∃ c d, a ≤ c ∧ c < d ∧ d ≤ b ∧ Disjoint (Set.Ioo c d) S := by
  induction n generalizing S a b with
  | zero =>
    set m : ℝ := (a + b) / 2 with hm
    by_cases h1 : Disjoint (Set.Ioo a m) S
    · exact ⟨a, m, le_rfl, by linarith, by linarith, h1⟩
    · refine ⟨m, b, by linarith, by linarith, le_rfl, ?_⟩
      rw [Set.not_disjoint_iff] at h1
      rcases h1 with ⟨x, hxI, hxS⟩
      rw [disjoint_left]
      intro y hyI hyS
      have hxy : x = y := hS hxS hyS
      linarith [hxI.2, hyI.1]
  | succ n ih =>
    rcases hS with ⟨L, ℓ, hL, hI⟩
    have hsep : ∃ c₀ d₀ ε, a ≤ c₀ ∧ c₀ < d₀ ∧ d₀ ≤ b ∧ 0 < ε ∧
        ∀ x ∈ Set.Ioo c₀ d₀, ε < |ℓ - x| := by
      set ε : ℝ := (b - a) / 4 with hε_def
      have hε : 0 < ε := by positivity
      by_cases hℓ : ℓ ≤ (a + b) / 2
      · refine ⟨(a + 3 * b) / 4, b, ε, by linarith, by linarith, le_rfl, hε, fun x hx ↦ ?_⟩
        rw [abs_sub_comm, abs_of_pos (by linarith [hx.1])]
        linarith [hx.1]
      · refine ⟨a, (3 * a + b) / 4, ε, le_rfl, by linarith, by linarith, hε, fun x hx ↦ ?_⟩
        rw [abs_of_pos (by linarith [hx.2])]
        linarith [hx.2]
    rcases hsep with ⟨c₀, d₀, ε, hac₀, hc₀d₀, hd₀b, hε, haway⟩
    have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * |ℓ - L 0|) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using h0.mul_const |ℓ - L 0|
    rcases (tendsto_order.mp htend).2 ε hε |>.exists_forall_of_atTop with ⟨K, hK⟩
    let F : Finset ℝ := (Finset.range K).image L
    rcases exists_Ioo_disjoint_finset F hc₀d₀ with ⟨c₁, d₁, hc₀c₁, hc₁d₁, hd₁d₀, hdisjF⟩
    have hdisj_lac : Disjoint (Set.Ioo c₁ d₁) (insert ℓ (Set.range L)) := by
      rw [disjoint_left]
      rintro x hx (rfl | ⟨k, rfl⟩)
      · have := haway x ⟨lt_of_le_of_lt hc₀c₁ hx.1, lt_of_lt_of_le hx.2 hd₁d₀⟩
        simp at this
        linarith
      · by_cases hk : k < K
        · exact disjoint_left.mp hdisjF hx (by simpa [F] using ⟨k, hk, rfl⟩)
        · have h1 := hL.dist_add_le 0 k
          rw [zero_add] at h1
          have h2 : |ℓ - L k| < ε := lt_of_le_of_lt h1 (hK k (not_lt.mp hk))
          have h3 := haway (L k) ⟨lt_of_le_of_lt hc₀c₁ hx.1, lt_of_lt_of_le hx.2 hd₁d₀⟩
          linarith
    have hSn : IsLacunaryOfOrder n (S ∩ Set.Ioo c₁ d₁) :=
      hI _ (isConnected_Ioo hc₁d₁) hdisj_lac
    rcases ih hSn hc₁d₁ with ⟨c, d, hc₁c, hcd, hdd₁, hdisj'⟩
    refine ⟨c, d, le_trans hac₀ (le_trans hc₀c₁ hc₁c), hcd,
      le_trans hdd₁ (le_trans hd₁d₀ hd₀b), ?_⟩
    rw [disjoint_left]
    intro x hx hxS
    exact disjoint_left.mp hdisj' hx
      ⟨hxS, lt_of_le_of_lt hc₁c hx.1, lt_of_lt_of_le hx.2 hdd₁⟩

/-- No nonempty open interval is finitely lacunary. -/
theorem not_isFinitelyLacunary_Ioo {a b : ℝ} (hab : a < b) :
    ¬ IsFinitelyLacunary (Set.Ioo a b) := by
  rintro ⟨M, S, N, hS, hcov⟩
  have hshrink : ∀ (m : ℕ) (S' : Fin m → Set ℝ) (N' : Fin m → ℕ),
      (∀ k, IsLacunaryOfOrder (N' k) (S' k)) →
      ∀ c d, c < d →
        ∃ c' d', c ≤ c' ∧ c' < d' ∧ d' ≤ d ∧ Disjoint (Set.Ioo c' d') (⋃ k, S' k) := by
    intro m
    induction m with
    | zero =>
      intro S' _ _ c d hcd
      exact ⟨c, d, le_rfl, hcd, le_rfl, by simp⟩
    | succ m ih =>
      intro S' N' hS' c d hcd
      rcases ih (fun k ↦ S' k.castSucc) (fun k ↦ N' k.castSucc)
          (fun k ↦ hS' k.castSucc) c d hcd with ⟨c₁, d₁, hcc₁, hc₁d₁, hd₁d, hdisj₁⟩
      rcases exists_Ioo_disjoint_of_isLacunaryOfOrder (hS' (Fin.last m)) hc₁d₁
        with ⟨c', d', hc₁c', hc'd', hd'd₁, hdisj₂⟩
      refine ⟨c', d', le_trans hcc₁ hc₁c', hc'd', le_trans hd'd₁ hd₁d, ?_⟩
      rw [disjoint_left]
      intro x hx hxU
      rcases mem_iUnion.mp hxU with ⟨k, hk⟩
      refine Fin.lastCases ?_ ?_ k hk
      · exact fun hlast ↦ disjoint_left.mp hdisj₂ hx hlast
      · intro j hj
        exact disjoint_left.mp hdisj₁
          ⟨lt_of_le_of_lt hc₁c' hx.1, lt_of_lt_of_le hx.2 hd'd₁⟩
          (mem_iUnion.mpr ⟨j, hj⟩)
  rcases hshrink M S N hS a b hab with ⟨c, d, hac, hcd, hdb, hdisj⟩
  set m : ℝ := (c + d) / 2 with hm
  have hm_cd : m ∈ Set.Ioo c d := ⟨by linarith, by linarith⟩
  have hm_ab : m ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  exact disjoint_left.mp hdisj hm_cd (hcov hm_ab)

/-! ### Stability of finite lacunarity under `slopeToAngle` -/

private lemma nat_le_two_pow (d : ℕ) : (d : ℝ) ≤ (2 : ℝ) ^ d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ']
    linarith

private lemma abs_arctan_sub_bounds {R : ℝ} {x y : ℝ}
    (hx : x ∈ Set.Icc (-R) R) (hy : y ∈ Set.Icc (-R) R) :
    (1 + R ^ 2)⁻¹ * |x - y| ≤ |Real.arctan x - Real.arctan y| ∧
      |Real.arctan x - Real.arctan y| ≤ |x - y| := by
  have aux : ∀ u v : ℝ, u ∈ Set.Icc (-R) R → v ∈ Set.Icc (-R) R → u ≤ v →
      (1 + R ^ 2)⁻¹ * (v - u) ≤ Real.arctan v - Real.arctan u ∧
        Real.arctan v - Real.arctan u ≤ v - u := by
    intro u v hu hv huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan
        (fun t ↦ 1 / (1 + t ^ 2)) hlt Real.continuous_arctan.continuousOn
        (fun t _ ↦ Real.hasDerivAt_arctan t)
      have hcR : c ^ 2 ≤ R ^ 2 := by
        have h1 : -R ≤ c := le_trans hu.1 hc.1.le
        have h2 : c ≤ R := le_trans hc.2.le hv.2
        nlinarith [abs_le.mpr ⟨h1, h2⟩, sq_abs c, sq_nonneg R]
      have hden_pos : 0 < 1 + c ^ 2 := by positivity
      have hlo : (1 + R ^ 2)⁻¹ ≤ (1 + c ^ 2)⁻¹ := inv_anti₀ hden_pos (by linarith)
      have hhi : (1 + c ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg c])
      have hsub : 0 < v - u := sub_pos.mpr hlt
      have heq : Real.arctan v - Real.arctan u = (1 + c ^ 2)⁻¹ * (v - u) := by
        rw [one_div] at hslope
        rw [hslope, div_mul_cancel₀ _ hsub.ne']
      rw [heq]
      exact ⟨mul_le_mul_of_nonneg_right hlo hsub.le, by nlinarith⟩
  rcases le_total x y with hxy | hyx
  · rcases aux x y hx hy hxy with ⟨h1, h2⟩
    have harc : Real.arctan x ≤ Real.arctan y := Real.arctan_mono hxy
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr harc)]
    exact ⟨h1, h2⟩
  · rcases aux y x hy hx hyx with ⟨h1, h2⟩
    have harc : Real.arctan y ≤ Real.arctan x := Real.arctan_mono hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonneg (sub_nonneg.mpr harc)]
    exact ⟨h1, h2⟩

private lemma isLacunaryOfOrder_of_finset_split {N K : ℕ} {T : Set ℝ} {F : Finset ℝ}
    (hcard : F.card ≤ K)
    (hsplit : ∀ J : Set ℝ, IsConnected J → Disjoint J (F : Set ℝ) →
      IsLacunaryOfOrder N (T ∩ J)) :
    IsLacunaryOfOrder (N + K) T := by
  classical
  induction K generalizing T F with
  | zero =>
    have hF : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have h := hsplit Set.univ isConnected_univ (by simp [hF])
    simpa using h
  | succ K ih =>
    by_cases hFe : F = ∅
    · exact isLacunaryOfOrder_mono_order (Nat.le_succ (N + K))
        (ih (F := ∅) (by simp) (by simpa [hFe] using hsplit))
    · rcases Finset.nonempty_iff_ne_empty.mpr hFe with ⟨c, hcF⟩
      let F' := F.erase c
      have hcard' : F'.card ≤ K := by
        have h1 : F'.card = F.card - 1 := Finset.card_erase_of_mem hcF
        have h2 : 0 < F.card := Finset.card_pos.mpr ⟨c, hcF⟩
        omega
      refine ⟨fun _ ↦ c, c, fun _ ↦ by simp, fun I hIc hId ↦ ?_⟩
      have hcI : c ∉ I := fun h ↦ disjoint_left.mp hId h (mem_insert c _)
      refine ih (F := F') hcard' fun J hJc hJd ↦ ?_
      rw [inter_assoc]
      by_cases hne : (I ∩ J).Nonempty
      · have hIJ_conn : IsConnected (I ∩ J) :=
          ⟨hne, isPreconnected_iff_ordConnected.mpr
            ((isPreconnected_iff_ordConnected.mp hIc.2).inter
              (isPreconnected_iff_ordConnected.mp hJc.2))⟩
        have hIJ_disj : Disjoint (I ∩ J) (F : Set ℝ) := by
          rw [disjoint_left]
          intro x ⟨hxI, hxJ⟩ hxF
          by_cases hxc : x = c
          · exact hcI (hxc ▸ hxI)
          · exact disjoint_left.mp hJd hxJ
              (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxc, hxF⟩))
        exact hsplit (I ∩ J) hIJ_conn hIJ_disj
      · rw [not_nonempty_iff_eq_empty.mp hne, inter_empty]
        exact isLacunaryOfOrder_empty N

private lemma isLacunaryOfOrder_image_add {n : ℕ} {S : Set ℝ} (hS : IsLacunaryOfOrder n S)
    (c : ℝ) : IsLacunaryOfOrder n ((· + c) '' S) := by
  induction n generalizing S with
  | zero => exact (isLacunaryOfOrder_zero_iff _).mpr (hS.image _)
  | succ n ih =>
    rcases hS with ⟨L, ℓ, hL, hI⟩
    refine ⟨fun k ↦ L k + c, ℓ + c, fun k ↦ ?_, fun I hIc hId ↦ ?_⟩
    · simpa [add_sub_add_right_eq_sub] using hL k
    · let J : Set ℝ := (· + c) ⁻¹' I
      have hJ_conn : IsConnected J := by
        have hhomeo : Homeomorph.addRight (-c) '' I = J := by ext x; simp [J]
        rw [← hhomeo]
        exact hIc.image _ (Homeomorph.addRight (-c)).continuous.continuousOn
      have hJ_disj : Disjoint J (insert ℓ (Set.range L)) := by
        rw [disjoint_left]
        rintro x hx (rfl | ⟨k, rfl⟩)
        · exact disjoint_left.mp hId hx (mem_insert _ _)
        · exact disjoint_left.mp hId hx (mem_insert_of_mem _ ⟨k, rfl⟩)
      have heq : (· + c) '' S ∩ I = (· + c) '' (S ∩ J) := by
        ext y
        constructor
        · rintro ⟨⟨x, hxS, rfl⟩, hyI⟩; exact ⟨x, ⟨hxS, hyI⟩, rfl⟩
        · rintro ⟨x, ⟨hxS, hxJ⟩, rfl⟩; exact ⟨⟨x, hxS, rfl⟩, hxJ⟩
      rw [heq]
      exact ih (hI J hJ_conn hJ_disj)

/-- Dyadic-shell isolation on a single side of `ℓ'`: an order-connected set `I'` in
`(ℓ' - π, ℓ' + π)` avoiding `ℓ'` and `{ℓ' ± π · 2⁻ᵐ}` lies in a single dyadic shell around `ℓ'`. -/
private lemma exists_dyadic_shell_of_ordConnected {I' : Set ℝ} {ℓ' : ℝ}
    (hI'_ne : I'.Nonempty) (hI'_ord : OrdConnected I')
    (hI'_sub : I' ⊆ Set.Ioo (ℓ' - Real.pi) (ℓ' + Real.pi))
    (hℓ'_not : ℓ' ∉ I')
    (hpos_not : ∀ m : ℕ, ℓ' + Real.pi * (1 / 2 : ℝ) ^ m ∉ I')
    (hneg_not : ∀ m : ℕ, ℓ' - Real.pi * (1 / 2 : ℝ) ^ m ∉ I') :
    ∃ j : ℕ, ∀ y ∈ I',
      Real.pi * (1 / 2 : ℝ) ^ (j + 1) < |y - ℓ'| ∧ |y - ℓ'| < Real.pi * (1 / 2 : ℝ) ^ j := by
  classical
  have hside : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      (∀ m : ℕ, ℓ' + s * (Real.pi * (1 / 2 : ℝ) ^ m) ∉ I') →
      ∀ x₀ ∈ I', 0 < s * (x₀ - ℓ') →
      ∃ j : ℕ, ∀ y ∈ I',
        Real.pi * (1 / 2 : ℝ) ^ (j + 1) < |y - ℓ'| ∧ |y - ℓ'| < Real.pi * (1 / 2 : ℝ) ^ j := by
    intro s hs havoid x₀ hx₀ hpos
    have hδ_lt : s * (x₀ - ℓ') < Real.pi := by
      have hB := hI'_sub hx₀
      rcases hs with rfl | rfl <;> linarith [hB.1, hB.2]
    have hex : ∃ m : ℕ, Real.pi * (1 / 2 : ℝ) ^ m ≤ s * (x₀ - ℓ') := by
      have htend : Tendsto (fun m : ℕ ↦ Real.pi * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
        have h0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa using h0.const_mul Real.pi
      rcases (tendsto_order.mp htend).2 _ hpos |>.exists with ⟨m, hm⟩
      exact ⟨m, hm.le⟩
    set m₀ : ℕ := Nat.find hex with hm₀_def
    have hm₀_spec : Real.pi * (1 / 2 : ℝ) ^ m₀ ≤ s * (x₀ - ℓ') := hm₀_def ▸ Nat.find_spec hex
    have hm₀_pos : 0 < m₀ := by
      by_contra h0
      have hm0 : m₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, pow_zero, mul_one] at hm₀_spec
      linarith
    set j : ℕ := m₀ - 1 with hj_def
    have hj_succ : j + 1 = m₀ := Nat.sub_add_cancel hm₀_pos
    have hspec : Real.pi * (1 / 2 : ℝ) ^ (j + 1) ≤ s * (x₀ - ℓ') := hj_succ ▸ hm₀_spec
    have hprev : s * (x₀ - ℓ') < Real.pi * (1 / 2 : ℝ) ^ j :=
      not_le.mp (Nat.find_min hex (by omega : j < Nat.find hex))
    have hstrict : Real.pi * (1 / 2 : ℝ) ^ (j + 1) < s * (x₀ - ℓ') := by
      refine lt_of_le_of_ne hspec ?_
      intro heq
      have hx₀_eq : x₀ = ℓ' + s * (Real.pi * (1 / 2 : ℝ) ^ (j + 1)) := by
        rcases hs with rfl | rfl <;> linarith
      exact havoid (j + 1) (hx₀_eq ▸ hx₀)
    refine ⟨j, fun y hy ↦ ?_⟩
    have hlow : Real.pi * (1 / 2 : ℝ) ^ (j + 1) < s * (y - ℓ') := by
      by_contra hle
      have hp : ℓ' + s * (Real.pi * (1 / 2 : ℝ) ^ (j + 1)) ∈ I' := by
        rcases hs with rfl | rfl
        · exact hI'_ord.out hy hx₀ ⟨by linarith, by linarith⟩
        · exact hI'_ord.out hx₀ hy ⟨by linarith, by linarith⟩
      exact havoid (j + 1) hp
    have hhigh : s * (y - ℓ') < Real.pi * (1 / 2 : ℝ) ^ j := by
      by_contra hge
      have hp : ℓ' + s * (Real.pi * (1 / 2 : ℝ) ^ j) ∈ I' := by
        rcases hs with rfl | rfl
        · exact hI'_ord.out hx₀ hy ⟨by linarith, by linarith⟩
        · exact hI'_ord.out hy hx₀ ⟨by linarith, by linarith⟩
      exact havoid j hp
    have hpos_y : 0 < s * (y - ℓ') := lt_trans (by positivity) hlow
    have habs : |y - ℓ'| = s * (y - ℓ') := by
      rcases hs with rfl | rfl
      · rw [one_mul, abs_of_pos (by linarith)]
      · rw [abs_sub_comm, abs_of_pos (by linarith)]; ring
    rw [habs]
    exact ⟨hlow, hhigh⟩
  rcases hI'_ne with ⟨x₀, hx₀⟩
  rcases lt_or_gt_of_ne (fun h : x₀ = ℓ' ↦ hℓ'_not (h ▸ hx₀)) with hlt | hgt
  · refine hside (-1) (Or.inr rfl) (fun m ↦ ?_) x₀ hx₀ (by linarith)
    simpa [sub_eq_add_neg] using hneg_not m
  · refine hside 1 (Or.inl rfl) (fun m ↦ ?_) x₀ hx₀ (by linarith)
    simpa using hpos_not m

private lemma isLacunaryOfOrder_image_arctan {R : ℝ} (hR : 0 ≤ R) :
    ∀ (n : ℕ) (S : Set ℝ), S ⊆ Set.Icc (-R) R → IsLacunaryOfOrder n S →
      IsLacunaryOfOrder ((Nat.ceil (2 * (1 + (R + 1) ^ 2)) + 3) * n) (Real.arctan '' S) := by
  classical
  set R₁ : ℝ := R + 1 with hR₁_def
  set M : ℕ := Nat.ceil (2 * (1 + R₁ ^ 2)) with hM_def
  set K : ℕ := M + 1 with hK_def
  have hR₁_pos : 0 < R₁ := by linarith
  have hM_ge : 2 * (1 + R₁ ^ 2) ≤ (M : ℝ) := Nat.le_ceil _
  intro n
  induction n with
  | zero =>
    intro S _ hS
    rw [mul_zero]
    exact (isLacunaryOfOrder_zero_iff _).mpr (hS.image Real.arctan)
  | succ n ih =>
    intro S hSR hS
    rcases hS with ⟨L, ℓ, hL, hI⟩
    set N : ℕ := (K + 2) * n
    have htarget : (Nat.ceil (2 * (1 + (R + 1) ^ 2)) + 3) * (n + 1) = N + K + 2 := by
      dsimp only [N, K, M, R₁]; ring
    rw [htarget]
    have hpre_step : ∀ (U : Set ℝ), OrdConnected U →
        Disjoint (Real.arctan ⁻¹' U ∩ Set.Icc (-R) R) (insert ℓ (Set.range L)) →
        IsLacunaryOfOrder N (Real.arctan '' S ∩ U) := by
      intro U hUo hUdisj
      let J' : Set ℝ := Real.arctan ⁻¹' U ∩ Set.Icc (-R) R
      have heq : Real.arctan '' S ∩ U = Real.arctan '' (S ∩ J') := by
        ext y
        constructor
        · rintro ⟨⟨x, hxS, rfl⟩, hyU⟩; exact ⟨x, ⟨hxS, hyU, hSR hxS⟩, rfl⟩
        · rintro ⟨x, ⟨hxS, hxU, _⟩, rfl⟩; exact ⟨⟨x, hxS, rfl⟩, hxU⟩
      rw [heq]
      by_cases hne : J'.Nonempty
      · have hJ'_ord : OrdConnected J' :=
          (hUo.preimage_mono Real.arctan_mono).inter ordConnected_Icc
        exact ih (S ∩ J') (inter_subset_left.trans hSR)
          (hI J' ⟨hne, isPreconnected_iff_ordConnected.mpr hJ'_ord⟩ hUdisj)
      · rw [not_nonempty_iff_eq_empty.mp hne, inter_empty, image_empty]
        exact isLacunaryOfOrder_empty N
    by_cases hℓ_big : R₁ < |ℓ|
    · -- Case 1: `|ℓ| > R + 1`, so at most `K` terms of `L` hit `[-R, R]`.
      let A : Set ℕ := {k | L k ∈ Set.Icc (-R) R}
      by_cases hA : A.Nonempty
      · let k₀ : ℕ := Nat.find hA
        have hk₀ : L k₀ ∈ Set.Icc (-R) R := Nat.find_spec hA
        have hA_sub : ∀ k ∈ A, k ∈ Finset.Icc k₀ (k₀ + M) := by
          intro k hk
          have hle : k₀ ≤ k := Nat.find_min' hA hk
          have hden_ge : |ℓ| - R ≤ |ℓ - L k| := by
            have := abs_sub_abs_le_abs_sub ℓ (L k)
            linarith [abs_le.mpr hk]
          have hnum_le : |ℓ - L k₀| ≤ |ℓ| + R :=
            (abs_sub ℓ (L k₀)).trans (by linarith [abs_le.mpr hk₀])
          have hdecay := hL.dist_add_le k₀ (k - k₀)
          rw [Nat.add_sub_of_le hle] at hdecay
          have hpow : (2 : ℝ) ^ (k - k₀) ≤ (|ℓ| + R) / (|ℓ| - R) := by
            have h1 : |ℓ| - R ≤ (1 / 2 : ℝ) ^ (k - k₀) * (|ℓ| + R) :=
              hden_ge.trans (hdecay.trans (mul_le_mul_of_nonneg_left hnum_le (by positivity)))
            rw [one_div, inv_pow] at h1
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - k₀) := by positivity
            have h3 := mul_le_mul_of_nonneg_left h1 h2pos.le
            rw [← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul] at h3
            exact (le_div_iff₀ (by linarith)).mpr h3
          have hfrac : (|ℓ| + R) / (|ℓ| - R) ≤ 1 + 2 * R := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          have hd_le : k - k₀ ≤ M := by
            have hcomp : 1 + 2 * R ≤ 2 * (1 + R₁ ^ 2) := by nlinarith
            exact_mod_cast (nat_le_two_pow (k - k₀)).trans
              (hpow.trans (hfrac.trans (hcomp.trans hM_ge)))
          exact Finset.mem_Icc.mpr ⟨hle, by omega⟩
        let F : Finset ℝ := (Finset.Icc k₀ (k₀ + M)).image (Real.arctan ∘ L)
        have hF_card : F.card ≤ K := by
          calc F.card ≤ (Finset.Icc k₀ (k₀ + M)).card := Finset.card_image_le
            _ = k₀ + M + 1 - k₀ := Nat.card_Icc k₀ (k₀ + M)
            _ = K := by omega
        refine isLacunaryOfOrder_mono_order (by omega : N + K ≤ N + K + 2)
          (isLacunaryOfOrder_of_finset_split hF_card fun J hJc hJd ↦ ?_)
        refine hpre_step J (isPreconnected_iff_ordConnected.mp hJc.2) ?_
        rw [disjoint_left]
        rintro x ⟨hxJ, hxR⟩ (rfl | ⟨k, rfl⟩)
        · have : |x| ≤ R := abs_le.mpr hxR; linarith
        · exact disjoint_left.mp hJd hxJ
            (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, hA_sub k hxR, rfl⟩))
      · refine isLacunaryOfOrder_mono_order (by omega : N ≤ N + K + 2) ?_
        have h0 := hpre_step Set.univ ordConnected_univ (by
          rw [disjoint_left]
          rintro x ⟨_, hxR⟩ (rfl | ⟨k, rfl⟩)
          · have : |x| ≤ R := abs_le.mpr hxR; linarith
          · exact hA ⟨k, hxR⟩)
        simpa using h0
    · -- Case 2: `|ℓ| ≤ R + 1`; peel off positive and negative dyadic shells around `arctan ℓ`.
      have hℓ_mem : ℓ ∈ Set.Icc (-R₁) R₁ := abs_le.mp (not_lt.mp hℓ_big)
      set ℓ' : ℝ := Real.arctan ℓ
      let Gpos : ℕ → ℝ := fun j ↦ ℓ' + Real.pi * (1 / 2 : ℝ) ^ j
      let Gneg : ℕ → ℝ := fun j ↦ ℓ' - Real.pi * (1 / 2 : ℝ) ^ j
      have hGpos : IsLacunarySeq Gpos ℓ' := fun j ↦ by
        have h1 : 0 ≤ Real.pi * (1 / 2 : ℝ) ^ (j + 1) := by positivity
        have h2 : 0 ≤ Real.pi * (1 / 2 : ℝ) ^ j := by positivity
        dsimp only [Gpos]
        rw [sub_add_cancel_left, sub_add_cancel_left, abs_neg, abs_neg,
          abs_of_nonneg h1, abs_of_nonneg h2, pow_succ']
        linarith
      have hGneg : IsLacunarySeq Gneg ℓ' := fun j ↦ by
        have h1 : 0 ≤ Real.pi * (1 / 2 : ℝ) ^ (j + 1) := by positivity
        have h2 : 0 ≤ Real.pi * (1 / 2 : ℝ) ^ j := by positivity
        dsimp only [Gneg]
        rw [sub_sub_cancel, sub_sub_cancel, abs_of_nonneg h1, abs_of_nonneg h2, pow_succ']
        linarith
      refine ⟨Gpos, ℓ', hGpos, fun I₁ hI₁c hI₁d ↦ ⟨Gneg, ℓ', hGneg, fun I₂ hI₂c hI₂d ↦ ?_⟩⟩
      rw [inter_assoc]
      let B : Set ℝ := Set.Ioo (ℓ' - Real.pi) (ℓ' + Real.pi)
      have hT_sub_B : Real.arctan '' S ⊆ B := by
        rintro _ ⟨x, _, rfl⟩
        exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two ℓ],
          by linarith [Real.arctan_lt_pi_div_two x, Real.neg_pi_div_two_lt_arctan ℓ]⟩
      let I' : Set ℝ := (I₁ ∩ I₂) ∩ B
      have hI'_eq : Real.arctan '' S ∩ (I₁ ∩ I₂) = Real.arctan '' S ∩ I' := by
        ext y
        constructor
        · rintro ⟨hyT, hyI⟩; exact ⟨hyT, hyI, hT_sub_B hyT⟩
        · rintro ⟨hyT, hyI, _⟩; exact ⟨hyT, hyI⟩
      rw [hI'_eq]
      by_cases hI'_ne : I'.Nonempty
      · have hI'_ord : OrdConnected I' :=
          ((isPreconnected_iff_ordConnected.mp hI₁c.2).inter
            (isPreconnected_iff_ordConnected.mp hI₂c.2)).inter ordConnected_Ioo
        have hℓ'_not_I' : ℓ' ∉ I' := fun h ↦ disjoint_left.mp hI₁d h.1.1 (mem_insert _ _)
        rcases exists_dyadic_shell_of_ordConnected hI'_ne hI'_ord inter_subset_right hℓ'_not_I'
            (fun m hm ↦ disjoint_left.mp hI₁d hm.1.1 (mem_insert_of_mem _ ⟨m, rfl⟩))
            (fun m hm ↦ disjoint_left.mp hI₂d hm.1.2 (mem_insert_of_mem _ ⟨m, rfl⟩))
          with ⟨j, hshell_j⟩
        let A : Set ℕ := {k | L k ∈ Set.Icc (-R) R ∧ Real.arctan (L k) ∈ I'}
        by_cases hA : A.Nonempty
        · let k₀ : ℕ := Nat.find hA
          have hk₀ : L k₀ ∈ Set.Icc (-R) R ∧ Real.arctan (L k₀) ∈ I' := Nat.find_spec hA
          have hA_sub : ∀ k ∈ A, k ∈ Finset.Icc k₀ (k₀ + M) := by
            intro k hk
            have hle : k₀ ≤ k := Nat.find_min' hA hk
            have hk₀_R₁ : L k₀ ∈ Set.Icc (-R₁) R₁ := ⟨by linarith [hk₀.1.1], by linarith [hk₀.1.2]⟩
            have hk_R₁ : L k ∈ Set.Icc (-R₁) R₁ := ⟨by linarith [hk.1.1], by linarith [hk.1.2]⟩
            have hbi₀ := (abs_arctan_sub_bounds hk₀_R₁ hℓ_mem).1
            have hbi := (abs_arctan_sub_bounds hk_R₁ hℓ_mem).2
            have hsh₀ := (hshell_j (Real.arctan (L k₀)) hk₀.2).2
            have hsh := (hshell_j (Real.arctan (L k)) hk.2).1
            have hdist₀ : |ℓ - L k₀| < (1 + R₁ ^ 2) * (Real.pi * (1 / 2 : ℝ) ^ j) := by
              have hpos : (0 : ℝ) < 1 + R₁ ^ 2 := by positivity
              have h1 := mul_le_mul_of_nonneg_left hbi₀ hpos.le
              rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h1
              rw [abs_sub_comm]
              exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hsh₀ hpos)
            have hdist : Real.pi * (1 / 2 : ℝ) ^ (j + 1) < |ℓ - L k| := by
              rw [abs_sub_comm]; exact lt_of_lt_of_le hsh hbi
            have hdecay := hL.dist_add_le k₀ (k - k₀)
            rw [Nat.add_sub_of_le hle] at hdecay
            have hstep : Real.pi * (1 / 2 : ℝ) ^ (j + 1) <
                (1 / 2 : ℝ) ^ (k - k₀) * ((1 + R₁ ^ 2) * (Real.pi * (1 / 2 : ℝ) ^ j)) := by
              have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k - k₀) := by positivity
              exact lt_of_lt_of_le hdist
                (hdecay.trans (mul_le_mul_of_nonneg_left hdist₀.le hpow_nonneg))
            have hpi_pow_pos : 0 < Real.pi * (1 / 2 : ℝ) ^ j := by positivity
            have hpow_lt : (2 : ℝ) ^ (k - k₀) < 2 * (1 + R₁ ^ 2) := by
              have hcancel : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (k - k₀) * (1 + R₁ ^ 2) := by
                have h1 : (1 / 2 : ℝ) * (Real.pi * (1 / 2 : ℝ) ^ j) <
                    ((1 / 2 : ℝ) ^ (k - k₀) * (1 + R₁ ^ 2)) * (Real.pi * (1 / 2 : ℝ) ^ j) := by
                  rw [pow_succ'] at hstep; linarith
                exact lt_of_mul_lt_mul_right h1 hpi_pow_pos.le
              rw [one_div, inv_pow] at hcancel
              have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - k₀) := by positivity
              have h2 := mul_lt_mul_of_pos_left hcancel h2pos
              rw [← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul] at h2
              linarith
            have hd_le : k - k₀ ≤ M := by
              exact_mod_cast (nat_le_two_pow (k - k₀)).trans (hpow_lt.le.trans hM_ge)
            exact Finset.mem_Icc.mpr ⟨hle, by omega⟩
          let F : Finset ℝ := (Finset.Icc k₀ (k₀ + M)).image (Real.arctan ∘ L)
          have hF_card : F.card ≤ K := by
            calc F.card ≤ (Finset.Icc k₀ (k₀ + M)).card := Finset.card_image_le
              _ = k₀ + M + 1 - k₀ := Nat.card_Icc k₀ (k₀ + M)
              _ = K := by omega
          refine isLacunaryOfOrder_of_finset_split hF_card fun J hJc hJd ↦ ?_
          rw [inter_assoc]
          refine hpre_step (I' ∩ J)
            (hI'_ord.inter (isPreconnected_iff_ordConnected.mp hJc.2)) ?_
          rw [disjoint_left]
          rintro x ⟨⟨hxI', hxJ⟩, hxR⟩ (rfl | ⟨k, rfl⟩)
          · exact hℓ'_not_I' hxI'
          · exact disjoint_left.mp hJd hxJ
              (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, hA_sub k ⟨hxR, hxI'⟩, rfl⟩))
        · refine isLacunaryOfOrder_mono_order (by omega : N ≤ N + K) ?_
          refine hpre_step I' hI'_ord ?_
          rw [disjoint_left]
          rintro x ⟨hxI', hxR⟩ (rfl | ⟨k, rfl⟩)
          · exact hℓ'_not_I' hxI'
          · exact hA ⟨k, hxR, hxI'⟩
      · rw [not_nonempty_iff_eq_empty.mp hI'_ne, inter_empty]
        exact isLacunaryOfOrder_empty (N + K)

private lemma isFinitelyLacunary_image_arctan {Ω : Set ℝ} (hΩ : IsFinitelyLacunary Ω) :
    IsFinitelyLacunary (Real.arctan '' Ω) := by
  classical
  rcases hΩ with ⟨M, S, N, hS, hcov⟩
  have hbd : ∀ k : Fin M, ∃ R : ℝ, 0 ≤ R ∧ S k ⊆ Set.Icc (-R) R := by
    intro k
    rcases (isLacunaryOfOrder_bounded (hS k)).subset_closedBall (0 : ℝ) with ⟨R, hR⟩
    refine ⟨max R 0, le_max_right R 0, fun x hx ↦ ?_⟩
    have hx' : |x| ≤ R := by simpa [Real.dist_eq] using hR hx
    exact abs_le.mp (hx'.trans (le_max_left R 0))
  choose R hR_nonneg hR_sub using hbd
  refine ⟨M, fun k ↦ Real.arctan '' S k,
    fun k ↦ (Nat.ceil (2 * (1 + (R k + 1) ^ 2)) + 3) * N k,
    fun k ↦ isLacunaryOfOrder_image_arctan (hR_nonneg k) (N k) (S k) (hR_sub k) (hS k), ?_⟩
  rintro _ ⟨x, hxΩ, rfl⟩
  rcases mem_iUnion.mp (hcov hxΩ) with ⟨k, hk⟩
  exact mem_iUnion.mpr ⟨k, x, hk, rfl⟩

private lemma isFinitelyLacunary_image_add {Ω : Set ℝ} (hΩ : IsFinitelyLacunary Ω) (c : ℝ) :
    IsFinitelyLacunary ((· + c) '' Ω) := by
  rcases hΩ with ⟨M, S, N, hS, hcov⟩
  refine ⟨M, fun k ↦ (· + c) '' S k, N, fun k ↦ isLacunaryOfOrder_image_add (hS k) c, ?_⟩
  rintro _ ⟨x, hxΩ, rfl⟩
  rcases mem_iUnion.mp (hcov hxΩ) with ⟨k, hk⟩
  exact mem_iUnion.mpr ⟨k, x, hk, rfl⟩

/-- The image of a finitely lacunary set of slopes under `slopeToAngle` is finitely lacunary. -/
theorem IsFinitelyLacunary.image_slopeToAngle {Ω : Set ℝ} (hΩ : IsFinitelyLacunary Ω) :
    IsFinitelyLacunary (slopeToAngle '' Ω) := by
  have hsub : slopeToAngle '' Ω ⊆
      Real.arctan '' (Ω ∩ Set.Ici 0) ∪ (· + Real.pi) '' (Real.arctan '' (Ω ∩ Set.Iio 0)) := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases h0 : 0 ≤ s
    · left
      rw [slopeToAngle_of_nonneg h0]
      exact ⟨s, ⟨hs, h0⟩, rfl⟩
    · right
      rw [slopeToAngle_of_neg (not_le.mp h0)]
      exact ⟨Real.arctan s, ⟨s, ⟨hs, not_le.mp h0⟩, rfl⟩, rfl⟩
  have hpos : IsFinitelyLacunary (Real.arctan '' (Ω ∩ Set.Ici 0)) :=
    isFinitelyLacunary_image_arctan (isFinitelyLacunary_mono inter_subset_left hΩ)
  have hneg : IsFinitelyLacunary ((· + Real.pi) '' (Real.arctan '' (Ω ∩ Set.Iio 0))) :=
    isFinitelyLacunary_image_add
      (isFinitelyLacunary_image_arctan (isFinitelyLacunary_mono inter_subset_left hΩ)) Real.pi
  exact isFinitelyLacunary_mono hsub (isFinitelyLacunary_union hpos hneg)

private lemma arctan_bounds_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 / 2 : ℝ) * t ≤ Real.arctan t ∧ Real.arctan t ≤ t := by
  rcases eq_or_lt_of_le ht0 with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan
      (fun u ↦ 1 / (1 + u ^ 2)) hlt Real.continuous_arctan.continuousOn
      (fun u _ ↦ Real.hasDerivAt_arctan u)
    have hc_sq : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
    have hden_pos : 0 < 1 + c ^ 2 := by positivity
    have hlo : (1 / 2 : ℝ) ≤ (1 + c ^ 2)⁻¹ := by
      rw [one_div]; exact inv_anti₀ hden_pos (by linarith)
    have hhi : (1 + c ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg c])
    have heq : Real.arctan t = (1 + c ^ 2)⁻¹ * t := by
      rw [Real.arctan_zero, sub_zero, sub_zero, one_div] at hslope
      rw [hslope, div_mul_cancel₀ _ hlt.ne']
    rw [heq]
    exact ⟨mul_le_mul_of_nonneg_right hlo ht0, mul_le_of_le_one_left ht0 hhi⟩

/-- Sharpness of restricting angle-based criteria to `Θ ⊆ [0, π)` rather than arbitrary unbounded
slope sets: the geometric slope set `Ω = {2 ^ k | k ∈ ℕ}` is not finitely lacunary, yet its
image `slopeToAngle '' Ω` under `slopeToAngle` is finitely lacunary. -/
theorem not_isFinitelyLacunary_two_pow_and_image_slopeToAngle :
    ¬ IsFinitelyLacunary (Set.range fun k : ℕ ↦ (2 : ℝ) ^ k) ∧
      IsFinitelyLacunary (slopeToAngle '' Set.range fun k : ℕ ↦ (2 : ℝ) ^ k) := by
  constructor
  · intro hΩ
    obtain ⟨R, hR⟩ := (isFinitelyLacunary_bounded hΩ).subset_closedBall (0 : ℝ)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt R (by norm_num : (1 : ℝ) < 2)
    have hmem : (2 : ℝ) ^ k ∈ Metric.closedBall (0 : ℝ) R := hR ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      at hmem
    linarith
  · let L₀ : ℕ → ℝ := fun m ↦ slopeToAngle ((2 : ℝ) ^ (2 * m))
    let L₁ : ℕ → ℝ := fun m ↦ slopeToAngle ((2 : ℝ) ^ (2 * m + 1))
    have harc_step : ∀ k : ℕ,
        |Real.pi / 2 - slopeToAngle ((2 : ℝ) ^ (k + 2))| ≤
          (1 / 2 : ℝ) * |Real.pi / 2 - slopeToAngle ((2 : ℝ) ^ k)| := by
      intro k
      rw [slopeToAngle_of_nonneg (by positivity), slopeToAngle_of_nonneg (by positivity),
        ← show ((1 / 2 : ℝ) ^ (k + 2))⁻¹ = (2 : ℝ) ^ (k + 2) by rw [one_div, inv_pow, inv_inv],
        ← show ((1 / 2 : ℝ) ^ k)⁻¹ = (2 : ℝ) ^ k by rw [one_div, inv_pow, inv_inv],
        Real.arctan_inv_of_pos (by positivity), Real.arctan_inv_of_pos (by positivity)]
      simp only [sub_sub_cancel]
      rw [abs_of_nonneg (Real.arctan_nonneg.mpr (by positivity)),
        abs_of_nonneg (Real.arctan_nonneg.mpr (by positivity))]
      have hb1 := (arctan_bounds_of_mem_Icc (t := (1 / 2 : ℝ) ^ (k + 2)) (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))).2
      have hb2 := (arctan_bounds_of_mem_Icc (t := (1 / 2 : ℝ) ^ k) (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))).1
      have hpow : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) := by
        rw [pow_succ, pow_succ]; ring
      linarith
    have hL₀ : IsLacunarySeq L₀ (Real.pi / 2) := fun m ↦ by
      simpa only [L₀, mul_add, mul_one] using harc_step (2 * m)
    have hL₁ : IsLacunarySeq L₁ (Real.pi / 2) := fun m ↦ by
      simpa only [L₁, show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega] using harc_step (2 * m + 1)
    have hU := isFinitelyLacunary_union
      (isFinitelyLacunary_of_isLacunaryOfOrder (isLacunaryOfOrder_one_of_isLacunarySeq hL₀))
      (isFinitelyLacunary_of_isLacunaryOfOrder (isLacunaryOfOrder_one_of_isLacunarySeq hL₁))
    refine isFinitelyLacunary_mono ?_ hU
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact Or.inl (mem_insert_of_mem _ ⟨m, rfl⟩)
    · exact Or.inr (mem_insert_of_mem _ ⟨m, rfl⟩)

/-! ### Unconditional $L^p$ boundedness for finite direction sets and $L^1$ sharpness -/

/-- Planar rotation into the orthonormal frame `(dirVec θ, perpVec θ)`. -/
private noncomputable def rotEquiv (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let toLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2
        ![inner ℝ x (PlanarRect.dirVec θ), inner ℝ x (PlanarRect.perpVec θ)]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [inner_add_left]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [inner_smul_left] }
  let invLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ y 0 • PlanarRect.dirVec θ + y 1 • PlanarRect.perpVec θ
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
  { toLinearEquiv := LinearEquiv.ofLinearMap toLin invLin
      (by ext y i; fin_cases i <;> simp [toLin, invLin, inner_add_left, inner_smul_left])
      (by
        ext x i
        have hcos := Real.cos_sq_add_sin_sq θ
        have h0 := PlanarRect.inner_dirVec_eq x θ
        have h1 := PlanarRect.inner_perpVec_eq x θ
        fin_cases i
        · change (invLin (toLin x)) 0 = x 0
          dsimp only [toLin, invLin, LinearMap.coe_mk, AddHom.coe_mk]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, PlanarRect.dirVec_apply_zero, PlanarRect.perpVec_apply_zero, h0, h1]
          linear_combination x 0 * hcos
        · change (invLin (toLin x)) 1 = x 1
          dsimp only [toLin, invLin, LinearMap.coe_mk, AddHom.coe_mk]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, PlanarRect.dirVec_apply_one, PlanarRect.perpVec_apply_one, h0, h1]
          linear_combination x 1 * hcos)
    norm_map' := fun x ↦ by
      change ‖toLin x‖ = ‖x‖
      have hsq : ‖toLin x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [toLin, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
        change (inner ℝ x (PlanarRect.dirVec θ)) ^ 2 +
            (inner ℝ x (PlanarRect.perpVec θ)) ^ 2 = x 0 ^ 2 + x 1 ^ 2
        rw [PlanarRect.inner_dirVec_eq, PlanarRect.inner_perpVec_eq]
        linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ
      nlinarith [norm_nonneg (toLin x), norm_nonneg x] }

private lemma rotEquiv_apply_zero (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotEquiv θ x 0 = inner ℝ x (PlanarRect.dirVec θ) := rfl

private lemma rotEquiv_apply_one (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotEquiv θ x 1 = inner ℝ x (PlanarRect.perpVec θ) := rfl

private lemma inner_dirVec_zero (y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ y (PlanarRect.dirVec 0) = y 0 := by
  rw [PlanarRect.inner_dirVec_eq, Real.cos_zero, Real.sin_zero]; ring

private lemma inner_perpVec_zero (y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ y (PlanarRect.perpVec 0) = y 1 := by
  rw [PlanarRect.inner_perpVec_eq, Real.cos_zero, Real.sin_zero]; ring

private lemma rotRect_toSet {R R₀ : PlanarRect} {θ : ℝ} (hang : R.angle = θ)
    (hang0 : R₀.angle = 0) (hc : R₀.center = rotEquiv θ R.center)
    (hL : R₀.halfLength = R.halfLength) (hW : R₀.halfWidth = R.halfWidth) :
    (rotEquiv θ).symm ⁻¹' R.toSet = R₀.toSet := by
  ext y
  simp only [mem_preimage, PlanarRect.mem_toSet_iff, hang, hang0, hc, hL, hW,
    inner_dirVec_zero, inner_perpVec_zero]
  have hsub : (rotEquiv θ).symm y - R.center = (rotEquiv θ).symm (y - rotEquiv θ R.center) := by
    rw [map_sub, LinearIsometryEquiv.symm_apply_apply]
  have hinv := LinearIsometryEquiv.apply_symm_apply (rotEquiv θ) (y - rotEquiv θ R.center)
  have h0 : inner ℝ ((rotEquiv θ).symm y - R.center) (PlanarRect.dirVec θ) =
      (y - rotEquiv θ R.center) 0 := by
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hinv
    rw [rotEquiv_apply_zero, ← hsub] at hcoord; exact hcoord
  have h1 : inner ℝ ((rotEquiv θ).symm y - R.center) (PlanarRect.perpVec θ) =
      (y - rotEquiv θ R.center) 1 := by
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hinv
    rw [rotEquiv_apply_one, ← hsub] at hcoord; exact hcoord
  rw [h0, h1]

private lemma directionalMaximalAngleOp_singleton_eq {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ < Real.pi)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalAngleOp {θ} f x =
      directionalMaximalAngleOp {0} (f ∘ (rotEquiv θ).symm) (rotEquiv θ x) := by
  have he : MeasurePreserving (rotEquiv θ).symm volume volume :=
    (rotEquiv θ).symm.measurePreserving
  have hmeas_int : ∀ (R R₀ : PlanarRect),
      (rotEquiv θ).symm ⁻¹' R.toSet = R₀.toSet →
      R.halfLength = R₀.halfLength → R.halfWidth = R₀.halfWidth →
      (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ =
        (volume R₀.toSet)⁻¹ * ∫⁻ z in R₀.toSet, ‖(f ∘ (rotEquiv θ).symm) z‖ₑ := by
    intro R R₀ hpre hL hW
    rw [PlanarRect.volume_toSet, PlanarRect.volume_toSet, hL, hW, ← hpre]
    congr 1
    exact (he.setLIntegral_comp_preimage_emb (rotEquiv θ).symm.toHomeomorph.measurableEmbedding
      (fun y ↦ ‖f y‖ₑ) R.toSet).symm
  refine le_antisymm ?_ ?_
  · rw [directionalMaximalAngleOp_le_iff]
    intro R hR hxR
    let R₀ : PlanarRect :=
      { center := rotEquiv θ R.center, angle := 0, halfLength := R.halfLength,
        halfWidth := R.halfWidth, angle_nonneg := le_rfl, angle_lt_pi := Real.pi_pos,
        halfWidth_pos := R.halfWidth_pos, halfWidth_le_halfLength := R.halfWidth_le_halfLength }
    have hpre := rotRect_toSet (mem_singleton_iff.mp hR) (R₀ := R₀) rfl rfl rfl rfl
    have hxR₀ : rotEquiv θ x ∈ R₀.toSet := by
      rwa [← hpre, mem_preimage, LinearIsometryEquiv.symm_apply_apply]
    rw [hmeas_int R R₀ hpre rfl rfl]
    exact avg_le_directionalMaximalAngleOp (R := R₀) (mem_singleton 0) hxR₀
  · rw [directionalMaximalAngleOp_le_iff]
    intro R₀ hR₀ hxR₀
    let R : PlanarRect :=
      { center := (rotEquiv θ).symm R₀.center, angle := θ, halfLength := R₀.halfLength,
        halfWidth := R₀.halfWidth, angle_nonneg := h0, angle_lt_pi := hpi,
        halfWidth_pos := R₀.halfWidth_pos, halfWidth_le_halfLength := R₀.halfWidth_le_halfLength }
    have hpre := rotRect_toSet (R := R) (R₀ := R₀) rfl (mem_singleton_iff.mp hR₀)
      (LinearIsometryEquiv.apply_symm_apply _ _).symm rfl rfl
    have hxR : x ∈ R.toSet := by
      have hmem : rotEquiv θ x ∈ (rotEquiv θ).symm ⁻¹' R.toSet := hpre ▸ hxR₀
      rwa [mem_preimage, LinearIsometryEquiv.symm_apply_apply] at hmem
    rw [← hmeas_int R R₀ hpre rfl rfl]
    exact avg_le_directionalMaximalAngleOp (R := R) (mem_singleton θ) hxR

private lemma directionalMaximalAngleLpNorm_singleton_eq {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ < Real.pi)
    (p : ℝ≥0∞) :
    directionalMaximalAngleLpNorm {θ} p = directionalMaximalAngleLpNorm {0} p := by
  have he := (rotEquiv θ).measurePreserving
  have he_symm := (rotEquiv θ).symm.measurePreserving
  have hnorm_symm : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      eLpNorm (f ∘ (rotEquiv θ).symm) p volume = eLpNorm f p volume := by
    intro f
    by_cases hf : AEStronglyMeasurable f volume
    · exact eLpNorm_comp_measurePreserving hf he_symm
    · have hnot : ¬ AEStronglyMeasurable (f ∘ (rotEquiv θ).symm) volume := fun hcomp ↦
        hf ((by ext x; simp : (f ∘ (rotEquiv θ).symm) ∘ rotEquiv θ = f) ▸
          hcomp.comp_measurePreserving he)
      rw [eLpNorm_of_not_aestronglyMeasurable hf, eLpNorm_of_not_aestronglyMeasurable hnot]
  have hnorm_op : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      eLpNorm (directionalMaximalAngleOp {θ} f) p volume =
        eLpNorm (directionalMaximalAngleOp {0} (f ∘ (rotEquiv θ).symm)) p volume := by
    intro f
    have hfun : directionalMaximalAngleOp {θ} f =
        directionalMaximalAngleOp {0} (f ∘ (rotEquiv θ).symm) ∘ rotEquiv θ :=
      funext (directionalMaximalAngleOp_singleton_eq h0 hpi f)
    rw [hfun]
    exact eLpNorm_comp_measurePreserving
      (measurable_directionalMaximalAngleOp {0} (f ∘ (rotEquiv θ).symm)).aestronglyMeasurable he
  rw [directionalMaximalAngleLpNorm_def, directionalMaximalAngleLpNorm_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_
    rw [hnorm_op f, ← hnorm_symm f]
    exact le_iSup_of_le (f ∘ (rotEquiv θ).symm)
      (le_iSup_of_le (hf.comp_measurePreserving he_symm)
        (le_iSup_of_le (by rwa [hnorm_symm f]) le_rfl))
  · refine iSup_le fun g ↦ iSup_le fun hg ↦ iSup_le fun hne ↦ ?_
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := g ∘ rotEquiv θ
    have hf_comp : f ∘ (rotEquiv θ).symm = g := by ext x; simp [f]
    have hf_norm : eLpNorm f p volume = eLpNorm g p volume :=
      eLpNorm_comp_measurePreserving hg.aestronglyMeasurable he
    have hle : eLpNorm (directionalMaximalAngleOp {θ} f) p volume / eLpNorm f p volume ≤
        ⨆ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (_ : MemLp f p volume) (_ : eLpNorm f p volume ≠ 0),
          eLpNorm (directionalMaximalAngleOp {θ} f) p volume / eLpNorm f p volume :=
      le_iSup_of_le f (le_iSup_of_le (hg.comp_measurePreserving he)
        (le_iSup_of_le (by rwa [hf_norm]) le_rfl))
    rw [hnorm_op f, hf_comp, hf_norm] at hle
    exact hle

/-- Coordinate measurable equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
private noncomputable def planeProdEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ where
  toFun x := (x 0, x 1)
  invFun q := WithLp.toLp 2 ![q.1, q.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv q := by ext <;> rfl
  measurable_toFun :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  measurable_invFun := by
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_).measurable
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · simpa using continuous_fst
    · simpa using continuous_snd

private lemma measurePreserving_planeProdEquiv :
    MeasurePreserving planeProdEquiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma measurable_prod_closedBallMaximalFunction_snd {H : ℝ × ℝ → ℝ≥0∞}
    (hH : Measurable H) :
    Measurable fun q : ℝ × ℝ ↦ closedBallMaximalFunction volume (fun t ↦ H (q.1, t)) q.2 := by
  have h_eq :
      (fun q : ℝ × ℝ ↦ closedBallMaximalFunction volume (fun t ↦ H (q.1, t)) q.2) =
        fun q : ℝ × ℝ ↦ ⨆ (r : ℚ) (_ : 0 < r),
          ⨍⁻ t in Metric.closedBall q.2 (r : ℝ), H (q.1, t) ∂volume := by
    ext q
    simpa only [eNorm_eq_self] using closedBallMaximalFunction_eq_iSup_rat_of_forall
      (fun t ↦ H (q.1, t)) fun _ _ ↦ measure_closedBall_lt_top.ne
  rw [h_eq]
  refine Measurable.iSup fun r ↦ Measurable.iSup fun _ ↦ ?_
  let D : Set ((ℝ × ℝ) × ℝ) := {p | dist p.1.2 p.2 ≤ (r : ℝ)}
  have hD : MeasurableSet D :=
    (isClosed_le ((continuous_snd.comp continuous_fst).dist continuous_snd)
      continuous_const).measurableSet
  have hF : Measurable (D.indicator fun p : (ℝ × ℝ) × ℝ ↦ H (p.1.1, p.2)) :=
    (hH.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator hD
  have hint_meas : Measurable fun q : ℝ × ℝ ↦
      ∫⁻ t in Metric.closedBall q.2 (r : ℝ), H (q.1, t) ∂volume := by
    have heq_int :
        (fun q : ℝ × ℝ ↦ ∫⁻ t in Metric.closedBall q.2 (r : ℝ), H (q.1, t) ∂volume) =
          fun q : ℝ × ℝ ↦
            ∫⁻ t, D.indicator (fun p : (ℝ × ℝ) × ℝ ↦ H (p.1.1, p.2)) (q, t) ∂volume := by
      ext q
      rw [← lintegral_indicator measurableSet_closedBall]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : dist q.2 t ≤ (r : ℝ)
      · have h2 : t ∈ Metric.closedBall q.2 (r : ℝ) := by rwa [Metric.mem_closedBall, dist_comm]
        rw [indicator_of_mem h2, indicator_of_mem (ht : (q, t) ∈ D)]
      · have h2 : t ∉ Metric.closedBall q.2 (r : ℝ) := by rwa [Metric.mem_closedBall, dist_comm]
        rw [indicator_of_notMem h2, indicator_of_notMem (ht : (q, t) ∉ D)]
    rw [heq_int]
    exact hF.lintegral_prod_right'
  have havg_eq : (fun q : ℝ × ℝ ↦ ⨍⁻ t in Metric.closedBall q.2 (r : ℝ), H (q.1, t) ∂volume) =
      fun q : ℝ × ℝ ↦
        (∫⁻ t in Metric.closedBall q.2 (r : ℝ), H (q.1, t) ∂volume) /
          ENNReal.ofReal (2 * (r : ℝ)) := by
    ext q; rw [setLAverage_eq, Real.volume_closedBall]
  rw [havg_eq]
  exact hint_meas.div_const _

private lemma measurable_prod_closedBallMaximalFunction_fst {H : ℝ × ℝ → ℝ≥0∞}
    (hH : Measurable H) :
    Measurable fun q : ℝ × ℝ ↦ closedBallMaximalFunction volume (fun s ↦ H (s, q.2)) q.1 := by
  have hswap := measurable_prod_closedBallMaximalFunction_snd (hH.comp measurable_swap)
  have h_eq : (fun q : ℝ × ℝ ↦ closedBallMaximalFunction volume (fun s ↦ H (s, q.2)) q.1) =
      (fun q : ℝ × ℝ ↦
        closedBallMaximalFunction volume (fun s ↦ (H ∘ Prod.swap) (q.1, s)) q.2) ∘ Prod.swap := by
    ext q
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk]
  rw [h_eq]
  exact hswap.comp measurable_swap

private noncomputable def coordNorm (g : EuclideanSpace ℝ (Fin 2) → ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  ‖g (planeProdEquiv.symm q)‖ₑ

private noncomputable def vertMaximal (g : EuclideanSpace ℝ (Fin 2) → ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  closedBallMaximalFunction volume (fun t ↦ coordNorm g (q.1, t)) q.2

private noncomputable def iterMaximal (g : EuclideanSpace ℝ (Fin 2) → ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  closedBallMaximalFunction volume (fun s ↦ vertMaximal g (s, q.2)) q.1

private lemma closedBall_subset_two_mul_of_mem {c x r : ℝ} (hx : x ∈ Metric.closedBall c r) :
    Metric.closedBall c r ⊆ Metric.closedBall x (2 * r) := by
  intro u hu
  rw [Metric.mem_closedBall] at hu hx ⊢
  calc dist u x ≤ dist u c + dist c x := dist_triangle u c x
    _ = dist u c + dist x c := by rw [dist_comm c x]
    _ ≤ r + r := add_le_add hu hx
    _ = 2 * r := by ring

private lemma directionalMaximalAngleOp_zero_le_iterated (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalAngleOp {0} g x ≤ 4 * iterMaximal g (planeProdEquiv x) := by
  rw [directionalMaximalAngleOp_le_iff]
  intro R hR hxR
  have hR0 : R.angle = 0 := mem_singleton_iff.mp hR
  set c₀ := R.center 0
  set c₁ := R.center 1
  set L := R.halfLength
  set W := R.halfWidth
  have hL_pos : 0 < L := R.halfLength_pos
  have hW_pos : 0 < W := R.halfWidth_pos
  have hpre : planeProdEquiv.symm ⁻¹' R.toSet =
      Metric.closedBall c₀ L ×ˢ Metric.closedBall c₁ W := by
    ext q
    simp only [mem_preimage, PlanarRect.mem_toSet_iff, hR0, inner_dirVec_zero, inner_perpVec_zero,
      mem_prod, Metric.mem_closedBall, Real.dist_eq]
    rfl
  rw [PlanarRect.mem_toSet_iff, hR0, inner_dirVec_zero, inner_perpVec_zero] at hxR
  have hsub_prod : Metric.closedBall c₀ L ×ˢ Metric.closedBall c₁ W ⊆
      Metric.closedBall (x 0) (2 * L) ×ˢ Metric.closedBall (x 1) (2 * W) :=
    prod_mono
      (closedBall_subset_two_mul_of_mem
        (by simpa [Metric.mem_closedBall, Real.dist_eq] using hxR.1))
      (closedBall_subset_two_mul_of_mem
        (by simpa [Metric.mem_closedBall, Real.dist_eq] using hxR.2))
  have hint_eq : ∫⁻ y in R.toSet, ‖g y‖ₑ =
      ∫⁻ q in Metric.closedBall c₀ L ×ˢ Metric.closedBall c₁ W, coordNorm g q ∂volume := by
    rw [← hpre]
    exact (measurePreserving_planeProdEquiv.symm.setLIntegral_comp_preimage_emb
      planeProdEquiv.symm.measurableEmbedding (fun y ↦ ‖g y‖ₑ) R.toSet).symm
  have hinner : ∀ s : ℝ,
      ∫⁻ t in Metric.closedBall (x 1) (2 * W), coordNorm g (s, t) ∂volume ≤
        volume (Metric.closedBall (x 1) (2 * W)) * vertMaximal g (s, x 1) := fun s ↦ by
    rw [vertMaximal]
    simpa only [eNorm_eq_self] using
      setLIntegral_closedBall_le_measure_mul_closedBallMaximalFunction
        (μ := volume) (f := fun t ↦ coordNorm g (s, t)) (x := x 1) (r := 2 * W)
        (by positivity) measure_closedBall_lt_top.ne
  have houter :
      ∫⁻ s in Metric.closedBall (x 0) (2 * L), vertMaximal g (s, x 1) ∂volume ≤
        volume (Metric.closedBall (x 0) (2 * L)) * iterMaximal g (planeProdEquiv x) := by
    have hx_eq : (x 0, x 1) = planeProdEquiv x := rfl
    rw [← hx_eq, iterMaximal]
    simpa only [eNorm_eq_self] using
      setLIntegral_closedBall_le_measure_mul_closedBallMaximalFunction
        (μ := volume) (f := fun s ↦ vertMaximal g (s, x 1)) (x := x 0) (r := 2 * L)
        (by positivity) measure_closedBall_lt_top.ne
  have hint_prod :
      ∫⁻ q in Metric.closedBall (x 0) (2 * L) ×ˢ Metric.closedBall (x 1) (2 * W),
          coordNorm g q ∂volume ≤
        volume (Metric.closedBall (x 0) (2 * L)) *
          volume (Metric.closedBall (x 1) (2 * W)) * iterMaximal g (planeProdEquiv x) := by
    calc ∫⁻ q in Metric.closedBall (x 0) (2 * L) ×ˢ Metric.closedBall (x 1) (2 * W),
            coordNorm g q ∂volume
        ≤ ∫⁻ s in Metric.closedBall (x 0) (2 * L),
            ∫⁻ t in Metric.closedBall (x 1) (2 * W), coordNorm g (s, t) ∂volume ∂volume := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact lintegral_prod_le (coordNorm g)
      _ ≤ ∫⁻ s in Metric.closedBall (x 0) (2 * L),
            volume (Metric.closedBall (x 1) (2 * W)) * vertMaximal g (s, x 1) ∂volume :=
          setLIntegral_mono_ae' measurableSet_closedBall (Eventually.of_forall fun s _ ↦ hinner s)
      _ = volume (Metric.closedBall (x 1) (2 * W)) *
            ∫⁻ s in Metric.closedBall (x 0) (2 * L), vertMaximal g (s, x 1) ∂volume :=
          lintegral_const_mul' _ _ measure_closedBall_lt_top.ne
      _ ≤ volume (Metric.closedBall (x 1) (2 * W)) *
            (volume (Metric.closedBall (x 0) (2 * L)) * iterMaximal g (planeProdEquiv x)) :=
          mul_le_mul_right houter _
      _ = volume (Metric.closedBall (x 0) (2 * L)) *
            volume (Metric.closedBall (x 1) (2 * W)) * iterMaximal g (planeProdEquiv x) := by ring
  have hvol_eq :
      volume (Metric.closedBall (x 0) (2 * L)) * volume (Metric.closedBall (x 1) (2 * W)) =
        4 * volume R.toSet := by
    rw [Real.volume_closedBall, Real.volume_closedBall, PlanarRect.volume_toSet,
      ← ENNReal.ofReal_mul (by positivity), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  calc (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖g y‖ₑ
      ≤ (volume R.toSet)⁻¹ *
          ∫⁻ q in Metric.closedBall (x 0) (2 * L) ×ˢ Metric.closedBall (x 1) (2 * W),
            coordNorm g q ∂volume := by
        rw [hint_eq]
        exact mul_le_mul_right (lintegral_mono_set hsub_prod) _
    _ ≤ (volume R.toSet)⁻¹ * (4 * volume R.toSet * iterMaximal g (planeProdEquiv x)) := by
        rw [← hvol_eq]
        exact mul_le_mul_right hint_prod _
    _ = ((volume R.toSet)⁻¹ * volume R.toSet) * (4 * iterMaximal g (planeProdEquiv x)) := by ring
    _ = 4 * iterMaximal g (planeProdEquiv x) := by
        rw [ENNReal.inv_mul_cancel R.volume_toSet_pos.ne' R.volume_toSet_ne_top, one_mul]

private lemma isDirectionalMaximalAngleBounded_singleton_zero {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p < ⊤) :
    IsDirectionalMaximalAngleBounded {0} p := by
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp1).ne'
  have hp_ne_top : p ≠ ⊤ := hp_top.ne
  set p₀ : ℝ := p.toReal
  have hp_pos : 0 < p₀ := ENNReal.toReal_pos hp0 hp_ne_top
  have hp1_real : 1 < p₀ := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_ne_top).mpr hp1
  obtain ⟨N, hN⟩ := Besicovitch.exists_lintegral_rpow_closedBallMaximalFunction_le
    (X := ℝ) (G := ℝ≥0∞)
  set K : ℝ≥0∞ := ENNReal.ofReal (2 ^ p₀ * p₀ / (p₀ - 1)) * N
  have hK_lt_top : K < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top N)
  set C : ℝ≥0∞ := 4 * (K ^ 2) ^ (1 / p₀)
  have hC_lt_top : C < ⊤ :=
    ENNReal.mul_lt_top (by norm_num)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.pow_lt_top hK_lt_top).ne)
  rw [isDirectionalMaximalAngleBounded_iff, directionalMaximalAngleLpNorm_def]
  refine lt_of_le_of_lt (iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun _ ↦ ?_) hC_lt_top
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := hf.aestronglyMeasurable.mk f
  have hf_ae : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hop_eq : directionalMaximalAngleOp {0} f = directionalMaximalAngleOp {0} f₀ := by
    ext x
    simp only [directionalMaximalAngleOp_def]
    refine iSup_congr fun R ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
    congr 1
    exact lintegral_congr_ae (ae_restrict_of_ae (hf_ae.mono fun _ hy ↦ congrArg (‖·‖ₑ) hy))
  have hG_meas : Measurable (coordNorm f₀) :=
    (hf₀_meas.comp planeProdEquiv.symm.measurable).eNorm
  have hMvert_meas : Measurable (vertMaximal f₀) :=
    measurable_prod_closedBallMaximalFunction_snd hG_meas
  have hM₂_meas : Measurable (iterMaximal f₀) :=
    measurable_prod_closedBallMaximalFunction_fst hMvert_meas
  have hmp := measurePreserving_planeProdEquiv
  have hstep1 : ∀ v : ℝ,
      ∫⁻ u : ℝ, iterMaximal f₀ (u, v) ^ p₀ ∂volume ≤
        K * ∫⁻ u : ℝ, vertMaximal f₀ (u, v) ^ p₀ ∂volume := fun v ↦ by
    have hs : AEMeasurable (fun s ↦ vertMaximal f₀ (s, v)) volume :=
      (hMvert_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable
    simpa only [iterMaximal, eNorm_eq_self] using
      hN (fun _ _ _ ↦ measure_closedBall_lt_top.ne) hs hp1_real
  have hstep2 : ∀ u : ℝ,
      ∫⁻ v : ℝ, vertMaximal f₀ (u, v) ^ p₀ ∂volume ≤
        K * ∫⁻ t : ℝ, coordNorm f₀ (u, t) ^ p₀ ∂volume := fun u ↦ by
    have ht : AEMeasurable (fun t ↦ coordNorm f₀ (u, t)) volume :=
      (hG_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
    simpa only [vertMaximal, eNorm_eq_self] using
      hN (fun _ _ _ ↦ measure_closedBall_lt_top.ne) ht hp1_real
  have hM₂_bound : ∫⁻ q : ℝ × ℝ, iterMaximal f₀ q ^ p₀ ∂volume ≤
      K ^ 2 * ∫⁻ q : ℝ × ℝ, coordNorm f₀ q ^ p₀ ∂volume := by
    calc ∫⁻ q : ℝ × ℝ, iterMaximal f₀ q ^ p₀ ∂volume
        = ∫⁻ v : ℝ, ∫⁻ u : ℝ, iterMaximal f₀ (u, v) ^ p₀ ∂volume ∂volume := by
          rw [Measure.volume_eq_prod]
          exact lintegral_prod_symm' _ (hM₂_meas.pow_const p₀)
      _ ≤ ∫⁻ v : ℝ, K * ∫⁻ u : ℝ, vertMaximal f₀ (u, v) ^ p₀ ∂volume ∂volume :=
          lintegral_mono hstep1
      _ = K * ∫⁻ q : ℝ × ℝ, vertMaximal f₀ q ^ p₀ ∂volume := by
          rw [lintegral_const_mul' _ _ hK_lt_top.ne, Measure.volume_eq_prod,
            lintegral_prod_symm' _ (hMvert_meas.pow_const p₀)]
      _ = K * ∫⁻ u : ℝ, ∫⁻ v : ℝ, vertMaximal f₀ (u, v) ^ p₀ ∂volume ∂volume := by
          rw [Measure.volume_eq_prod,
            lintegral_prod _ (hMvert_meas.pow_const p₀).aemeasurable]
      _ ≤ K * ∫⁻ u : ℝ, K * ∫⁻ t : ℝ, coordNorm f₀ (u, t) ^ p₀ ∂volume ∂volume :=
          mul_le_mul_right (lintegral_mono hstep2) _
      _ = K ^ 2 * ∫⁻ q : ℝ × ℝ, coordNorm f₀ q ^ p₀ ∂volume := by
          rw [lintegral_const_mul' _ _ hK_lt_top.ne, Measure.volume_eq_prod,
            ← lintegral_prod _ (hG_meas.pow_const p₀).aemeasurable]
          ring
  have hG_int : ∫⁻ q : ℝ × ℝ, coordNorm f₀ q ^ p₀ ∂volume = ∫⁻ y, ‖f₀ y‖ₑ ^ p₀ ∂volume := by
    simpa only [coordNorm, Function.comp_apply] using
      hmp.symm.lintegral_comp_emb planeProdEquiv.symm.measurableEmbedding (fun y ↦ ‖f₀ y‖ₑ ^ p₀)
  have hM₂_int : ∫⁻ x, iterMaximal f₀ (planeProdEquiv x) ^ p₀ ∂volume =
      ∫⁻ q : ℝ × ℝ, iterMaximal f₀ q ^ p₀ ∂volume :=
    hmp.lintegral_comp_emb planeProdEquiv.measurableEmbedding (fun q ↦ iterMaximal f₀ q ^ p₀)
  have hpow_le : ∫⁻ x, directionalMaximalAngleOp {0} f x ^ p₀ ∂volume ≤
      (4 ^ p₀ * K ^ 2) * ∫⁻ y, ‖f₀ y‖ₑ ^ p₀ ∂volume := by
    calc ∫⁻ x, directionalMaximalAngleOp {0} f x ^ p₀ ∂volume
        = ∫⁻ x, directionalMaximalAngleOp {0} f₀ x ^ p₀ ∂volume := by rw [hop_eq]
      _ ≤ ∫⁻ x, (4 * iterMaximal f₀ (planeProdEquiv x)) ^ p₀ ∂volume :=
          lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
            (directionalMaximalAngleOp_zero_le_iterated f₀ x) hp_pos.le
      _ = 4 ^ p₀ * ∫⁻ x, iterMaximal f₀ (planeProdEquiv x) ^ p₀ ∂volume := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
          exact lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp_pos.le (by norm_num)).ne
      _ ≤ (4 ^ p₀ * K ^ 2) * ∫⁻ y, ‖f₀ y‖ₑ ^ p₀ ∂volume := by
          rw [hM₂_int, ← hG_int, mul_assoc]
          exact mul_le_mul_right hM₂_bound _
  have heLp_le : eLpNorm (directionalMaximalAngleOp {0} f) p volume ≤ C * eLpNorm f p volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_ne_top
        (measurable_directionalMaximalAngleOp {0} f).aestronglyMeasurable,
      eLpNorm_congr_ae hf_ae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_ne_top hf₀_meas.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    calc (∫⁻ x, directionalMaximalAngleOp {0} f x ^ p₀ ∂volume) ^ (1 / p₀)
        ≤ ((4 ^ p₀ * K ^ 2) * ∫⁻ y, ‖f₀ y‖ₑ ^ p₀ ∂volume) ^ (1 / p₀) :=
          ENNReal.rpow_le_rpow hpow_le (by positivity)
      _ = C * (∫⁻ y, ‖f₀ y‖ₑ ^ p₀ ∂volume) ^ (1 / p₀) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  exact ENNReal.div_le_of_le_mul heLp_le

/-- Every singleton angle `{θ}` in `[0, π)` yields an `L^p`-bounded directional maximal operator
for `1 < p < ∞`. -/
theorem isDirectionalMaximalAngleBounded_singleton {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ < Real.pi)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p < ⊤) :
    IsDirectionalMaximalAngleBounded {θ} p := by
  rw [isDirectionalMaximalAngleBounded_iff, directionalMaximalAngleLpNorm_singleton_eq h0 hpi p]
  exact (isDirectionalMaximalAngleBounded_iff _ _).mp
    (isDirectionalMaximalAngleBounded_singleton_zero hp1 hp_top)

private lemma directionalMaximalAngleOp_union_le (Θ₁ Θ₂ : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalAngleOp (Θ₁ ∪ Θ₂) f x ≤
      directionalMaximalAngleOp Θ₁ f x + directionalMaximalAngleOp Θ₂ f x := by
  rw [directionalMaximalAngleOp_le_iff]
  rintro R (hR₁ | hR₂) hx
  · exact (avg_le_directionalMaximalAngleOp hR₁ hx).trans le_self_add
  · exact (avg_le_directionalMaximalAngleOp hR₂ hx).trans le_add_self

private lemma eLpNorm_directionalMaximalAngleOp_le {Θ : Set ℝ} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemLp f p volume) (hne : eLpNorm f p volume ≠ 0) :
    eLpNorm (directionalMaximalAngleOp Θ f) p volume ≤
      directionalMaximalAngleLpNorm Θ p * eLpNorm f p volume := by
  have hle : eLpNorm (directionalMaximalAngleOp Θ f) p volume / eLpNorm f p volume ≤
      directionalMaximalAngleLpNorm Θ p := by
    rw [directionalMaximalAngleLpNorm_def]
    exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hne le_rfl))
  exact (ENNReal.div_le_iff_le_mul (Or.inl hne) (Or.inl hf.eLpNorm_lt_top.ne)).mp hle

private lemma isDirectionalMaximalAngleBounded_union {Θ₁ Θ₂ : Set ℝ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (h₁ : IsDirectionalMaximalAngleBounded Θ₁ p)
    (h₂ : IsDirectionalMaximalAngleBounded Θ₂ p) :
    IsDirectionalMaximalAngleBounded (Θ₁ ∪ Θ₂) p := by
  rw [isDirectionalMaximalAngleBounded_iff] at h₁ h₂ ⊢
  rw [directionalMaximalAngleLpNorm_def]
  refine lt_of_le_of_lt (iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_)
    (ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩)
  have hmono : eLpNorm (directionalMaximalAngleOp (Θ₁ ∪ Θ₂) f) p volume ≤
      eLpNorm (directionalMaximalAngleOp Θ₁ f + directionalMaximalAngleOp Θ₂ f) p volume :=
    eLpNorm_mono_eNorm (measurable_directionalMaximalAngleOp (Θ₁ ∪ Θ₂) f).aestronglyMeasurable
      fun x ↦ by
        simpa only [Pi.add_apply, eNorm_eq_self] using
          directionalMaximalAngleOp_union_le Θ₁ Θ₂ f x
  have hmul : eLpNorm (directionalMaximalAngleOp (Θ₁ ∪ Θ₂) f) p volume ≤
      (directionalMaximalAngleLpNorm Θ₁ p + directionalMaximalAngleLpNorm Θ₂ p) *
        eLpNorm f p volume := by
    calc eLpNorm (directionalMaximalAngleOp (Θ₁ ∪ Θ₂) f) p volume
        ≤ eLpNorm (directionalMaximalAngleOp Θ₁ f) p volume +
            eLpNorm (directionalMaximalAngleOp Θ₂ f) p volume :=
          hmono.trans (eLpNorm_add_le hp1)
      _ ≤ directionalMaximalAngleLpNorm Θ₁ p * eLpNorm f p volume +
            directionalMaximalAngleLpNorm Θ₂ p * eLpNorm f p volume :=
          add_le_add (eLpNorm_directionalMaximalAngleOp_le hf hne)
            (eLpNorm_directionalMaximalAngleOp_le hf hne)
      _ = (directionalMaximalAngleLpNorm Θ₁ p + directionalMaximalAngleLpNorm Θ₂ p) *
            eLpNorm f p volume := (add_mul _ _ _).symm
  exact ENNReal.div_le_of_le_mul hmul

/-- Every finite set of angles `Θ ⊆ [0, π)` yields an `L^p`-bounded directional maximal operator
for `1 < p < ∞`. -/
theorem isDirectionalMaximalAngleBounded_of_finite {Θ : Set ℝ}
    (hΘ : Θ ⊆ Set.Ico 0 Real.pi) (hfin : Θ.Finite) {p : ℝ≥0∞} (hp1 : 1 < p)
    (hp_top : p < ⊤) :
    IsDirectionalMaximalAngleBounded Θ p := by
  revert hΘ
  refine Set.Finite.induction_on Θ hfin (fun _ ↦ isDirectionalMaximalAngleBounded_empty p)
    fun {θ s} _ _ ih hs ↦ ?_
  have hθ := hs (mem_insert θ s)
  rw [insert_eq]
  exact isDirectionalMaximalAngleBounded_union hp1.le
    (isDirectionalMaximalAngleBounded_singleton hθ.1 hθ.2 hp1 hp_top)
    (ih ((subset_insert θ s).trans hs))

/-- No finite set of angles `Θ ⊆ [0, π)` admits Kakeya blows. -/
theorem not_hasKakeyaBlowAngle_of_finite {Θ : Set ℝ} (hΘ : Θ ⊆ Set.Ico 0 Real.pi)
    (hfin : Θ.Finite) : ¬ HasKakeyaBlowAngle Θ := fun hK ↦
  hK.not_isDirectionalMaximalAngleBounded (p := 2) (by norm_num) (by norm_num)
    (isDirectionalMaximalAngleBounded_of_finite hΘ hfin (by norm_num) (by norm_num))

/-- Every finite set of slopes `Ω` yields an `L^p`-bounded directional maximal operator for every
`1 < p < ∞`. -/
theorem isDirectionalMaximalBounded_of_finite_slopes {Ω : Set ℝ} (hΩ : Ω.Finite)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p < ⊤) :
    IsDirectionalMaximalBounded Ω p := by
  rw [isDirectionalMaximalBounded_iff_angleBounded]
  exact isDirectionalMaximalAngleBounded_of_finite
    (by rintro _ ⟨s, _, rfl⟩; exact ⟨slopeToAngle_nonneg s, slopeToAngle_lt_pi s⟩)
    (hΩ.image slopeToAngle) hp1 hp_top

private lemma not_isDirectionalMaximalAngleBounded_singleton_zero_one :
    ¬ IsDirectionalMaximalAngleBounded {0} 1 := by
  intro hB
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    planeProdEquiv ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hS_meas : MeasurableSet S :=
    planeProdEquiv.measurable (measurableSet_Icc.prod measurableSet_Icc)
  have hmp := measurePreserving_planeProdEquiv
  have hS_vol : volume S = 1 := by
    rw [hmp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
    change (volume.prod volume) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1
    rw [Measure.prod_prod, Real.volume_Icc]
    simp
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := S.indicator 1
  have hnorm_f : eLpNorm f 1 volume = 1 := by
    simpa [f, Pi.one_def, hS_vol] using
      eLpNorm_indicator_const (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
        (s := S) (c := (1 : ℝ)) hS_meas.nullMeasurableSet one_ne_zero ENNReal.one_ne_top
  have hf_mem : MemLp f 1 volume := by rw [MemLp, hnorm_f]; exact ENNReal.one_lt_top
  have hop_lt_top : eLpNorm (directionalMaximalAngleOp {0} f) 1 volume < ⊤ := by
    have hle := eLpNorm_directionalMaximalAngleOp_le (Θ := {0}) hf_mem
      (by rw [hnorm_f]; exact one_ne_zero)
    rw [hnorm_f, mul_one] at hle
    exact lt_of_le_of_lt hle ((isDirectionalMaximalAngleBounded_iff _ _).mp hB)
  have hint_lt_top : ∫⁻ x, directionalMaximalAngleOp {0} f x ∂volume < ⊤ := by
    rw [eLpNorm_one_eq_lintegral_eNorm
      (measurable_directionalMaximalAngleOp {0} f).aestronglyMeasurable] at hop_lt_top
    simpa only [eNorm_eq_self] using hop_lt_top
  let T : Set (EuclideanSpace ℝ (Fin 2)) :=
    planeProdEquiv ⁻¹' (Set.Ioi (1 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1)
  have hT_meas : MeasurableSet T :=
    planeProdEquiv.measurable (measurableSet_Ioi.prod measurableSet_Icc)
  have hbound : ∀ x ∈ T, ENNReal.ofReal ((x 0)⁻¹) ≤ directionalMaximalAngleOp {0} f x := by
    intro x hx
    change 1 < x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 at hx
    have hx0_gt : 1 < x 0 := hx.1
    let R : PlanarRect :=
      { center := WithLp.toLp 2 ![x 0 / 2, 1 / 2], angle := 0, halfLength := x 0 / 2,
        halfWidth := 1 / 2, angle_nonneg := le_rfl, angle_lt_pi := Real.pi_pos,
        halfWidth_pos := by norm_num, halfWidth_le_halfLength := by linarith }
    have hxR : x ∈ R.toSet := by
      rw [PlanarRect.mem_toSet_iff]
      simp only [R, inner_dirVec_zero, inner_perpVec_zero, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
        abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
    have hSR : S ⊆ R.toSet := fun y hy ↦ by
      change (0 ≤ y 0 ∧ y 0 ≤ 1) ∧ 0 ≤ y 1 ∧ y 1 ≤ 1 at hy
      rw [PlanarRect.mem_toSet_iff]
      simp only [R, inner_dirVec_zero, inner_perpVec_zero, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨abs_le.mpr ⟨by linarith [hy.1.1], by linarith [hy.1.2, hx0_gt]⟩,
        abs_le.mpr ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩
    have hR_vol : volume R.toSet = ENNReal.ofReal (x 0) := by
      rw [PlanarRect.volume_toSet]; congr 1; dsimp [R]; ring
    have hint_ge : (1 : ℝ≥0∞) ≤ ∫⁻ y in R.toSet, ‖f y‖ₑ := by
      calc (1 : ℝ≥0∞) = ∫⁻ _ in S, (1 : ℝ≥0∞) := by simp [hS_vol]
        _ = ∫⁻ y in S, ‖f y‖ₑ := setLIntegral_congr_fun hS_meas fun y hy ↦ by simp [f, hy]
        _ ≤ ∫⁻ y in R.toSet, ‖f y‖ₑ := lintegral_mono_set hSR
    have havg_ge : ENNReal.ofReal ((x 0)⁻¹) ≤
        (volume R.toSet)⁻¹ * ∫⁻ y in R.toSet, ‖f y‖ₑ := by
      rw [ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hx0_gt), ← hR_vol]
      simpa using mul_le_mul_right hint_ge (volume R.toSet)⁻¹
    exact havg_ge.trans (avg_le_directionalMaximalAngleOp (R := R) (mem_singleton 0) hxR)
  have htail : ∫⁻ u in Set.Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-1 : ℝ)) ∂volume = ⊤ := by
    by_contra hne
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] fun u : ℝ ↦ u ^ (-1 : ℝ) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun _ hu ↦
        Real.rpow_nonneg (zero_lt_one.trans hu).le _
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) le_rfl
      ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnn).mp hne)
  have hT_int : ∫⁻ x in T, ENNReal.ofReal ((x 0)⁻¹) ∂volume = ⊤ := by
    have heq_pre :
        ∫⁻ x in T, ENNReal.ofReal ((x 0)⁻¹) ∂volume =
          ∫⁻ q in Set.Ioi (1 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1, ENNReal.ofReal (q.1⁻¹) ∂volume := by
      have h0 : ∀ q : ℝ × ℝ, (planeProdEquiv.symm q) 0 = q.1 := fun _ ↦ rfl
      have hpre : planeProdEquiv.symm ⁻¹' T = Set.Ioi (1 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1 := by
        ext q; simp [T]
      have hcomp := hmp.symm.setLIntegral_comp_preimage_emb planeProdEquiv.symm.measurableEmbedding
        (fun x ↦ ENNReal.ofReal ((x 0)⁻¹)) T
      simpa [hpre, h0] using hcomp.symm
    have hprod_eq :
        ∫⁻ q in Set.Ioi (1 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1, ENNReal.ofReal (q.1⁻¹) ∂volume =
          ∫⁻ u in Set.Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-1 : ℝ)) ∂volume := by
      have hmeas_q : AEMeasurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1⁻¹))
          ((volume.prod volume).restrict (Set.Ioi (1 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1)) :=
        (measurable_fst.inv.ennreal_ofReal).aemeasurable
      rw [Measure.volume_eq_prod, setLIntegral_prod _ hmeas_q]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      simp [Real.volume_Icc, Real.rpow_neg_one]
    rw [heq_pre, hprod_eq, htail]
  have htop_le : ⊤ ≤ ∫⁻ x, directionalMaximalAngleOp {0} f x ∂volume :=
    hT_int ▸ (setLIntegral_mono_ae' hT_meas (Eventually.of_forall hbound)).trans
      (setLIntegral_le_lintegral _ _)
  exact not_lt_of_ge htop_le hint_lt_top

/-- Sharpness of `1 < p`: even for a singleton angle set `{θ}` with `θ ∈ [0, π)`, the
directional maximal operator fails to be bounded on `L^1(ℝ²)`. -/
theorem not_isDirectionalMaximalAngleBounded_singleton_one (θ : ℝ) (h0 : 0 ≤ θ)
    (hpi : θ < Real.pi) : ¬ IsDirectionalMaximalAngleBounded {θ} 1 := by
  rw [isDirectionalMaximalAngleBounded_iff, directionalMaximalAngleLpNorm_singleton_eq h0 hpi 1]
  exact (isDirectionalMaximalAngleBounded_iff _ _).not.mp
    not_isDirectionalMaximalAngleBounded_singleton_zero_one

end MeasureTheory
