/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldBMY
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Bicolored and $r$-Equichromatic Planar Affine Incidence Theory

Combinatorial incidence theory for finite bicolored planar affine point configurations
$G, R \subseteq K \times K$ over an arbitrary field $K$, built directly on canonical
`AffineSubspace K (K × K)` lines and `Projectivization.affinePointCount`,
`Projectivization.determinedAffineLines`, and `Projectivization.affineLineMultiplicityCount` from
`PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldBMY`, together with `Collinear` from
`Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional`.

## Main declarations

* **Affine line and collinearity bridges**: `Projectivization.affinePointCount_le_card`,
  `Projectivization.affinePointCount_union_of_disjoint`,
  `Projectivization.mem_determinedAffineLines_iff`,
  `Projectivization.collinear_iff_exists_affineLine`,
  `Projectivization.forall_collinear_card_le_iff_forall_affinePointCount_le`,
  `Projectivization.forall_card_eq_not_collinear_iff_forall_affinePointCount_lt`,
  `Projectivization.affineLineMultiplicityCount_eq_zero_of_card_lt`,
  `Projectivization.affineLineMultiplicityCount_eq_zero_of_forall_affinePointCount_le`,
  `Projectivization.card_determinedAffineLines_eq_sum_affineLineMultiplicityCount`,
  `Projectivization.sum_choose_two_mul_affineLineMultiplicityCount`.
* **Bicolored, monochromatic, and $r$-equichromatic affine lines**:
  `Projectivization.IsBichromaticAffineLine`, `Projectivization.IsMonochromaticAffineLine`,
  `Projectivization.IsEquichromaticAffineLine`,
  `Projectivization.IsEquichromaticAffineLine.isBichromaticAffineLine_of_one`,
  `Projectivization.bicoloredAffineLineCount`, `Projectivization.bicoloredIndexFinset`,
  `Projectivization.equichromaticAffineLines`, `Projectivization.equichromaticAffineLinesAtMost`,
  `Projectivization.equichromaticPairs`,
  `Projectivization.affineLineMultiplicityCount_union_eq_sum_antidiagonal`,
  `Projectivization.sum_affineLineMultiplicityCount_union_eq_sum_bicoloredAffineLineCount`,
  `Projectivization.card_determinedAffineLines_union_eq_sum_bicoloredAffineLineCount`,
  `Projectivization.card_equichromaticAffineLines_eq_sum`,
  `Projectivization.card_equichromaticAffineLinesAtMost_eq_sum_equichromaticPairs`,
  `Projectivization.card_equichromaticAffineLinesAtMost_one_four`,
  `Projectivization.card_equichromaticAffineLinesAtMost_one_five`,
  `Projectivization.card_equichromaticAffineLinesAtMost_one_six`,
  `Projectivization.card_equichromaticAffineLinesAtMost_two_four`,
  `Projectivization.sum_le_mul_card_equichromaticAffineLines`,
  `Projectivization.sum_le_mul_card_equichromaticAffineLinesAtMost`.
* **Pair-counting and quadratic discrepancy identities**:
  `Projectivization.sum_mul_bicoloredAffineLineCount`,
  `Projectivization.sum_choose_two_bicoloredAffineLineCount`,
  `Projectivization.sum_mul_bicoloredAffineLineCount_param`,
  `Projectivization.sum_mul_bicoloredAffineLineCount_param_mul`,
  `Projectivization.sum_choose_two_bicoloredAffineLineCount_param_int`,
  `Projectivization.sum_choose_two_bicoloredAffineLineCount_param`,
  `Projectivization.sum_choose_two_sub_mul_bicoloredAffineLineCount_param`,
  `Projectivization.sum_add_bicoloredAffineLineCount_param`.
* **General Purdy–Smith algebraic elimination bounds**:
  `Projectivization.div_four_le_card_equichromaticAffineLines_one_of_melchior`,
  `Projectivization.div_four_le_card_equichromaticAffineLinesAtMost_one_four_of_melchior`,
  `Projectivization.div_twelve_le_card_equichromaticAffineLinesAtMost_one_six_of_melchior`,
  `Projectivization.div_four_le_card_equichromaticAffineLinesAtMost_one_five_of_hirzebruch1986`.
* **Unit-square witnesses over arbitrary fields**:
  `Projectivization.squareGreen`, `Projectivization.squareRed`, `Projectivization.squareUnion`,
  `Projectivization.disjoint_squareGreen_squareRed`, `Projectivization.not_collinear_squareUnion`,
  `Projectivization.affinePointCount_squareUnion_le_two`,
  `Projectivization.affineLineMultiplicityCount_squareUnion_two`,
  `Projectivization.exists_isBichromaticAffineLine_square`,
  `Projectivization.exists_isMonochromaticAffineLine_square`.
-/

public section

namespace Projectivization

/-! ### Part 1: Affine line and collinearity bridges -/

section AffineBridges

variable {K : Type*} [Field K]

private lemma finrank_direction_affineSpan_pair_eq_one {p q : K × K} (hpq : p ≠ q) :
    Module.finrank K (affineSpan K ({p, q} : Set (K × K))).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hpq)]

private lemma affineSpan_pair_eq_of_finrank_one {p q : K × K} {ℓ : AffineSubspace K (K × K)}
    (hpq : p ≠ q) (hℓ : Module.finrank K ℓ.direction = 1) (hp : p ∈ ℓ) (hq : q ∈ ℓ) :
    affineSpan K ({p, q} : Set (K × K)) = ℓ :=
  AffineSubspace.ext_of_direction_eq
    (Submodule.eq_of_le_of_finrank_eq
      (AffineSubspace.direction_le (affineSpan_le.mpr (Set.pair_subset hp hq)))
      ((finrank_direction_affineSpan_pair_eq_one hpq).trans hℓ.symm))
    ⟨p, left_mem_affineSpan_pair K p q, hp⟩

/-- The number of points of `S` on an affine subspace `ℓ` never exceeds `S.card`. -/
theorem affinePointCount_le_card (S : Finset (K × K)) (ℓ : AffineSubspace K (K × K)) :
    affinePointCount S ℓ ≤ S.card := by classical
  rw [affinePointCount_def]; exact Finset.card_filter_le _ _

/-- Point counts on an affine subspace are monotone under subset inclusion. -/
theorem affinePointCount_mono {S₁ S₂ : Finset (K × K)} (h : S₁ ⊆ S₂)
    (ℓ : AffineSubspace K (K × K)) :
    affinePointCount S₁ ℓ ≤ affinePointCount S₂ ℓ := by classical
  rw [affinePointCount_def, affinePointCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

@[simp, grind =]
theorem affinePointCount_empty (ℓ : AffineSubspace K (K × K)) :
    affinePointCount (∅ : Finset (K × K)) ℓ = 0 := by classical
  rw [affinePointCount_def]; simp

theorem affinePointCount_eq_zero_iff (S : Finset (K × K)) (ℓ : AffineSubspace K (K × K)) :
    affinePointCount S ℓ = 0 ↔ ∀ p ∈ S, p ∉ ℓ := by classical
  rw [affinePointCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem one_le_affinePointCount_iff (S : Finset (K × K)) (ℓ : AffineSubspace K (K × K)) :
    1 ≤ affinePointCount S ℓ ↔ ∃ p ∈ S, p ∈ ℓ := by classical
  rw [affinePointCount_def, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  simp only [Finset.Nonempty, Finset.mem_filter]

theorem two_le_affinePointCount_iff (S : Finset (K × K)) (ℓ : AffineSubspace K (K × K)) :
    2 ≤ affinePointCount S ℓ ↔
      ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ p ∈ ℓ ∧ q ∈ ℓ := by classical
  rw [affinePointCount_def, Nat.succ_le_iff, Finset.one_lt_card_iff]; constructor
  · rintro ⟨p, q, hp, hq, hne⟩; simp only [Finset.mem_filter] at hp hq
    exact ⟨p, hp.1, q, hq.1, hne, hp.2, hq.2⟩
  · rintro ⟨p, hp, q, hq, hne, hpℓ, hqℓ⟩
    exact ⟨p, q, Finset.mem_filter.mpr ⟨hp, hpℓ⟩,
      Finset.mem_filter.mpr ⟨hq, hqℓ⟩, hne⟩

/-- Additivity of `affinePointCount` over disjoint finite point sets. -/
theorem affinePointCount_union_of_disjoint [DecidableEq (K × K)] {G R : Finset (K × K)}
    (hdisj : Disjoint G R) (ℓ : AffineSubspace K (K × K)) :
    affinePointCount (G ∪ R) ℓ = affinePointCount G ℓ + affinePointCount R ℓ := by classical
  rw [affinePointCount_def, affinePointCount_def, affinePointCount_def, Finset.filter_union]
  exact Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ G)
    (Finset.filter_subset _ R))

/-- An affine subspace lies in `determinedAffineLines S` iff it is an affine line containing at
least two points of `S`. -/
@[simp, grind =]
theorem mem_determinedAffineLines_iff (S : Finset (K × K)) (ℓ : AffineSubspace K (K × K)) :
    ℓ ∈ determinedAffineLines S ↔
      Module.finrank K ℓ.direction = 1 ∧ 2 ≤ affinePointCount S ℓ := by classical
  rw [determinedAffineLines_def, Finset.mem_image, two_le_affinePointCount_iff]; constructor
  · rintro ⟨⟨p, q⟩, hpq, rfl⟩; rcases Finset.mem_offDiag.mp hpq with ⟨hp, hq, hne⟩
    exact ⟨finrank_direction_affineSpan_pair_eq_one hne,
      p, hp, q, hq, hne, left_mem_affineSpan_pair K p q, right_mem_affineSpan_pair K p q⟩
  · rintro ⟨hℓ, p, hp, q, hq, hne, hpℓ, hqℓ⟩
    exact ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hne⟩,
      affineSpan_pair_eq_of_finrank_one hne hℓ hpℓ hqℓ⟩

/-- A subset of `K × K` is collinear iff it lies in an affine line of direction rank `1`. -/
theorem collinear_iff_exists_affineLine (T : Set (K × K)) :
    Collinear K T ↔
      ∃ ℓ : AffineSubspace K (K × K),
        Module.finrank K ℓ.direction = 1 ∧ T ⊆ (ℓ : Set (K × K)) := by
  constructor
  · intro hT; rcases (collinear_iff_exists_forall_eq_smul_vadd T).mp hT with ⟨p₀, v, hv⟩
    by_cases hv0 : v = 0
    · refine ⟨AffineSubspace.mk' p₀ (K ∙ ((1, 0) : K × K)),
        by rw [AffineSubspace.direction_mk', finrank_span_singleton (by simp)], fun p hp ↦ ?_⟩
      rcases hv p hp with ⟨r, rfl⟩; rw [hv0, smul_zero, zero_vadd]
      exact AffineSubspace.self_mem_mk' p₀ _
    · refine ⟨AffineSubspace.mk' p₀ (K ∙ v),
        by rw [AffineSubspace.direction_mk', finrank_span_singleton hv0], fun p hp ↦ ?_⟩
      rcases hv p hp with ⟨r, rfl⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vadd_vsub]
      exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
  · rintro ⟨ℓ, hℓ, hsub⟩; rw [collinear_iff_finrank_le_one]
    have hdir : vectorSpan K T ≤ ℓ.direction := by
      rw [← direction_affineSpan]; exact AffineSubspace.direction_le (affineSpan_le.mpr hsub)
    exact (Submodule.finrank_mono hdir).trans_eq hℓ

/-- An upper bound on the cardinalities of collinear subsets of `S` is equivalent to the same upper
bound on `affinePointCount S ℓ` over all affine lines `ℓ`. -/
theorem forall_collinear_card_le_iff_forall_affinePointCount_le
    {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] (S : Finset (K × K)) (B : R) :
    (∀ T ⊆ S, Collinear K (T : Set (K × K)) → (T.card : R) ≤ B) ↔
      (∀ ℓ : AffineSubspace K (K × K), Module.finrank K ℓ.direction = 1 →
        (affinePointCount S ℓ : R) ≤ B) := by classical
  constructor
  · intro h ℓ hℓ; rw [affinePointCount_def]
    exact h (S.filter fun p ↦ p ∈ ℓ) (Finset.filter_subset _ S)
      ((collinear_iff_exists_affineLine _).mpr
        ⟨ℓ, hℓ, fun p hp ↦ (Finset.mem_filter.mp hp).2⟩)
  · intro h T hTS hT; rcases (collinear_iff_exists_affineLine _).mp hT with ⟨ℓ, hℓ, hsub⟩
    have hcard : T.card ≤ affinePointCount S ℓ := by
      rw [affinePointCount_def]
      exact Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr ⟨hTS hp, hsub hp⟩
    exact (Nat.cast_le.mpr hcard).trans (h ℓ hℓ)

/-- A set `S : Finset (K × K)` has no `m` collinear points iff every affine line meets `S` in
strictly fewer than `m` points. -/
theorem forall_card_eq_not_collinear_iff_forall_affinePointCount_lt
    (S : Finset (K × K)) (m : ℕ) :
    (∀ T ⊆ S, T.card = m → ¬ Collinear K (T : Set (K × K))) ↔
      (∀ ℓ : AffineSubspace K (K × K), Module.finrank K ℓ.direction = 1 →
        affinePointCount S ℓ < m) := by classical
  constructor
  · intro h ℓ hℓ; by_contra hge
    have hm : m ≤ (S.filter fun p ↦ p ∈ ℓ).card := by rw [← affinePointCount_def]; omega
    rcases Finset.exists_subset_card_eq hm with ⟨T, hTsub, hTcard⟩
    exact h T (hTsub.trans (Finset.filter_subset _ S)) hTcard
      ((collinear_iff_exists_affineLine _).mpr
        ⟨ℓ, hℓ, fun p hp ↦ (Finset.mem_filter.mp (hTsub hp)).2⟩)
  · intro h T hTS hTcard hTcol
    rcases (collinear_iff_exists_affineLine _).mp hTcol with ⟨ℓ, hℓ, hsub⟩
    have hle : m ≤ affinePointCount S ℓ := by
      rw [← hTcard, affinePointCount_def]
      exact Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr ⟨hTS hp, hsub hp⟩
    exact (h ℓ hℓ).not_ge hle

/-- No determined affine line of `S` has multiplicity less than `2`. -/
theorem affineLineMultiplicityCount_eq_zero_of_lt_two (S : Finset (K × K)) {k : ℕ} (hk : k < 2) :
    affineLineMultiplicityCount S k = 0 := by
  rw [affineLineMultiplicityCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ℓ hℓ _; have := ((mem_determinedAffineLines_iff S ℓ).mp hℓ).2; omega

/-- No determined affine line of `S` has multiplicity exceeding `S.card`. -/
theorem affineLineMultiplicityCount_eq_zero_of_card_lt (S : Finset (K × K)) {k : ℕ}
    (hk : S.card < k) : affineLineMultiplicityCount S k = 0 := by
  rw [affineLineMultiplicityCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ℓ _ _; have := affinePointCount_le_card S ℓ; omega

/-- If every affine line contains at most `m` points of `S`, then `t_k(S) = 0` for all `k > m`. -/
theorem affineLineMultiplicityCount_eq_zero_of_forall_affinePointCount_le
    {S : Finset (K × K)} {m k : ℕ}
    (hle : ∀ ℓ : AffineSubspace K (K × K), Module.finrank K ℓ.direction = 1 →
      affinePointCount S ℓ ≤ m) (hk : m < k) : affineLineMultiplicityCount S k = 0 := by
  rw [affineLineMultiplicityCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ℓ hℓ _; have := hle ℓ ((mem_determinedAffineLines_iff S ℓ).mp hℓ).1; omega

/-- Fiberwise summation over `determinedAffineLines S` grouped by multiplicity `k ∈ [2, |S|]`. -/
theorem sum_determinedAffineLines_eq_sum_affineLineMultiplicityCount
    {M : Type*} [AddCommMonoid M] (S : Finset (K × K)) (f : ℕ → M) :
    ∑ ℓ ∈ determinedAffineLines S, f (affinePointCount S ℓ) =
      ∑ k ∈ Finset.Icc 2 S.card, affineLineMultiplicityCount S k • f k := by
  have hmaps : ∀ ℓ ∈ determinedAffineLines S,
      affinePointCount S ℓ ∈ Finset.Icc 2 S.card :=
    fun ℓ hℓ ↦ Finset.mem_Icc.mpr
      ⟨((mem_determinedAffineLines_iff S ℓ).mp hℓ).2, affinePointCount_le_card S ℓ⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg f (Finset.mem_filter.mp hℓ).2,
      Finset.sum_const, affineLineMultiplicityCount_def]

/-- Total number of determined affine lines expressed as the sum of multiplicity counts. -/
theorem card_determinedAffineLines_eq_sum_affineLineMultiplicityCount (S : Finset (K × K)) :
    (determinedAffineLines S).card =
      ∑ k ∈ Finset.Icc 2 S.card, affineLineMultiplicityCount S k := by
  simpa using sum_determinedAffineLines_eq_sum_affineLineMultiplicityCount S (fun _ ↦ (1 : ℕ))

private lemma sum_choose_two_subset_determinedAffineLines {A S : Finset (K × K)} (hsub : A ⊆ S) :
    ∑ ℓ ∈ determinedAffineLines S, (affinePointCount A ℓ).choose 2 = A.card.choose 2 := by
  classical
  have hmaps : ∀ pq ∈ A.offDiag,
      affineSpan K ({pq.1, pq.2} : Set (K × K)) ∈ determinedAffineLines S := fun pq hpq ↦ by
    rcases Finset.mem_offDiag.mp hpq with ⟨hp, hq, hne⟩
    rw [determinedAffineLines_def]
    exact Finset.mem_image.mpr ⟨pq, Finset.mem_offDiag.mpr ⟨hsub hp, hsub hq, hne⟩, rfl⟩
  have hfib : ∀ ℓ ∈ determinedAffineLines S,
      (A.offDiag.filter fun pq ↦ affineSpan K ({pq.1, pq.2} : Set (K × K)) = ℓ).card =
        (A.filter fun p ↦ p ∈ ℓ).offDiag.card := by
    intro ℓ hℓ; have h1 := ((mem_determinedAffineLines_iff S ℓ).mp hℓ).1
    congr 1; ext ⟨p, q⟩; simp only [Finset.mem_filter, Finset.mem_offDiag]; constructor
    · rintro ⟨⟨hp, hq, hne⟩, rfl⟩
      exact ⟨⟨hp, left_mem_affineSpan_pair K p q⟩,
        ⟨hq, right_mem_affineSpan_pair K p q⟩, hne⟩
    · rintro ⟨⟨hp, hpℓ⟩, ⟨hq, hqℓ⟩, hne⟩
      exact ⟨⟨hp, hq, hne⟩, affineSpan_pair_eq_of_finrank_one hne h1 hpℓ hqℓ⟩
  have h2off : ∀ F : Finset (K × K), F.offDiag.card = 2 * F.card.choose 2 := fun F ↦ by
    rw [Finset.offDiag_card, Nat.choose_two_right,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self F.card).two_dvd, Nat.mul_sub_one]
  have h2 : 2 * A.card.choose 2 =
      2 * ∑ ℓ ∈ determinedAffineLines S, (affinePointCount A ℓ).choose 2 := by
    rw [← h2off A, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [h2off, ← affinePointCount_def]
  omega

/-- Every unordered pair of distinct points in `S` lies on a unique determined affine line:
`∑_{k=2}^{|S|} C(k, 2) t_k(S) = C(|S|, 2)`. -/
theorem sum_choose_two_mul_affineLineMultiplicityCount (S : Finset (K × K)) :
    ∑ k ∈ Finset.Icc 2 S.card, k.choose 2 * affineLineMultiplicityCount S k =
      S.card.choose 2 := by
  rw [← sum_choose_two_subset_determinedAffineLines (Finset.Subset.refl S),
    sum_determinedAffineLines_eq_sum_affineLineMultiplicityCount S (fun k ↦ k.choose 2)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, mul_comm]

end AffineBridges

/-! ### Part 2: Bicolored, monochromatic, and `r`-equichromatic affine lines -/

section IndexSets

/-- Index set `{(i, j) | i ≤ |G|, j ≤ |R|, 2 ≤ i + j}` of realizable bicolored line types. -/
def bicoloredIndexFinset {K : Type*} (G R : Finset (K × K)) : Finset (ℕ × ℕ) :=
  (Finset.range (G.card + 1) ×ˢ Finset.range (R.card + 1)).filter fun p ↦ 2 ≤ p.1 + p.2

theorem bicoloredIndexFinset_def {K : Type*} (G R : Finset (K × K)) :
    bicoloredIndexFinset G R =
      (Finset.range (G.card + 1) ×ˢ Finset.range (R.card + 1)).filter
        fun p ↦ 2 ≤ p.1 + p.2 := by rfl

@[simp, grind =]
theorem mem_bicoloredIndexFinset_iff {K : Type*} (G R : Finset (K × K)) (p : ℕ × ℕ) :
    p ∈ bicoloredIndexFinset G R ↔ p.1 ≤ G.card ∧ p.2 ≤ R.card ∧ 2 ≤ p.1 + p.2 := by
  simp only [bicoloredIndexFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, and_assoc]

/-- Finite set of bicolored multiplicity pairs `(i, j)` with `2 ≤ i + j ≤ m` and
`|i - j| ≤ r`. -/
def equichromaticPairs (r m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun p ↦
    2 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ m ∧ |(p.1 : ℤ) - (p.2 : ℤ)| ≤ (r : ℤ)

theorem equichromaticPairs_def (r m : ℕ) :
    equichromaticPairs r m =
      (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun p ↦
        2 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ m ∧ |(p.1 : ℤ) - (p.2 : ℤ)| ≤ (r : ℤ) := by rfl

@[simp, grind =]
theorem mem_equichromaticPairs_iff (r m : ℕ) (p : ℕ × ℕ) :
    p ∈ equichromaticPairs r m ↔
      2 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ m ∧ |(p.1 : ℤ) - (p.2 : ℤ)| ≤ (r : ℤ) := by
  simp only [equichromaticPairs_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩

end IndexSets

section BicoloredLines

variable {K : Type*} [Field K]

/-- Predicate that `ℓ` is a determined affine line of `G ∪ R` meeting both `G` and `R`. -/
def IsBichromaticAffineLine (G R : Finset (K × K)) (ℓ : AffineSubspace K (K × K)) : Prop := by
  classical exact ℓ ∈ determinedAffineLines (G ∪ R) ∧
    1 ≤ affinePointCount G ℓ ∧ 1 ≤ affinePointCount R ℓ

theorem isBichromaticAffineLine_def [DecidableEq (K × K)] (G R : Finset (K × K))
    (ℓ : AffineSubspace K (K × K)) :
    IsBichromaticAffineLine G R ℓ ↔
      ℓ ∈ determinedAffineLines (G ∪ R) ∧
        1 ≤ affinePointCount G ℓ ∧ 1 ≤ affinePointCount R ℓ := by
  dsimp only [IsBichromaticAffineLine]; convert Iff.rfl

@[simp, grind =]
theorem isBichromaticAffineLine_iff [DecidableEq (K × K)] (G R : Finset (K × K))
    (ℓ : AffineSubspace K (K × K)) :
    IsBichromaticAffineLine G R ℓ ↔
      ℓ ∈ determinedAffineLines (G ∪ R) ∧
        1 ≤ affinePointCount G ℓ ∧ 1 ≤ affinePointCount R ℓ :=
  isBichromaticAffineLine_def G R ℓ

/-- For disjoint sets `G` and `R`, `ℓ` is bichromatic iff it is an affine line meeting both. -/
theorem isBichromaticAffineLine_iff_of_disjoint {G R : Finset (K × K)} (hdisj : Disjoint G R)
    (ℓ : AffineSubspace K (K × K)) :
    IsBichromaticAffineLine G R ℓ ↔
      Module.finrank K ℓ.direction = 1 ∧
        1 ≤ affinePointCount G ℓ ∧ 1 ≤ affinePointCount R ℓ := by
  classical
  rw [isBichromaticAffineLine_iff, mem_determinedAffineLines_iff,
    affinePointCount_union_of_disjoint hdisj]
  exact ⟨fun ⟨⟨h1, _⟩, hG, hR⟩ ↦ ⟨h1, hG, hR⟩,
    fun ⟨h1, hG, hR⟩ ↦ ⟨⟨h1, by omega⟩, hG, hR⟩⟩

/-- Symmetry of `IsBichromaticAffineLine` in the two color classes `G` and `R`. -/
theorem IsBichromaticAffineLine.symm {G R : Finset (K × K)} {ℓ : AffineSubspace K (K × K)}
    (h : IsBichromaticAffineLine G R ℓ) : IsBichromaticAffineLine R G ℓ := by classical
  rw [isBichromaticAffineLine_iff, Finset.union_comm]
  rw [isBichromaticAffineLine_iff] at h
  exact ⟨h.1, h.2.2, h.2.1⟩

/-- Predicate that `ℓ` is a determined affine line of `G ∪ R` that is not bichromatic. -/
def IsMonochromaticAffineLine (G R : Finset (K × K)) (ℓ : AffineSubspace K (K × K)) : Prop := by
  classical exact ℓ ∈ determinedAffineLines (G ∪ R) ∧ ¬ IsBichromaticAffineLine G R ℓ

theorem isMonochromaticAffineLine_def [DecidableEq (K × K)] (G R : Finset (K × K))
    (ℓ : AffineSubspace K (K × K)) :
    IsMonochromaticAffineLine G R ℓ ↔
      ℓ ∈ determinedAffineLines (G ∪ R) ∧ ¬ IsBichromaticAffineLine G R ℓ := by
  dsimp only [IsMonochromaticAffineLine]; convert Iff.rfl

@[simp, grind =]
theorem isMonochromaticAffineLine_iff [DecidableEq (K × K)] (G R : Finset (K × K))
    (ℓ : AffineSubspace K (K × K)) :
    IsMonochromaticAffineLine G R ℓ ↔
      ℓ ∈ determinedAffineLines (G ∪ R) ∧ ¬ IsBichromaticAffineLine G R ℓ :=
  isMonochromaticAffineLine_def G R ℓ

/-- A determined affine line of `G ∪ R` is monochromatic iff it misses either `G` or `R`. -/
theorem isMonochromaticAffineLine_iff_eq_zero_or_eq_zero [DecidableEq (K × K)]
    (G R : Finset (K × K)) (ℓ : AffineSubspace K (K × K)) :
    IsMonochromaticAffineLine G R ℓ ↔
      ℓ ∈ determinedAffineLines (G ∪ R) ∧
        (affinePointCount G ℓ = 0 ∨ affinePointCount R ℓ = 0) := by
  rw [isMonochromaticAffineLine_iff, isBichromaticAffineLine_iff]; constructor
  · rintro ⟨hℓ, hnot⟩; refine ⟨hℓ, ?_⟩; by_contra h; push Not at h
    exact hnot ⟨hℓ, Nat.pos_of_ne_zero h.1, Nat.pos_of_ne_zero h.2⟩
  · rintro ⟨hℓ, h0 | h0⟩ <;> exact ⟨hℓ, fun ⟨_, hG, hR⟩ ↦ by omega⟩

/-- Predicate that `ℓ` is an `r`-equichromatic determined affine line of `(G, R)`, i.e.
`ℓ ∈ determinedAffineLines (G ∪ R)` and `||G ∩ ℓ| - |R ∩ ℓ|| ≤ r`. -/
def IsEquichromaticAffineLine (r : ℕ) (G R : Finset (K × K))
    (ℓ : AffineSubspace K (K × K)) : Prop := by
  classical exact ℓ ∈ determinedAffineLines (G ∪ R) ∧
    |(affinePointCount G ℓ : ℤ) - (affinePointCount R ℓ : ℤ)| ≤ (r : ℤ)

theorem isEquichromaticAffineLine_def [DecidableEq (K × K)] (r : ℕ) (G R : Finset (K × K))
    (ℓ : AffineSubspace K (K × K)) :
    IsEquichromaticAffineLine r G R ℓ ↔
      ℓ ∈ determinedAffineLines (G ∪ R) ∧
        |(affinePointCount G ℓ : ℤ) - (affinePointCount R ℓ : ℤ)| ≤ (r : ℤ) := by
  dsimp only [IsEquichromaticAffineLine]; convert Iff.rfl

@[simp, grind =]
theorem isEquichromaticAffineLine_iff [DecidableEq (K × K)] (r : ℕ) (G R : Finset (K × K))
    (ℓ : AffineSubspace K (K × K)) :
    IsEquichromaticAffineLine r G R ℓ ↔
      ℓ ∈ determinedAffineLines (G ∪ R) ∧
        |(affinePointCount G ℓ : ℤ) - (affinePointCount R ℓ : ℤ)| ≤ (r : ℤ) :=
  isEquichromaticAffineLine_def r G R ℓ

/-- Monotonicity of `IsEquichromaticAffineLine` in the discrepancy bound `r`. -/
theorem IsEquichromaticAffineLine.mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {G R : Finset (K × K)} {ℓ : AffineSubspace K (K × K)}
    (h : IsEquichromaticAffineLine r₁ G R ℓ) :
    IsEquichromaticAffineLine r₂ G R ℓ := by classical
  rw [isEquichromaticAffineLine_iff] at h ⊢; exact ⟨h.1, h.2.trans (by exact_mod_cast hr)⟩

/-- For disjoint color classes `G` and `R`, every `1`-equichromatic affine line is bichromatic. -/
theorem IsEquichromaticAffineLine.isBichromaticAffineLine_of_one
    {G R : Finset (K × K)} (hdisj : Disjoint G R) {ℓ : AffineSubspace K (K × K)}
    (h : IsEquichromaticAffineLine 1 G R ℓ) : IsBichromaticAffineLine G R ℓ := by classical
  rw [isEquichromaticAffineLine_iff] at h; rw [isBichromaticAffineLine_iff]
  have h2 := ((mem_determinedAffineLines_iff (G ∪ R) ℓ).mp h.1).2
  rw [affinePointCount_union_of_disjoint hdisj] at h2
  have habs := abs_le.mp h.2
  exact ⟨h.1, by omega, by omega⟩

/-- Number `t_{i, j}(G, R)` of determined affine lines of `G ∪ R` containing `i` points of `G`
and `j` points of `R`. -/
noncomputable def bicoloredAffineLineCount (G R : Finset (K × K)) (i j : ℕ) : ℕ := by
  classical exact ((determinedAffineLines (G ∪ R)).filter fun ℓ ↦
    affinePointCount G ℓ = i ∧ affinePointCount R ℓ = j).card

theorem bicoloredAffineLineCount_def [DecidableEq (K × K)] (G R : Finset (K × K)) (i j : ℕ) :
    bicoloredAffineLineCount G R i j =
      ((determinedAffineLines (G ∪ R)).filter fun ℓ ↦
        affinePointCount G ℓ = i ∧ affinePointCount R ℓ = j).card := by
  dsimp only [bicoloredAffineLineCount]; congr 1; ext ℓ
  simp only [Finset.mem_filter]; convert Iff.rfl

/-- The finite set `E_r(G, R)` of `r`-equichromatic affine lines determined by `G ∪ R`. -/
noncomputable def equichromaticAffineLines (r : ℕ) (G R : Finset (K × K)) :
    Finset (AffineSubspace K (K × K)) := by
  classical exact (determinedAffineLines (G ∪ R)).filter fun ℓ ↦
    |(affinePointCount G ℓ : ℤ) - (affinePointCount R ℓ : ℤ)| ≤ (r : ℤ)

theorem equichromaticAffineLines_def [DecidableEq (K × K)] (r : ℕ) (G R : Finset (K × K)) :
    equichromaticAffineLines r G R =
      (determinedAffineLines (G ∪ R)).filter fun ℓ ↦
        |(affinePointCount G ℓ : ℤ) - (affinePointCount R ℓ : ℤ)| ≤ (r : ℤ) := by
  dsimp only [equichromaticAffineLines]; ext ℓ
  simp only [Finset.mem_filter]; convert Iff.rfl

@[simp, grind =]
theorem mem_equichromaticAffineLines_iff (r : ℕ) (G R : Finset (K × K))
    (ℓ : AffineSubspace K (K × K)) :
    ℓ ∈ equichromaticAffineLines r G R ↔ IsEquichromaticAffineLine r G R ℓ := by classical
  rw [equichromaticAffineLines_def, isEquichromaticAffineLine_iff, Finset.mem_filter]

/-- The finite set `E_{r, ≤ m}(G, R)` of `r`-equichromatic affine lines determined by `G ∪ R`
containing at most `m` points of `G ∪ R`. -/
noncomputable def equichromaticAffineLinesAtMost (r m : ℕ) (G R : Finset (K × K)) :
    Finset (AffineSubspace K (K × K)) := by
  classical
  exact (equichromaticAffineLines r G R).filter fun ℓ ↦ affinePointCount (G ∪ R) ℓ ≤ m

theorem equichromaticAffineLinesAtMost_def [DecidableEq (K × K)] (r m : ℕ)
    (G R : Finset (K × K)) :
    equichromaticAffineLinesAtMost r m G R =
      (equichromaticAffineLines r G R).filter fun ℓ ↦ affinePointCount (G ∪ R) ℓ ≤ m := by
  dsimp only [equichromaticAffineLinesAtMost]; ext ℓ
  simp only [Finset.mem_filter]; convert Iff.rfl

@[simp, grind =]
theorem mem_equichromaticAffineLinesAtMost_iff [DecidableEq (K × K)] (r m : ℕ)
    (G R : Finset (K × K)) (ℓ : AffineSubspace K (K × K)) :
    ℓ ∈ equichromaticAffineLinesAtMost r m G R ↔
      IsEquichromaticAffineLine r G R ℓ ∧ affinePointCount (G ∪ R) ℓ ≤ m := by
  rw [equichromaticAffineLinesAtMost_def, Finset.mem_filter, mem_equichromaticAffineLines_iff]

theorem bicoloredAffineLineCount_eq_zero_of_card_lt_left (G R : Finset (K × K)) {i j : ℕ}
    (hi : G.card < i) : bicoloredAffineLineCount G R i j = 0 := by classical
  rw [bicoloredAffineLineCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ℓ _ _; have := affinePointCount_le_card G ℓ; omega

theorem bicoloredAffineLineCount_eq_zero_of_card_lt_right (G R : Finset (K × K)) {i j : ℕ}
    (hj : R.card < j) : bicoloredAffineLineCount G R i j = 0 := by classical
  rw [bicoloredAffineLineCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ℓ _ _; have := affinePointCount_le_card R ℓ; omega

/-- Fiberwise summation over `determinedAffineLines (G ∪ R)` by bicolored type `(i, j)`. -/
theorem sum_determinedAffineLines_union_eq_sum_bicoloredIndexFinset
    {M : Type*} [AddCommMonoid M] [DecidableEq (K × K)] {G R : Finset (K × K)}
    (hdisj : Disjoint G R) (f : ℕ × ℕ → M) :
    ∑ ℓ ∈ determinedAffineLines (G ∪ R),
        f (affinePointCount G ℓ, affinePointCount R ℓ) =
      ∑ p ∈ bicoloredIndexFinset G R, bicoloredAffineLineCount G R p.1 p.2 • f p := by
  have hmaps : ∀ ℓ ∈ determinedAffineLines (G ∪ R),
      (affinePointCount G ℓ, affinePointCount R ℓ) ∈ bicoloredIndexFinset G R := by
    intro ℓ hℓ
    rw [mem_bicoloredIndexFinset_iff]
    have h2 := ((mem_determinedAffineLines_iff (G ∪ R) ℓ).mp hℓ).2
    rw [affinePointCount_union_of_disjoint hdisj] at h2
    exact ⟨affinePointCount_le_card G ℓ, affinePointCount_le_card R ℓ, h2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg f (Finset.mem_filter.mp hℓ).2,
    Finset.sum_const, bicoloredAffineLineCount_def]
  congr 1

/-- Decomposition of the `k`-point line count `t_k(G ∪ R)` along the antidiagonal `i + j = k`. -/
theorem affineLineMultiplicityCount_union_eq_sum_antidiagonal [DecidableEq (K × K)]
    {G R : Finset (K × K)} (hdisj : Disjoint G R) (k : ℕ) :
    affineLineMultiplicityCount (G ∪ R) k =
      ∑ p ∈ Finset.antidiagonal k, bicoloredAffineLineCount G R p.1 p.2 := by
  rw [affineLineMultiplicityCount_def]
  have hmaps : ∀ ℓ ∈ (determinedAffineLines (G ∪ R)).filter
        (fun ℓ ↦ affinePointCount (G ∪ R) ℓ = k),
      (affinePointCount G ℓ, affinePointCount R ℓ) ∈ Finset.antidiagonal k := by
    intro ℓ hℓ
    rw [Finset.mem_antidiagonal, ← affinePointCount_union_of_disjoint hdisj]
    exact (Finset.mem_filter.mp hℓ).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [bicoloredAffineLineCount_def]; congr 1; ext ℓ
  simp only [Finset.mem_filter, Prod.ext_iff]
  have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
  exact ⟨fun ⟨⟨hℓ, _⟩, hG, hR⟩ ↦ ⟨hℓ, hG, hR⟩,
    fun ⟨hℓ, hG, hR⟩ ↦
      ⟨⟨hℓ, by rw [affinePointCount_union_of_disjoint hdisj, hG, hR, hpk]⟩, hG, hR⟩⟩

/-- Reindexing any weighted multiplicity sum over `G ∪ R` via `bicoloredIndexFinset G R`. -/
theorem sum_affineLineMultiplicityCount_union_eq_sum_bicoloredAffineLineCount
    {M : Type*} [AddCommMonoid M] [DecidableEq (K × K)] {G R : Finset (K × K)}
    (hdisj : Disjoint G R) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 2 (G ∪ R).card, affineLineMultiplicityCount (G ∪ R) k • f k =
      ∑ p ∈ bicoloredIndexFinset G R,
        bicoloredAffineLineCount G R p.1 p.2 • f (p.1 + p.2) := by
  rw [← sum_determinedAffineLines_eq_sum_affineLineMultiplicityCount (G ∪ R) f,
    ← sum_determinedAffineLines_union_eq_sum_bicoloredIndexFinset hdisj (fun p ↦ f (p.1 + p.2))]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [affinePointCount_union_of_disjoint hdisj]

/-- Total determined affine line count of `G ∪ R` expressed as `∑ t_{i,j}`. -/
theorem card_determinedAffineLines_union_eq_sum_bicoloredAffineLineCount [DecidableEq (K × K)]
    {G R : Finset (K × K)} (hdisj : Disjoint G R) :
    (determinedAffineLines (G ∪ R)).card =
      ∑ p ∈ bicoloredIndexFinset G R, bicoloredAffineLineCount G R p.1 p.2 := by
  simpa using
    sum_determinedAffineLines_union_eq_sum_bicoloredIndexFinset hdisj (fun _ ↦ (1 : ℕ))

/-- Cardinality of `equichromaticAffineLines r G R` as a sum of `bicoloredAffineLineCount`. -/
theorem card_equichromaticAffineLines_eq_sum {G R : Finset (K × K)} (hdisj : Disjoint G R)
    (r : ℕ) :
    (equichromaticAffineLines r G R).card =
      ∑ p ∈ (bicoloredIndexFinset G R).filter
          (fun p ↦ |(p.1 : ℤ) - (p.2 : ℤ)| ≤ (r : ℤ)),
        bicoloredAffineLineCount G R p.1 p.2 := by classical
  have hmaps : ∀ ℓ ∈ equichromaticAffineLines r G R,
      (affinePointCount G ℓ, affinePointCount R ℓ) ∈
        (bicoloredIndexFinset G R).filter
          (fun p ↦ |(p.1 : ℤ) - (p.2 : ℤ)| ≤ (r : ℤ)) := by
    intro ℓ hℓ; rw [mem_equichromaticAffineLines_iff, isEquichromaticAffineLine_iff] at hℓ
    have h2 := ((mem_determinedAffineLines_iff (G ∪ R) ℓ).mp hℓ.1).2
    rw [affinePointCount_union_of_disjoint hdisj] at h2
    exact Finset.mem_filter.mpr
      ⟨(mem_bicoloredIndexFinset_iff G R _).mpr
        ⟨affinePointCount_le_card G ℓ, affinePointCount_le_card R ℓ, h2⟩, hℓ.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [bicoloredAffineLineCount_def]; congr 1; ext ℓ
  simp only [Finset.mem_filter, mem_equichromaticAffineLines_iff, isEquichromaticAffineLine_iff,
    Prod.ext_iff]
  have hpr := (Finset.mem_filter.mp hp).2
  exact ⟨fun ⟨⟨hℓ, _⟩, hG, hR⟩ ↦ ⟨hℓ, hG, hR⟩,
    fun ⟨hℓ, hG, hR⟩ ↦ ⟨⟨hℓ, by rwa [hG, hR]⟩, hG, hR⟩⟩

/-- Cardinality of `equichromaticAffineLinesAtMost r m G R` as a sum over `equichromaticPairs r m`.
-/
theorem card_equichromaticAffineLinesAtMost_eq_sum_equichromaticPairs
    {G R : Finset (K × K)} (hdisj : Disjoint G R) (r m : ℕ) :
    (equichromaticAffineLinesAtMost r m G R).card =
      ∑ p ∈ equichromaticPairs r m, bicoloredAffineLineCount G R p.1 p.2 := by classical
  have hmaps : ∀ ℓ ∈ equichromaticAffineLinesAtMost r m G R,
      (affinePointCount G ℓ, affinePointCount R ℓ) ∈ equichromaticPairs r m := by
    intro ℓ hℓ
    rw [mem_equichromaticAffineLinesAtMost_iff, isEquichromaticAffineLine_iff] at hℓ
    have h2 := ((mem_determinedAffineLines_iff (G ∪ R) ℓ).mp hℓ.1.1).2
    have hle := hℓ.2
    rw [affinePointCount_union_of_disjoint hdisj] at h2 hle
    exact (mem_equichromaticPairs_iff r m _).mpr ⟨h2, hle, hℓ.1.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [bicoloredAffineLineCount_def]; congr 1; ext ℓ
  simp only [Finset.mem_filter, mem_equichromaticAffineLinesAtMost_iff,
    isEquichromaticAffineLine_iff, Prod.ext_iff]
  rcases (mem_equichromaticPairs_iff r m p).mp hp with ⟨_, hpm, hpr⟩
  exact ⟨fun ⟨⟨⟨hℓ, _⟩, _⟩, hG, hR⟩ ↦ ⟨hℓ, hG, hR⟩,
    fun ⟨hℓ, hG, hR⟩ ↦ ⟨⟨⟨hℓ, by rwa [hG, hR]⟩,
      by rw [affinePointCount_union_of_disjoint hdisj, hG, hR]; exact hpm⟩, hG, hR⟩⟩

/-- Explicit expansion of `|E_{1, ≤ 4}(G, R)|` into its four bicolored line types. -/
theorem card_equichromaticAffineLinesAtMost_one_four {G R : Finset (K × K)}
    (hdisj : Disjoint G R) :
    (equichromaticAffineLinesAtMost 1 4 G R).card =
      bicoloredAffineLineCount G R 1 1 + bicoloredAffineLineCount G R 1 2 +
        bicoloredAffineLineCount G R 2 1 + bicoloredAffineLineCount G R 2 2 := by
  rw [card_equichromaticAffineLinesAtMost_eq_sum_equichromaticPairs hdisj,
    show equichromaticPairs 1 4 = {(1, 1), (1, 2), (2, 1), (2, 2)} by decide]; simp; ring

/-- Explicit expansion of `|E_{1, ≤ 5}(G, R)|` into its six bicolored line types. -/
theorem card_equichromaticAffineLinesAtMost_one_five {G R : Finset (K × K)}
    (hdisj : Disjoint G R) :
    (equichromaticAffineLinesAtMost 1 5 G R).card =
      bicoloredAffineLineCount G R 1 1 + bicoloredAffineLineCount G R 1 2 +
        bicoloredAffineLineCount G R 2 1 + bicoloredAffineLineCount G R 2 2 +
        bicoloredAffineLineCount G R 2 3 + bicoloredAffineLineCount G R 3 2 := by
  rw [card_equichromaticAffineLinesAtMost_eq_sum_equichromaticPairs hdisj,
    show equichromaticPairs 1 5 = {(1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 2)} by decide]
  simp; ring

/-- Explicit expansion of `|E_{1, ≤ 6}(G, R)|` into its seven bicolored line types. -/
theorem card_equichromaticAffineLinesAtMost_one_six {G R : Finset (K × K)} (hdisj : Disjoint G R) :
    (equichromaticAffineLinesAtMost 1 6 G R).card =
      bicoloredAffineLineCount G R 1 1 + bicoloredAffineLineCount G R 1 2 +
        bicoloredAffineLineCount G R 2 1 + bicoloredAffineLineCount G R 2 2 +
        bicoloredAffineLineCount G R 2 3 + bicoloredAffineLineCount G R 3 2 +
        bicoloredAffineLineCount G R 3 3 := by
  rw [card_equichromaticAffineLinesAtMost_eq_sum_equichromaticPairs hdisj,
    show equichromaticPairs 1 6 =
      {(1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 2), (3, 3)} by decide]
  simp; ring

/-- Explicit expansion of `|E_{2, ≤ 4}(G, R)|` into its eight bicolored line types. -/
theorem card_equichromaticAffineLinesAtMost_two_four {G R : Finset (K × K)}
    (hdisj : Disjoint G R) :
    (equichromaticAffineLinesAtMost 2 4 G R).card =
      bicoloredAffineLineCount G R 2 0 + bicoloredAffineLineCount G R 1 1 +
        bicoloredAffineLineCount G R 0 2 + bicoloredAffineLineCount G R 2 1 +
        bicoloredAffineLineCount G R 1 2 + bicoloredAffineLineCount G R 3 1 +
        bicoloredAffineLineCount G R 2 2 + bicoloredAffineLineCount G R 1 3 := by
  rw [card_equichromaticAffineLinesAtMost_eq_sum_equichromaticPairs hdisj,
    show equichromaticPairs 2 4 =
      {(2, 0), (1, 1), (0, 2), (2, 1), (1, 2), (3, 1), (2, 2), (1, 3)} by decide]
  simp; ring

/-- Weighted upper bound on a bicolored sum in terms of `|E_r(G, R)|`. -/
theorem sum_le_mul_card_equichromaticAffineLines
    {A : Type*} [Ring A] [LinearOrder A] [IsStrictOrderedRing A]
    {G R : Finset (K × K)} (hdisj : Disjoint G R) (r : ℕ) (w : ℕ → ℕ → A) (C : A)
    (hin : ∀ p ∈ bicoloredIndexFinset G R,
      |(p.1 : ℤ) - (p.2 : ℤ)| ≤ (r : ℤ) → w p.1 p.2 ≤ C)
    (hout : ∀ p ∈ bicoloredIndexFinset G R,
      (r : ℤ) < |(p.1 : ℤ) - (p.2 : ℤ)| → w p.1 p.2 ≤ 0) :
    ∑ p ∈ bicoloredIndexFinset G R, w p.1 p.2 * (bicoloredAffineLineCount G R p.1 p.2 : A) ≤
      C * ((equichromaticAffineLines r G R).card : A) := by
  rw [card_equichromaticAffineLines_eq_sum hdisj, Nat.cast_sum, Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not (bicoloredIndexFinset G R)
      (fun p ↦ |(p.1 : ℤ) - (p.2 : ℤ)| ≤ (r : ℤ))]
  exact add_le_of_le_of_nonpos
    (Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right
      (hin p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2) (Nat.cast_nonneg _))
    (Finset.sum_nonpos fun p hp ↦ mul_nonpos_of_nonpos_of_nonneg
      (hout p (Finset.mem_filter.mp hp).1 (lt_of_not_ge (Finset.mem_filter.mp hp).2))
      (Nat.cast_nonneg _))

/-- Weighted upper bound on a bicolored sum in terms of `|E_{r, ≤ m}(G, R)|`. -/
theorem sum_le_mul_card_equichromaticAffineLinesAtMost
    {A : Type*} [Ring A] [LinearOrder A] [IsStrictOrderedRing A]
    {G R : Finset (K × K)} (hdisj : Disjoint G R) (r m : ℕ) (w : ℕ → ℕ → A) (C : A)
    (hin : ∀ p ∈ bicoloredIndexFinset G R, p ∈ equichromaticPairs r m → w p.1 p.2 ≤ C)
    (hout : ∀ p ∈ bicoloredIndexFinset G R, p ∉ equichromaticPairs r m → w p.1 p.2 ≤ 0) :
    ∑ p ∈ bicoloredIndexFinset G R, w p.1 p.2 * (bicoloredAffineLineCount G R p.1 p.2 : A) ≤
      C * ((equichromaticAffineLinesAtMost r m G R).card : A) := by
  have heq : ∑ p ∈ (bicoloredIndexFinset G R).filter (fun p ↦ p ∈ equichromaticPairs r m),
        C * (bicoloredAffineLineCount G R p.1 p.2 : A) =
      ∑ p ∈ equichromaticPairs r m, C * (bicoloredAffineLineCount G R p.1 p.2 : A) := by
    refine Finset.sum_subset (fun p hp ↦ (Finset.mem_filter.mp hp).2) fun p hp hnot ↦ ?_
    have hnotmem : p ∉ bicoloredIndexFinset G R :=
      fun hm ↦ hnot (Finset.mem_filter.mpr ⟨hm, hp⟩)
    rw [mem_bicoloredIndexFinset_iff] at hnotmem
    have h2 := ((mem_equichromaticPairs_iff r m p).mp hp).1
    have hz : bicoloredAffineLineCount G R p.1 p.2 = 0 := by
      by_cases h1 : p.1 ≤ G.card
      · exact bicoloredAffineLineCount_eq_zero_of_card_lt_right G R (by omega)
      · exact bicoloredAffineLineCount_eq_zero_of_card_lt_left G R (by omega)
    simp [hz]
  rw [card_equichromaticAffineLinesAtMost_eq_sum_equichromaticPairs hdisj, Nat.cast_sum,
    Finset.mul_sum, ← heq, ← Finset.sum_filter_add_sum_filter_not (bicoloredIndexFinset G R)
      (fun p ↦ p ∈ equichromaticPairs r m)]
  exact add_le_of_le_of_nonpos
    (Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right
      (hin p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2) (Nat.cast_nonneg _))
    (Finset.sum_nonpos fun p hp ↦ mul_nonpos_of_nonpos_of_nonneg
      (hout p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2) (Nat.cast_nonneg _))

end BicoloredLines

/-! ### Part 3: Pair-counting and quadratic discrepancy identities -/

section PairCounting

variable {K : Type*} [Field K]

/-- Bichromatic pair-counting identity: `∑ i * j * t_{i, j} = |G| * |R|`. -/
theorem sum_mul_bicoloredAffineLineCount {G R : Finset (K × K)} (hdisj : Disjoint G R) :
    ∑ p ∈ bicoloredIndexFinset G R, p.1 * p.2 * bicoloredAffineLineCount G R p.1 p.2 =
      G.card * R.card := by classical
  have hmaps : ∀ gr ∈ G ×ˢ R,
      affineSpan K ({gr.1, gr.2} : Set (K × K)) ∈ determinedAffineLines (G ∪ R) := by
    intro gr hgr
    rcases Finset.mem_product.mp hgr with ⟨hg, hr⟩
    have hne : gr.1 ≠ gr.2 := fun heq ↦ Finset.disjoint_left.mp hdisj hg (heq ▸ hr)
    rw [determinedAffineLines_def]
    exact Finset.mem_image.mpr ⟨gr, Finset.mem_offDiag.mpr
      ⟨Finset.mem_union_left R hg, Finset.mem_union_right G hr, hne⟩, rfl⟩
  have hfib : ∀ ℓ ∈ determinedAffineLines (G ∪ R),
      ((G ×ˢ R).filter fun gr ↦ affineSpan K ({gr.1, gr.2} : Set (K × K)) = ℓ).card =
        affinePointCount G ℓ * affinePointCount R ℓ := by
    intro ℓ hℓ; have h1 := ((mem_determinedAffineLines_iff (G ∪ R) ℓ).mp hℓ).1
    rw [affinePointCount_def, affinePointCount_def, ← Finset.card_product]
    congr 1; ext ⟨g, r⟩; simp only [Finset.mem_filter, Finset.mem_product]; constructor
    · rintro ⟨⟨hg, hr⟩, rfl⟩
      exact ⟨⟨hg, left_mem_affineSpan_pair K g r⟩,
        ⟨hr, right_mem_affineSpan_pair K g r⟩⟩
    · rintro ⟨⟨hg, hgℓ⟩, ⟨hr, hrℓ⟩⟩
      exact ⟨⟨hg, hr⟩, affineSpan_pair_eq_of_finrank_one
        (fun heq ↦ Finset.disjoint_left.mp hdisj hg (heq ▸ hr)) h1 hgℓ hrℓ⟩
  have hsum : G.card * R.card =
      ∑ ℓ ∈ determinedAffineLines (G ∪ R),
        affinePointCount G ℓ * affinePointCount R ℓ := by
    rw [← Finset.card_product, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib]
  rw [hsum, sum_determinedAffineLines_union_eq_sum_bicoloredIndexFinset hdisj (fun p ↦ p.1 * p.2)]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Monochromatic pair-counting identity:
`∑ (C(i, 2) + C(j, 2)) * t_{i, j} = C(|G|, 2) + C(|R|, 2)`. -/
theorem sum_choose_two_bicoloredAffineLineCount {G R : Finset (K × K)} (hdisj : Disjoint G R) :
    ∑ p ∈ bicoloredIndexFinset G R,
        (p.1.choose 2 + p.2.choose 2) * bicoloredAffineLineCount G R p.1 p.2 =
      G.card.choose 2 + R.card.choose 2 := by classical
  have hG := sum_choose_two_subset_determinedAffineLines
    (Finset.subset_union_left (s₁ := G) (s₂ := R))
  have hR := sum_choose_two_subset_determinedAffineLines
    (Finset.subset_union_right (s₁ := G) (s₂ := R))
  rw [← hG, ← hR, ← Finset.sum_add_distrib,
    sum_determinedAffineLines_union_eq_sum_bicoloredIndexFinset hdisj
      (fun p ↦ p.1.choose 2 + p.2.choose 2)]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Parameterized bichromatic pair-counting identity (`|G| = n`, `|R| = n - k`):
`∑ i * j * t_{i, j} = n^2 - n * k`. -/
theorem sum_mul_bicoloredAffineLineCount_param {G R : Finset (K × K)} (hdisj : Disjoint G R)
    {n k : ℤ} (hG : (G.card : ℤ) = n) (hR : (R.card : ℤ) = n - k) :
    ∑ p ∈ bicoloredIndexFinset G R,
        (p.1 : ℤ) * (p.2 : ℤ) * (bicoloredAffineLineCount G R p.1 p.2 : ℤ) =
      n ^ 2 - n * k := by
  have hnat : ((∑ p ∈ bicoloredIndexFinset G R,
        p.1 * p.2 * bicoloredAffineLineCount G R p.1 p.2 : ℕ) : ℤ) =
      ((G.card * R.card : ℕ) : ℤ) := congrArg Nat.cast (sum_mul_bicoloredAffineLineCount hdisj)
  push_cast at hnat; rw [hG, hR] at hnat; linarith

/-- Factored form of the parameterized bichromatic pair-counting identity:
`∑ i * j * t_{i, j} = n * (n - k)`. -/
theorem sum_mul_bicoloredAffineLineCount_param_mul {G R : Finset (K × K)} (hdisj : Disjoint G R)
    {n k : ℤ} (hG : (G.card : ℤ) = n) (hR : (R.card : ℤ) = n - k) :
    ∑ p ∈ bicoloredIndexFinset G R,
        (p.1 : ℤ) * (p.2 : ℤ) * (bicoloredAffineLineCount G R p.1 p.2 : ℤ) = n * (n - k) := by
  rw [sum_mul_bicoloredAffineLineCount_param hdisj hG hR]; ring

private lemma two_mul_choose_two_int (a : ℕ) :
    2 * (a.choose 2 : ℤ) = (a : ℤ) * ((a : ℤ) - 1) := by
  have hnat : 2 * a.choose 2 = a * (a - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd]
  cases a with
  | zero => simp
  | succ m =>
    have hc : ((2 * (m + 1).choose 2 : ℕ) : ℤ) = (((m + 1) * m : ℕ) : ℤ) :=
      congrArg Nat.cast hnat
    push_cast at hc ⊢; linarith

/-- Cleared-denominator integer form of the parameterized monochromatic pair-counting identity:
`2 * ∑ (C(i, 2) + C(j, 2)) * t_{i, j} = 2n^2 - 2n - 2nk + k^2 + k`. -/
theorem sum_choose_two_bicoloredAffineLineCount_param_int {G R : Finset (K × K)}
    (hdisj : Disjoint G R) {n k : ℤ} (hG : (G.card : ℤ) = n) (hR : (R.card : ℤ) = n - k) :
    2 * ∑ p ∈ bicoloredIndexFinset G R,
        ((p.1.choose 2 : ℤ) + (p.2.choose 2 : ℤ)) *
          (bicoloredAffineLineCount G R p.1 p.2 : ℤ) =
      2 * n ^ 2 - 2 * n - 2 * n * k + k ^ 2 + k := by
  have hnat : ((∑ p ∈ bicoloredIndexFinset G R,
        (p.1.choose 2 + p.2.choose 2) * bicoloredAffineLineCount G R p.1 p.2 : ℕ) : ℤ) =
      ((G.card.choose 2 + R.card.choose 2 : ℕ) : ℤ) :=
    congrArg Nat.cast (sum_choose_two_bicoloredAffineLineCount hdisj)
  push_cast at hnat
  have h2G := two_mul_choose_two_int G.card; have h2R := two_mul_choose_two_int R.card
  rw [hG] at h2G; rw [hR] at h2R; linarith

/-- Parameterized monochromatic pair-counting identity over any field `A` of characteristic zero:
`∑ (C(i, 2) + C(j, 2)) * t_{i, j} = n^2 - n - n * k + (k^2 + k) / 2`. -/
theorem sum_choose_two_bicoloredAffineLineCount_param {A : Type*} [Field A] [CharZero A]
    {G R : Finset (K × K)} (hdisj : Disjoint G R) {n k : ℤ}
    (hG : (G.card : ℤ) = n) (hR : (R.card : ℤ) = n - k) :
    ∑ p ∈ bicoloredIndexFinset G R,
        ((p.1.choose 2 : A) + (p.2.choose 2 : A)) * (bicoloredAffineLineCount G R p.1 p.2 : A) =
      (n : A) ^ 2 - (n : A) - (n : A) * (k : A) + ((k : A) ^ 2 + (k : A)) / 2 := by
  have hint := congrArg (Int.cast (R := A))
    (sum_choose_two_bicoloredAffineLineCount_param_int hdisj hG hR)
  push_cast at hint
  apply mul_left_cancel₀ (two_ne_zero : (2 : A) ≠ 0); rw [hint]; field_simp; ring

/-- Difference between monochromatic and bichromatic pair counts over any field `A` of
characteristic zero: `∑ (C(i, 2) + C(j, 2) - i * j) * t_{i, j} = -n + (k^2 + k) / 2`. -/
theorem sum_choose_two_sub_mul_bicoloredAffineLineCount_param {A : Type*} [Field A] [CharZero A]
    {G R : Finset (K × K)} (hdisj : Disjoint G R) {n k : ℤ}
    (hG : (G.card : ℤ) = n) (hR : (R.card : ℤ) = n - k) :
    ∑ p ∈ bicoloredIndexFinset G R,
        ((p.1.choose 2 : A) + (p.2.choose 2 : A) - (p.1 : A) * (p.2 : A)) *
          (bicoloredAffineLineCount G R p.1 p.2 : A) =
      -(n : A) + ((k : A) ^ 2 + (k : A)) / 2 := by
  have hmono := sum_choose_two_bicoloredAffineLineCount_param (A := A) hdisj hG hR
  have hbi := congrArg (Int.cast (R := A)) (sum_mul_bicoloredAffineLineCount_param hdisj hG hR)
  push_cast at hbi
  have hsplit : ∑ p ∈ bicoloredIndexFinset G R,
        ((p.1.choose 2 : A) + (p.2.choose 2 : A) - (p.1 : A) * (p.2 : A)) *
          (bicoloredAffineLineCount G R p.1 p.2 : A) =
      (∑ p ∈ bicoloredIndexFinset G R,
        ((p.1.choose 2 : A) + (p.2.choose 2 : A)) * (bicoloredAffineLineCount G R p.1 p.2 : A)) -
      (∑ p ∈ bicoloredIndexFinset G R,
        (p.1 : A) * (p.2 : A) * (bicoloredAffineLineCount G R p.1 p.2 : A)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hmono, hbi]; ring

/-- **Quadratic discrepancy identity**: for disjoint `G, R : Finset (K × K)` with `|G| = n` and
`|R| = n - k`, `∑ (i + j) * t_{i, j} = ∑ (i - j)^2 * t_{i, j} + 2 * n - (k^2 + k)`. -/
theorem sum_add_bicoloredAffineLineCount_param {G R : Finset (K × K)} (hdisj : Disjoint G R)
    {n k : ℤ} (hG : (G.card : ℤ) = n) (hR : (R.card : ℤ) = n - k) :
    ∑ p ∈ bicoloredIndexFinset G R,
        ((p.1 : ℤ) + (p.2 : ℤ)) * (bicoloredAffineLineCount G R p.1 p.2 : ℤ) =
      ∑ p ∈ bicoloredIndexFinset G R,
        ((p.1 : ℤ) - (p.2 : ℤ)) ^ 2 * (bicoloredAffineLineCount G R p.1 p.2 : ℤ) +
        2 * n - (k ^ 2 + k) := by
  have hmono := sum_choose_two_bicoloredAffineLineCount_param_int hdisj hG hR
  have hbi := sum_mul_bicoloredAffineLineCount_param hdisj hG hR
  have hsub :
      (∑ p ∈ bicoloredIndexFinset G R,
        ((p.1 : ℤ) - (p.2 : ℤ)) ^ 2 * (bicoloredAffineLineCount G R p.1 p.2 : ℤ)) -
      (∑ p ∈ bicoloredIndexFinset G R,
        ((p.1 : ℤ) + (p.2 : ℤ)) * (bicoloredAffineLineCount G R p.1 p.2 : ℤ)) =
      2 * (∑ p ∈ bicoloredIndexFinset G R,
        ((p.1.choose 2 : ℤ) + (p.2.choose 2 : ℤ)) *
          (bicoloredAffineLineCount G R p.1 p.2 : ℤ)) -
      2 * (∑ p ∈ bicoloredIndexFinset G R,
        (p.1 : ℤ) * (p.2 : ℤ) * (bicoloredAffineLineCount G R p.1 p.2 : ℤ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h1 := two_mul_choose_two_int p.1; have h2 := two_mul_choose_two_int p.2
    linear_combination -(h1 + h2) * (bicoloredAffineLineCount G R p.1 p.2 : ℤ)
  rw [hmono, hbi] at hsub; linarith

end PairCounting

/-! ### Part 4: General Purdy–Smith algebraic elimination theorems -/

section PurdySmithElimination

variable {K : Type*} [Field K]

private lemma sum_bicolored_weight_eq {A : Type*} [CommRing A] [DecidableEq (K × K)]
    {G R : Finset (K × K)} (hdisj : Disjoint G R) (f : ℕ → A) :
    ∑ m ∈ Finset.Icc 2 (G ∪ R).card, f m * (affineLineMultiplicityCount (G ∪ R) m : A) =
      ∑ p ∈ bicoloredIndexFinset G R,
        f (p.1 + p.2) * (bicoloredAffineLineCount G R p.1 p.2 : A) := by
  have h := sum_affineLineMultiplicityCount_union_eq_sum_bicoloredAffineLineCount (M := A) hdisj f
  simp only [nsmul_eq_mul] at h
  calc
    _ = ∑ m ∈ Finset.Icc 2 (G ∪ R).card,
          (affineLineMultiplicityCount (G ∪ R) m : A) * f m :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = ∑ p ∈ bicoloredIndexFinset G R,
          (bicoloredAffineLineCount G R p.1 p.2 : A) * f (p.1 + p.2) := h
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma sum_discrepancy_cast {A : Type*} [CommRing A] {G R : Finset (K × K)}
    (hdisj : Disjoint G R) {n k : ℤ} (hG : (G.card : ℤ) = n) (hR : (R.card : ℤ) = n - k) :
    ∑ p ∈ bicoloredIndexFinset G R,
        (((p.1 : A) + (p.2 : A)) - ((p.1 : A) - (p.2 : A)) ^ 2) *
          (bicoloredAffineLineCount G R p.1 p.2 : A) =
      2 * (n : A) - (k : A) * ((k : A) + 1) := by
  have hq := congrArg (Int.cast (R := A)) (sum_add_bicoloredAffineLineCount_param hdisj hG hR)
  push_cast at hq
  have hsub : ∑ p ∈ bicoloredIndexFinset G R,
        (((p.1 : A) + (p.2 : A)) - ((p.1 : A) - (p.2 : A)) ^ 2) *
          (bicoloredAffineLineCount G R p.1 p.2 : A) =
      (∑ p ∈ bicoloredIndexFinset G R,
        ((p.1 : A) + (p.2 : A)) * (bicoloredAffineLineCount G R p.1 p.2 : A)) -
      (∑ p ∈ bicoloredIndexFinset G R,
        ((p.1 : A) - (p.2 : A)) ^ 2 * (bicoloredAffineLineCount G R p.1 p.2 : A)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsub, hq]; ring

private lemma melchior_discrepancy_comb
    {A : Type*} [CommRing A] [LinearOrder A] [IsStrictOrderedRing A] [DecidableEq (K × K)]
    {G R : Finset (K × K)} (hdisj : Disjoint G R) {n k : ℤ}
    (hG : (G.card : ℤ) = n) (hR : (R.card : ℤ) = n - k)
    (hMel : (3 : A) ≤ ∑ m ∈ Finset.Icc 2 (G ∪ R).card,
      (3 - (m : A)) * (affineLineMultiplicityCount (G ∪ R) m : A))
    {a b c : A} (hb : 0 ≤ b) :
    a * ((determinedAffineLines (G ∪ R)).card : A) + 3 * b +
        c * (2 * (n : A) - (k : A) * ((k : A) + 1)) ≤
      ∑ p ∈ bicoloredIndexFinset G R,
        (a + 3 * b + (c - b) * ((p.1 : A) + (p.2 : A)) - c * ((p.1 : A) - (p.2 : A)) ^ 2) *
          (bicoloredAffineLineCount G R p.1 p.2 : A) := by
  have hMel' : (3 : A) ≤ ∑ p ∈ bicoloredIndexFinset G R,
      (3 - ((p.1 : A) + (p.2 : A))) * (bicoloredAffineLineCount G R p.1 p.2 : A) := by
    simpa [Nat.cast_add] using hMel.trans_eq (sum_bicolored_weight_eq hdisj fun m ↦ (3 : A) - m)
  have hq := sum_discrepancy_cast (A := A) hdisj hG hR
  have ht : ((determinedAffineLines (G ∪ R)).card : A) =
      ∑ p ∈ bicoloredIndexFinset G R, (1 : A) * (bicoloredAffineLineCount G R p.1 p.2 : A) := by
    rw [card_determinedAffineLines_union_eq_sum_bicoloredAffineLineCount hdisj, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum : ∑ p ∈ bicoloredIndexFinset G R,
        (a + 3 * b + (c - b) * ((p.1 : A) + (p.2 : A)) - c * ((p.1 : A) - (p.2 : A)) ^ 2) *
          (bicoloredAffineLineCount G R p.1 p.2 : A) =
      a * (∑ p ∈ bicoloredIndexFinset G R,
        (1 : A) * (bicoloredAffineLineCount G R p.1 p.2 : A)) +
      b * (∑ p ∈ bicoloredIndexFinset G R,
        (3 - ((p.1 : A) + (p.2 : A))) * (bicoloredAffineLineCount G R p.1 p.2 : A)) +
      c * (∑ p ∈ bicoloredIndexFinset G R,
        (((p.1 : A) + (p.2 : A)) - ((p.1 : A) - (p.2 : A)) ^ 2) *
          (bicoloredAffineLineCount G R p.1 p.2 : A)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hbm := mul_le_mul_of_nonneg_left hMel' hb
  rw [hsum, ← ht, hq]; linarith

private lemma four_le_sq_of_one_lt_abs {x : ℤ} (hx : 1 < |x|) : (4 : ℤ) ≤ x ^ 2 := by
  rcases lt_abs.mp hx with h | h
  · have : 2 ≤ x := by omega
    nlinarith
  · have : x ≤ -2 := by omega
    nlinarith

/-- **Purdy–Smith elimination (all `1`-equichromatic lines)**: combining Melchior's inequality
`3 ≤ ∑ (3 - m) t_m` with the quadratic discrepancy identity yields
`(t + 2n + 3 - k(k + 1)) / 4 ≤ |E_1(G, R)|`. -/
theorem div_four_le_card_equichromaticAffineLines_one_of_melchior
    {A : Type*} [Field A] [LinearOrder A] [IsStrictOrderedRing A] [DecidableEq (K × K)]
    {G R : Finset (K × K)} (hdisj : Disjoint G R) {n k : ℤ}
    (hG : (G.card : ℤ) = n) (hR : (R.card : ℤ) = n - k)
    (hMel : (3 : A) ≤ ∑ m ∈ Finset.Icc 2 (G ∪ R).card,
      (3 - (m : A)) * (affineLineMultiplicityCount (G ∪ R) m : A)) :
    (((determinedAffineLines (G ∪ R)).card : A) + 2 * (n : A) + 3 -
        (k : A) * ((k : A) + 1)) / 4 ≤
      ((equichromaticAffineLines 1 G R).card : A) := by
  have hcomb := melchior_discrepancy_comb hdisj hG hR hMel (a := (1 : A)) (b := 1) (c := 1)
    (by norm_num)
  have hbound := sum_le_mul_card_equichromaticAffineLines (A := A) hdisj 1
    (fun i j ↦ (1 : A) + 3 * 1 + (1 - 1) * ((i : A) + (j : A)) - 1 * ((i : A) - (j : A)) ^ 2) 4
    (fun p _ _ ↦ by nlinarith [sq_nonneg ((p.1 : A) - (p.2 : A))])
    (fun p _ hgt ↦ by
      have h4 : (4 : A) ≤ ((p.1 : A) - (p.2 : A)) ^ 2 := by
        exact_mod_cast four_le_sq_of_one_lt_abs hgt
      linarith)
  linarith

/-- **Purdy–Smith elimination (`1`-equichromatic lines of length `≤ 4`)**: combining Melchior's
inequality `3 ≤ ∑ (3 - m) t_m` with the quadratic discrepancy identity yields
`(2n + 6 - k(k + 1)) / 4 ≤ |E_{1, ≤ 4}(G, R)|`. -/
theorem div_four_le_card_equichromaticAffineLinesAtMost_one_four_of_melchior
    {A : Type*} [Field A] [LinearOrder A] [IsStrictOrderedRing A] [DecidableEq (K × K)]
    {G R : Finset (K × K)} (hdisj : Disjoint G R) {n k : ℤ}
    (hG : (G.card : ℤ) = n) (hR : (R.card : ℤ) = n - k)
    (hMel : (3 : A) ≤ ∑ m ∈ Finset.Icc 2 (G ∪ R).card,
      (3 - (m : A)) * (affineLineMultiplicityCount (G ∪ R) m : A)) :
    (2 * (n : A) + 6 - (k : A) * ((k : A) + 1)) / 4 ≤
      ((equichromaticAffineLinesAtMost 1 4 G R).card : A) := by
  have hcomb := melchior_discrepancy_comb hdisj hG hR hMel (a := (0 : A)) (b := 2) (c := 1)
    (by norm_num)
  have hbound := sum_le_mul_card_equichromaticAffineLinesAtMost (A := A) hdisj 1 4
    (fun i j ↦ (0 : A) + 3 * 2 + (1 - 2) * ((i : A) + (j : A)) - 1 * ((i : A) - (j : A)) ^ 2) 4
    (fun p hp _ ↦ by
      have h2 : (2 : A) ≤ (p.1 : A) + (p.2 : A) := by
        exact_mod_cast ((mem_bicoloredIndexFinset_iff G R p).mp hp).2.2
      nlinarith [sq_nonneg ((p.1 : A) - (p.2 : A))])
    (fun p hp hnot ↦ by
      have h2nat := ((mem_bicoloredIndexFinset_iff G R p).mp hp).2.2
      rw [mem_equichromaticPairs_iff] at hnot
      have hint : (0 : ℤ) + 3 * 2 + (1 - 2) * ((p.1 : ℤ) + (p.2 : ℤ)) -
          1 * ((p.1 : ℤ) - (p.2 : ℤ)) ^ 2 ≤ 0 := by
        by_cases hdiff : |(p.1 : ℤ) - (p.2 : ℤ)| ≤ 1
        · have habs := abs_le.mp hdiff
          by_cases h5 : p.1 + p.2 = 5
          · have h1 : (p.1 : ℤ) - (p.2 : ℤ) = 1 ∨ (p.1 : ℤ) - (p.2 : ℤ) = -1 := by omega
            rcases h1 with h | h <;> rw [h] <;> omega
          · have h6 : (6 : ℤ) ≤ (p.1 : ℤ) + (p.2 : ℤ) := by omega
            nlinarith [sq_nonneg ((p.1 : ℤ) - (p.2 : ℤ))]
        · have h4 := four_le_sq_of_one_lt_abs (lt_of_not_ge hdiff); omega
      exact_mod_cast hint)
  linarith

/-- **Purdy–Smith elimination (`1`-equichromatic lines of length `≤ 6`)**: combining Melchior's
inequality `3 ≤ ∑ (3 - m) t_m` with the quadratic discrepancy identity yields
`(t + 6n + 15 - 3k(k + 1)) / 12 ≤ |E_{1, ≤ 6}(G, R)|`. -/
theorem div_twelve_le_card_equichromaticAffineLinesAtMost_one_six_of_melchior
    {A : Type*} [Field A] [LinearOrder A] [IsStrictOrderedRing A] [DecidableEq (K × K)]
    {G R : Finset (K × K)} (hdisj : Disjoint G R) {n k : ℤ}
    (hG : (G.card : ℤ) = n) (hR : (R.card : ℤ) = n - k)
    (hMel : (3 : A) ≤ ∑ m ∈ Finset.Icc 2 (G ∪ R).card,
      (3 - (m : A)) * (affineLineMultiplicityCount (G ∪ R) m : A)) :
    (((determinedAffineLines (G ∪ R)).card : A) + 6 * (n : A) + 15 -
        3 * (k : A) * ((k : A) + 1)) / 12 ≤
      ((equichromaticAffineLinesAtMost 1 6 G R).card : A) := by
  have hcomb := melchior_discrepancy_comb hdisj hG hR hMel (a := (1 : A)) (b := 5) (c := 3)
    (by norm_num)
  have hbound := sum_le_mul_card_equichromaticAffineLinesAtMost (A := A) hdisj 1 6
    (fun i j ↦ (1 : A) + 3 * 5 + (3 - 5) * ((i : A) + (j : A)) - 3 * ((i : A) - (j : A)) ^ 2) 12
    (fun p hp _ ↦ by
      have h2 : (2 : A) ≤ (p.1 : A) + (p.2 : A) := by
        exact_mod_cast ((mem_bicoloredIndexFinset_iff G R p).mp hp).2.2
      nlinarith [sq_nonneg ((p.1 : A) - (p.2 : A))])
    (fun p hp hnot ↦ by
      have h2nat := ((mem_bicoloredIndexFinset_iff G R p).mp hp).2.2
      rw [mem_equichromaticPairs_iff] at hnot
      have hint : (1 : ℤ) + 3 * 5 + (3 - 5) * ((p.1 : ℤ) + (p.2 : ℤ)) -
          3 * ((p.1 : ℤ) - (p.2 : ℤ)) ^ 2 ≤ 0 := by
        by_cases hdiff : |(p.1 : ℤ) - (p.2 : ℤ)| ≤ 1
        · have habs := abs_le.mp hdiff
          by_cases h7 : p.1 + p.2 = 7
          · have h1 : (p.1 : ℤ) - (p.2 : ℤ) = 1 ∨ (p.1 : ℤ) - (p.2 : ℤ) = -1 := by omega
            rcases h1 with h | h <;> rw [h] <;> omega
          · have h8 : (8 : ℤ) ≤ (p.1 : ℤ) + (p.2 : ℤ) := by omega
            nlinarith [sq_nonneg ((p.1 : ℤ) - (p.2 : ℤ))]
        · have h4 := four_le_sq_of_one_lt_abs (lt_of_not_ge hdiff); omega
      exact_mod_cast hint)
  linarith

private def hirz1986Weight (A : Type*) [Field A] (m : ℕ) : A :=
  if m = 2 then 2 else if m = 3 then 3 / 2 else if m = 4 then 0 else 18 - 4 * (m : A)

private lemma hirz1986Weight_of_five_le (A : Type*) [Field A] {m : ℕ} (hm : 5 ≤ m) :
    hirz1986Weight A m = 18 - 4 * (m : A) := by
  rw [hirz1986Weight]; split_ifs <;> first | rfl | omega

private lemma sum_Icc_two_eq_head_add_tail_comm {A : Type*} [CommRing A] {d : ℕ} (hd : 4 ≤ d)
    (g : ℕ → A) :
    ∑ k ∈ Finset.Icc 2 d, g k = g 2 + g 3 + g 4 + ∑ k ∈ Finset.Icc 5 d, g k := by
  have hsplit : Finset.Icc 2 d = ({2, 3, 4} : Finset ℕ) ∪ Finset.Icc 5 d := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1; rw [Finset.mem_Icc] at h2; omega),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- **Purdy–Smith elimination (`1`-equichromatic lines of length `≤ 5` via Hirzebruch 1986)**:
combining Hirzebruch's 1986 inequality `|P| + ∑_{m ≥ 5} (2m - 9) t_m ≤ t_2 + (3/4) t_3` with
the quadratic discrepancy identity yields `(6n - k(k + 3)) / 4 ≤ |E_{1, ≤ 5}(G, R)|`. -/
theorem div_four_le_card_equichromaticAffineLinesAtMost_one_five_of_hirzebruch1986
    {A : Type*} [Field A] [LinearOrder A] [IsStrictOrderedRing A] [DecidableEq (K × K)]
    {G R : Finset (K × K)} (hdisj : Disjoint G R) {n k : ℤ}
    (hG : (G.card : ℤ) = n) (hR : (R.card : ℤ) = n - k)
    (hHirz : ((G ∪ R).card : A) + ∑ m ∈ Finset.Icc 5 (G ∪ R).card,
        (2 * (m : A) - 9) * (affineLineMultiplicityCount (G ∪ R) m : A) ≤
      (affineLineMultiplicityCount (G ∪ R) 2 : A) +
        (3 / 4 : A) * (affineLineMultiplicityCount (G ∪ R) 3 : A)) :
    (6 * (n : A) - (k : A) * ((k : A) + 3)) / 4 ≤
      ((equichromaticAffineLinesAtMost 1 5 G R).card : A) := by
  have hcardP : ((G ∪ R).card : A) = 2 * (n : A) - (k : A) := by
    have hnat : ((G ∪ R).card : ℤ) = (G.card : ℤ) + (R.card : ℤ) := by
      exact_mod_cast Finset.card_union_of_disjoint hdisj
    have hZ : ((G ∪ R).card : ℤ) = 2 * n - k := by linarith
    exact_mod_cast hZ
  have hHirzSum : 2 * ((G ∪ R).card : A) ≤
      ∑ m ∈ Finset.Icc 2 (G ∪ R).card,
        hirz1986Weight A m * (affineLineMultiplicityCount (G ∪ R) m : A) := by
    rcases lt_or_ge (G ∪ R).card 4 with hd4 | hd4
    · interval_cases hcard : (G ∪ R).card
      · simp
      · have h2z := affineLineMultiplicityCount_eq_zero_of_card_lt (G ∪ R) (by omega : _ < 2)
        have h3z := affineLineMultiplicityCount_eq_zero_of_card_lt (G ∪ R) (by omega : _ < 3)
        simp [h2z, h3z] at hHirz; linarith
      · have h3z := affineLineMultiplicityCount_eq_zero_of_card_lt (G ∪ R) (by omega : _ < 3)
        rw [show Finset.Icc 2 2 = {2} by decide, Finset.sum_singleton]
        rw [show Finset.Icc 5 2 = ∅ by decide, Finset.sum_empty, h3z] at hHirz
        simp only [hirz1986Weight, ↓reduceIte, Nat.cast_ofNat] at hHirz ⊢; linarith
      · rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by decide)]
        rw [show Finset.Icc 5 3 = ∅ by decide, Finset.sum_empty] at hHirz
        simp only [hirz1986Weight, ↓reduceIte, (by decide : (3 : ℕ) ≠ 2),
          Nat.cast_ofNat] at hHirz ⊢
        linarith
    · rw [sum_Icc_two_eq_head_add_tail_comm hd4]
      have htail : ∑ m ∈ Finset.Icc 5 (G ∪ R).card,
            hirz1986Weight A m * (affineLineMultiplicityCount (G ∪ R) m : A) =
          -2 * ∑ m ∈ Finset.Icc 5 (G ∪ R).card,
            (2 * (m : A) - 9) * (affineLineMultiplicityCount (G ∪ R) m : A) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [hirz1986Weight_of_five_le A (Finset.mem_Icc.mp hm).1]; ring
      rw [htail]
      simp only [hirz1986Weight, ↓reduceIte, (by decide : (3 : ℕ) ≠ 2),
        (by decide : (4 : ℕ) ≠ 2), (by decide : (4 : ℕ) ≠ 3), zero_mul, add_zero]
      linarith
  have hHirzBi : 4 * (n : A) - 2 * (k : A) ≤
      ∑ p ∈ bicoloredIndexFinset G R,
        hirz1986Weight A (p.1 + p.2) * (bicoloredAffineLineCount G R p.1 p.2 : A) := by
    rw [← sum_bicolored_weight_eq hdisj (hirz1986Weight A)]; linarith
  have hq := sum_discrepancy_cast (A := A) hdisj hG hR
  have hcomb : 6 * (n : A) - (k : A) * ((k : A) + 3) ≤
      ∑ p ∈ bicoloredIndexFinset G R,
        (hirz1986Weight A (p.1 + p.2) + ((p.1 : A) + (p.2 : A)) - ((p.1 : A) - (p.2 : A)) ^ 2) *
          (bicoloredAffineLineCount G R p.1 p.2 : A) := by
    have hsum : ∑ p ∈ bicoloredIndexFinset G R,
          (hirz1986Weight A (p.1 + p.2) + ((p.1 : A) + (p.2 : A)) - ((p.1 : A) - (p.2 : A)) ^ 2) *
            (bicoloredAffineLineCount G R p.1 p.2 : A) =
        (∑ p ∈ bicoloredIndexFinset G R,
          hirz1986Weight A (p.1 + p.2) * (bicoloredAffineLineCount G R p.1 p.2 : A)) +
        (∑ p ∈ bicoloredIndexFinset G R,
          (((p.1 : A) + (p.2 : A)) - ((p.1 : A) - (p.2 : A)) ^ 2) *
            (bicoloredAffineLineCount G R p.1 p.2 : A)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hbound := sum_le_mul_card_equichromaticAffineLinesAtMost (A := A) hdisj 1 5
    (fun i j ↦ hirz1986Weight A (i + j) + ((i : A) + (j : A)) - ((i : A) - (j : A)) ^ 2) 4
    (fun p _ hp ↦ by
      rw [show equichromaticPairs 1 5 =
        {(1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 2)} by decide] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [hirz1986Weight]; norm_num))
    (fun p hp hnot ↦ by
      have h2nat := ((mem_bicoloredIndexFinset_iff G R p).mp hp).2.2
      rw [mem_equichromaticPairs_iff] at hnot
      by_cases hs : p.1 + p.2 ≤ 5
      · have hgt1 : (1 : ℤ) < |(p.1 : ℤ) - (p.2 : ℤ)| := by omega
        have hsq4 : (4 : A) ≤ ((p.1 : A) - (p.2 : A)) ^ 2 := by
          exact_mod_cast four_le_sq_of_one_lt_abs hgt1
        interval_cases hsum : p.1 + p.2
        · have : (p.1 : A) + (p.2 : A) = 2 := by exact_mod_cast hsum
          simp only [hirz1986Weight, ↓reduceIte]; linarith
        · have : (p.1 : A) + (p.2 : A) = 3 := by exact_mod_cast hsum
          have hsq9 : (9 : A) ≤ ((p.1 : A) - (p.2 : A)) ^ 2 := by
            have h3 : (p.1 : ℤ) - (p.2 : ℤ) = 3 ∨ (p.1 : ℤ) - (p.2 : ℤ) = -3 := by
              rcases lt_abs.mp hgt1 with h | h <;> omega
            have h9 : (9 : ℤ) ≤ ((p.1 : ℤ) - (p.2 : ℤ)) ^ 2 := by
              rcases h3 with h | h <;> rw [h] <;> norm_num
            exact_mod_cast h9
          simp only [hirz1986Weight, (by decide : (3 : ℕ) ≠ 2), ↓reduceIte]; linarith
        · have : (p.1 : A) + (p.2 : A) = 4 := by exact_mod_cast hsum
          simp only [hirz1986Weight, (by decide : (4 : ℕ) ≠ 2), (by decide : (4 : ℕ) ≠ 3),
            ↓reduceIte]
          linarith
        · have : (p.1 : A) + (p.2 : A) = 5 := by exact_mod_cast hsum
          rw [hirz1986Weight_of_five_le A (by decide : 5 ≤ 5)]; norm_num; linarith
      · have hge6 : 6 ≤ p.1 + p.2 := by omega
        have hcast6 : (6 : A) ≤ (p.1 : A) + (p.2 : A) := by exact_mod_cast hge6
        rw [hirz1986Weight_of_five_le A (by omega), Nat.cast_add]
        nlinarith [sq_nonneg ((p.1 : A) - (p.2 : A))])
  linarith

end PurdySmithElimination

/-! ### Part 5: Concrete unit-square witnesses over arbitrary fields -/

section UnitSquareWitnesses

variable (K : Type*) [Field K]

/-- Green vertices `{(0, 0), (0, 1)}` of the unit square in `K × K`. -/
noncomputable def squareGreen : Finset (K × K) := by classical exact {(0, 0), (0, 1)}

theorem squareGreen_def [DecidableEq (K × K)] : squareGreen K = {(0, 0), (0, 1)} := by
  ext p; simp [squareGreen]

@[simp, grind =]
theorem mem_squareGreen_iff (p : K × K) :
    p ∈ squareGreen K ↔ p = (0, 0) ∨ p = (0, 1) := by classical simp [squareGreen_def]

/-- Red vertices `{(1, 0), (1, 1)}` of the unit square in `K × K`. -/
noncomputable def squareRed : Finset (K × K) := by classical exact {(1, 0), (1, 1)}

theorem squareRed_def [DecidableEq (K × K)] : squareRed K = {(1, 0), (1, 1)} := by
  ext p; simp [squareRed]

@[simp, grind =]
theorem mem_squareRed_iff (p : K × K) :
    p ∈ squareRed K ↔ p = (1, 0) ∨ p = (1, 1) := by classical simp [squareRed_def]

/-- All four vertices `{(0, 0), (0, 1), (1, 0), (1, 1)}` of the unit square in `K × K`. -/
noncomputable def squareUnion : Finset (K × K) := by classical exact squareGreen K ∪ squareRed K

theorem squareUnion_def [DecidableEq (K × K)] :
    squareUnion K = squareGreen K ∪ squareRed K := by ext p; simp [squareUnion]

@[simp, grind =]
theorem mem_squareUnion_iff (p : K × K) :
    p ∈ squareUnion K ↔ p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨ p = (1, 1) := by classical
  rw [squareUnion_def, Finset.mem_union, mem_squareGreen_iff, mem_squareRed_iff]; tauto

/-- The green and red vertex sets of the unit square are disjoint over every field `K`. -/
theorem disjoint_squareGreen_squareRed : Disjoint (squareGreen K) (squareRed K) := by
  rw [Finset.disjoint_left]; intro p hpG hpR
  rw [mem_squareGreen_iff] at hpG; rw [mem_squareRed_iff] at hpR
  rcases hpG with rfl | rfl <;> rcases hpR with h | h <;> simp at h

@[simp, grind =]
theorem card_squareGreen : (squareGreen K).card = 2 := by classical
  rw [squareGreen_def, Finset.card_pair]; intro h; simpa using congrArg Prod.snd h

@[simp, grind =]
theorem card_squareRed : (squareRed K).card = 2 := by classical
  rw [squareRed_def, Finset.card_pair]; intro h; simpa using congrArg Prod.snd h

@[simp, grind =]
theorem card_squareUnion : (squareUnion K).card = 4 := by classical
  rw [squareUnion_def, Finset.card_union_of_disjoint (disjoint_squareGreen_squareRed K),
    card_squareGreen, card_squareRed]

private lemma not_collinear_triple_of_det_ne_zero {a b c : K × K}
    (hdet : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0) :
    ¬ Collinear K ({a, b, c} : Set (K × K)) := by
  intro hcol
  rcases (collinear_iff_of_mem (Set.mem_insert a _)).mp hcol with ⟨v, hv⟩
  rcases hv b (Set.mem_insert_of_mem _ (Set.mem_insert b _)) with ⟨r₁, hr₁⟩
  rcases hv c (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton c))) with
    ⟨r₂, hr₂⟩
  have hb1 : b.1 - a.1 = r₁ * v.1 := by
    have := congrArg Prod.fst hr₁; simp at this; linear_combination this
  have hb2 : b.2 - a.2 = r₁ * v.2 := by
    have := congrArg Prod.snd hr₁; simp at this; linear_combination this
  have hc1 : c.1 - a.1 = r₂ * v.1 := by
    have := congrArg Prod.fst hr₂; simp at this; linear_combination this
  have hc2 : c.2 - a.2 = r₂ * v.2 := by
    have := congrArg Prod.snd hr₂; simp at this; linear_combination this
  apply hdet; rw [hb1, hb2, hc1, hc2]; ring

/-- The four vertices of the unit square are not collinear over any field `K`. -/
theorem not_collinear_squareUnion : ¬ Collinear K (squareUnion K : Set (K × K)) := by
  intro hcol
  have hsub : ({(0, 0), (0, 1), (1, 0)} : Set (K × K)) ⊆ (squareUnion K : Set (K × K)) := by
    intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rw [Finset.mem_coe, mem_squareUnion_iff]; tauto
  exact not_collinear_triple_of_det_ne_zero K (a := (0, 0)) (b := (0, 1)) (c := (1, 0))
    (by simp) (hcol.subset hsub)

/-- Every affine line in `K × K` contains at most `2` vertices of the unit square. -/
theorem affinePointCount_squareUnion_le_two (ℓ : AffineSubspace K (K × K))
    (hℓ : Module.finrank K ℓ.direction = 1) : affinePointCount (squareUnion K) ℓ ≤ 2 := by
  classical
  have hsq : squareUnion K = {((0, 0) : K × K), (0, 1), (1, 0), (1, 1)} := by
    ext p; simp [mem_squareUnion_iff]
  rw [affinePointCount_def, Finset.card_eq_sum_ones, Finset.sum_filter, hsq,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  have hno3 : ∀ a b c : K × K,
      (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0 →
      ¬ (a ∈ ℓ ∧ b ∈ ℓ ∧ c ∈ ℓ) := fun a b c hdet ⟨ha, hb, hc⟩ ↦
    not_collinear_triple_of_det_ne_zero K hdet
      ((collinear_iff_exists_affineLine _).mpr ⟨ℓ, hℓ, fun p hp ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl <;> assumption⟩)
  by_cases h0 : ((0, 0) : K × K) ∈ ℓ <;> by_cases h1 : ((0, 1) : K × K) ∈ ℓ <;>
    by_cases h2 : ((1, 0) : K × K) ∈ ℓ <;> by_cases h3 : ((1, 1) : K × K) ∈ ℓ <;>
    simp only [h0, h1, h2, h3, ↓reduceIte]
  all_goals first
    | omega
    | exact False.elim (hno3 (0, 0) (0, 1) (1, 0) (by simp) ⟨h0, h1, h2⟩)
    | exact False.elim (hno3 (0, 0) (0, 1) (1, 1) (by simp) ⟨h0, h1, h3⟩)
    | exact False.elim (hno3 (0, 0) (1, 0) (1, 1) (by simp) ⟨h0, h2, h3⟩)
    | exact False.elim (hno3 (0, 1) (1, 0) (1, 1) (by simp) ⟨h1, h2, h3⟩)

/-- The unit square determines exactly `6` ordinary (`2`-point) affine lines over any field `K`. -/
theorem affineLineMultiplicityCount_squareUnion_two :
    affineLineMultiplicityCount (squareUnion K) 2 = 6 := by
  have hsum := sum_choose_two_mul_affineLineMultiplicityCount (squareUnion K)
  rw [card_squareUnion, show Finset.Icc 2 4 = {2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    affineLineMultiplicityCount_eq_zero_of_forall_affinePointCount_le
      (affinePointCount_squareUnion_le_two K) (by decide : 2 < 3),
    affineLineMultiplicityCount_eq_zero_of_forall_affinePointCount_le
      (affinePointCount_squareUnion_le_two K) (by decide : 2 < 4)] at hsum
  simpa [Nat.choose] using hsum

private lemma mem_affineSpan_pair_zero_left (p : K × K) :
    p ∈ affineSpan K ({((0, 0) : K × K), (1, 0)} : Set (K × K)) ↔ p.2 = 0 := by
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem
      (left_mem_affineSpan_pair K (0, 0) (1, 0)),
    direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
  exact ⟨fun ⟨_, ht⟩ ↦ by simpa [vsub_eq_sub] using (congrArg Prod.snd ht).symm,
    fun hp2 ↦ ⟨-p.1, Prod.ext (by simp [vsub_eq_sub]) (by simp [vsub_eq_sub, hp2])⟩⟩

private lemma mem_affineSpan_pair_zero_up (p : K × K) :
    p ∈ affineSpan K ({((0, 0) : K × K), (0, 1)} : Set (K × K)) ↔ p.1 = 0 := by
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem
      (left_mem_affineSpan_pair K (0, 0) (0, 1)),
    direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
  exact ⟨fun ⟨_, ht⟩ ↦ by simpa [vsub_eq_sub] using (congrArg Prod.fst ht).symm,
    fun hp1 ↦ ⟨-p.2, Prod.ext (by simp [vsub_eq_sub, hp1]) (by simp [vsub_eq_sub])⟩⟩

/-- Positive witness for `IsBichromaticAffineLine` and `IsEquichromaticAffineLine 1`, and negative
witness for `IsMonochromaticAffineLine`, on the unit square over any field `K`. -/
theorem exists_isBichromaticAffineLine_square :
    ∃ ℓ : AffineSubspace K (K × K),
      IsBichromaticAffineLine (squareGreen K) (squareRed K) ℓ ∧
      IsEquichromaticAffineLine 1 (squareGreen K) (squareRed K) ℓ ∧
      ¬ IsMonochromaticAffineLine (squareGreen K) (squareRed K) ℓ := by classical
  let ℓ := affineSpan K ({((0, 0) : K × K), (1, 0)} : Set (K × K))
  have h00 : ((0, 0) : K × K) ∈ ℓ := (mem_affineSpan_pair_zero_left K _).mpr rfl
  have h01 : ((0, 1) : K × K) ∉ ℓ := by rw [mem_affineSpan_pair_zero_left]; exact one_ne_zero
  have h10 : ((1, 0) : K × K) ∈ ℓ := (mem_affineSpan_pair_zero_left K _).mpr rfl
  have h11 : ((1, 1) : K × K) ∉ ℓ := by rw [mem_affineSpan_pair_zero_left]; exact one_ne_zero
  have hcG : affinePointCount (squareGreen K) ℓ = 1 := by
    rw [affinePointCount_def, squareGreen_def, Finset.filter_insert, Finset.filter_singleton]
    simp [h00, h01]
  have hcR : affinePointCount (squareRed K) ℓ = 1 := by
    rw [affinePointCount_def, squareRed_def, Finset.filter_insert, Finset.filter_singleton]
    simp [h10, h11]
  have hdet : ℓ ∈ determinedAffineLines (squareGreen K ∪ squareRed K) := by
    rw [mem_determinedAffineLines_iff,
      affinePointCount_union_of_disjoint (disjoint_squareGreen_squareRed K), hcG, hcR]
    exact ⟨finrank_direction_affineSpan_pair_eq_one (by simp), le_rfl⟩
  have hbi : IsBichromaticAffineLine (squareGreen K) (squareRed K) ℓ := by
    rw [isBichromaticAffineLine_iff, hcG, hcR]; exact ⟨hdet, le_rfl, le_rfl⟩
  exact ⟨ℓ, hbi, by rw [isEquichromaticAffineLine_iff, hcG, hcR]; exact ⟨hdet, by norm_num⟩,
    by rw [isMonochromaticAffineLine_iff]; exact fun h ↦ h.2 hbi⟩

/-- Positive witness for `IsMonochromaticAffineLine`, and negative witness for
`IsBichromaticAffineLine` and `IsEquichromaticAffineLine 1`, on the unit square over any field `K`.
-/
theorem exists_isMonochromaticAffineLine_square :
    ∃ ℓ : AffineSubspace K (K × K),
      IsMonochromaticAffineLine (squareGreen K) (squareRed K) ℓ ∧
      ¬ IsBichromaticAffineLine (squareGreen K) (squareRed K) ℓ ∧
      ¬ IsEquichromaticAffineLine 1 (squareGreen K) (squareRed K) ℓ := by classical
  let ℓ := affineSpan K ({((0, 0) : K × K), (0, 1)} : Set (K × K))
  have h00 : ((0, 0) : K × K) ∈ ℓ := (mem_affineSpan_pair_zero_up K _).mpr rfl
  have h01 : ((0, 1) : K × K) ∈ ℓ := (mem_affineSpan_pair_zero_up K _).mpr rfl
  have hcG : affinePointCount (squareGreen K) ℓ = 2 := by
    rw [affinePointCount_def, squareGreen_def, Finset.filter_insert, Finset.filter_singleton]
    simp only [h00, h01, ↓reduceIte]; exact Finset.card_pair (by simp)
  have hcR : affinePointCount (squareRed K) ℓ = 0 := by
    rw [affinePointCount_eq_zero_iff]; intro p hp
    rw [mem_squareRed_iff] at hp; rw [mem_affineSpan_pair_zero_up]
    rcases hp with rfl | rfl <;> exact one_ne_zero
  have hdet : ℓ ∈ determinedAffineLines (squareGreen K ∪ squareRed K) := by
    rw [mem_determinedAffineLines_iff,
      affinePointCount_union_of_disjoint (disjoint_squareGreen_squareRed K), hcG, hcR]
    exact ⟨finrank_direction_affineSpan_pair_eq_one (by simp), le_rfl⟩
  have hnotbi : ¬ IsBichromaticAffineLine (squareGreen K) (squareRed K) ℓ := by
    rw [isBichromaticAffineLine_iff, hcR]; rintro ⟨_, _, h⟩; omega
  exact ⟨ℓ, by rw [isMonochromaticAffineLine_iff]; exact ⟨hdet, hnotbi⟩, hnotbi,
    by rw [isEquichromaticAffineLine_iff, hcG, hcR]; rintro ⟨_, h⟩; norm_num at h⟩

end UnitSquareWitnesses

end Projectivization
