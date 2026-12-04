module

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import PaperLib.Combinatorics.Hypergraph.SpernerDuality
public import PaperLib.Combinatorics.SetFamily.SpreadApproximation
public import Mathlib.Combinatorics.SetFamily.Intersecting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Maximal Intersecting Families, Antipodality, Boolean Duals, and Fourier Weights

This module develops inclusion-maximal intersecting finite set families, antipodal set families,
Boolean duals, and Walsh–Fourier maximum-coordinate weights and influences on finite Boolean
cubes, proved in Lean with standard axioms.

## Main declarations

- `Finset.IsMaxIntersectingFamily`, `Finset.isMaxIntersectingFamily_def`,
  `Finset.isMaxIntersectingFamily_iff`, `Finset.IsMaxIntersectingFamily.intersecting`,
  `Finset.IsMaxIntersectingFamily.eq_of_subset`, `Finset.IsMaxIntersectingFamily.isUpperSet`,
  `Finset.isMaxIntersectingFamily_iff_insert`, `Finset.isMaxIntersectingFamily_map_equiv`,
  `Set.Intersecting.exists_isMaxIntersectingFamily`: inclusion-maximal intersecting families and
  existence of maximal intersecting extensions.
- `Finset.IsAntipodalFamily`, `Finset.isAntipodalFamily_def`, `Finset.isAntipodalFamily_iff`,
  `Finset.isAntipodalFamily_iff_mem_iff_notMem_compl`,
  `Finset.IsAntipodalFamily.card_eq_two_pow_pred`,
  `Finset.isMaxIntersectingFamily_iff_isUpperSet_and_isAntipodalFamily`,
  `Finset.IsMaxIntersectingFamily.card_eq_two_pow_pred`: antipodal families and the
  characterization and $2^{n - 1}$ cardinality of maximal intersecting families.
- `Finset.booleanDual`, `Finset.booleanDual_def`, `Finset.mem_booleanDual_iff`,
  `Finset.card_booleanDual`, `Finset.IsUpperSet.booleanDual`,
  `Finset.subset_booleanDual_of_intersecting`,
  `Finset.card_booleanDual_sdiff_of_intersecting`: the Boolean dual
  $\mathcal{A}^\dagger = \{T \subseteq \alpha : \alpha \setminus T \notin \mathcal{A}\}$.
- `BooleanFunction.ofFinset`, `BooleanFunction.fourCoordInf`,
  `BooleanFunction.fourCoordInf_eq_sum_fourierCoeff_sq`,
  `BooleanFunction.fourCoordInf_eq_sum_abs_sub`,
  `BooleanFunction.fourCoordInf_ofFinset_eq_of_isMaxIntersectingFamily`,
  `Finset.fourierMaxWeight`, `Finset.fourierMaxWeight_nonneg`,
  `Finset.sum_fourierMaxWeight_eq_one`, `Finset.sum_fourierMaxWeight_mul_le_sup`,
  `Finset.fourierMaxWeight_top_eq_fourCoordInf`, `Finset.fourierMaxWeight_orderIso`: Boolean-cube
  indicators, factor-$4$ coordinate influences, and Walsh–Fourier maximum-coordinate weights.
-/

public section

namespace Finset

open scoped BigOperators

/-! ### 1. Maximal Intersecting and Antipodal Families -/

section MaxIntersectingAndAntipodal

variable {α : Type*}

/-- A finite set family `ℬ : Finset (Finset α)` is *inclusion-maximal intersecting* if `ℬ` is
intersecting and every intersecting finite family containing `ℬ` equals `ℬ`. -/
def IsMaxIntersectingFamily [DecidableEq α] (ℬ : Finset (Finset α)) : Prop :=
  (ℬ : Set (Finset α)).Intersecting ∧
    ∀ 𝒞 : Finset (Finset α), (𝒞 : Set (Finset α)).Intersecting → ℬ ⊆ 𝒞 → ℬ = 𝒞

/-- Definitional unfolding of `Finset.IsMaxIntersectingFamily`. -/
lemma isMaxIntersectingFamily_def [DecidableEq α] (ℬ : Finset (Finset α)) :
    ℬ.IsMaxIntersectingFamily ↔
      (ℬ : Set (Finset α)).Intersecting ∧
        ∀ 𝒞 : Finset (Finset α), (𝒞 : Set (Finset α)).Intersecting → ℬ ⊆ 𝒞 → ℬ = 𝒞 :=
  Iff.rfl

/-- Characterization of `Finset.IsMaxIntersectingFamily`. -/
@[grind =]
theorem isMaxIntersectingFamily_iff [DecidableEq α] {ℬ : Finset (Finset α)} :
    ℬ.IsMaxIntersectingFamily ↔
      (ℬ : Set (Finset α)).Intersecting ∧
        ∀ 𝒞 : Finset (Finset α), (𝒞 : Set (Finset α)).Intersecting → ℬ ⊆ 𝒞 → ℬ = 𝒞 :=
  Iff.rfl

/-- Every inclusion-maximal intersecting family is intersecting. -/
theorem IsMaxIntersectingFamily.intersecting [DecidableEq α] {ℬ : Finset (Finset α)}
    (hℬ : ℬ.IsMaxIntersectingFamily) : (ℬ : Set (Finset α)).Intersecting :=
  hℬ.1

/-- Any intersecting family containing an inclusion-maximal intersecting family `ℬ` equals `ℬ`. -/
theorem IsMaxIntersectingFamily.eq_of_subset [DecidableEq α] {ℬ 𝒞 : Finset (Finset α)}
    (hℬ : ℬ.IsMaxIntersectingFamily) (h𝒞 : (𝒞 : Set (Finset α)).Intersecting)
    (hsub : ℬ ⊆ 𝒞) : ℬ = 𝒞 :=
  hℬ.2 𝒞 h𝒞 hsub

/-- Every inclusion-maximal intersecting family of finite sets is an upper set. -/
theorem IsMaxIntersectingFamily.isUpperSet [DecidableEq α] {ℬ : Finset (Finset α)}
    (hℬ : ℬ.IsMaxIntersectingFamily) : IsUpperSet (ℬ : Set (Finset α)) :=
  Set.Intersecting.isUpperSet' hℬ.1 hℬ.2

/-- Single-element insertion characterization of `Finset.IsMaxIntersectingFamily`. -/
theorem isMaxIntersectingFamily_iff_insert [DecidableEq α] {ℬ : Finset (Finset α)} :
    ℬ.IsMaxIntersectingFamily ↔
      (ℬ : Set (Finset α)).Intersecting ∧
        ∀ A : Finset α, A ∉ ℬ →
          ¬ ((insert A ℬ : Finset (Finset α)) : Set (Finset α)).Intersecting := by
  refine ⟨fun hℬ ↦ ⟨hℬ.1, fun A hA hins ↦ ?_⟩, fun ⟨hint, hmax⟩ ↦ ⟨hint, fun 𝒞 h𝒞 hsub ↦ ?_⟩⟩
  · have heq := hℬ.2 (insert A ℬ) hins (subset_insert A ℬ)
    exact hA (heq ▸ mem_insert_self A ℬ)
  · by_contra hne
    have hss : ℬ ⊂ 𝒞 := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    obtain ⟨A, hA𝒞, hAℬ⟩ := exists_of_ssubset hss
    exact hmax A hAℬ (h𝒞.mono (coe_subset.mpr (insert_subset_iff.mpr ⟨hA𝒞, hsub⟩)))

/-- Transporting a set family along an equivalence `e : α ≃ β` preserves and reflects
`Finset.IsMaxIntersectingFamily`. -/
theorem isMaxIntersectingFamily_map_equiv {β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (ℬ : Finset (Finset α)) :
    (ℬ.image (Finset.map e.toEmbedding)).IsMaxIntersectingFamily ↔
      ℬ.IsMaxIntersectingFamily := by
  have himg_inter : ∀ ℱ : Finset (Finset α),
      ((ℱ.image (Finset.map e.toEmbedding) : Finset (Finset β)) :
        Set (Finset β)).Intersecting ↔
        (ℱ : Set (Finset α)).Intersecting := by
    intro ℱ
    constructor
    · intro h A hA B hB hdisj
      have hdisj' : Disjoint (A.map e.toEmbedding) (B.map e.toEmbedding) :=
        (disjoint_map e.toEmbedding).mpr hdisj
      exact h (mem_coe.mpr (mem_image_of_mem _ hA))
        (mem_coe.mpr (mem_image_of_mem _ hB)) hdisj'
    · intro h A' hA' B' hB' hdisj
      rcases mem_image.mp (mem_coe.mp hA') with ⟨A, hA, rfl⟩
      rcases mem_image.mp (mem_coe.mp hB') with ⟨B, hB, rfl⟩
      exact h hA hB ((disjoint_map e.toEmbedding).mp hdisj)
  rw [isMaxIntersectingFamily_iff_insert, isMaxIntersectingFamily_iff_insert, himg_inter]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h A hA hins
    have hnot : A.map e.toEmbedding ∉ ℬ.image (Finset.map e.toEmbedding) := by
      rw [mem_image]
      rintro ⟨B, hB, hEq⟩
      exact hA ((map_injective e.toEmbedding hEq) ▸ hB)
    have hins' : ((insert (A.map e.toEmbedding) (ℬ.image (Finset.map e.toEmbedding)) :
        Finset (Finset β)) : Set (Finset β)).Intersecting := by
      rw [← image_insert]
      exact (himg_inter (insert A ℬ)).mpr hins
    exact h (A.map e.toEmbedding) hnot hins'
  · intro h B' hB' hins'
    let A : Finset α := B'.map e.symm.toEmbedding
    have hAB' : A.map e.toEmbedding = B' := by
      ext x
      simp [A]
    have hA : A ∉ ℬ := fun hm ↦ hB' (hAB' ▸ mem_image_of_mem _ hm)
    have hins : ((insert A ℬ : Finset (Finset α)) : Set (Finset α)).Intersecting := by
      rw [← himg_inter (insert A ℬ), image_insert, hAB']
      exact hins'
    exact h A hA hins

end MaxIntersectingAndAntipodal

end Finset

namespace Set

/-- Every intersecting family on a nonempty finite type extends to an inclusion-maximal
intersecting family. -/
theorem Intersecting.exists_isMaxIntersectingFamily {α : Type*} [Finite α] [DecidableEq α]
    [Nonempty α] {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Intersecting) :
    ∃ ℬ : Finset (Finset α), ℱ ⊆ ℬ ∧ ℬ.IsMaxIntersectingFamily := by
  have := Fintype.ofFinite α
  have hnontriv : Nontrivial (Finset α) := by
    obtain ⟨a⟩ := ‹Nonempty α›
    exact ⟨⟨∅, {a}, Finset.empty_ne_singleton a⟩⟩
  obtain ⟨ℬ, hsub, hcard, hint⟩ := hℱ.exists_card_eq
  exact ⟨ℬ, hsub, hint, (Intersecting.is_max_iff_card_eq hint).mpr hcard⟩

end Set

namespace Finset

section AntipodalFamilies

variable {α : Type*}

/-- A finite set family `𝒜 : Finset (Finset α)` is *antipodal* if for every `A : Finset α`,
`𝒜` contains exactly one of `A` and `Aᶜ`. -/
def IsAntipodalFamily [Fintype α] [DecidableEq α] (𝒜 : Finset (Finset α)) : Prop :=
  ∀ A : Finset α, Xor (A ∈ 𝒜) (Aᶜ ∈ 𝒜)

/-- Definitional unfolding of `Finset.IsAntipodalFamily`. -/
lemma isAntipodalFamily_def [Fintype α] [DecidableEq α] (𝒜 : Finset (Finset α)) :
    𝒜.IsAntipodalFamily ↔ ∀ A : Finset α, Xor (A ∈ 𝒜) (Aᶜ ∈ 𝒜) :=
  Iff.rfl

/-- Characterization of `Finset.IsAntipodalFamily`. -/
@[grind =]
theorem isAntipodalFamily_iff [Fintype α] [DecidableEq α] {𝒜 : Finset (Finset α)} :
    𝒜.IsAntipodalFamily ↔ ∀ A : Finset α, Xor (A ∈ 𝒜) (Aᶜ ∈ 𝒜) :=
  Iff.rfl

/-- Equivalence characterization of `Finset.IsAntipodalFamily` via complement non-membership. -/
theorem isAntipodalFamily_iff_mem_iff_notMem_compl [Fintype α] [DecidableEq α]
    {𝒜 : Finset (Finset α)} :
    𝒜.IsAntipodalFamily ↔ ∀ A : Finset α, A ∈ 𝒜 ↔ Aᶜ ∉ 𝒜 := by
  refine forall_congr' fun A ↦ ?_
  by_cases h1 : A ∈ 𝒜 <;> by_cases h2 : Aᶜ ∈ 𝒜 <;> simp [Xor, h1, h2]

/-- Every antipodal family on a nonempty finite type `α` has cardinality `2 ^ (Fintype.card α - 1)`.
-/
theorem IsAntipodalFamily.card_eq_two_pow_pred [Fintype α] [DecidableEq α] [Nonempty α]
    {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜.IsAntipodalFamily) :
    #𝒜 = 2 ^ (Fintype.card α - 1) := by
  have hiff := isAntipodalFamily_iff_mem_iff_notMem_compl.mp h𝒜
  have hdisj : Disjoint 𝒜 𝒜.complFamily := by
    rw [Finset.disjoint_left]
    intro A hA hAc
    rw [mem_complFamily_iff] at hAc
    exact (hiff A).mp hA hAc
  have hunion : 𝒜 ∪ 𝒜.complFamily = Finset.univ := by
    ext A
    simp only [mem_union, mem_complFamily_iff, mem_univ, iff_true]
    by_cases hA : A ∈ 𝒜
    · exact Or.inl hA
    · refine Or.inr ?_
      by_contra hAc
      exact hA ((hiff A).mpr hAc)
  have hsum : #𝒜 + #𝒜.complFamily = 2 ^ Fintype.card α := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_finset]
  rw [card_complFamily, ← Nat.two_mul] at hsum
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos
  have hpow : 2 ^ Fintype.card α = 2 * 2 ^ (Fintype.card α - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  omega

/-- **Characterization of maximal intersecting families**: on a nonempty finite ground type `α`, a
family `ℬ : Finset (Finset α)` is inclusion-maximal intersecting if and only if `ℬ` is an upper
set and antipodal. -/
theorem isMaxIntersectingFamily_iff_isUpperSet_and_isAntipodalFamily [Fintype α] [DecidableEq α]
    [Nonempty α] {ℬ : Finset (Finset α)} :
    ℬ.IsMaxIntersectingFamily ↔ IsUpperSet (ℬ : Set (Finset α)) ∧ ℬ.IsAntipodalFamily := by
  rw [isAntipodalFamily_iff_mem_iff_notMem_compl]
  constructor
  · intro hℬ
    refine ⟨hℬ.isUpperSet, fun A ↦ ⟨fun hA ↦ hℬ.1.compl_notMem hA, fun hAc ↦ ?_⟩⟩
    by_contra hA
    have huniv_ne : (Finset.univ : Finset α) ≠ ∅ := Finset.univ_nonempty.ne_empty
    have huniv_ins : ((insert (Finset.univ : Finset α) ℬ : Finset (Finset α)) :
        Set (Finset α)).Intersecting := by
      rw [coe_insert]
      refine hℬ.1.insert huniv_ne fun B hB hdisj ↦ ?_
      rw [Finset.disjoint_left] at hdisj
      have hBempty : B = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hdisj (mem_univ x) hx
      rw [← Finset.bot_eq_empty] at hBempty
      exact hℬ.1.bot_notMem (hBempty ▸ hB)
    have huniv_mem : (Finset.univ : Finset α) ∈ ℬ :=
      (hℬ.eq_of_subset huniv_ins (subset_insert _ _)) ▸ mem_insert_self _ _
    have hAne : A ≠ ∅ := by
      rintro rfl
      rw [compl_empty] at hAc
      exact hAc huniv_mem
    have hnot_ins := (isMaxIntersectingFamily_iff_insert.mp hℬ).2 A hA
    rw [coe_insert, Set.intersecting_insert] at hnot_ins
    push Not at hnot_ins
    obtain ⟨B, hB, hdisj⟩ := hnot_ins hℬ.1 hAne
    exact hAc (hℬ.isUpperSet (le_compl_iff_disjoint_left.mpr hdisj) hB)
  · rintro ⟨hup, hanti⟩
    refine ⟨?_, ?_⟩
    · intro A hA B hB hdisj
      exact (hanti A).mp hA (hup (le_compl_iff_disjoint_right.mpr hdisj.symm) hB)
    · intro 𝒞 h𝒞 hsub
      refine Subset.antisymm hsub fun A hA ↦ ?_
      by_contra hAnℬ
      have hAc : Aᶜ ∈ ℬ := by
        by_contra hnot
        exact hAnℬ ((hanti A).mpr hnot)
      exact h𝒞.compl_notMem hA (hsub hAc)

/-- Every inclusion-maximal intersecting family on a nonempty finite type `α` has cardinality
`2 ^ (Fintype.card α - 1)`. -/
theorem IsMaxIntersectingFamily.card_eq_two_pow_pred [Fintype α] [DecidableEq α] [Nonempty α]
    {ℬ : Finset (Finset α)} (hℬ : ℬ.IsMaxIntersectingFamily) :
    #ℬ = 2 ^ (Fintype.card α - 1) :=
  (isMaxIntersectingFamily_iff_isUpperSet_and_isAntipodalFamily.mp hℬ).2.card_eq_two_pow_pred

end AntipodalFamilies

/-! ### 2. Boolean Duals of Set Families -/

section BooleanDual

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The *Boolean dual* `𝒜†` of a finite set family `𝒜 : Finset (Finset α)`, defined by
`𝒜† = {T : Finset α | Tᶜ ∉ 𝒜} = Finset.univ \ 𝒜.complFamily`. -/
def booleanDual (𝒜 : Finset (Finset α)) : Finset (Finset α) :=
  Finset.univ \ 𝒜.complFamily

/-- Definitional unfolding of `Finset.booleanDual`. -/
lemma booleanDual_def (𝒜 : Finset (Finset α)) :
    𝒜.booleanDual = Finset.univ \ 𝒜.complFamily := by
  rfl

/-- Membership in `𝒜.booleanDual` holds if and only if `Tᶜ ∉ 𝒜`. -/
@[simp, grind =]
theorem mem_booleanDual_iff {𝒜 : Finset (Finset α)} {T : Finset α} :
    T ∈ 𝒜.booleanDual ↔ Tᶜ ∉ 𝒜 := by
  simp [booleanDual_def]

/-- The cardinality of `𝒜.booleanDual` is `2 ^ Fintype.card α - #𝒜`. -/
theorem card_booleanDual (𝒜 : Finset (Finset α)) :
    #(𝒜.booleanDual) = 2 ^ Fintype.card α - #𝒜 := by
  rw [booleanDual_def, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_finset,
    card_complFamily]

/-- If `𝒜` is an upper set, then its Boolean dual `𝒜.booleanDual` is also an upper set. -/
theorem IsUpperSet.booleanDual {𝒜 : Finset (Finset α)}
    (h𝒜 : IsUpperSet (𝒜 : Set (Finset α))) :
    IsUpperSet (𝒜.booleanDual : Set (Finset α)) := by
  intro A B hAB hA
  rw [mem_coe, mem_booleanDual_iff] at hA ⊢
  exact fun hBc ↦ hA (h𝒜 (compl_subset_compl.mpr hAB) hBc)

/-- If `𝒜` is intersecting, then `𝒜 ⊆ 𝒜.booleanDual`. -/
theorem subset_booleanDual_of_intersecting {𝒜 : Finset (Finset α)}
    (h𝒜 : (𝒜 : Set (Finset α)).Intersecting) :
    𝒜 ⊆ 𝒜.booleanDual := by
  intro T hT
  rw [mem_booleanDual_iff]
  exact h𝒜.compl_notMem hT

/-- For an intersecting family `𝒜`, `#(𝒜.booleanDual \ 𝒜) = 2 ^ Fintype.card α - 2 * #𝒜`. -/
theorem card_booleanDual_sdiff_of_intersecting {𝒜 : Finset (Finset α)}
    (h𝒜 : (𝒜 : Set (Finset α)).Intersecting) :
    #(𝒜.booleanDual \ 𝒜) = 2 ^ Fintype.card α - 2 * #𝒜 := by
  rw [card_sdiff_of_subset (subset_booleanDual_of_intersecting h𝒜), card_booleanDual]
  omega

end BooleanDual

end Finset

/-! ### 3. Boolean-Cube Indicators, Factor-4 Influences, and Max-Coordinate Fourier Weights -/

namespace BooleanFunction

open scoped BigOperators BooleanFunction

section IndicatorAndInfluence

variable {α : Type*}

/-- Real-valued Boolean-cube indicator function `x ↦ 1_{boolSupport x ∈ 𝒜}` of a finite set family
`𝒜 : Finset (Finset α)`. -/
def ofFinset [Fintype α] [DecidableEq α] (𝒜 : Finset (Finset α)) : (α → Bool) → ℝ :=
  fun x ↦ if boolSupport x ∈ 𝒜 then 1 else 0

/-- Definitional unfolding of `BooleanFunction.ofFinset`. -/
lemma ofFinset_def [Fintype α] [DecidableEq α] (𝒜 : Finset (Finset α)) :
    ofFinset 𝒜 = fun x ↦ if boolSupport x ∈ 𝒜 then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `BooleanFunction.ofFinset`. -/
@[simp, grind =]
lemma ofFinset_apply [Fintype α] [DecidableEq α] (𝒜 : Finset (Finset α)) (x : α → Bool) :
    ofFinset 𝒜 x = if boolSupport x ∈ 𝒜 then 1 else 0 := by
  rfl

private lemma boolSupport_boolSupportOrderIso_symm [Fintype α] [DecidableEq α] (T : Finset α) :
    boolSupport ((boolSupportOrderIso α).symm T) = T :=
  (boolSupportOrderIso α).apply_symm_apply T

/-- Evaluation of `BooleanFunction.ofFinset` on the Boolean vector corresponding to `T : Finset α`.
-/
lemma ofFinset_boolSupportOrderIso_symm [Fintype α] [DecidableEq α] (𝒜 : Finset (Finset α))
    (T : Finset α) :
    ofFinset 𝒜 ((boolSupportOrderIso α).symm T) = if T ∈ 𝒜 then 1 else 0 := by
  rw [ofFinset_apply, boolSupport_boolSupportOrderIso_symm]

/-- `BooleanFunction.ofFinset 𝒜` takes values in `{0, 1}`. -/
lemma ofFinset_zero_or_one [Fintype α] [DecidableEq α] (𝒜 : Finset (Finset α)) (x : α → Bool) :
    ofFinset 𝒜 x = 0 ∨ ofFinset 𝒜 x = 1 := by
  by_cases hx : boolSupport x ∈ 𝒜 <;> simp [hx]

/-- Uniform expectation of `BooleanFunction.ofFinset 𝒜` equals `#𝒜 / 2 ^ Fintype.card α`. -/
theorem cubeExpect_ofFinset [Fintype α] [DecidableEq α] (𝒜 : Finset (Finset α)) :
    cubeExpect (ofFinset 𝒜) = (𝒜.card : ℝ) / (2 : ℝ) ^ Fintype.card α := by
  rw [cubeExpect_def]
  congr 1
  trans (∑ T : Finset α, if T ∈ 𝒜 then (1 : ℝ) else 0)
  · convert Fintype.sum_equiv (boolSupportOrderIso α).toEquiv
      (ofFinset 𝒜) (fun T : Finset α ↦ if T ∈ 𝒜 then (1 : ℝ) else 0) fun _ ↦ rfl
  · rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Combinatorial coordinate influence $\mathrm{Inf}_i(f) := 4\,\mathrm{Inf}_i^{\mathrm{spec}}[f]
= \mathbb{E}_x[(f(x) - f(x^{\oplus i}))^2]$, normalized to `[0, 1]` on Boolean-valued functions. -/
noncomputable def fourCoordInf [Fintype α] (i : α) (f : (α → Bool) → ℝ) : ℝ :=
  4 * coordInf i f

/-- Definitional unfolding of `BooleanFunction.fourCoordInf`. -/
lemma fourCoordInf_def [Fintype α] (i : α) (f : (α → Bool) → ℝ) :
    fourCoordInf i f = 4 * coordInf i f := by
  rfl

/-- `BooleanFunction.fourCoordInf` is always nonnegative. -/
theorem fourCoordInf_nonneg [Fintype α] (i : α) (f : (α → Bool) → ℝ) :
    0 ≤ fourCoordInf i f :=
  mul_nonneg (by norm_num) (coordInf_nonneg i f)

/-- Walsh–Fourier expansion of combinatorial coordinate influence:
$\mathrm{Inf}_i(f) = 4 \sum_{S \ni i} \widehat{f}(S)^2$. -/
theorem fourCoordInf_eq_sum_fourierCoeff_sq [Fintype α] [DecidableEq α] (i : α)
    (f : (α → Bool) → ℝ) :
    fourCoordInf i f =
      4 * ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), fourierCoeff f S ^ 2 := by
  rw [fourCoordInf_def, coordInf_eq_sum_fourierCoeff_sq]

private lemma boolSupport_flipCoord [Fintype α] [DecidableEq α] (i : α) (x : α → Bool) :
    boolSupport (flipCoord i x) =
      if i ∈ boolSupport x then (boolSupport x).erase i else insert i (boolSupport x) := by
  ext j
  by_cases hj : j = i
  · subst hj
    by_cases hxi : x j = true <;> simp [flipCoord_def, hxi]
  · simp only [mem_boolSupport_iff, flipCoord_of_ne x hj]
    split_ifs <;> simp [Finset.mem_erase, Finset.mem_insert, hj]

private lemma flipCoord_boolSupportOrderIso_symm [Fintype α] [DecidableEq α]
    (i : α) (T : Finset α) :
    flipCoord i ((boolSupportOrderIso α).symm T) =
      (boolSupportOrderIso α).symm (if i ∈ T then T.erase i else insert i T) := by
  apply boolSupport_inj.mp
  rw [boolSupport_flipCoord, boolSupport_boolSupportOrderIso_symm,
    boolSupport_boolSupportOrderIso_symm]

/-- Combinatorial coordinate-flip formula for `{0, 1}`-valued functions on a nonempty finite
ground type:
$\mathrm{Inf}_i(f) = \frac{1}{2^{n - 1}} \sum_{T \subseteq \alpha \setminus \{i\}}
|f(T \cup \{i\}) - f(T)|$. -/
theorem fourCoordInf_eq_sum_abs_sub [Fintype α] [DecidableEq α] [Nonempty α] (i : α)
    {f : (α → Bool) → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1) :
    fourCoordInf i f =
      (1 / (2 : ℝ) ^ (Fintype.card α - 1)) *
        ∑ T ∈ Finset.univ.filter (fun T : Finset α ↦ i ∉ T),
          |f ((boolSupportOrderIso α).symm (insert i T)) -
            f ((boolSupportOrderIso α).symm T)| := by
  rw [fourCoordInf_def, coordInf_eq_quarter_cubeExpect_sub_flipCoord_sq]
  have h4 : (4 : ℝ) * ((1 / 4 : ℝ) * cubeExpect (fun x ↦ (f x - f (flipCoord i x)) ^ 2)) =
      cubeExpect (fun x ↦ (f x - f (flipCoord i x)) ^ 2) := by ring
  rw [h4, cubeExpect_def]
  let g : Finset α → ℝ := fun T ↦
    (f ((boolSupportOrderIso α).symm T) -
      f (flipCoord i ((boolSupportOrderIso α).symm T))) ^ 2
  have hpart : (∑ T : Finset α, g T) =
      (∑ T ∈ Finset.univ.filter (fun T : Finset α ↦ i ∈ T), g T) +
        (∑ T ∈ Finset.univ.filter (fun T : Finset α ↦ i ∉ T), g T) := by
    simpa only [Finset.filter_not] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset α ↦ i ∈ T) g).symm
  have hin_eq : (∑ T ∈ Finset.univ.filter (fun T : Finset α ↦ i ∈ T), g T) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset α ↦ i ∉ T), g T := by
    refine Finset.sum_bij (fun T _ ↦ T.erase i)
      (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i T⟩)
      (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_)
      (fun U hU ↦ ⟨insert i U, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_insert_self i U⟩,
        Finset.erase_insert (Finset.mem_filter.mp hU).2⟩)
      (fun T hT ↦ ?_)
    · have h1 := Finset.insert_erase (Finset.mem_filter.mp hT₁).2
      have h2 := Finset.insert_erase (Finset.mem_filter.mp hT₂).2
      rw [← h1, ← h2, hEq]
    · have hiT : i ∈ T := (Finset.mem_filter.mp hT).2
      have hni : i ∉ T.erase i := Finset.notMem_erase i T
      simp only [g, flipCoord_boolSupportOrderIso_symm, hiT, ↓reduceIte, hni,
        Finset.insert_erase hiT]
      ring
  have habs : ∀ T ∈ Finset.univ.filter (fun T : Finset α ↦ i ∉ T),
      g T = |f ((boolSupportOrderIso α).symm (insert i T)) -
        f ((boolSupportOrderIso α).symm T)| := by
    intro T hT
    have hni : i ∉ T := (Finset.mem_filter.mp hT).2
    simp only [g, flipCoord_boolSupportOrderIso_symm, hni, ↓reduceIte]
    rcases hf ((boolSupportOrderIso α).symm T) with h | h <;>
      rcases hf ((boolSupportOrderIso α).symm (insert i T)) with h' | h' <;>
      rw [h, h'] <;> norm_num
  have htot : (∑ T : Finset α, g T) =
      2 * ∑ T ∈ Finset.univ.filter (fun T : Finset α ↦ i ∉ T),
        |f ((boolSupportOrderIso α).symm (insert i T)) -
          f ((boolSupportOrderIso α).symm T)| := by
    rw [hpart, hin_eq, ← two_mul, Finset.sum_congr rfl habs]
  have hsum_cube :
      (@Finset.univ (α → Bool) BooleanFunction.instFintypeBoolCube).sum
        (fun x ↦ (f x - f (flipCoord i x)) ^ 2) = ∑ T : Finset α, g T := by
    convert Fintype.sum_equiv (boolSupportOrderIso α).toEquiv _ g fun x ↦ ?_
    dsimp only [g]
    change (f x - f (flipCoord i x)) ^ 2 =
      (f ((boolSupportOrderIso α).symm ((boolSupportOrderIso α) x)) -
        f (flipCoord i ((boolSupportOrderIso α).symm ((boolSupportOrderIso α) x)))) ^ 2
    rw [(boolSupportOrderIso α).symm_apply_apply]
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos
  have hpow : (2 : ℝ) ^ Fintype.card α = 2 * (2 : ℝ) ^ (Fintype.card α - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  change (@Finset.univ (α → Bool) BooleanFunction.instFintypeBoolCube).sum
      (fun x ↦ (f x - f (flipCoord i x)) ^ 2) / (2 : ℝ) ^ Fintype.card α = _
  rw [hsum_cube, htot, hpow]
  ring

/-- Exact star-cardinality formula for the coordinate influence of a maximal intersecting family:
$\mathrm{Inf}_k(\mathbf{1}_{\mathcal{B}}) = \frac{|\mathcal{B}(k)|}{2^{n - 2}} - 1$. -/
theorem fourCoordInf_ofFinset_eq_of_isMaxIntersectingFamily [Fintype α] [DecidableEq α]
    [Nonempty α] {ℬ : Finset (Finset α)} (hℬ : ℬ.IsMaxIntersectingFamily) (k : α) :
    fourCoordInf k (ofFinset ℬ) =
      ((ℬ.starAt {k}).card : ℝ) / (2 : ℝ) ^ ((Fintype.card α : ℤ) - 2) - 1 := by
  rw [fourCoordInf_eq_sum_abs_sub k (ofFinset_zero_or_one ℬ)]
  have hup := hℬ.isUpperSet
  have hsub_eq : ∀ T ∈ Finset.univ.filter (fun T : Finset α ↦ k ∉ T),
      |ofFinset ℬ ((boolSupportOrderIso α).symm (insert k T)) -
        ofFinset ℬ ((boolSupportOrderIso α).symm T)| =
      (if insert k T ∈ ℬ then (1 : ℝ) else 0) - (if T ∈ ℬ then (1 : ℝ) else 0) := by
    intro T _
    simp only [ofFinset_boolSupportOrderIso_symm]
    by_cases hT : T ∈ ℬ
    · have hkT : insert k T ∈ ℬ := hup (Finset.subset_insert k T) hT
      simp [hT, hkT]
    · by_cases hkT : insert k T ∈ ℬ <;> simp [hT, hkT]
  rw [Finset.sum_congr rfl hsub_eq, Finset.sum_sub_distrib]
  have hsum1 : (∑ T ∈ Finset.univ.filter (fun T : Finset α ↦ k ∉ T),
      if insert k T ∈ ℬ then (1 : ℝ) else 0) = ((ℬ.starAt {k}).card : ℝ) := by
    rw [Finset.sum_boole]
    congr 1
    refine Finset.card_nbij (fun T ↦ insert k T)
      (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_) (fun A hA ↦ ?_)
    · obtain ⟨_, hmem⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_starAt.mpr
        ⟨hmem, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self k T)⟩
    · have h1 := Finset.erase_insert (Finset.mem_filter.mp (Finset.mem_filter.mp hT₁).1).2
      have h2 := Finset.erase_insert (Finset.mem_filter.mp (Finset.mem_filter.mp hT₂).1).2
      have hEr : (insert k T₁).erase k = (insert k T₂).erase k := congrArg (fun S ↦ S.erase k) hEq
      rwa [h1, h2] at hEr
    · obtain ⟨hAℬ, hkA⟩ := Finset.mem_starAt.mp (Finset.mem_coe.mp hA)
      have hk : k ∈ A := Finset.singleton_subset_iff.mp hkA
      exact ⟨A.erase k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.notMem_erase k A⟩,
        (Finset.insert_erase hk).symm ▸ hAℬ⟩, Finset.insert_erase hk⟩
  have hpartℬ : (ℬ.starAt {k}).card + (ℬ.filter (fun T : Finset α ↦ k ∉ T)).card = ℬ.card := by
    rw [Finset.starAt_def]
    simp only [Finset.singleton_subset_iff]
    exact Finset.card_filter_add_card_filter_not (s := ℬ) (fun T : Finset α ↦ k ∈ T)
  have hsum2 : (∑ T ∈ Finset.univ.filter (fun T : Finset α ↦ k ∉ T),
      if T ∈ ℬ then (1 : ℝ) else 0) = (ℬ.card : ℝ) - ((ℬ.starAt {k}).card : ℝ) := by
    rw [Finset.sum_boole]
    have hfilt : (Finset.univ.filter (fun T : Finset α ↦ k ∉ T)).filter (fun T ↦ T ∈ ℬ) =
        ℬ.filter (fun T : Finset α ↦ k ∉ T) := by
      ext T
      simp [and_comm]
    rw [hfilt]
    have hle : (ℬ.starAt {k}).card ≤ ℬ.card := Finset.card_starAt_le_card ℬ {k}
    have hnat : (ℬ.filter (fun T : Finset α ↦ k ∉ T)).card = ℬ.card - (ℬ.starAt {k}).card := by
      omega
    rw [hnat, Nat.cast_sub hle]
  rw [hsum1, hsum2, hℬ.card_eq_two_pow_pred]
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos
  have hzpow : (2 : ℝ) ^ (Fintype.card α - 1) =
      2 * (2 : ℝ) ^ ((Fintype.card α : ℤ) - 2) := by
    have hexp : ((Fintype.card α - 1 : ℕ) : ℤ) = 1 + ((Fintype.card α : ℤ) - 2) := by omega
    rw [← zpow_natCast (2 : ℝ), hexp, zpow_add₀ (by norm_num), zpow_one]
  have hne0 : (2 : ℝ) ^ ((Fintype.card α : ℤ) - 2) ≠ 0 := by positivity
  rw [Nat.cast_pow, Nat.cast_ofNat, hzpow]
  field_simp [hne0]
  ring

/-- Natural-power specialization of
`BooleanFunction.fourCoordInf_ofFinset_eq_of_isMaxIntersectingFamily` when `2 ≤ Fintype.card α`. -/
theorem fourCoordInf_ofFinset_eq_of_two_le_card [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) {ℬ : Finset (Finset α)} (hℬ : ℬ.IsMaxIntersectingFamily)
    (k : α) :
    fourCoordInf k (ofFinset ℬ) =
      ((ℬ.starAt {k}).card : ℝ) / (2 : ℝ) ^ (Fintype.card α - 2) - 1 := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  rw [fourCoordInf_ofFinset_eq_of_isMaxIntersectingFamily hℬ k]
  have hexp : ((Fintype.card α : ℤ) - 2) = ((Fintype.card α - 2 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast]

end IndicatorAndInfluence

end BooleanFunction

namespace Finset

open scoped BigOperators BooleanFunction

/-! ### 4. Walsh–Fourier Maximum-Coordinate Weights -/

section FourierMaxWeight

private lemma max_eq_coe_iff_mem_and_le {α : Type*} [LinearOrder α] (S : Finset α) (i : α) :
    S.max = (i : WithBot α) ↔ i ∈ S ∧ ∀ j ∈ S, j ≤ i := by
  constructor
  · intro h
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      simp at h
    obtain ⟨m, hm⟩ := Finset.max_of_nonempty hne
    rw [hm] at h
    have hmi : m = i := WithBot.coe_eq_coe.mp h
    subst hmi
    exact ⟨Finset.mem_of_max hm, fun j hj ↦ Finset.le_max_of_eq hj hm⟩
  · rintro ⟨hi, hle⟩
    exact le_antisymm (Finset.max_le fun j hj ↦ WithBot.coe_le_coe.mpr (hle j hj))
      (Finset.le_max hi)

/-- Walsh–Fourier maximum-coordinate weight
$\lambda_i(\mathcal{B}) := 4 \sum_{\emptyset \ne S \subseteq \alpha,\, \max S = i}
\widehat{\mathbf{1}_{\mathcal{B}}}(S)^2$
associated with a family `ℬ : Finset (Finset α)` and linear order on `α`. -/
noncomputable def fourierMaxWeight {α : Type*} [Fintype α] [LinearOrder α]
    (ℬ : Finset (Finset α)) (i : α) : ℝ :=
  4 * ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ S.max = (i : WithBot α)),
    BooleanFunction.fourierCoeff (BooleanFunction.ofFinset ℬ) S ^ 2

/-- Definitional unfolding of `Finset.fourierMaxWeight`. -/
lemma fourierMaxWeight_def {α : Type*} [Fintype α] [LinearOrder α]
    (ℬ : Finset (Finset α)) (i : α) :
    fourierMaxWeight ℬ i =
      4 * ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ S.max = (i : WithBot α)),
        BooleanFunction.fourierCoeff (BooleanFunction.ofFinset ℬ) S ^ 2 := by
  rfl

/-- Every Walsh–Fourier maximum-coordinate weight `fourierMaxWeight ℬ i` is nonnegative. -/
theorem fourierMaxWeight_nonneg {α : Type*} [Fintype α] [LinearOrder α]
    (ℬ : Finset (Finset α)) (i : α) :
    0 ≤ fourierMaxWeight ℬ i := by
  rw [fourierMaxWeight_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun S _ ↦ sq_nonneg _)

/-- For any inclusion-maximal intersecting family `ℬ` on a nonempty finite linear order `α`, the
Walsh–Fourier maximum-coordinate weights sum to `1`: `∑ i : α, fourierMaxWeight ℬ i = 1`. -/
theorem sum_fourierMaxWeight_eq_one {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    {ℬ : Finset (Finset α)} (hℬ : ℬ.IsMaxIntersectingFamily) :
    ∑ i : α, fourierMaxWeight ℬ i = 1 := by
  let f := BooleanFunction.ofFinset ℬ
  simp only [fourierMaxWeight_def, ← Finset.mul_sum]
  have hpart : (∑ i : α, ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ S.max = (i : WithBot α)),
      BooleanFunction.fourierCoeff f S ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ S.Nonempty),
        BooleanFunction.fourierCoeff f S ^ 2 := by
    let unbotMax : Finset α → α := fun S ↦ match S.max with
      | ⊥ => Classical.arbitrary α
      | (a : α) => a
    have hsum_eq : (∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ S.Nonempty),
        BooleanFunction.fourierCoeff f S ^ 2) =
        ∑ i : α, ∑ S ∈ (Finset.univ.filter (fun S : Finset α ↦ S.Nonempty)).filter
          (fun S : Finset α ↦ S.max = (i : WithBot α)),
          BooleanFunction.fourierCoeff f S ^ 2 := by
      refine (Finset.sum_fiberwise_of_maps_to (g := unbotMax)
        (fun _ _ ↦ Finset.mem_univ _) _).symm.trans ?_
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hSne, hunb⟩
        obtain ⟨j, hj⟩ := Finset.max_of_nonempty hSne
        have hj' : unbotMax S = j := by simp [unbotMax, hj]
        have hji : j = i := hj'.symm.trans hunb
        exact ⟨hSne, hj.trans (congrArg WithBot.some hji)⟩
      · rintro ⟨hSne, hmax⟩
        exact ⟨hSne, by simp [unbotMax, hmax]⟩
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne] at h
    simp at h
  rw [hpart, ← BooleanFunction.cubeVar_eq_sum_fourierCoeff_sq, BooleanFunction.cubeVar_eq_sub]
  have hsq : (fun x : α → Bool ↦ f x ^ 2) = f := funext fun x ↦ by
    change BooleanFunction.ofFinset ℬ x ^ 2 = BooleanFunction.ofFinset ℬ x
    rcases BooleanFunction.ofFinset_zero_or_one ℬ x with h | h <;> rw [h] <;> norm_num
  have hexp : BooleanFunction.cubeExpect f = 1 / 2 := by
    rw [BooleanFunction.cubeExpect_ofFinset, hℬ.card_eq_two_pow_pred]
    have hpos : 1 ≤ Fintype.card α := Fintype.card_pos
    have hpow : (2 : ℝ) ^ Fintype.card α = 2 * (2 : ℝ) ^ (Fintype.card α - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    have hne0 : (2 : ℝ) ^ (Fintype.card α - 1) ≠ 0 := by positivity
    rw [Nat.cast_pow, Nat.cast_ofNat, hpow]
    field_simp [hne0]
  rw [hsq, hexp]
  norm_num

/-- Convex-combination upper bound: for any maximal intersecting family `ℬ` on a nonempty finite
linear order `α` and any weight `ω : Finset α → ℝ`, the `fourierMaxWeight`-weighted
average of star sums is at most the maximum star sum over `i : α`. -/
theorem sum_fourierMaxWeight_mul_le_sup {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    {ℬ : Finset (Finset α)} (hℬ : ℬ.IsMaxIntersectingFamily) (ω : Finset α → ℝ) :
    ∑ i : α, fourierMaxWeight ℬ i * ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : α ↦ ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : α ↦ ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S)
  calc
    ∑ i : α, fourierMaxWeight ℬ i * ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S
        ≤ ∑ i : α, fourierMaxWeight ℬ i * M := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j : α ↦
              ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ j ∈ S), ω S) hi)
            (fourierMaxWeight_nonneg ℬ i)
    _ = (∑ i : α, fourierMaxWeight ℬ i) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [sum_fourierMaxWeight_eq_one hℬ, one_mul]

/-- If `z : α` is the maximum element of `α`, then `fourierMaxWeight ℬ z` equals the coordinate
influence `BooleanFunction.fourCoordInf z (BooleanFunction.ofFinset ℬ)`. -/
theorem fourierMaxWeight_top_eq_fourCoordInf {α : Type*} [Fintype α] [LinearOrder α]
    (ℬ : Finset (Finset α)) {z : α} (hz : ∀ j : α, j ≤ z) :
    fourierMaxWeight ℬ z = BooleanFunction.fourCoordInf z (BooleanFunction.ofFinset ℬ) := by
  rw [fourierMaxWeight_def, BooleanFunction.fourCoordInf_eq_sum_fourierCoeff_sq]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, max_eq_coe_iff_mem_and_le]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j _ ↦ hz j⟩⟩

/-- Order isomorphisms preserve `Finset.fourierMaxWeight`. -/
theorem fourierMaxWeight_orderIso {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] (e : α ≃o β) (ℬ : Finset (Finset α)) (i : α) :
    fourierMaxWeight (ℬ.image (Finset.map e.toEmbedding)) (e i) = fourierMaxWeight ℬ i := by
  have he_symm : ∀ b : β, e.symm.toEmbedding b = e.symm b := fun _ ↦ rfl
  have he_fwd : ∀ a : α, e.toEmbedding a = e a := fun _ ↦ rfl
  simp only [fourierMaxWeight_def]
  congr 1
  refine Finset.sum_bij (fun T _ ↦ T.map e.symm.toEmbedding)
    (fun T hT ↦ ?_) (fun T₁ _ T₂ _ hEq ↦ ?_)
    (fun S hS ↦ ?_) (fun T _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, max_eq_coe_iff_mem_and_le,
      Finset.mem_map] at hT ⊢
    refine ⟨⟨e i, hT.1, by simp⟩, fun a ha ↦ ?_⟩
    rcases ha with ⟨y, hy, rfl⟩
    simp only [he_symm]
    rw [← e.symm_apply_apply i]
    exact e.symm.monotone (hT.2 y hy)
  · exact Finset.map_injective e.symm.toEmbedding hEq
  · refine ⟨S.map e.toEmbedding, ?_, by ext a; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, max_eq_coe_iff_mem_and_le,
      Finset.mem_map] at hS ⊢
    refine ⟨⟨i, hS.1, rfl⟩, fun b hb ↦ ?_⟩
    rcases hb with ⟨a, ha, rfl⟩
    simp only [he_fwd]
    exact e.monotone (hS.2 a ha)
  · congr 1
    simp only [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def,
      BooleanFunction.cubeExpect_def, Fintype.card_congr e.toEquiv.symm]
    congr 1
    let φ : (β → Bool) ≃ (α → Bool) := Equiv.piCongrLeft' (fun _ ↦ Bool) e.symm
    convert Fintype.sum_equiv φ _ _ fun y ↦ ?_
    have hsupp : BooleanFunction.boolSupport (φ y) =
        (BooleanFunction.boolSupport y).map e.symm.toEmbedding := by
      ext a
      obtain ⟨b, rfl⟩ := e.symm.surjective a
      simp [φ, Equiv.piCongrLeft'_apply]
    have hmem : BooleanFunction.boolSupport y ∈ ℬ.image (Finset.map e.toEmbedding) ↔
        BooleanFunction.boolSupport (φ y) ∈ ℬ := by
      rw [hsupp, Finset.mem_image]
      constructor
      · rintro ⟨U, hU, hEq⟩
        have hUeq : U = (BooleanFunction.boolSupport y).map e.symm.toEmbedding := by
          ext a
          rw [← hEq]
          simp
        exact hUeq ▸ hU
      · intro hU
        refine ⟨(BooleanFunction.boolSupport y).map e.symm.toEmbedding, hU, ?_⟩
        ext b
        simp
    have hwalsh : BooleanFunction.walshChar T y =
        BooleanFunction.walshChar (T.map e.symm.toEmbedding) (φ y) := by
      simp only [BooleanFunction.walshChar_def, Finset.prod_map]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      simp [φ, Equiv.piCongrLeft'_apply]
    simp only [BooleanFunction.ofFinset_apply, hmem, hwalsh]

end FourierMaxWeight

end Finset

end
