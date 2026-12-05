module

public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Central Hyperplane Arrangements, Dual Projective Lines, and Rank-Two Flats

This module develops the linear-algebraic and combinatorial foundations of finite central
hyperplane arrangements in an arbitrary vector space `V` over a field `K`, parameterized without
multiplicity as finite subsets `A : Finset (ℙ K (Module.Dual K V))` of the dual projective space.

No finite-dimensionality assumption on `V` and no `DecidableEq` hypotheses are imposed in public
signatures: every point `H : ℙ K (Module.Dual K V)` spans a one-dimensional subspace
`H.submodule ≤ Module.Dual K V` whose dual coannihilator `H.hyperplane ≤ V` has codimension one,
and every pair of distinct points spans a two-dimensional subspace `lineSpan H₁ H₂` of
`Module.Dual K V` corresponding to a codimension-two intersection of hyperplanes.

## Main declarations

* `PaperLib.Projectivization.hyperplane`: the codimension-one central hyperplane
  `H.submodule.dualCoannihilator ≤ V` cut out by `H : ℙ K (Module.Dual K V)`.
* `PaperLib.Projectivization.finrank_quotient_hyperplane`:
  `Module.finrank K (V ⧸ hyperplane H) = 1`.
* `PaperLib.Projectivization.hyperplane_injective`: `hyperplane` is injective on
  `ℙ K (Module.Dual K V)`.
* `PaperLib.Projectivization.lineSpan`: the subspace `H₁.submodule ⊔ H₂.submodule` of
  `Module.Dual K V`, which has dimension `2` whenever `H₁ ≠ H₂`
  (`PaperLib.Projectivization.finrank_lineSpan_of_ne`).
* `PaperLib.Projectivization.localizedArrangement`: the subarrangement `{H ∈ A | H.submodule ≤ W}`
  of hyperplanes containing `W.dualCoannihilator`.
* `PaperLib.Projectivization.rankTwoFlats`: the finite set of rank-two flats `lineSpan H₁ H₂`
  spanned by distinct pairs in `A`, characterized intrinsically by
  `PaperLib.Projectivization.mem_rankTwoFlats_iff`.
* `PaperLib.Projectivization.existsUnique_mem_rankTwoFlats`: every pair of distinct hyperplanes in
  `A` lies in a unique rank-two flat of `A`.
* `PaperLib.Projectivization.simpleRankTwoFlats`,
  `PaperLib.Projectivization.multipleRankTwoFlats`: the disjoint simple (`|A_X| = 2`) and
  multiple (`|A_X| ≥ 3`) strata partitioning `rankTwoFlats A`
  (`PaperLib.Projectivization.disjoint_simpleRankTwoFlats_multipleRankTwoFlats`,
  `PaperLib.Projectivization.card_simpleRankTwoFlats_add_card_multipleRankTwoFlats`).
* `PaperLib.Projectivization.secondWhitneyNumber`: the unsigned second Whitney number,
  `∑ X ∈ rankTwoFlats A, ((localizedArrangement A X).card - 1)`.
* `PaperLib.Projectivization.choose_two_card_eq_sum_rankTwoFlats`,
  `PaperLib.Projectivization.secondWhitneyNumber_add_sum_multipleRankTwoFlats_eq`,
  `PaperLib.Projectivization.choose_two_sub_secondWhitneyNumber_eq`,
  `PaperLib.Projectivization.secondWhitneyNumber_le_choose_two_card`,
  `PaperLib.Projectivization.secondWhitneyNumber_eq_choose_two_card_iff`: pair-counting binomial
  identities, upper bound, and equality characterization over rank-two and multiple rank-two flats.

## References

* P. Orlik and H. Terao, *Arrangements of Hyperplanes*, Grundlehren der mathematischen
  Wissenschaften 300, Springer-Verlag, Berlin, 1992 (DOI: `10.1007/978-3-662-02772-1`).
* S. Papadima and A. I. Suciu, *When does the associated graded Lie algebra of an arrangement group
  decompose?*, Comment. Math. Helv. 81 (2006), 859–875 (DOI: `10.4171/cmh/77`).
-/

public section

namespace PaperLib.Projectivization

open scoped LinearAlgebra.Projectivization
open _root_.Projectivization (mk submodule_mk submodule_injective mk_eq_mk_iff')

section Arrangement

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-! ### Central hyperplanes from dual projective points -/

/-- The central hyperplane in `V` cut out by a projective linear functional
`H : ℙ K (Module.Dual K V)`, defined as the dual coannihilator of the line `H.submodule`. -/
def hyperplane (H : ℙ K (Module.Dual K V)) : Submodule K V :=
  H.submodule.dualCoannihilator

/-- Definitional unfolding of `PaperLib.Projectivization.hyperplane`. -/
lemma hyperplane_def (H : ℙ K (Module.Dual K V)) :
    hyperplane H = H.submodule.dualCoannihilator := by rfl

/-- A vector lies in `hyperplane H` if and only if every linear functional in `H.submodule`
vanishes on it. -/
@[grind =]
theorem mem_hyperplane_iff {H : ℙ K (Module.Dual K V)} {v : V} :
    v ∈ hyperplane H ↔ ∀ φ ∈ H.submodule, φ v = 0 :=
  Submodule.mem_dualCoannihilator v

/-- The central hyperplane cut out by `mk K α hα` is the kernel of `α`. -/
@[simp]
theorem hyperplane_mk {α : Module.Dual K V} (hα : α ≠ 0) :
    hyperplane (mk K α hα) = LinearMap.ker α := by
  ext v
  rw [mem_hyperplane_iff, submodule_mk, LinearMap.mem_ker]
  refine ⟨fun h ↦ h α (Submodule.mem_span_singleton_self α), fun hv φ hφ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hφ
  rw [LinearMap.smul_apply, hv, smul_zero]

/-- A vector lies in `hyperplane H` if and only if the chosen nonzero representative `H.rep`
vanishes on it. -/
theorem mem_hyperplane_iff_rep {H : ℙ K (Module.Dual K V)} {v : V} :
    v ∈ hyperplane H ↔ H.rep v = 0 := by
  conv_lhs => rw [← H.mk_rep]
  rw [hyperplane_mk, LinearMap.mem_ker]

/-- Every central hyperplane cut out by a point of `ℙ K (Module.Dual K V)` has codimension one
in `V`, without assuming `V` is finite-dimensional. -/
theorem finrank_quotient_hyperplane (H : ℙ K (Module.Dual K V)) :
    Module.finrank K (V ⧸ hyperplane H) = 1 := by
  rw [hyperplane_def,
    (LinearEquiv.ofBijective _
      (Subspace.quotDualCoannihilatorToDual_bijective H.submodule)).finrank_eq,
    Subspace.dual_finrank_eq (K := K) (V := H.submodule), H.finrank_submodule]

/-- Distinct points of the dual projective space `ℙ K (Module.Dual K V)` cut out distinct central
hyperplanes in `V`. -/
theorem hyperplane_injective : Function.Injective (hyperplane (K := K) (V := V)) := by
  intro H₁ H₂ h
  apply submodule_injective
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := H₁.submodule),
    ← Subspace.dualCoannihilator_dualAnnihilator_eq (W := H₂.submodule),
    ← hyperplane_def, ← hyperplane_def, h]

/-- Two projective points cut out the same central hyperplane if and only if they are equal. -/
@[simp]
theorem hyperplane_eq_iff {H₁ H₂ : ℙ K (Module.Dual K V)} :
    hyperplane H₁ = hyperplane H₂ ↔ H₁ = H₂ := hyperplane_injective.eq_iff

/-! ### Dual projective lines -/

/-- The subspace of `Module.Dual K V` spanned by two projective points `H₁` and `H₂`, forming a
dual projective line when `H₁ ≠ H₂`. -/
def lineSpan (H₁ H₂ : ℙ K (Module.Dual K V)) : Submodule K (Module.Dual K V) :=
  H₁.submodule ⊔ H₂.submodule

/-- Definitional unfolding of `PaperLib.Projectivization.lineSpan`. -/
lemma lineSpan_def (H₁ H₂ : ℙ K (Module.Dual K V)) :
    lineSpan H₁ H₂ = H₁.submodule ⊔ H₂.submodule := by rfl

/-- The dual span `lineSpan H₁ H₂` is symmetric in `H₁` and `H₂`. -/
theorem lineSpan_comm (H₁ H₂ : ℙ K (Module.Dual K V)) : lineSpan H₁ H₂ = lineSpan H₂ H₁ :=
  sup_comm H₁.submodule H₂.submodule

/-- The dual span of a projective point with itself is its defining one-dimensional subspace. -/
@[simp]
theorem lineSpan_self (H : ℙ K (Module.Dual K V)) : lineSpan H H = H.submodule :=
  sup_idem H.submodule

/-- The left projective point's line is contained in `lineSpan H₁ H₂`. -/
theorem submodule_le_lineSpan_left (H₁ H₂ : ℙ K (Module.Dual K V)) :
    H₁.submodule ≤ lineSpan H₁ H₂ := le_sup_left

/-- The right projective point's line is contained in `lineSpan H₁ H₂`. -/
theorem submodule_le_lineSpan_right (H₁ H₂ : ℙ K (Module.Dual K V)) :
    H₂.submodule ≤ lineSpan H₁ H₂ := le_sup_right

/-- The dual span of any two projective points is finite-dimensional over `K`. -/
instance instModuleFiniteLineSpan (H₁ H₂ : ℙ K (Module.Dual K V)) :
    Module.Finite K (lineSpan H₁ H₂) :=
  Submodule.finiteDimensional_sup H₁.submodule H₂.submodule

/-- Two distinct points in `ℙ K (Module.Dual K V)` span a `2`-dimensional subspace of
`Module.Dual K V`. -/
theorem finrank_lineSpan_of_ne {H₁ H₂ : ℙ K (Module.Dual K V)} (hne : H₁ ≠ H₂) :
    Module.finrank K (lineSpan H₁ H₂) = 2 := by
  have hlt : H₁.submodule ⊓ H₂.submodule < H₁.submodule := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ hne (submodule_injective ?_)
    exact Submodule.eq_of_le_of_finrank_eq (inf_eq_left.mp heq)
      (H₁.finrank_submodule.trans H₂.finrank_submodule.symm)
  have hinf : Module.finrank K ↑(H₁.submodule ⊓ H₂.submodule) < 1 :=
    H₁.finrank_submodule ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq H₁.submodule H₂.submodule
  rw [← lineSpan_def, H₁.finrank_submodule, H₂.finrank_submodule] at hsum
  omega

/-- The dual coannihilator of `lineSpan H₁ H₂` is the intersection of the central hyperplanes
`hyperplane H₁` and `hyperplane H₂`. -/
theorem dualCoannihilator_lineSpan (H₁ H₂ : ℙ K (Module.Dual K V)) :
    (lineSpan H₁ H₂).dualCoannihilator = hyperplane H₁ ⊓ hyperplane H₂ :=
  Submodule.dualCoannihilator_sup_eq H₁.submodule H₂.submodule

/-! ### Localized subarrangements -/

/-- The localization of a finite arrangement `A` at a dual subspace `W ≤ Module.Dual K V`,
consisting of all `H ∈ A` whose defining line lies in `W`. -/
noncomputable def localizedArrangement (A : Finset (ℙ K (Module.Dual K V)))
    (W : Submodule K (Module.Dual K V)) : Finset (ℙ K (Module.Dual K V)) := by
  classical exact A.filter fun H ↦ H.submodule ≤ W

/-- Definitional unfolding of `PaperLib.Projectivization.localizedArrangement`. -/
lemma localizedArrangement_def (A : Finset (ℙ K (Module.Dual K V)))
    (W : Submodule K (Module.Dual K V)) :
    localizedArrangement A W =
      @Finset.filter _ (fun H ↦ H.submodule ≤ W) (Classical.decPred _) A := by
  ext H; simp [localizedArrangement]

/-- Membership in `localizedArrangement A W` holds if and only if `H ∈ A` and
`H.submodule ≤ W`. -/
@[grind =]
theorem mem_localizedArrangement_iff {A : Finset (ℙ K (Module.Dual K V))}
    {W : Submodule K (Module.Dual K V)} {H : ℙ K (Module.Dual K V)} :
    H ∈ localizedArrangement A W ↔ H ∈ A ∧ H.submodule ≤ W := by
  simp [localizedArrangement]

/-- For a finite-dimensional dual subspace `W`, a hyperplane `H ∈ A` belongs to the localized
arrangement at `W` if and only if `hyperplane H` contains the flat `W.dualCoannihilator`. -/
theorem mem_localizedArrangement_iff_hyperplane {A : Finset (ℙ K (Module.Dual K V))}
    {W : Submodule K (Module.Dual K V)} [Module.Finite K W] {H : ℙ K (Module.Dual K V)} :
    H ∈ localizedArrangement A W ↔ H ∈ A ∧ W.dualCoannihilator ≤ hyperplane H := by
  rw [mem_localizedArrangement_iff, hyperplane_def,
    ← Submodule.le_dualAnnihilator_iff_le_dualCoannihilator,
    Subspace.dualCoannihilator_dualAnnihilator_eq]

/-- Every localized subarrangement is a subset of the ambient arrangement `A`. -/
theorem localizedArrangement_subset (A : Finset (ℙ K (Module.Dual K V)))
    (W : Submodule K (Module.Dual K V)) : localizedArrangement A W ⊆ A :=
  fun _ hH ↦ (mem_localizedArrangement_iff.mp hH).1

/-- The localization of the empty arrangement at any dual subspace is empty. -/
@[simp]
theorem localizedArrangement_empty (W : Submodule K (Module.Dual K V)) :
    localizedArrangement (∅ : Finset (ℙ K (Module.Dual K V))) W = ∅ := by
  ext H; simp [mem_localizedArrangement_iff]

/-! ### Rank-two flats and pair-incidence uniqueness -/

/-- The finite set of rank-two flats of `A`, represented canonically in dual form as the
`2`-dimensional subspaces `lineSpan H₁ H₂ ≤ Module.Dual K V` spanned by distinct pairs in `A`. -/
noncomputable def rankTwoFlats (A : Finset (ℙ K (Module.Dual K V))) :
    Finset (Submodule K (Module.Dual K V)) := by
  classical exact A.offDiag.image fun p ↦ lineSpan p.1 p.2

/-- Definitional unfolding of `PaperLib.Projectivization.rankTwoFlats`. -/
lemma rankTwoFlats_def (A : Finset (ℙ K (Module.Dual K V))) :
    rankTwoFlats A =
      @Finset.image _ _ (Classical.decEq _) (fun p ↦ lineSpan p.1 p.2) A.offDiag := by
  ext X; simp [rankTwoFlats]

private lemma mem_rankTwoFlats_iff_exists {A : Finset (ℙ K (Module.Dual K V))}
    {X : Submodule K (Module.Dual K V)} :
    X ∈ rankTwoFlats A ↔ ∃ H₁ ∈ A, ∃ H₂ ∈ A, H₁ ≠ H₂ ∧ lineSpan H₁ H₂ = X := by
  simp only [rankTwoFlats, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb, hne⟩, hX⟩ ↦ ⟨a, ha, b, hb, hne, hX⟩,
    fun ⟨a, ha, b, hb, hne, hX⟩ ↦ ⟨a, b, ⟨ha, hb, hne⟩, hX⟩⟩

/-- The empty arrangement has no rank-two flats. -/
@[simp]
theorem rankTwoFlats_empty : rankTwoFlats (∅ : Finset (ℙ K (Module.Dual K V))) = ∅ := by
  simp [rankTwoFlats]

/-- The dual line spanned by any two distinct elements of `A` is a rank-two flat of `A`. -/
theorem lineSpan_mem_rankTwoFlats {A : Finset (ℙ K (Module.Dual K V))}
    {H₁ H₂ : ℙ K (Module.Dual K V)} (h₁ : H₁ ∈ A) (h₂ : H₂ ∈ A) (hne : H₁ ≠ H₂) :
    lineSpan H₁ H₂ ∈ rankTwoFlats A :=
  mem_rankTwoFlats_iff_exists.mpr ⟨H₁, h₁, H₂, h₂, hne, rfl⟩

/-- Every rank-two flat of `A` is finite-dimensional over `K`. -/
theorem finite_of_mem_rankTwoFlats {A : Finset (ℙ K (Module.Dual K V))}
    {X : Submodule K (Module.Dual K V)} (hX : X ∈ rankTwoFlats A) : Module.Finite K X := by
  rcases mem_rankTwoFlats_iff_exists.mp hX with ⟨_, -, _, -, -, rfl⟩; infer_instance

/-- Every rank-two flat of `A` has `K`-dimension `2`. -/
theorem finrank_of_mem_rankTwoFlats {A : Finset (ℙ K (Module.Dual K V))}
    {X : Submodule K (Module.Dual K V)} (hX : X ∈ rankTwoFlats A) : Module.finrank K X = 2 := by
  rcases mem_rankTwoFlats_iff_exists.mp hX with ⟨_, -, _, -, hne, rfl⟩
  exact finrank_lineSpan_of_ne hne

/-- Every rank-two flat of `A` contains at least two elements of `A` in its localization. -/
theorem two_le_card_localizedArrangement_of_mem_rankTwoFlats
    {A : Finset (ℙ K (Module.Dual K V))} {X : Submodule K (Module.Dual K V)}
    (hX : X ∈ rankTwoFlats A) : 2 ≤ (localizedArrangement A X).card := by
  rcases mem_rankTwoFlats_iff_exists.mp hX with ⟨H₁, h₁, H₂, h₂, hne, rfl⟩
  exact Finset.one_lt_card_iff.mpr ⟨H₁, H₂,
    mem_localizedArrangement_iff.mpr ⟨h₁, submodule_le_lineSpan_left H₁ H₂⟩,
    mem_localizedArrangement_iff.mpr ⟨h₂, submodule_le_lineSpan_right H₁ H₂⟩, hne⟩

/-- Any `2`-dimensional subspace `X ≤ Module.Dual K V` containing two distinct projective points
`H₁` and `H₂` coincides with `lineSpan H₁ H₂`. -/
theorem eq_lineSpan_of_finrank_eq_two {X : Submodule K (Module.Dual K V)}
    (hfin : Module.finrank K X = 2) {H₁ H₂ : ℙ K (Module.Dual K V)}
    (h₁ : H₁.submodule ≤ X) (h₂ : H₂.submodule ≤ X) (hne : H₁ ≠ H₂) :
    X = lineSpan H₁ H₂ := by
  have : FiniteDimensional K X := FiniteDimensional.of_finrank_eq_succ hfin
  exact (Submodule.eq_of_le_of_finrank_eq (sup_le h₁ h₂)
    ((finrank_lineSpan_of_ne hne).trans hfin.symm)).symm

/-- A rank-two flat `X` of `A` is spanned by any two distinct elements of its localized
subarrangement. -/
theorem eq_lineSpan_of_mem_rankTwoFlats {A : Finset (ℙ K (Module.Dual K V))}
    {X : Submodule K (Module.Dual K V)} (hX : X ∈ rankTwoFlats A)
    {H₁ H₂ : ℙ K (Module.Dual K V)}
    (h₁ : H₁ ∈ localizedArrangement A X) (h₂ : H₂ ∈ localizedArrangement A X) (hne : H₁ ≠ H₂) :
    X = lineSpan H₁ H₂ :=
  eq_lineSpan_of_finrank_eq_two (finrank_of_mem_rankTwoFlats hX)
    (mem_localizedArrangement_iff.mp h₁).2 (mem_localizedArrangement_iff.mp h₂).2 hne

/-- A dual subspace `X ≤ Module.Dual K V` is a rank-two flat of `A` if and only if `X` is
finite-dimensional over `K` of dimension `2` and its localized subarrangement has cardinality at
least `2`. -/
@[grind =]
theorem mem_rankTwoFlats_iff {A : Finset (ℙ K (Module.Dual K V))}
    {X : Submodule K (Module.Dual K V)} :
    X ∈ rankTwoFlats A ↔
      Module.Finite K X ∧ Module.finrank K X = 2 ∧ 2 ≤ (localizedArrangement A X).card := by
  refine ⟨fun hX ↦ ⟨finite_of_mem_rankTwoFlats hX, finrank_of_mem_rankTwoFlats hX,
    two_le_card_localizedArrangement_of_mem_rankTwoFlats hX⟩, ?_⟩
  rintro ⟨-, hfin, hcard⟩
  obtain ⟨H₁, H₂, h₁, h₂, hne⟩ := Finset.one_lt_card_iff.mp hcard
  rw [eq_lineSpan_of_finrank_eq_two hfin
    (mem_localizedArrangement_iff.mp h₁).2 (mem_localizedArrangement_iff.mp h₂).2 hne]
  exact lineSpan_mem_rankTwoFlats
    (mem_localizedArrangement_iff.mp h₁).1 (mem_localizedArrangement_iff.mp h₂).1 hne

/-- Every pair of distinct hyperplanes in `A` belongs to the localization at a unique rank-two
flat of `A`. -/
theorem existsUnique_mem_rankTwoFlats {A : Finset (ℙ K (Module.Dual K V))}
    {H₁ H₂ : ℙ K (Module.Dual K V)} (h₁ : H₁ ∈ A) (h₂ : H₂ ∈ A) (hne : H₁ ≠ H₂) :
    ∃! X, X ∈ rankTwoFlats A ∧
      H₁ ∈ localizedArrangement A X ∧ H₂ ∈ localizedArrangement A X := by
  refine ⟨lineSpan H₁ H₂, ⟨lineSpan_mem_rankTwoFlats h₁ h₂ hne,
    mem_localizedArrangement_iff.mpr ⟨h₁, submodule_le_lineSpan_left H₁ H₂⟩,
    mem_localizedArrangement_iff.mpr ⟨h₂, submodule_le_lineSpan_right H₁ H₂⟩⟩, ?_⟩
  rintro X ⟨hX, hX₁, hX₂⟩
  exact eq_lineSpan_of_mem_rankTwoFlats hX hX₁ hX₂ hne

/-- Two distinct rank-two flats of `A` share at most one hyperplane in their localizations. -/
theorem eq_of_mem_localizedArrangement_of_ne {A : Finset (ℙ K (Module.Dual K V))}
    {X Y : Submodule K (Module.Dual K V)} {H₁ H₂ : ℙ K (Module.Dual K V)}
    (h₁X : H₁ ∈ localizedArrangement A X) (h₁Y : H₁ ∈ localizedArrangement A Y)
    (h₂X : H₂ ∈ localizedArrangement A X) (h₂Y : H₂ ∈ localizedArrangement A Y)
    (hX : X ∈ rankTwoFlats A) (hY : Y ∈ rankTwoFlats A) (hne : X ≠ Y) :
    H₁ = H₂ := by
  by_contra hH
  exact hne ((eq_lineSpan_of_mem_rankTwoFlats hX h₁X h₂X hH).trans
    (eq_lineSpan_of_mem_rankTwoFlats hY h₁Y h₂Y hH).symm)

/-- For distinct rank-two flats `X ≠ Y` of `A`, the intersection of their localized
subarrangements has at most one element. -/
theorem subsingleton_inter_localizedArrangement {A : Finset (ℙ K (Module.Dual K V))}
    {X Y : Submodule K (Module.Dual K V)}
    (hX : X ∈ rankTwoFlats A) (hY : Y ∈ rankTwoFlats A) (hne : X ≠ Y) :
    ((localizedArrangement A X : Set (ℙ K (Module.Dual K V))) ∩
      (localizedArrangement A Y : Set (ℙ K (Module.Dual K V)))).Subsingleton := by
  rintro H₁ ⟨h₁X, h₁Y⟩ H₂ ⟨h₂X, h₂Y⟩
  exact eq_of_mem_localizedArrangement_of_ne
    (Finset.mem_coe.mp h₁X) (Finset.mem_coe.mp h₁Y)
    (Finset.mem_coe.mp h₂X) (Finset.mem_coe.mp h₂Y) hX hY hne

private lemma rankTwoFlats_eq_singleton_of_localized_eq {A : Finset (ℙ K (Module.Dual K V))}
    {H₁ H₂ : ℙ K (Module.Dual K V)} (h₁ : H₁ ∈ A) (h₂ : H₂ ∈ A) (hne : H₁ ≠ H₂)
    (hloc : localizedArrangement A (lineSpan H₁ H₂) = A) :
    rankTwoFlats A = {lineSpan H₁ H₂} := by
  ext X; rw [mem_rankTwoFlats_iff_exists, Finset.mem_singleton]
  refine ⟨fun ⟨a, ha, b, hb, hab, hX⟩ ↦ hX ▸ (eq_lineSpan_of_mem_rankTwoFlats
    (lineSpan_mem_rankTwoFlats h₁ h₂ hne) (hloc.symm ▸ ha) (hloc.symm ▸ hb) hab).symm,
    fun hX ↦ ⟨H₁, h₁, H₂, h₂, hne, hX.symm⟩⟩

/-! ### Simple and multiple rank-two flats, second Whitney number, and binomial identities -/

/-- The finite set of multiple rank-two flats of `A`, consisting of those rank-two flats whose
localized subarrangement has cardinality at least `3`. -/
noncomputable def multipleRankTwoFlats (A : Finset (ℙ K (Module.Dual K V))) :
    Finset (Submodule K (Module.Dual K V)) := by
  classical exact (rankTwoFlats A).filter fun X ↦ 3 ≤ (localizedArrangement A X).card

/-- Definitional unfolding of `PaperLib.Projectivization.multipleRankTwoFlats`. -/
lemma multipleRankTwoFlats_def (A : Finset (ℙ K (Module.Dual K V))) :
    multipleRankTwoFlats A =
      @Finset.filter _ (fun X ↦ 3 ≤ (localizedArrangement A X).card)
        (Classical.decPred _) (rankTwoFlats A) := by
  ext X; simp [multipleRankTwoFlats]

/-- A dual subspace belongs to `multipleRankTwoFlats A` if and only if it is a rank-two flat of `A`
whose localized subarrangement has cardinality at least `3`. -/
@[grind =]
theorem mem_multipleRankTwoFlats_iff {A : Finset (ℙ K (Module.Dual K V))}
    {X : Submodule K (Module.Dual K V)} :
    X ∈ multipleRankTwoFlats A ↔
      X ∈ rankTwoFlats A ∧ 3 ≤ (localizedArrangement A X).card := by
  simp only [multipleRankTwoFlats, Finset.mem_filter]

/-- Every multiple rank-two flat of `A` is a rank-two flat of `A`. -/
theorem multipleRankTwoFlats_subset_rankTwoFlats (A : Finset (ℙ K (Module.Dual K V))) :
    multipleRankTwoFlats A ⊆ rankTwoFlats A :=
  fun _ hX ↦ (mem_multipleRankTwoFlats_iff.mp hX).1

/-- The empty arrangement has no multiple rank-two flats. -/
@[simp]
theorem multipleRankTwoFlats_empty :
    multipleRankTwoFlats (∅ : Finset (ℙ K (Module.Dual K V))) = ∅ := by
  ext X; simp [mem_multipleRankTwoFlats_iff]

/-- A rank-two flat of `A` that is not a multiple rank-two flat has multiplicity exactly `2`. -/
theorem card_localizedArrangement_eq_two_of_notMem_multipleRankTwoFlats
    {A : Finset (ℙ K (Module.Dual K V))} {X : Submodule K (Module.Dual K V)}
    (hX : X ∈ rankTwoFlats A) (hnot : X ∉ multipleRankTwoFlats A) :
    (localizedArrangement A X).card = 2 := by
  have hle := two_le_card_localizedArrangement_of_mem_rankTwoFlats hX
  have hlt : ¬ 3 ≤ (localizedArrangement A X).card := fun h3 ↦
    hnot (mem_multipleRankTwoFlats_iff.mpr ⟨hX, h3⟩)
  omega

/-- The finite set of simple rank-two flats of `A`, consisting of those rank-two flats whose
localized subarrangement has cardinality `2`. -/
noncomputable def simpleRankTwoFlats (A : Finset (ℙ K (Module.Dual K V))) :
    Finset (Submodule K (Module.Dual K V)) := by
  classical exact (rankTwoFlats A).filter fun X ↦ (localizedArrangement A X).card = 2

/-- Unfolding equation expressing `simpleRankTwoFlats A` as the classical filter of
`rankTwoFlats A` by `(localizedArrangement A X).card = 2`. -/
lemma simpleRankTwoFlats_def (A : Finset (ℙ K (Module.Dual K V))) :
    simpleRankTwoFlats A =
      @Finset.filter _ (fun X ↦ (localizedArrangement A X).card = 2)
        (Classical.decPred _) (rankTwoFlats A) := by
  ext X; simp [simpleRankTwoFlats]

/-- A dual subspace belongs to `simpleRankTwoFlats A` if and only if it is a rank-two flat of `A`
whose localized subarrangement has cardinality `2`. -/
@[grind =]
theorem mem_simpleRankTwoFlats_iff {A : Finset (ℙ K (Module.Dual K V))}
    {X : Submodule K (Module.Dual K V)} :
    X ∈ simpleRankTwoFlats A ↔
      X ∈ rankTwoFlats A ∧ (localizedArrangement A X).card = 2 := by
  simp only [simpleRankTwoFlats, Finset.mem_filter]

/-- Every simple rank-two flat of `A` is a rank-two flat of `A`. -/
theorem simpleRankTwoFlats_subset_rankTwoFlats (A : Finset (ℙ K (Module.Dual K V))) :
    simpleRankTwoFlats A ⊆ rankTwoFlats A :=
  fun _ hX ↦ (mem_simpleRankTwoFlats_iff.mp hX).1

/-- The empty arrangement has no simple rank-two flats. -/
@[simp]
theorem simpleRankTwoFlats_empty :
    simpleRankTwoFlats (∅ : Finset (ℙ K (Module.Dual K V))) = ∅ := by
  ext X; simp [mem_simpleRankTwoFlats_iff]

/-- A rank-two flat of `A` is simple if and only if it is not a multiple rank-two flat. -/
theorem mem_simpleRankTwoFlats_iff_notMem_multipleRankTwoFlats
    {A : Finset (ℙ K (Module.Dual K V))} {X : Submodule K (Module.Dual K V)}
    (hX : X ∈ rankTwoFlats A) :
    X ∈ simpleRankTwoFlats A ↔ X ∉ multipleRankTwoFlats A := by
  refine ⟨fun h hm ↦ ?_, fun hnot ↦ mem_simpleRankTwoFlats_iff.mpr
    ⟨hX, card_localizedArrangement_eq_two_of_notMem_multipleRankTwoFlats hX hnot⟩⟩
  have h2 := (mem_simpleRankTwoFlats_iff.mp h).2
  have h3 := (mem_multipleRankTwoFlats_iff.mp hm).2
  omega

/-- The simple and multiple rank-two flat strata of `A` are disjoint. -/
theorem disjoint_simpleRankTwoFlats_multipleRankTwoFlats
    (A : Finset (ℙ K (Module.Dual K V))) :
    Disjoint (simpleRankTwoFlats A) (multipleRankTwoFlats A) := by
  rw [Finset.disjoint_left]
  exact fun _ hX ↦ (mem_simpleRankTwoFlats_iff_notMem_multipleRankTwoFlats
    (simpleRankTwoFlats_subset_rankTwoFlats A hX)).mp hX

/-- The simple and multiple rank-two flat strata partition `rankTwoFlats A`, so their
cardinalities sum to `(rankTwoFlats A).card`. -/
theorem card_simpleRankTwoFlats_add_card_multipleRankTwoFlats
    (A : Finset (ℙ K (Module.Dual K V))) :
    (simpleRankTwoFlats A).card + (multipleRankTwoFlats A).card = (rankTwoFlats A).card := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_simpleRankTwoFlats_multipleRankTwoFlats A)]
  congr 1; ext X; rw [Finset.mem_union]
  refine ⟨fun h ↦ h.elim (fun h₁ ↦ simpleRankTwoFlats_subset_rankTwoFlats A h₁)
      (fun h₂ ↦ multipleRankTwoFlats_subset_rankTwoFlats A h₂), fun hX ↦ ?_⟩
  by_cases hm : X ∈ multipleRankTwoFlats A
  · exact Or.inr hm
  · exact Or.inl ((mem_simpleRankTwoFlats_iff_notMem_multipleRankTwoFlats hX).mpr hm)

/-- The unsigned second Whitney number of the first kind of `A`,
`w₂⁺(A) = ∑ X ∈ rankTwoFlats A, (|A_X| - 1)`. -/
noncomputable def secondWhitneyNumber (A : Finset (ℙ K (Module.Dual K V))) : ℕ :=
  ∑ X ∈ rankTwoFlats A, ((localizedArrangement A X).card - 1)

/-- Definitional unfolding of `PaperLib.Projectivization.secondWhitneyNumber`. -/
lemma secondWhitneyNumber_def (A : Finset (ℙ K (Module.Dual K V))) :
    secondWhitneyNumber A = ∑ X ∈ rankTwoFlats A, ((localizedArrangement A X).card - 1) := by rfl

/-- The unsigned second Whitney number of the empty arrangement is `0`. -/
@[simp]
theorem secondWhitneyNumber_empty :
    secondWhitneyNumber (∅ : Finset (ℙ K (Module.Dual K V))) = 0 := by simp [secondWhitneyNumber]

private lemma choose_two_mul_two (n : ℕ) : n.choose 2 * 2 = n * n - n := by
  rw [Nat.choose_succ_right_eq n 1, Nat.choose_one_right, Nat.mul_sub_one]

/-- Partition of unordered hyperplane pairs by rank-two flats:
`(|A|).choose 2 = ∑ X ∈ rankTwoFlats A, (|A_X|).choose 2`. -/
theorem choose_two_card_eq_sum_rankTwoFlats (A : Finset (ℙ K (Module.Dual K V))) :
    A.card.choose 2 = ∑ X ∈ rankTwoFlats A, (localizedArrangement A X).card.choose 2 := by
  classical
  have hbi : A.offDiag =
      (rankTwoFlats A).biUnion (fun X ↦ (localizedArrangement A X).offDiag) := by
    ext ⟨H₁, H₂⟩
    simp only [Finset.mem_offDiag, Finset.mem_biUnion, mem_localizedArrangement_iff]
    refine ⟨fun ⟨h₁, h₂, hne⟩ ↦ ⟨lineSpan H₁ H₂, lineSpan_mem_rankTwoFlats h₁ h₂ hne,
      ⟨h₁, submodule_le_lineSpan_left H₁ H₂⟩,
      ⟨h₂, submodule_le_lineSpan_right H₁ H₂⟩, hne⟩, fun ⟨_, _, ⟨h₁, _⟩, ⟨h₂, _⟩, hne⟩ ↦
      ⟨h₁, h₂, hne⟩⟩
  have hdisj : Set.PairwiseDisjoint (rankTwoFlats A : Set (Submodule K (Module.Dual K V)))
      (fun X ↦ (localizedArrangement A X).offDiag) := by
    intro X hX Y hY hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨H₁, H₂⟩ hmemX hmemY
    rcases Finset.mem_offDiag.mp hmemX with ⟨h₁X, h₂X, hneH⟩
    rcases Finset.mem_offDiag.mp hmemY with ⟨h₁Y, h₂Y, -⟩
    exact hneH (eq_of_mem_localizedArrangement_of_ne h₁X h₁Y h₂X h₂Y
      (Finset.mem_coe.mp hX) (Finset.mem_coe.mp hY) hne)
  have hcard : A.offDiag.card =
      ∑ X ∈ rankTwoFlats A, (localizedArrangement A X).offDiag.card := by
    rw [hbi, Finset.card_biUnion hdisj]
  apply Nat.mul_right_cancel Nat.zero_lt_two
  rw [choose_two_mul_two, ← Finset.offDiag_card, hcard, Nat.mul_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [← Nat.mul_two, choose_two_mul_two, Finset.offDiag_card]

/-- Decomposition of `(|A|).choose 2` into the second Whitney number plus the excess over multiple
rank-two flats: `w₂⁺(A) + ∑ X ∈ multipleRankTwoFlats A, (|A_X| - 1).choose 2 = (|A|).choose 2`. -/
theorem secondWhitneyNumber_add_sum_multipleRankTwoFlats_eq
    (A : Finset (ℙ K (Module.Dual K V))) :
    secondWhitneyNumber A +
      ∑ X ∈ multipleRankTwoFlats A, ((localizedArrangement A X).card - 1).choose 2 =
      A.card.choose 2 := by
  have hsub : ∑ X ∈ multipleRankTwoFlats A, ((localizedArrangement A X).card - 1).choose 2 =
      ∑ X ∈ rankTwoFlats A, ((localizedArrangement A X).card - 1).choose 2 := by
    refine Finset.sum_subset (multipleRankTwoFlats_subset_rankTwoFlats A) fun X hX hnot ↦ ?_
    rw [card_localizedArrangement_eq_two_of_notMem_multipleRankTwoFlats hX hnot]; rfl
  rw [secondWhitneyNumber_def, hsub, ← Finset.sum_add_distrib, choose_two_card_eq_sum_rankTwoFlats]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le'
    (Nat.zero_lt_of_lt (two_le_card_localizedArrangement_of_mem_rankTwoFlats hX))
  rw [hk, Nat.add_sub_cancel, Nat.choose_succ_succ' k 1, Nat.choose_one_right]

/-- Degree-two relation excess formula:
`(|A|).choose 2 - w₂⁺(A) = ∑ X ∈ multipleRankTwoFlats A, (|A_X| - 1).choose 2`. -/
theorem choose_two_sub_secondWhitneyNumber_eq (A : Finset (ℙ K (Module.Dual K V))) :
    A.card.choose 2 - secondWhitneyNumber A =
      ∑ X ∈ multipleRankTwoFlats A, ((localizedArrangement A X).card - 1).choose 2 := by
  rw [← secondWhitneyNumber_add_sum_multipleRankTwoFlats_eq, Nat.add_sub_cancel_left]

/-- The unsigned second Whitney number of `A` is bounded above by `(|A|).choose 2`. -/
theorem secondWhitneyNumber_le_choose_two_card (A : Finset (ℙ K (Module.Dual K V))) :
    secondWhitneyNumber A ≤ A.card.choose 2 :=
  Nat.le.intro (secondWhitneyNumber_add_sum_multipleRankTwoFlats_eq A)

/-- The unsigned second Whitney number of `A` equals `(|A|).choose 2` if and only if `A` has no
multiple rank-two flats. -/
theorem secondWhitneyNumber_eq_choose_two_card_iff (A : Finset (ℙ K (Module.Dual K V))) :
    secondWhitneyNumber A = A.card.choose 2 ↔ multipleRankTwoFlats A = ∅ := by
  refine ⟨fun heq ↦ Finset.eq_empty_iff_forall_notMem.mpr fun X hX ↦ ?_, fun hemp ↦ ?_⟩
  · have hsum :
        ∑ Y ∈ multipleRankTwoFlats A, ((localizedArrangement A Y).card - 1).choose 2 = 0 := by
      have h := secondWhitneyNumber_add_sum_multipleRankTwoFlats_eq A; omega
    have hzero : ((localizedArrangement A X).card - 1).choose 2 = 0 :=
      Finset.sum_eq_zero_iff.mp hsum X hX
    have h3 : 3 ≤ (localizedArrangement A X).card := (mem_multipleRankTwoFlats_iff.mp hX).2
    have hpos := Nat.choose_le_choose 2 (show 2 ≤ (localizedArrangement A X).card - 1 by omega)
    rw [Nat.choose_self] at hpos; omega
  · rw [← secondWhitneyNumber_add_sum_multipleRankTwoFlats_eq A, hemp, Finset.sum_empty, add_zero]

end Arrangement

/-! ### Non-vacuity witnesses on `Fin 2 → K` -/

section Witnesses

variable {K : Type*} [Field K]

private def coordZero : Module.Dual K (Fin 2 → K) := LinearMap.proj (0 : Fin 2)

private def coordOne : Module.Dual K (Fin 2 → K) := LinearMap.proj (1 : Fin 2)

private def coordSum : Module.Dual K (Fin 2 → K) := coordZero + coordOne

private def basisVec (j : Fin 2) : Fin 2 → K := fun i ↦ if i = j then (1 : K) else 0

private lemma ne_zero_of_eval_one {α : Module.Dual K (Fin 2 → K)} {v : Fin 2 → K}
    (hv : α v = 1) : α ≠ 0 := by
  intro h
  have happ := DFunLike.congr_fun h v
  rw [LinearMap.zero_apply, hv] at happ
  exact one_ne_zero happ

private lemma coordZero_ne_zero : (coordZero : Module.Dual K (Fin 2 → K)) ≠ 0 :=
  ne_zero_of_eval_one (v := basisVec 0) (by simp [coordZero, basisVec])

private lemma coordOne_ne_zero : (coordOne : Module.Dual K (Fin 2 → K)) ≠ 0 :=
  ne_zero_of_eval_one (v := basisVec 1) (by simp [coordOne, basisVec])

private lemma coordSum_ne_zero : (coordSum : Module.Dual K (Fin 2 → K)) ≠ 0 :=
  ne_zero_of_eval_one (v := basisVec 0) (by simp [coordSum, coordZero, coordOne, basisVec])

private lemma mk_ne_mk_of_eval {α β : Module.Dual K (Fin 2 → K)} (hα : α ≠ 0) (hβ : β ≠ 0)
    (v w : Fin 2 → K) (hαv : α v = 1) (hαw : α w = 0) (hβw : β w = 1) :
    mk K α hα ≠ mk K β hβ := by
  intro h
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ hα hβ).mp h
  have hw : c = 0 := by simpa [LinearMap.smul_apply, hαw, hβw] using DFunLike.congr_fun hc w
  have hv := DFunLike.congr_fun hc v
  rw [LinearMap.smul_apply, hw, zero_smul, hαv] at hv
  exact zero_ne_one hv

private lemma mk_coordZero_ne_mk_coordOne :
    mk K (coordZero (K := K)) coordZero_ne_zero ≠ mk K (coordOne (K := K)) coordOne_ne_zero :=
  mk_ne_mk_of_eval coordZero_ne_zero coordOne_ne_zero (basisVec 0) (basisVec 1)
    (by simp [coordZero, basisVec]) (by simp [coordZero, basisVec]) (by simp [coordOne, basisVec])

private lemma mk_coordZero_ne_mk_coordSum :
    mk K (coordZero (K := K)) coordZero_ne_zero ≠ mk K (coordSum (K := K)) coordSum_ne_zero :=
  mk_ne_mk_of_eval coordZero_ne_zero coordSum_ne_zero (basisVec 0 - basisVec 1) (basisVec 1)
    (by simp [coordZero, basisVec]) (by simp [coordZero, basisVec])
    (by simp [coordSum, coordZero, coordOne, basisVec])

private lemma mk_coordOne_ne_mk_coordSum :
    mk K (coordOne (K := K)) coordOne_ne_zero ≠ mk K (coordSum (K := K)) coordSum_ne_zero :=
  mk_ne_mk_of_eval coordOne_ne_zero coordSum_ne_zero (basisVec 1 - basisVec 0) (basisVec 0)
    (by simp [coordOne, basisVec]) (by simp [coordOne, basisVec])
    (by simp [coordSum, coordZero, coordOne, basisVec])

/-- Over any field `K`, the coordinate axes in `Fin 2 → K` form a `2`-hyperplane central
arrangement with a unique simple rank-two flat, no multiple rank-two flats, and unsigned second
Whitney number `1`. -/
theorem exists_simpleRankTwoFlats_secondWhitneyNumber_eq_one :
    ∃ A : Finset (ℙ K (Module.Dual K (Fin 2 → K))),
      A.card = 2 ∧ (simpleRankTwoFlats A).card = 1 ∧
        multipleRankTwoFlats A = ∅ ∧ secondWhitneyNumber A = 1 := by
  classical
  let H₀ : ℙ K (Module.Dual K (Fin 2 → K)) := mk K coordZero coordZero_ne_zero
  let H₁ : ℙ K (Module.Dual K (Fin 2 → K)) := mk K coordOne coordOne_ne_zero
  have h01 : H₀ ≠ H₁ := mk_coordZero_ne_mk_coordOne
  let A : Finset (ℙ K (Module.Dual K (Fin 2 → K))) := {H₀, H₁}
  have hcard : A.card = 2 := Finset.card_pair h01
  have hloc : localizedArrangement A (lineSpan H₀ H₁) = A := by
    refine Finset.Subset.antisymm (localizedArrangement_subset A _) fun H hH ↦ ?_
    rcases Finset.mem_insert.mp hH with rfl | hH
    · exact mem_localizedArrangement_iff.mpr ⟨by simp [A], submodule_le_lineSpan_left H₀ H₁⟩
    · rw [Finset.mem_singleton.mp hH]
      exact mem_localizedArrangement_iff.mpr ⟨by simp [A], submodule_le_lineSpan_right H₀ H₁⟩
  have hemp : multipleRankTwoFlats A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun X hX ↦ by
    have h3 := (mem_multipleRankTwoFlats_iff.mp hX).2
    have hle := Finset.card_le_card (localizedArrangement_subset A X)
    omega
  have hflats := rankTwoFlats_eq_singleton_of_localized_eq (by simp [A]) (by simp [A]) h01 hloc
  have hsimple : (simpleRankTwoFlats A).card = 1 := by
    have hpart := card_simpleRankTwoFlats_add_card_multipleRankTwoFlats A
    rwa [hemp, Finset.card_empty, add_zero, hflats, Finset.card_singleton] at hpart
  have hw : secondWhitneyNumber A = 1 := by
    rw [(secondWhitneyNumber_eq_choose_two_card_iff A).mpr hemp, hcard, Nat.choose_self]
  exact ⟨A, hcard, hsimple, hemp, hw⟩

/-- Over any field `K`, the coordinate axes in `Fin 2 → K` form a `2`-hyperplane arrangement with
a nonempty set of rank-two flats and no multiple rank-two flats. -/
theorem exists_multipleRankTwoFlats_empty_of_card_two :
    ∃ A : Finset (ℙ K (Module.Dual K (Fin 2 → K))),
      A.card = 2 ∧ (rankTwoFlats A).Nonempty ∧ multipleRankTwoFlats A = ∅ := by
  obtain ⟨A, hcard, hsimple, hemp, -⟩ :=
    exists_simpleRankTwoFlats_secondWhitneyNumber_eq_one (K := K)
  exact ⟨A, hcard, (Finset.card_pos.mp (by omega)).mono (simpleRankTwoFlats_subset_rankTwoFlats A),
    hemp⟩

/-- Over any field `K`, the three lines `x₀ = 0`, `x₁ = 0`, and `x₀ + x₁ = 0` in `Fin 2 → K`
form a `3`-hyperplane central arrangement with a unique multiple rank-two flat and unsigned
second Whitney number `2`. -/
theorem exists_multipleRankTwoFlats_secondWhitneyNumber_eq_two :
    ∃ A : Finset (ℙ K (Module.Dual K (Fin 2 → K))),
      A.card = 3 ∧ (multipleRankTwoFlats A).card = 1 ∧ secondWhitneyNumber A = 2 := by
  classical
  let H₀ : ℙ K (Module.Dual K (Fin 2 → K)) := mk K coordZero coordZero_ne_zero
  let H₁ : ℙ K (Module.Dual K (Fin 2 → K)) := mk K coordOne coordOne_ne_zero
  let H₂ : ℙ K (Module.Dual K (Fin 2 → K)) := mk K coordSum coordSum_ne_zero
  have h01 : H₀ ≠ H₁ := mk_coordZero_ne_mk_coordOne
  have h02 : H₀ ≠ H₂ := mk_coordZero_ne_mk_coordSum
  have h12 : H₁ ≠ H₂ := mk_coordOne_ne_mk_coordSum
  let A : Finset (ℙ K (Module.Dual K (Fin 2 → K))) := {H₀, H₁, H₂}
  have hcard : A.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hH₂ : H₂.submodule ≤ lineSpan H₀ H₁ := by
    rw [submodule_mk, Submodule.span_singleton_le_iff_mem]
    refine Submodule.add_mem _ (submodule_le_lineSpan_left H₀ H₁ ?_)
      (submodule_le_lineSpan_right H₀ H₁ ?_) <;>
      · rw [submodule_mk]; exact Submodule.mem_span_singleton_self _
  have hloc : localizedArrangement A (lineSpan H₀ H₁) = A := by
    refine Finset.Subset.antisymm (localizedArrangement_subset A _) fun H hH ↦ ?_
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl | rfl
    · exact mem_localizedArrangement_iff.mpr ⟨by simp [A], submodule_le_lineSpan_left H₀ H₁⟩
    · exact mem_localizedArrangement_iff.mpr ⟨by simp [A], submodule_le_lineSpan_right H₀ H₁⟩
    · exact mem_localizedArrangement_iff.mpr ⟨by simp [A], hH₂⟩
  have hflats := rankTwoFlats_eq_singleton_of_localized_eq (by simp [A]) (by simp [A]) h01 hloc
  have hmult : multipleRankTwoFlats A = {lineSpan H₀ H₁} := by
    ext X; rw [mem_multipleRankTwoFlats_iff, hflats, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun hX ↦ ⟨hX, by rw [hX, hloc, hcard]⟩⟩
  refine ⟨A, hcard, by rw [hmult, Finset.card_singleton], ?_⟩
  rw [secondWhitneyNumber_def, hflats, Finset.sum_singleton, hloc, hcard]

/-- Over any field `K`, the three lines `x₀ = 0`, `x₁ = 0`, and `x₀ + x₁ = 0` in `Fin 2 → K`
form a `3`-hyperplane central arrangement with a multiple rank-two flat. -/
theorem exists_multipleRankTwoFlats_nonempty :
    ∃ A : Finset (ℙ K (Module.Dual K (Fin 2 → K))),
      A.card = 3 ∧ (multipleRankTwoFlats A).Nonempty := by
  obtain ⟨A, hcard, hmult, -⟩ :=
    exists_multipleRankTwoFlats_secondWhitneyNumber_eq_two (K := K)
  exact ⟨A, hcard, Finset.card_pos.mp (by omega)⟩

end Witnesses

end PaperLib.Projectivization
