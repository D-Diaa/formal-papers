/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure

import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector

/-!
# Balanced Simplicial Complexes, Face Types, Flag `f`-Vectors, and Flag `h`-Vectors

Enumerative and flag-combinatorial foundations for color-balanced and completely balanced
simplicial precomplexes (Stanley 1979): color-balanced complexes, completely balanced complexes,
face-type projections, flag `f`-vectors, flag `h`-vectors via Boolean lattice Möbius inversion,
Stanley's decomposition of the `h`-vector into flag `h`-numbers, relabeling invariance, and
concrete positive and negative examples.

All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PreAbstractSimplicialComplex.IsBalanced`: `a`-balanced `d`-dimensional simplicial precomplex
  with respect to a vertex coloring `color : ι → κ`.
- `PreAbstractSimplicialComplex.IsCompletelyBalanced`: completely balanced simplicial precomplex
  over a finite nonempty color set `κ` (pure of dimension `|κ| - 1` with one vertex of each color
  in every maximal face).
- `PreAbstractSimplicialComplex.faceType`: color subset `color(σ)` of a vertex finset `σ`.
- `PreAbstractSimplicialComplex.flagF`: flag `f`-number `f_S(K)` counting augmented faces of type
  `S`.
- `PreAbstractSimplicialComplex.flagH`: flag `h`-number `h_S(K)` via alternating inclusion–exclusion
  on `S.powerset`.

## Main results

- `PreAbstractSimplicialComplex.IsPure.exists_maximal_coface`,
  `PreAbstractSimplicialComplex.IsBalanced.sum_type_eq`,
  `PreAbstractSimplicialComplex.isBalanced_comp_equiv_iff`,
  `PreAbstractSimplicialComplex.isBalanced_map_iff`: structural properties and relabeling
  invariance of `IsBalanced`.
- `PreAbstractSimplicialComplex.IsCompletelyBalanced.injOn_color`,
  `PreAbstractSimplicialComplex.isCompletelyBalanced_comp_equiv_iff`,
  `PreAbstractSimplicialComplex.isCompletelyBalanced_map_iff`: color injectivity on faces and
  relabeling invariance of `IsCompletelyBalanced`.
- `PreAbstractSimplicialComplex.IsCompletelyBalanced.card_faceType_eq`,
  `PreAbstractSimplicialComplex.IsCompletelyBalanced.faceType_eq_univ_of_maximal`,
  `PreAbstractSimplicialComplex.IsCompletelyBalanced.flagF_univ`,
  `PreAbstractSimplicialComplex.IsCompletelyBalanced.sum_flagF_card_eq_augFaceCount`,
  `PreAbstractSimplicialComplex.flagF_comp_equiv`,
  `PreAbstractSimplicialComplex.flagF_map_of_injective`: face-type cardinality, augmented face
  count partition, and relabeling invariance of `flagF`.
- `PreAbstractSimplicialComplex.flagF_eq_sum_flagH`,
  `PreAbstractSimplicialComplex.hNumber_eq_sum_flagH`,
  `PreAbstractSimplicialComplex.IsCompletelyBalanced.sum_flagH_univ`,
  `PreAbstractSimplicialComplex.flagH_comp_equiv`,
  `PreAbstractSimplicialComplex.flagH_map_of_injective`: Boolean lattice Möbius inversion and
  Stanley's decomposition `h_d(K, |κ|) = ∑_{|S| = d} h_S(K)`.
- `PreAbstractSimplicialComplex.flagF_bot`, `PreAbstractSimplicialComplex.flagH_bot`,
  `PreAbstractSimplicialComplex.isCompletelyBalanced_simplex_univ`,
  `PreAbstractSimplicialComplex.flagF_simplex_univ_id`,
  `PreAbstractSimplicialComplex.flagH_simplex_univ_id`,
  `PreAbstractSimplicialComplex.not_isCompletelyBalanced_simplex_const`,
  `PreAbstractSimplicialComplex.not_isCompletelyBalanced_simplexBoundary_fin_three`,
  `PreAbstractSimplicialComplex.exists_isCompletelyBalanced_fin`,
  `PreAbstractSimplicialComplex.exists_not_isCompletelyBalanced_isPure_fin_three`: void, full
  simplex, and non-balanced examples.

## References

* R. P. Stanley, *Balanced Cohen–Macaulay Complexes*, Trans. Amer. Math. Soc. **249** (1979),
  139–157, `doi:10.1090/s0002-9947-1979-0526314-6`.
* A. Björner, P. Frankl, and R. P. Stanley, *The number of faces of balanced Cohen–Macaulay
  complexes and a generalized Macaulay theorem*, Combinatorica **7** (1987), 23–34,
  `doi:10.1007/bf02579197`.
* R. P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Progress in Mathematics **41**,
  Birkhäuser, Boston, 1996, `doi:10.1007/b139094`.
* J. Biermann and A. Van Tuyl, *Balanced vertex decomposable simplicial complexes and their
  h-vectors*, Electron. J. Combin. **20** (2013), no. 3, Paper 15, `doi:10.37236/2552`.

## Tags

simplicial complex, balanced complex, completely balanced, face type, flag f-vector, flag h-vector
-/

public section

namespace PreAbstractSimplicialComplex

/-! ### 1. Balanced and completely balanced simplicial complexes -/

section Balanced

variable {ι κ : Type*}

/-- Every face of a pure `d`-dimensional simplicial precomplex extends to a maximal face of
cardinality `d + 1`. -/
theorem IsPure.exists_maximal_coface {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (h : K.IsPure d) {σ : Finset ι} (hσ : σ ∈ K) :
    ∃ τ, Maximal (· ∈ K) τ ∧ σ ⊆ τ ∧ τ.card = d + 1 := by
  obtain ⟨τ, hτ, hστ, hcard⟩ := h.exists_coface hσ
  refine ⟨τ, ⟨hτ, fun ω hω hτω ↦ ?_⟩, hστ, hcard⟩
  exact le_of_eq (Finset.eq_of_subset_of_card_le hτω (hcard ▸ h.card_le hω)).symm

/-- A simplicial precomplex `K` is `a`-balanced of dimension `d` with respect to `color : ι → κ`
if `K` is pure of dimension `d` and every maximal face has exactly `a c` vertices of color `c`. -/
def IsBalanced (K : PreAbstractSimplicialComplex ι) (d : ℕ) (color : ι → κ)
    (a : κ → ℕ) : Prop :=
  K.IsPure d ∧
    ∀ σ, Maximal (· ∈ K) σ → ∀ c : κ, Set.ncard ((σ : Set ι) ∩ color ⁻¹' {c}) = a c

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsBalanced`. -/
theorem isBalanced_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) (color : ι → κ)
    (a : κ → ℕ) :
    K.IsBalanced d color a ↔
      K.IsPure d ∧
        ∀ σ, Maximal (· ∈ K) σ → ∀ c : κ, Set.ncard ((σ : Set ι) ∩ color ⁻¹' {c}) = a c := by
  rfl

/-- Characterization of `PreAbstractSimplicialComplex.IsBalanced` via color-class sets. -/
theorem isBalanced_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} {color : ι → κ}
    {a : κ → ℕ} :
    K.IsBalanced d color a ↔
      K.IsPure d ∧
        ∀ σ, Maximal (· ∈ K) σ → ∀ c : κ, Set.ncard {v ∈ (σ : Set ι) | color v = c} = a c := by
  rfl

private theorem coe_filter_eq_inter_preimage [DecidableEq κ] (σ : Finset ι) (color : ι → κ)
    (c : κ) :
    ((σ.filter fun v ↦ color v = c) : Set ι) = (σ : Set ι) ∩ color ⁻¹' {c} := by
  ext v; simp

/-- Decidable `Finset.filter` characterization of `PreAbstractSimplicialComplex.IsBalanced`. -/
theorem isBalanced_iff_filter [DecidableEq κ] {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {color : ι → κ} {a : κ → ℕ} :
    K.IsBalanced d color a ↔
      K.IsPure d ∧
        ∀ σ, Maximal (· ∈ K) σ → ∀ c : κ, (σ.filter fun v ↦ color v = c).card = a c := by
  rw [isBalanced_def]
  simp_rw [← coe_filter_eq_inter_preimage, Set.ncard_coe_finset]

/-- An `a`-balanced `d`-dimensional complex is pure of dimension `d`. -/
theorem IsBalanced.isPure {K : PreAbstractSimplicialComplex ι} {d : ℕ} {color : ι → κ}
    {a : κ → ℕ} (h : K.IsBalanced d color a) : K.IsPure d :=
  h.1

/-- On any maximal face `σ` of an `a`-balanced complex, `a c` vertices have color `c`. -/
theorem IsBalanced.ncard_eq_of_maximal {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {color : ι → κ} {a : κ → ℕ} (h : K.IsBalanced d color a) {σ : Finset ι}
    (hσ : Maximal (· ∈ K) σ) (c : κ) :
    Set.ncard ((σ : Set ι) ∩ color ⁻¹' {c}) = a c :=
  h.2 σ hσ c

/-- `Finset.filter` form of `IsBalanced.ncard_eq_of_maximal`. -/
theorem IsBalanced.card_filter_eq_of_maximal [DecidableEq κ] {K : PreAbstractSimplicialComplex ι}
    {d : ℕ} {color : ι → κ} {a : κ → ℕ} (h : K.IsBalanced d color a) {σ : Finset ι}
    (hσ : Maximal (· ∈ K) σ) (c : κ) :
    (σ.filter fun v ↦ color v = c).card = a c :=
  (isBalanced_iff_filter.mp h).2 σ hσ c

/-- For any nonvoid `a`-balanced `d`-complex over a finite color set `κ`, `∑ c, a c = d + 1`. -/
theorem IsBalanced.sum_type_eq [Fintype κ] {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {color : ι → κ} {a : κ → ℕ} (h : K.IsBalanced d color a) (hK : K ≠ ⊥) :
    ∑ c : κ, a c = d + 1 := by
  classical
  obtain ⟨σ₀, hσ₀, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hK)
  obtain ⟨τ, hτmax, -, hcard⟩ := h.isPure.exists_maximal_coface hσ₀
  have hsum : ∑ c ∈ Finset.univ, (τ.filter fun v ↦ color v = c).card = τ.card := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter (s := τ)
      (t := (Finset.univ : Finset κ)) (g := color)
  calc
    ∑ c : κ, a c = ∑ c : κ, (τ.filter fun v ↦ color v = c).card :=
      Finset.sum_congr rfl fun c _ ↦ (h.card_filter_eq_of_maximal hτmax c).symm
    _ = τ.card := hsum
    _ = d + 1 := hcard

/-- Color relabeling invariance of `IsBalanced` under an equivalence `e : κ ≃ κ'`. -/
theorem isBalanced_comp_equiv_iff {κ' : Type*} (e : κ ≃ κ')
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {color : ι → κ} {a : κ' → ℕ} :
    K.IsBalanced d (e ∘ color) a ↔ K.IsBalanced d color (a ∘ e) := by
  rw [isBalanced_def, isBalanced_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun σ _ ↦ ?_
  have hpre : ∀ c' : κ', (σ : Set ι) ∩ (e ∘ color) ⁻¹' {c'} =
      (σ : Set ι) ∩ color ⁻¹' {e.symm c'} := fun c' ↦ by
    ext v; simp [Function.comp_apply, ← e.eq_symm_apply]
  simp_rw [hpre]
  exact e.symm.forall_congr (fun c' ↦ by simp)

private theorem maximal_map_iff {ι' : Type*} [DecidableEq ι']
    {K : PreAbstractSimplicialComplex ι} {f : ι → ι'} (hf : Function.Injective f)
    {τ : Finset ι'} :
    Maximal (· ∈ K.map f) τ ↔ ∃ σ, Maximal (· ∈ K) σ ∧ σ.image f = τ := by
  constructor
  · intro hτ
    obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hτ.1
    refine ⟨σ, ⟨hσ, fun ρ hρ hσρ ↦ ?_⟩, rfl⟩
    exact (Finset.image_subset_image_iff hf).mp
      (hτ.2 (mem_map_iff.mpr ⟨ρ, hρ, rfl⟩) (Finset.image_subset_image hσρ))
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨mem_map_iff.mpr ⟨σ, hσ.1, rfl⟩, fun ω hω hσω ↦ ?_⟩
    obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp hω
    exact Finset.image_subset_image (hσ.2 hρ ((Finset.image_subset_image_iff hf).mp hσω))

private theorem inter_preimage_image_eq {ι' : Type*} [DecidableEq ι'] {f : ι → ι'}
    {color : ι → κ} {color' : ι' → κ} (hcol : ∀ v, color' (f v) = color v)
    (σ : Finset ι) (c : κ) :
    ((σ.image f : Finset ι') : Set ι') ∩ color' ⁻¹' {c} =
      f '' ((σ : Set ι) ∩ color ⁻¹' {c}) := by
  ext y
  simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Set.mem_preimage,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hcy⟩
    exact ⟨v, ⟨hv, by rwa [hcol] at hcy⟩, rfl⟩
  · rintro ⟨v, ⟨hv, hcv⟩, rfl⟩
    exact ⟨⟨v, hv, rfl⟩, by rw [hcol, hcv]⟩

/-- Injective vertex relabeling invariance of `IsBalanced`. -/
theorem isBalanced_map_iff {ι' : Type*} [DecidableEq ι']
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {f : ι → ι'} (hf : Function.Injective f)
    {color : ι → κ} {color' : ι' → κ} (hcol : ∀ v, color' (f v) = color v) {a : κ → ℕ} :
    (K.map f).IsBalanced d color' a ↔ K.IsBalanced d color a := by
  rw [isBalanced_def, isBalanced_def, isPure_map_iff f hf]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h σ hσ c
    have hmax := (maximal_map_iff hf).mpr ⟨σ, hσ, rfl⟩
    have hnc := h (σ.image f) hmax c
    rwa [inter_preimage_image_eq hcol σ c, Set.ncard_image_of_injective _ hf] at hnc
  · intro h τ hτ c
    obtain ⟨σ, hσ, rfl⟩ := (maximal_map_iff hf).mp hτ
    rw [inter_preimage_image_eq hcol σ c, Set.ncard_image_of_injective _ hf]
    exact h σ hσ c

/-- A simplicial precomplex `K` is completely balanced with respect to a finite color set `κ`
and coloring `color : ι → κ` if `κ` is nonempty, `K` is pure of dimension `|κ| - 1`, and every
maximal face contains exactly one vertex of each color. -/
def IsCompletelyBalanced (K : PreAbstractSimplicialComplex ι) [Fintype κ] (color : ι → κ) :
    Prop :=
  0 < Fintype.card κ ∧ K.IsBalanced (Fintype.card κ - 1) color (fun _ ↦ 1)

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsCompletelyBalanced`. -/
theorem isCompletelyBalanced_def (K : PreAbstractSimplicialComplex ι) [Fintype κ]
    (color : ι → κ) :
    K.IsCompletelyBalanced color ↔
      0 < Fintype.card κ ∧ K.IsBalanced (Fintype.card κ - 1) color (fun _ ↦ 1) :=
  Iff.rfl

/-- Expanded characterization of `PreAbstractSimplicialComplex.IsCompletelyBalanced`. -/
theorem isCompletelyBalanced_iff [Fintype κ] {K : PreAbstractSimplicialComplex ι}
    {color : ι → κ} :
    K.IsCompletelyBalanced color ↔
      0 < Fintype.card κ ∧ K.IsPure (Fintype.card κ - 1) ∧
        ∀ σ, Maximal (· ∈ K) σ → ∀ c : κ, Set.ncard ((σ : Set ι) ∩ color ⁻¹' {c}) = 1 := by
  rw [isCompletelyBalanced_def, isBalanced_def]

/-- Decidable `Finset.filter` characterization of `IsCompletelyBalanced`. -/
theorem isCompletelyBalanced_iff_filter [Fintype κ] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {color : ι → κ} :
    K.IsCompletelyBalanced color ↔
      0 < Fintype.card κ ∧ K.IsPure (Fintype.card κ - 1) ∧
        ∀ σ, Maximal (· ∈ K) σ → ∀ c : κ, (σ.filter fun v ↦ color v = c).card = 1 := by
  rw [isCompletelyBalanced_def, isBalanced_iff_filter]

/-- A completely balanced complex requires a positive number of colors. -/
theorem IsCompletelyBalanced.card_pos [Fintype κ] {K : PreAbstractSimplicialComplex ι}
    {color : ι → κ} (h : K.IsCompletelyBalanced color) : 0 < Fintype.card κ :=
  h.1

/-- Every completely balanced complex is `(fun _ ↦ 1)`-balanced of dimension `|κ| - 1`. -/
theorem IsCompletelyBalanced.isBalanced [Fintype κ] {K : PreAbstractSimplicialComplex ι}
    {color : ι → κ} (h : K.IsCompletelyBalanced color) :
    K.IsBalanced (Fintype.card κ - 1) color (fun _ ↦ 1) :=
  h.2

/-- A completely balanced complex over `κ` is pure of dimension `|κ| - 1`. -/
theorem IsCompletelyBalanced.isPure [Fintype κ] {K : PreAbstractSimplicialComplex ι}
    {color : ι → κ} (h : K.IsCompletelyBalanced color) : K.IsPure (Fintype.card κ - 1) :=
  h.isBalanced.isPure

/-- Every face of a completely balanced complex has at most `|κ|` vertices. -/
theorem IsCompletelyBalanced.card_le [Fintype κ] {K : PreAbstractSimplicialComplex ι}
    {color : ι → κ} (h : K.IsCompletelyBalanced color) {σ : Finset ι} (hσ : σ ∈ K) :
    σ.card ≤ Fintype.card κ := by
  have hle := h.isPure.card_le hσ
  have hpos := h.card_pos
  omega

/-- Every maximal face of a completely balanced complex has exactly `|κ|` vertices. -/
theorem IsCompletelyBalanced.card_eq_of_maximal [Fintype κ] {K : PreAbstractSimplicialComplex ι}
    {color : ι → κ} (h : K.IsCompletelyBalanced color) {σ : Finset ι}
    (hσ : Maximal (· ∈ K) σ) :
    σ.card = Fintype.card κ := by
  have heq := h.isPure.card_eq_of_maximal hσ
  have hpos := h.card_pos
  omega

/-- In a completely balanced complex, `color` is injective on every face `σ ∈ K`. -/
theorem IsCompletelyBalanced.injOn_color [Fintype κ] {K : PreAbstractSimplicialComplex ι}
    {color : ι → κ} (h : K.IsCompletelyBalanced color) {σ : Finset ι} (hσ : σ ∈ K) :
    Set.InjOn color (σ : Set ι) := by
  obtain ⟨τ, hτmax, hστ, -⟩ := h.isPure.exists_maximal_coface hσ
  intro u hu v hv huv
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (h.isBalanced.ncard_eq_of_maximal hτmax (color u))
  have huw : u ∈ ({w} : Set ι) := hw ▸ ⟨hστ hu, rfl⟩
  have hvw : v ∈ ({w} : Set ι) := hw ▸ ⟨hστ hv, huv.symm⟩
  exact (Set.mem_singleton_iff.mp huw).trans (Set.mem_singleton_iff.mp hvw).symm

/-- Color relabeling invariance of `IsCompletelyBalanced` under an equivalence `e : κ ≃ κ'`. -/
theorem isCompletelyBalanced_comp_equiv_iff {κ' : Type*} [Fintype κ] [Fintype κ']
    (e : κ ≃ κ') {K : PreAbstractSimplicialComplex ι} {color : ι → κ} :
    K.IsCompletelyBalanced (e ∘ color) ↔ K.IsCompletelyBalanced color := by
  rw [isCompletelyBalanced_def, isCompletelyBalanced_def, Fintype.card_congr e,
    isBalanced_comp_equiv_iff e]
  rfl

/-- Injective vertex relabeling invariance of `IsCompletelyBalanced`. -/
theorem isCompletelyBalanced_map_iff {ι' : Type*} [DecidableEq ι'] [Fintype κ]
    {K : PreAbstractSimplicialComplex ι} {f : ι → ι'} (hf : Function.Injective f)
    {color : ι → κ} {color' : ι' → κ} (hcol : ∀ v, color' (f v) = color v) :
    (K.map f).IsCompletelyBalanced color' ↔ K.IsCompletelyBalanced color := by
  rw [isCompletelyBalanced_def, isCompletelyBalanced_def, isBalanced_map_iff hf hcol]

end Balanced

/-! ### 2. Face types and the flag `f`-vector -/

section FlagF

variable {ι κ : Type*}

/-- The color set (face type) `faceType color σ = color(σ)` of a vertex set `σ`. -/
def faceType [DecidableEq κ] (color : ι → κ) (σ : Finset ι) : Finset κ :=
  σ.image color

/-- Definitional equation for `PreAbstractSimplicialComplex.faceType`. -/
theorem faceType_def [DecidableEq κ] (color : ι → κ) (σ : Finset ι) :
    faceType color σ = σ.image color := by rfl

/-- Membership characterization for `faceType`. -/
@[simp, grind =]
theorem mem_faceType [DecidableEq κ] {color : ι → κ} {σ : Finset ι} {c : κ} :
    c ∈ faceType color σ ↔ ∃ v ∈ σ, color v = c :=
  Finset.mem_image

/-- The face type of the empty set is empty. -/
@[simp, grind =]
theorem faceType_empty [DecidableEq κ] (color : ι → κ) : faceType color ∅ = ∅ :=
  Finset.image_empty color

/-- The face type of a singleton `{v}` is `{color v}`. -/
@[simp, grind =]
theorem faceType_singleton [DecidableEq κ] (color : ι → κ) (v : ι) :
    faceType color {v} = {color v} :=
  Finset.image_singleton color v

/-- A vertex set has empty face type if and only if it is empty. -/
@[simp, grind =]
theorem faceType_eq_empty [DecidableEq κ] {color : ι → κ} {σ : Finset ι} :
    faceType color σ = ∅ ↔ σ = ∅ :=
  Finset.image_eq_empty

/-- A vertex set has nonempty face type if and only if it is nonempty. -/
theorem faceType_nonempty [DecidableEq κ] {color : ι → κ} {σ : Finset ι} :
    (faceType color σ).Nonempty ↔ σ.Nonempty :=
  Finset.image_nonempty

/-- Inclusion monotonicity for `faceType`. -/
theorem faceType_mono [DecidableEq κ] {color : ι → κ} {σ τ : Finset ι} (h : σ ⊆ τ) :
    faceType color σ ⊆ faceType color τ :=
  Finset.image_subset_image h

/-- The face type of `σ` has cardinality at most `σ.card`. -/
theorem card_faceType_le [DecidableEq κ] (color : ι → κ) (σ : Finset ι) :
    (faceType color σ).card ≤ σ.card :=
  Finset.card_image_le

/-- In a completely balanced complex, every face `σ ∈ K` satisfies
`|(faceType color σ)| = |σ|`. -/
theorem IsCompletelyBalanced.card_faceType_eq [Fintype κ] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {color : ι → κ} (h : K.IsCompletelyBalanced color)
    {σ : Finset ι} (hσ : σ ∈ K) :
    (faceType color σ).card = σ.card :=
  Finset.card_image_of_injOn (h.injOn_color hσ)

/-- In a completely balanced complex, every maximal face has full face type `Finset.univ`. -/
theorem IsCompletelyBalanced.faceType_eq_univ_of_maximal [Fintype κ] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {color : ι → κ} (h : K.IsCompletelyBalanced color)
    {σ : Finset ι} (hσ : Maximal (· ∈ K) σ) :
    faceType color σ = Finset.univ :=
  Finset.eq_univ_of_card _ (by rw [h.card_faceType_eq hσ.1, h.card_eq_of_maximal hσ])

/-- The flag `f`-number `f_S(K)` counting augmented faces `(σ = ∅ ∨ σ ∈ K)` of type `S`. -/
noncomputable def flagF (K : PreAbstractSimplicialComplex ι) [DecidableEq κ]
    (color : ι → κ) (S : Finset κ) : ℕ :=
  Set.ncard {σ : Finset ι | (σ = ∅ ∨ σ ∈ K) ∧ faceType color σ = S}

/-- Definitional equation for `PreAbstractSimplicialComplex.flagF`. -/
theorem flagF_def (K : PreAbstractSimplicialComplex ι) [DecidableEq κ]
    (color : ι → κ) (S : Finset κ) :
    K.flagF color S =
      Set.ncard {σ : Finset ι | (σ = ∅ ∨ σ ∈ K) ∧ faceType color σ = S} := by rfl

/-- At the empty color set `∅`, `f_∅(K) = 1`, counting the unique empty augmented face. -/
@[simp, grind =]
theorem flagF_empty (K : PreAbstractSimplicialComplex ι) [DecidableEq κ] (color : ι → κ) :
    K.flagF color ∅ = 1 := by
  have heq : {σ : Finset ι | (σ = ∅ ∨ σ ∈ K) ∧ faceType color σ = ∅} = {∅} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, faceType_eq_empty]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Or.inl h, h⟩⟩
  rw [flagF_def, heq, Set.ncard_singleton]

/-- For a nonempty color subset `S`, `f_S(K)` counts faces `σ ∈ K` with `faceType color σ = S`. -/
theorem flagF_of_nonempty {K : PreAbstractSimplicialComplex ι} [DecidableEq κ]
    {color : ι → κ} {S : Finset κ} (hS : S.Nonempty) :
    K.flagF color S = Set.ncard {σ : Finset ι | σ ∈ K ∧ faceType color σ = S} := by
  have heq : {σ : Finset ι | (σ = ∅ ∨ σ ∈ K) ∧ faceType color σ = S} =
      {σ : Finset ι | σ ∈ K ∧ faceType color σ = S} := by
    ext σ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl | hσ, hft⟩
      · rw [faceType_empty] at hft
        exact absurd hft.symm hS.ne_empty
      · exact ⟨hσ, hft⟩
    · rintro ⟨hσ, hft⟩
      exact ⟨Or.inr hσ, hft⟩
  rw [flagF_def, heq]

/-- Counts `f_S(K)` via an explicit finset `A` enumerating the augmented faces `K ∪ {∅}`. -/
theorem flagF_eq_card_filter_of_iff {K : PreAbstractSimplicialComplex ι} [DecidableEq κ]
    {color : ι → κ} {A : Finset (Finset ι)} (hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ K)
    (S : Finset κ) :
    K.flagF color S = (A.filter fun σ ↦ faceType color σ = S).card := by
  have heq : {σ : Finset ι | (σ = ∅ ∨ σ ∈ K) ∧ faceType color σ = S} =
      ((A.filter fun σ ↦ faceType color σ = S) : Set (Finset ι)) := by
    ext σ
    simp [hA]
  rw [flagF_def, heq, Set.ncard_coe_finset]

/-- For finite `K`, `f_S(K)` equals `(insert ∅ hK.toFinset).filter (faceType color · = S)`. -/
theorem flagF_eq_card_filter [DecidableEq ι] [DecidableEq κ] {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (color : ι → κ) (S : Finset κ) :
    K.flagF color S = ((insert ∅ hK.toFinset).filter fun σ ↦ faceType color σ = S).card :=
  flagF_eq_card_filter_of_iff
    (fun σ ↦ by simp [Set.Finite.mem_toFinset, mem_faces]) S

/-- For finite `K` and nonempty `S`, `f_S(K)` equals
`(hK.toFinset.filter fun σ ↦ faceType color σ = S).card`. -/
theorem flagF_eq_card_filter_of_nonempty [DecidableEq κ] {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (color : ι → κ) {S : Finset κ} (hS : S.Nonempty) :
    K.flagF color S = (hK.toFinset.filter fun σ ↦ faceType color σ = S).card := by
  have heq : {σ : Finset ι | σ ∈ K ∧ faceType color σ = S} =
      ((hK.toFinset.filter fun σ ↦ faceType color σ = S) : Set (Finset ι)) := by
    ext σ
    simp [Set.Finite.mem_toFinset, mem_faces]
  rw [flagF_of_nonempty hS, heq, Set.ncard_coe_finset]

/-- In a completely balanced complex, `f_κ(K)` equals the top-dimensional face count. -/
theorem IsCompletelyBalanced.flagF_univ [Fintype κ] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {color : ι → κ} (h : K.IsCompletelyBalanced color) :
    K.flagF color Finset.univ = K.faceCount (Fintype.card κ - 1) := by
  have : Nonempty κ := Fintype.card_pos_iff.mp h.card_pos
  have hne : (Finset.univ : Finset κ).Nonempty := Finset.univ_nonempty
  have hpos := h.card_pos
  have heq : {σ : Finset ι | σ ∈ K ∧ faceType color σ = Finset.univ} =
      {σ : Finset ι | σ ∈ K ∧ σ.card = Fintype.card κ - 1 + 1} := by
    ext σ
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hσ ↦ ?_
    constructor
    · intro hft
      rw [← h.card_faceType_eq hσ, hft, Finset.card_univ]
      omega
    · intro hcard
      exact Finset.eq_univ_of_card _ (by rw [h.card_faceType_eq hσ, hcard]; omega)
  rw [flagF_of_nonempty hne, heq, faceCount_def]

/-- In a finite completely balanced complex, summing `f_S(K)` over all `j`-element color sets
recovers the `j`-th augmented face count `\tilde{f}_j(K)`. -/
theorem IsCompletelyBalanced.sum_flagF_card_eq_augFaceCount [Fintype κ] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) {color : ι → κ}
    (h : K.IsCompletelyBalanced color) (j : ℕ) :
    ∑ S : Finset κ with S.card = j, K.flagF color S = K.augFaceCount j := by
  classical
  let A : Finset (Finset ι) := insert ∅ hK.toFinset
  have hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ K := fun σ ↦ by
    simp [A, Set.Finite.mem_toFinset, mem_faces]
  have hcard_eq : ∀ σ ∈ A, (faceType color σ).card = σ.card := fun σ hσ ↦ by
    obtain rfl | hσK := (hA σ).mp hσ
    · simp
    · exact h.card_faceType_eq hσK
  have hsum :
      ∑ S ∈ Finset.univ.filter (fun S : Finset κ ↦ S.card = j), K.flagF color S =
        ∑ S ∈ Finset.univ.filter (fun S : Finset κ ↦ S.card = j),
          (A.filter fun σ ↦ faceType color σ = S).card :=
    Finset.sum_congr rfl fun S _ ↦ flagF_eq_card_filter_of_iff hA S
  rw [hsum, Finset.sum_card_fiberwise_eq_card_filter]
  have hfilt : A.filter (fun σ ↦ faceType color σ ∈ Finset.univ.filter fun S : Finset κ ↦
      S.card = j) = A.filter (fun σ ↦ σ.card = j) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun hσ ↦ by rw [hcard_eq σ hσ]
  rw [hfilt]
  cases j with
  | zero =>
    have hzero : A.filter (fun σ ↦ σ.card = 0) = {∅} := by
      ext σ
      simp only [Finset.mem_filter, hA, Finset.card_eq_zero, Finset.mem_singleton]
      exact ⟨fun hσ ↦ hσ.2, fun h0 ↦ ⟨Or.inl h0, h0⟩⟩
    rw [hzero, Finset.card_singleton, augFaceCount_zero]
  | succ k =>
    have hsucc : {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1} =
        ((A.filter fun σ ↦ σ.card = k + 1) : Set (Finset ι)) := by
      ext σ
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, hA]
      exact ⟨fun ⟨hσ, hc⟩ ↦ ⟨Or.inr hσ, hc⟩,
        fun ⟨hσ, hc⟩ ↦ ⟨hσ.elim (fun h0 ↦ by simp [h0] at hc) id, hc⟩⟩
    rw [augFaceCount_succ, faceCount_def, hsucc, Set.ncard_coe_finset]

/-- Color relabeling invariance of `flagF` under an equivalence `e : κ ≃ κ'`. -/
theorem flagF_comp_equiv {κ' : Type*} [DecidableEq κ] [DecidableEq κ'] (e : κ ≃ κ')
    (K : PreAbstractSimplicialComplex ι) (color : ι → κ) (S : Finset κ) :
    K.flagF (e ∘ color) (S.map e.toEmbedding) = K.flagF color S := by
  have heq : ∀ σ : Finset ι, faceType (e ∘ color) σ = (faceType color σ).map e.toEmbedding :=
    fun σ ↦ by ext c'; simp [faceType, ← e.eq_symm_apply]
  have hinj : Function.Injective (fun T : Finset κ ↦ T.map e.toEmbedding) :=
    Finset.map_injective e.toEmbedding
  simp only [flagF_def, heq, hinj.eq_iff]

/-- Injective vertex relabeling invariance of `flagF`. -/
theorem flagF_map_of_injective {ι' : Type*} [DecidableEq ι'] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {f : ι → ι'} (hf : Function.Injective f)
    {color : ι → κ} {color' : ι' → κ} (hcol : ∀ v, color' (f v) = color v) (S : Finset κ) :
    (K.map f).flagF color' S = K.flagF color S := by
  let g : Finset ι → Finset ι' := fun σ ↦ σ.image f
  have hginj : Function.Injective g := Finset.image_injective hf
  have hft : ∀ σ : Finset ι, faceType color' (g σ) = faceType color σ := fun σ ↦ by
    ext c
    simp [g, faceType, hcol]
  have himg : {τ : Finset ι' | (τ = ∅ ∨ τ ∈ K.map f) ∧ faceType color' τ = S} =
      g '' {σ : Finset ι | (σ = ∅ ∨ σ ∈ K) ∧ faceType color σ = S} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨rfl | hτ, hftτ⟩
      · exact ⟨∅, ⟨Or.inl rfl, by simpa [g] using hftτ⟩, by simp [g]⟩
      · obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hτ
        exact ⟨σ, ⟨Or.inr hσ, by rwa [← hft σ]⟩, rfl⟩
    · rintro ⟨σ, ⟨rfl | hσ, hftσ⟩, rfl⟩
      · exact ⟨Or.inl (by simp [g]), by simpa [hft] using hftσ⟩
      · exact ⟨Or.inr (mem_map_iff.mpr ⟨σ, hσ, rfl⟩), by rwa [hft σ]⟩
  rw [flagF_def, flagF_def, himg, Set.ncard_image_of_injective _ hginj]

end FlagF

/-! ### 3. Flag `h`-vector, Boolean lattice Möbius inversion, and Stanley's identity -/

section FlagH

variable {ι κ : Type*}

/-- The flag `h`-number `h_S(K) = ∑_{T ⊆ S} (-1)^{|S| - |T|} f_T(K)` in `ℤ`. -/
noncomputable def flagH (K : PreAbstractSimplicialComplex ι) [DecidableEq κ]
    (color : ι → κ) (S : Finset κ) : ℤ :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * (K.flagF color T : ℤ)

/-- Definitional equation for `PreAbstractSimplicialComplex.flagH`. -/
theorem flagH_def (K : PreAbstractSimplicialComplex ι) [DecidableEq κ]
    (color : ι → κ) (S : Finset κ) :
    K.flagH color S =
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * (K.flagF color T : ℤ) := by rfl

/-- At the empty color set `∅`, `h_∅(K) = 1`. -/
@[simp, grind =]
theorem flagH_empty (K : PreAbstractSimplicialComplex ι) [DecidableEq κ] (color : ι → κ) :
    K.flagH color ∅ = 1 := by
  simp [flagH_def]

private theorem sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ V ∈ A.powerset, (-1 : ℤ) ^ V.card = if A = ∅ then 1 else 0 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · rw [ite_eq_right (Finset.Nonempty.ne_empty ⟨a, ha⟩), ← Finset.insert_erase ha]
    set B := A.erase a
    have haB : a ∉ B := Finset.notMem_erase a A
    have hdisj : Disjoint B.powerset (B.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro V hV₁ hV₂
      obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hV₂
      exact haB (Finset.mem_powerset.mp hV₁ (Finset.mem_insert_self a W))
    have hinj : Set.InjOn (insert a) (B.powerset : Set (Finset α)) := by
      intro X hX Y hY hXY
      have haX : a ∉ X := fun h ↦ haB (Finset.mem_powerset.mp hX h)
      have haY : a ∉ Y := fun h ↦ haB (Finset.mem_powerset.mp hY h)
      have := congrArg (fun s ↦ s.erase a) hXY
      simpa [Finset.erase_insert haX, Finset.erase_insert haY] using this
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hneg : ∑ V ∈ B.powerset, (-1 : ℤ) ^ (insert a V).card =
        - ∑ V ∈ B.powerset, (-1 : ℤ) ^ V.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun V hV ↦ ?_
      have haV : a ∉ V := fun h ↦ haB (Finset.mem_powerset.mp hV h)
      rw [Finset.card_insert_of_notMem haV, pow_succ]; ring
    rw [hneg, add_neg_cancel]

private theorem sum_filter_subset_neg_one_pow {α : Type*} [DecidableEq α]
    {U S : Finset α} (hUS : U ⊆ S) :
    ∑ T ∈ S.powerset.filter (U ⊆ ·), (-1 : ℤ) ^ (T.card - U.card) =
      if U = S then 1 else 0 := by
  have hbij :
      ∑ T ∈ S.powerset.filter (U ⊆ ·), (-1 : ℤ) ^ (T.card - U.card) =
        ∑ V ∈ (S \ U).powerset, (-1 : ℤ) ^ V.card := by
    refine Finset.sum_bij (fun T _ ↦ T \ U) ?_ ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)
        Finset.Subset.rfl
    · intro T₁ hT₁ T₂ hT₂ hT
      have h₁ : U ⊆ T₁ := (Finset.mem_filter.mp hT₁).2
      have h₂ : U ⊆ T₂ := (Finset.mem_filter.mp hT₂).2
      rw [← Finset.union_sdiff_of_subset h₁, hT, Finset.union_sdiff_of_subset h₂]
    · intro V hV
      have hVsub : V ⊆ S \ U := Finset.mem_powerset.mp hV
      have hdisj : Disjoint U V :=
        Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp (hVsub h₂)).2 h₁
      refine ⟨U ∪ V,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_left⟩,
        Finset.union_sdiff_cancel_left hdisj⟩
      exact Finset.union_subset hUS (hVsub.trans Finset.sdiff_subset)
    · intro T hT
      rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hT).2]
  have hSU : S \ U = ∅ ↔ U = S :=
    ⟨fun h ↦ le_antisymm hUS (Finset.sdiff_eq_empty_iff_subset.mp h),
      fun h ↦ h ▸ Finset.sdiff_self S⟩
  rw [hbij, sum_powerset_neg_one_pow_card]
  simp [hSU]

private theorem sum_powerset_sum_powerset_neg_one_pow {α : Type*}
    (f : Finset α → ℤ) (S : Finset α) :
    ∑ T ∈ S.powerset, ∑ U ∈ T.powerset, (-1 : ℤ) ^ (T.card - U.card) * f U = f S := by
  classical
  -- Step 1: Extend the inner sum from `T.powerset` to `S.powerset` via an `if U ⊆ T` guard.
  have hinner : ∀ T ∈ S.powerset,
      ∑ U ∈ T.powerset, (-1 : ℤ) ^ (T.card - U.card) * f U =
        ∑ U ∈ S.powerset, if U ⊆ T then (-1 : ℤ) ^ (T.card - U.card) * f U else 0 := by
    intro T hT
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext U
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hUT ↦ ⟨hUT.trans (Finset.mem_powerset.mp hT), hUT⟩, fun h ↦ h.2⟩
  -- Step 2: Swap summation and evaluate the Boolean-interval alternating sum via `(S \ U)`.
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hswap : ∀ U ∈ S.powerset,
      (∑ T ∈ S.powerset, if U ⊆ T then (-1 : ℤ) ^ (T.card - U.card) * f U else 0) =
        (if U = S then 1 else 0) * f U := by
    intro U hU
    rw [← Finset.sum_filter, ← Finset.sum_mul,
      sum_filter_subset_neg_one_pow (Finset.mem_powerset.mp hU)]
  rw [Finset.sum_congr rfl hswap, Finset.sum_eq_single S]
  · simp
  · intro U _ hUS
    simp [hUS]
  · intro hSmem
    exact absurd (Finset.mem_powerset_self S) hSmem

/-- Boolean lattice Möbius inversion: `f_S(K) = ∑_{T ⊆ S} h_T(K)`. -/
theorem flagF_eq_sum_flagH (K : PreAbstractSimplicialComplex ι) [DecidableEq κ]
    (color : ι → κ) (S : Finset κ) :
    (K.flagF color S : ℤ) = ∑ T ∈ S.powerset, K.flagH color T := by
  symm
  exact sum_powerset_sum_powerset_neg_one_pow (fun T ↦ (K.flagF color T : ℤ)) S

private theorem card_filter_card_eq_and_subset [Fintype κ] [DecidableEq κ]
    (T : Finset κ) (d : ℕ) :
    ((Finset.univ : Finset (Finset κ)).filter fun S ↦ S.card = d ∧ T ⊆ S).card =
      if T.card ≤ d then (Fintype.card κ - T.card).choose (d - T.card) else 0 := by
  by_cases hTd : T.card ≤ d
  · rw [ite_eq_left hTd]
    have hcard : ((Finset.univ \ T).powersetCard (d - T.card)).card =
        (Fintype.card κ - T.card).choose (d - T.card) := by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T),
        Finset.card_univ]
    rw [← hcard]
    refine Finset.card_bij (fun S _ ↦ S \ T) ?_ ?_ ?_
    · intro S hS
      obtain ⟨_, hc, hTS⟩ := Finset.mem_filter.mp hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) Finset.Subset.rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hTS, hc]
    · intro S₁ hS₁ S₂ hS₂ hS
      have h₁ : T ⊆ S₁ := (Finset.mem_filter.mp hS₁).2.2
      have h₂ : T ⊆ S₂ := (Finset.mem_filter.mp hS₂).2.2
      rw [← Finset.union_sdiff_of_subset h₁, hS, Finset.union_sdiff_of_subset h₂]
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      have hdisj : Disjoint T U :=
        Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp (hU.1 h₂)).2 h₁
      refine ⟨T ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.subset_union_left⟩,
        Finset.union_sdiff_cancel_left hdisj⟩
      rw [Finset.card_union_of_disjoint hdisj, hU.2, Nat.add_sub_of_le hTd]
  · rw [ite_eq_right hTd, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ ⟨hc, hTS⟩
    exact hTd (hc ▸ Finset.card_le_card hTS)

/-- Stanley's (1979) identity: in a finite completely balanced complex over `κ`,
`h_d(K, |κ|) = ∑_{|S| = d} h_S(K)` for every `d ≤ |κ|`. -/
theorem hNumber_eq_sum_flagH {K : PreAbstractSimplicialComplex ι} [Fintype κ] [DecidableEq κ]
    {color : ι → κ} (hK : K.faces.Finite) (hbal : K.IsCompletelyBalanced color)
    (d : ℕ) (hd : d ≤ Fintype.card κ) :
    K.hNumber (Fintype.card κ) d = ∑ S : Finset κ with S.card = d, K.flagH color S := by
  symm
  -- Step 1: Expand `flagH color S` over all `T : Finset κ` with an `if T ⊆ S` guard and commute.
  have hinner : ∀ S ∈ Finset.univ.filter (fun S : Finset κ ↦ S.card = d),
      K.flagH color S =
        ∑ T : Finset κ,
          if T ⊆ S then (-1 : ℤ) ^ (d - T.card) * (K.flagF color T : ℤ) else 0 := by
    intro S hS
    have hSd : S.card = d := (Finset.mem_filter.mp hS).2
    rw [flagH_def, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun T _ ↦ by rw [hSd]
    ext T; simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  -- Step 2: Count `d`-element supersets `S ⊇ T` via `card_filter_card_eq_and_subset`.
  have hswap : ∀ T : Finset κ,
      (∑ S ∈ Finset.univ.filter (fun S : Finset κ ↦ S.card = d),
        if T ⊆ S then (-1 : ℤ) ^ (d - T.card) * (K.flagF color T : ℤ) else 0) =
        if T.card ≤ d then
          (-1 : ℤ) ^ (d - T.card) * ((Fintype.card κ - T.card).choose (d - T.card) : ℤ) *
            (K.flagF color T : ℤ)
        else 0 := by
    intro T
    have hconst :
        (∑ S ∈ Finset.univ.filter (fun S : Finset κ ↦ S.card = d),
          if T ⊆ S then (-1 : ℤ) ^ (d - T.card) * (K.flagF color T : ℤ) else 0) =
          (((Finset.univ : Finset (Finset κ)).filter fun S ↦ S.card = d ∧ T ⊆ S).card : ℤ) *
            ((-1 : ℤ) ^ (d - T.card) * (K.flagF color T : ℤ)) := by
      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hconst, card_filter_card_eq_and_subset T d]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun T _ ↦ hswap T, ← Finset.sum_filter]
  -- Step 3: Fiber by `i = T.card ∈ {0, ..., d}` and aggregate `flagF` via `augFaceCount`.
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (d + 1)) (g := Finset.card)
    (fun T hT ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hT).2))]
  have hgroup : ∀ i ∈ Finset.range (d + 1),
      (∑ T ∈ (Finset.univ.filter (fun T : Finset κ ↦ T.card ≤ d)).filter (·.card = i),
        (-1 : ℤ) ^ (d - T.card) * ((Fintype.card κ - T.card).choose (d - T.card) : ℤ) *
          (K.flagF color T : ℤ)) =
        (-1 : ℤ) ^ (d - i) * ((Fintype.card κ - i).choose (d - i) : ℤ) *
          (K.augFaceCount i : ℤ) := by
    intro i hi
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfilt : (Finset.univ.filter (fun T : Finset κ ↦ T.card ≤ d)).filter (·.card = i) =
        Finset.univ.filter (fun T : Finset κ ↦ T.card = i) := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hid, h⟩⟩
    rw [hfilt]
    have hterm : ∀ T ∈ Finset.univ.filter (fun T : Finset κ ↦ T.card = i),
        (-1 : ℤ) ^ (d - T.card) * ((Fintype.card κ - T.card).choose (d - T.card) : ℤ) *
          (K.flagF color T : ℤ) =
          (-1 : ℤ) ^ (d - i) * ((Fintype.card κ - i).choose (d - i) : ℤ) *
            (K.flagF color T : ℤ) := fun T hT ↦ by
      rw [(Finset.mem_filter.mp hT).2]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum,
      hbal.sum_flagF_card_eq_augFaceCount hK i]
  rw [Finset.sum_congr rfl hgroup, ← hNumber_eq_sum hd]

/-- In a completely balanced complex, the sum of all flag `h`-numbers equals the top-dimensional
face count `f_{|κ| - 1}(K)`. -/
theorem IsCompletelyBalanced.sum_flagH_univ [Fintype κ] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {color : ι → κ} (hbal : K.IsCompletelyBalanced color) :
    ∑ S : Finset κ, K.flagH color S = (K.faceCount (Fintype.card κ - 1) : ℤ) := by
  have heq : (Finset.univ : Finset (Finset κ)) = (Finset.univ : Finset κ).powerset := by
    ext S; simp
  rw [heq, ← flagF_eq_sum_flagH K color Finset.univ, hbal.flagF_univ]

/-- Color relabeling invariance of `flagH` under an equivalence `e : κ ≃ κ'`. -/
theorem flagH_comp_equiv {κ' : Type*} [DecidableEq κ] [DecidableEq κ'] (e : κ ≃ κ')
    (K : PreAbstractSimplicialComplex ι) (color : ι → κ) (S : Finset κ) :
    K.flagH (e ∘ color) (S.map e.toEmbedding) = K.flagH color S := by
  rw [flagH_def, flagH_def, Finset.card_map]
  symm
  refine Finset.sum_bij (fun T _ ↦ T.map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro T hT
    exact Finset.mem_powerset.mpr
      (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hT))
  · intro _ _ _ _ h
    exact Finset.map_injective e.toEmbedding h
  · intro U hU
    refine ⟨U.map e.symm.toEmbedding, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro c hc
      obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hc
      obtain ⟨x, hx, hxc⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp hU hc')
      simpa [← hxc] using hx
    · ext c'
      simp
  · intro T _
    rw [Finset.card_map, flagF_comp_equiv]

/-- Injective vertex relabeling invariance of `flagH`. -/
theorem flagH_map_of_injective {ι' : Type*} [DecidableEq ι'] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {f : ι → ι'} (hf : Function.Injective f)
    {color : ι → κ} {color' : ι' → κ} (hcol : ∀ v, color' (f v) = color v) (S : Finset κ) :
    (K.map f).flagH color' S = K.flagH color S := by
  simp only [flagH_def, flagF_map_of_injective hf hcol]

end FlagH

/-! ### 4. Concrete models and positive / negative witnesses -/

section Witnesses

variable {ι κ : Type*}

/-- For the void complex `⊥`, `f_∅(⊥) = 1` and `f_S(⊥) = 0` for `S ≠ ∅`. -/
theorem flagF_bot [DecidableEq κ] (color : ι → κ) (S : Finset κ) :
    (⊥ : PreAbstractSimplicialComplex ι).flagF color S = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS,
      flagF_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hS)]
    have hempty : {σ : Finset ι | σ ∈ (⊥ : PreAbstractSimplicialComplex ι) ∧
        faceType color σ = S} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦ h.1
    rw [hempty, Set.ncard_empty]

/-- For the void complex `⊥`, `h_S(⊥) = (-1)^{|S|}`. -/
theorem flagH_bot [DecidableEq κ] (color : ι → κ) (S : Finset κ) :
    (⊥ : PreAbstractSimplicialComplex ι).flagH color S = (-1 : ℤ) ^ S.card := by
  rw [flagH_def]
  simp_rw [flagF_bot]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro T _ hT
    simp [hT]
  · intro hmem
    exact absurd (Finset.empty_mem_powerset S) hmem

/-- The full simplex on a finite nonempty type `κ`, colored by `id`, is completely balanced. -/
theorem isCompletelyBalanced_simplex_univ [Fintype κ] [Nonempty κ] :
    (simplex (Finset.univ : Finset κ)).IsCompletelyBalanced id := by
  refine ⟨Fintype.card_pos, isPure_simplex (by simp [Nat.sub_add_cancel Fintype.card_pos]), ?_⟩
  intro σ hσ c
  have hσeq : σ = Finset.univ := by
    have hsub : σ ⊆ Finset.univ := (mem_simplex.mp hσ.1).2
    have huniv : (Finset.univ : Finset κ) ∈ simplex (Finset.univ : Finset κ) :=
      self_mem_simplex.mpr Finset.univ_nonempty
    exact le_antisymm hsub (hσ.2 huniv hsub)
  subst hσeq
  have heq : ((Finset.univ : Finset κ) : Set κ) ∩ id ⁻¹' {c} = {c} := by
    ext x; simp
  rw [heq, Set.ncard_singleton]

/-- Specialization of `isCompletelyBalanced_simplex_univ` to `Fin (d + 1)`. -/
theorem isCompletelyBalanced_simplex_univ_fin (d : ℕ) :
    (simplex (Finset.univ : Finset (Fin (d + 1)))).IsCompletelyBalanced id :=
  isCompletelyBalanced_simplex_univ

/-- On the full simplex `simplex Finset.univ` with `color = id`, `f_S = 1` for every `S`. -/
theorem flagF_simplex_univ_id [Fintype κ] [DecidableEq κ] (S : Finset κ) :
    (simplex (Finset.univ : Finset κ)).flagF id S = 1 := by
  by_cases hS : S = ∅
  · subst hS; simp
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    have heq : {σ : Finset κ | σ ∈ simplex (Finset.univ : Finset κ) ∧ faceType id σ = S} =
        {S} := by
      ext σ
      simp only [Set.mem_ofPred_eq, mem_simplex, Finset.subset_univ, and_true, faceType,
        Finset.image_id, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hSne, h⟩⟩
    rw [flagF_of_nonempty hSne, heq, Set.ncard_singleton]

/-- On the full simplex `simplex Finset.univ` with `color = id`, `h_∅ = 1` and `h_S = 0` for
`S.Nonempty`. -/
theorem flagH_simplex_univ_id [Fintype κ] [DecidableEq κ] (S : Finset κ) :
    (simplex (Finset.univ : Finset κ)).flagH id S = if S = ∅ then 1 else 0 := by
  rw [flagH_def]
  simp_rw [flagF_simplex_univ_id, Nat.cast_one, mul_one]
  have hbij : ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) =
      ∑ U ∈ S.powerset, (-1 : ℤ) ^ U.card := by
    refine Finset.sum_bij (fun T _ ↦ S \ T) ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro T₁ hT₁ T₂ hT₂ hT
      have h₁ : T₁ ⊆ S := Finset.mem_powerset.mp hT₁
      have h₂ : T₂ ⊆ S := Finset.mem_powerset.mp hT₂
      rw [← Finset.sdiff_sdiff_eq_self h₁, hT, Finset.sdiff_sdiff_eq_self h₂]
    · intro U hU
      have hUS : U ⊆ S := Finset.mem_powerset.mp hU
      exact ⟨S \ U, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hUS⟩
    · intro T hT
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT)]
  rw [hbij, sum_powerset_neg_one_pow_card]

/-- Negative witness: constant coloring on the edge `simplex (Finset.univ : Finset (Fin 2))`
is not completely balanced. -/
theorem not_isCompletelyBalanced_simplex_const :
    ¬ (simplex (Finset.univ : Finset (Fin 2))).IsCompletelyBalanced (fun _ ↦ (0 : Fin 2)) := by
  intro h
  have hmax : Maximal (· ∈ simplex (Finset.univ : Finset (Fin 2))) Finset.univ :=
    ⟨self_mem_simplex.mpr Finset.univ_nonempty, fun ω hω _ ↦ (mem_simplex.mp hω).2⟩
  have hcard := (isCompletelyBalanced_iff_filter.mp h).2.2 Finset.univ hmax 0
  have heq : ((Finset.univ : Finset (Fin 2)).filter fun _ ↦ (0 : Fin 2) = 0) = Finset.univ := by
    ext x; simp
  rw [heq, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- Negative witness: the pure `1`-dimensional triangle boundary `simplexBoundary Finset.univ` on
`Fin 3` admits no completely balanced `2`-coloring. -/
theorem not_isCompletelyBalanced_simplexBoundary_fin_three (color : Fin 3 → Fin 2) :
    ¬ (simplexBoundary (Finset.univ : Finset (Fin 3))).IsCompletelyBalanced color := by
  intro h
  have hne : ∃ u v : Fin 3, u ≠ v ∧ color u = color v := by
    by_contra! hinj
    have hinj' : Function.Injective color := fun u v heq ↦ by_contra fun huv ↦ hinj u v huv heq
    have hcard := Fintype.card_le_of_injective color hinj'
    simp at hcard
  obtain ⟨u, v, huv, hcol⟩ := hne
  have huv_mem : ({u, v} : Finset (Fin 3)) ∈ simplexBoundary (Finset.univ : Finset (Fin 3)) := by
    refine mem_simplexBoundary.mpr ⟨Finset.insert_nonempty u {v}, Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun heq ↦ ?_⟩⟩
    have hc : ({u, v} : Finset (Fin 3)).card = 3 := by
      rw [heq, Finset.card_univ, Fintype.card_fin]
    have hle : ({u, v} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two
    omega
  have huv_max : Maximal (· ∈ simplexBoundary (Finset.univ : Finset (Fin 3))) {u, v} := by
    refine ⟨huv_mem, fun ω hω hsub ↦ ?_⟩
    have hcard : ({u, v} : Finset (Fin 3)).card = 2 := Finset.card_pair huv
    have hle : ω.card ≤ 2 := by
      simpa [Fintype.card_fin] using h.isPure.card_le hω
    exact le_of_eq (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hcard1 := (isCompletelyBalanced_iff_filter.mp h).2.2 {u, v} huv_max (color u)
  have hpair : ({u, v} : Finset (Fin 3)).filter (fun w ↦ color w = color u) = {u, v} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hw ↦ hw.1,
      fun hw ↦ ⟨hw, hw.elim (fun hwu ↦ hwu ▸ rfl) (fun hwv ↦ hwv ▸ hcol.symm)⟩⟩
  rw [hpair, Finset.card_pair huv] at hcard1
  omega

/-- Non-vacuity positive witness: on `Fin (d + 1)`, there exists a completely balanced complex. -/
theorem exists_isCompletelyBalanced_fin (d : ℕ) :
    ∃ (K : PreAbstractSimplicialComplex (Fin (d + 1))) (color : Fin (d + 1) → Fin (d + 1)),
      K.IsCompletelyBalanced color :=
  ⟨simplex Finset.univ, id, isCompletelyBalanced_simplex_univ_fin d⟩

/-- Non-tautology witness: there exists a pure `1`-complex on `Fin 3` with no completely balanced
`2`-coloring. -/
theorem exists_not_isCompletelyBalanced_isPure_fin_three :
    ∃ K : PreAbstractSimplicialComplex (Fin 3),
      K.IsPure 1 ∧ ∀ color : Fin 3 → Fin 2, ¬ K.IsCompletelyBalanced color :=
  ⟨simplexBoundary Finset.univ, isPure_simplexBoundary (by simp),
    not_isCompletelyBalanced_simplexBoundary_fin_three⟩

end Witnesses

end PreAbstractSimplicialComplex
