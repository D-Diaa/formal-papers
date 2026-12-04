/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.BundleReduction
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SlicePushforward
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Base-Hyperplane Splitting, Hermitian Veronese Embedding, and Order-2 Shear

This module constructs the geometric infrastructure for the Vassiliev resolution of the
discriminant complement:

1. **Base-hyperplane splitting** (`tupleSplitHomeo`, `tupleOfSplit`, `BaseFib`, `RestHyp`):
   identifies `HomogTupleSpace N d` with `BaseFib h × RestHyp N d`, matching
   `baseZeroHyperplane N d` with `{0} × RestHyp N d` and `baseZeroSlice` with `sliceSet`.
2. **Hermitian Veronese embedding** (`veroneseEmbed : (ℙ^N_ℂ)^{an} → VerAmb N M`):
   `[z] ↦ (z^α * conj(z)^β / ‖z‖_2^{2M})_{α,β}`, which is continuous, `ℂˣ`-invariant, bounded in
   norm by `1`, and maps any `≤ M + 1` distinct points to `ℝ`-linearly independent vectors.
3. **Canonical order-2 vanishing linear shear** (`canonicalOrderTwoPoly`, `orderTwoShear`):
   global symmetric continuous shear vanishing to order `2` at `r + 1` points away from
   `basePoint N` and evaluating to `1` at `basePoint N`.

## Main declarations

* `AlgebraicGeometry.baseMonom`, `AlgebraicGeometry.TotalMonomIdx`,
  `AlgebraicGeometry.RestMonomIdx`, `AlgebraicGeometry.BaseFib`, `AlgebraicGeometry.RestHyp`,
  `AlgebraicGeometry.totalToSplitCLE`, `AlgebraicGeometry.tupleSplitHomeo`,
  `AlgebraicGeometry.tupleOfSplit`, `AlgebraicGeometry.baseZeroSliceHomeoSliceSet`:
  base-hyperplane splitting of `HomogTupleSpace N d`.
* `AlgebraicGeometry.VeroneseIdx`, `AlgebraicGeometry.VerAmb`,
  `AlgebraicGeometry.hermitianVeroneseVec`, `AlgebraicGeometry.veroneseEmbed`,
  `AlgebraicGeometry.linearIndependent_veroneseEmbed`,
  `AlgebraicGeometry.veroneseEmbed_simplex_vertices_unique`: Hermitian Veronese embedding, general
  position, and simplex vertex uniqueness.
* `AlgebraicGeometry.baseLinearForm`, `AlgebraicGeometry.canonicalOrderTwoPoly`,
  `AlgebraicGeometry.orderTwoShear`, `AlgebraicGeometry.isSingularAt_add_orderTwoShear_iff`,
  `AlgebraicGeometry.continuousOn_coeff_baseLinearForm`: canonical global order-2 vanishing shear.
-/

public section

noncomputable section

open CategoryTheory Limits Topology

namespace AlgebraicGeometry

/-! ### Section 1: Base-Hyperplane Splitting of `HomogTupleSpace N d` -/

section BaseSplitting

/-- The base monomial `X₀^k` in `HomogMonomialIndex N k`. -/
def baseMonom (N k : ℕ) : HomogMonomialIndex N k :=
  ⟨Finsupp.single 0 k, by simp [Finsupp.degree_eq_sum]⟩

/-- Underlying exponent vector of `baseMonom N k` is `Finsupp.single 0 k`. -/
@[simp]
lemma baseMonom_val (N k : ℕ) : (baseMonom N k).1 = Finsupp.single (0 : Fin (N + 1)) k := by rfl

/-- Total index type of all monomials across all `h` homogeneous components. -/
abbrev TotalMonomIdx (N : ℕ) {h : ℕ} (d : Fin h → ℕ) : Type :=
  Σ j : Fin h, HomogMonomialIndex N (d j)

/-- Index type of all monomials other than the base monomial `X₀^{d j}`. -/
abbrev RestMonomIdx (N : ℕ) {h : ℕ} (d : Fin h → ℕ) : Type :=
  { p : TotalMonomIdx N d // p.2 ≠ baseMonom N (d p.1) }

/-- The `h`-dimensional complex fiber of `X₀^{d j}` coefficients. -/
abbrev BaseFib (h : ℕ) : Type := Fin h → ℂ

/-- The complementary complex hyperplane of non-`X₀^{d j}` coefficients. -/
abbrev RestHyp (N : ℕ) {h : ℕ} (d : Fin h → ℕ) : Type := RestMonomIdx N d → ℂ

/-- Real dimension of `BaseFib h` is `2 * h`. -/
lemma finrank_BaseFib (h : ℕ) : Module.finrank ℝ (BaseFib h) = 2 * h := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Complex.finrank_real_complex, smul_eq_mul, mul_comm]

/-- Real dimension of `RestHyp N d` is `2 * Fintype.card (RestMonomIdx N d)`. -/
lemma finrank_RestHyp (N : ℕ) {h : ℕ} (d : Fin h → ℕ) :
    Module.finrank ℝ (RestHyp N d) = 2 * Fintype.card (RestMonomIdx N d) := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Complex.finrank_real_complex, smul_eq_mul, mul_comm]

/-- Real dimension of the split product `BaseFib h × RestHyp N d`. -/
lemma finrank_prod_split (N : ℕ) {h : ℕ} (d : Fin h → ℕ) :
    Module.finrank ℝ (BaseFib h × RestHyp N d) = 2 * h + 2 * Fintype.card (RestMonomIdx N d) := by
  rw [Module.finrank_prod, finrank_BaseFib, finrank_RestHyp]

/-- Cardinality decomposition `|TotalMonomIdx N d| = h + |RestMonomIdx N d|`. -/
lemma card_totalMonomIdx (N : ℕ) {h : ℕ} (d : Fin h → ℕ) :
    Fintype.card (TotalMonomIdx N d) = h + Fintype.card (RestMonomIdx N d) := by
  classical
  let e : TotalMonomIdx N d ≃ Fin h ⊕ RestMonomIdx N d :=
    { toFun := fun p ↦ if hp : p.2 = baseMonom N (d p.1) then Sum.inl p.1 else Sum.inr ⟨p, hp⟩
      invFun := fun s ↦ s.elim (fun j ↦ ⟨j, baseMonom N (d j)⟩) Subtype.val
      left_inv := fun ⟨j, m⟩ ↦ by
        by_cases hm : m = baseMonom N (d j)
        · subst hm; simp
        · simp [hm]
      right_inv := fun s ↦ by
        cases s with
        | inl j => simp
        | inr r => simp [r.2] }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]

/-- Real dimension of `BaseFib h × RestHyp N d` equals `2 * |TotalMonomIdx N d|`. -/
lemma finrank_prod_split_eq_card_total (N : ℕ) {h : ℕ} (d : Fin h → ℕ) :
    Module.finrank ℝ (BaseFib h × RestHyp N d) = 2 * Fintype.card (TotalMonomIdx N d) := by
  rw [finrank_prod_split, card_totalMonomIdx, mul_add]

/-- Lower bound `2 * d 0 ≤ finrank ℝ (RestHyp N d)` when `1 ≤ h ≤ N`. -/
lemma le_finrank_RestHyp {N h : ℕ} {d : Fin h → ℕ} (hh : 1 ≤ h) (hN : h ≤ N) :
    2 * d ⟨0, hh⟩ ≤ Module.finrank ℝ (RestHyp N d) := by
  rw [finrank_RestHyp]
  apply Nat.mul_le_mul_left 2
  let j₀ : Fin h := ⟨0, hh⟩
  let i₁ : Fin (N + 1) := ⟨1, by omega⟩
  have hi₁0 : i₁ ≠ 0 := by intro h0; have := congrArg Fin.val h0; dsimp [i₁] at this; omega
  let emb : Fin (d j₀) → RestMonomIdx N d := fun k ↦
    let s : Fin (N + 1) →₀ ℕ := Finsupp.single 0 (d j₀ - (k.1 + 1)) + Finsupp.single i₁ (k.1 + 1)
    have hs_deg : s.degree = d j₀ := by
      rw [Finsupp.degree_eq_sum]
      simp only [s, Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hk := k.2; omega
    have hs_ne : (⟨s, hs_deg⟩ : HomogMonomialIndex N (d j₀)) ≠ baseMonom N (d j₀) := by
      intro heq
      have hval := congrArg (fun m : HomogMonomialIndex N (d j₀) ↦ m.1 i₁) heq
      simp only [s, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hi₁0, baseMonom_val, zero_add] at hval
      omega
    ⟨⟨j₀, ⟨s, hs_deg⟩⟩, hs_ne⟩
  have hemb_inj : Function.Injective emb := by
    intro k₁ k₂ h
    have hval := congrArg (fun r : RestMonomIdx N d ↦ r.1.2.1 i₁) h
    simp only [emb, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hi₁0, zero_add] at hval
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective emb hemb_inj

/-- Continuous linear equivalence splitting `(TotalMonomIdx N d → ℂ)` into
`BaseFib h × RestHyp N d`. -/
def totalToSplitCLE (N : ℕ) {h : ℕ} (d : Fin h → ℕ) :
    (TotalMonomIdx N d → ℂ) ≃L[ℝ] (BaseFib h × RestHyp N d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun c ↦ (fun j ↦ c ⟨j, baseMonom N (d j)⟩, fun r ↦ c r.1)
      invFun := fun v p ↦ if hp : p.2 = baseMonom N (d p.1) then v.1 p.1 else v.2 ⟨p, hp⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun c ↦ funext fun ⟨j, m⟩ ↦ by
        by_cases hm : m = baseMonom N (d j)
        · subst hm; simp
        · simp [hm]
      right_inv := fun ⟨a, x⟩ ↦ Prod.ext (funext fun j ↦ by simp)
        (funext fun r ↦ by simp [r.2]) }

/-- `(totalToSplitCLE N d).symm v` evaluates to `v.1 j` on the base monomial `baseMonom N (d j)`. -/
@[simp]
lemma totalToSplitCLE_symm_apply_base {N h : ℕ} {d : Fin h → ℕ}
    (v : BaseFib h × RestHyp N d) (j : Fin h) :
    (totalToSplitCLE N d).symm v ⟨j, baseMonom N (d j)⟩ = v.1 j := by
  change (if hp : baseMonom N (d j) = baseMonom N (d j) then v.1 j else v.2 ⟨_, hp⟩) = v.1 j
  simp

/-- `(totalToSplitCLE N d).symm v` evaluates to `v.2 r` on a non-base monomial index `r`. -/
@[simp]
lemma totalToSplitCLE_symm_apply_rest {N h : ℕ} {d : Fin h → ℕ}
    (v : BaseFib h × RestHyp N d) (r : RestMonomIdx N d) :
    (totalToSplitCLE N d).symm v r.1 = v.2 r := by
  change (if hp : r.1.2 = baseMonom N (d r.1.1) then v.1 r.1.1 else v.2 ⟨r.1, hp⟩) = v.2 r
  rw [dite_eq_right r.2]

private def piSigmaHomeo (N : ℕ) {h : ℕ} (d : Fin h → ℕ) :
    (∀ j : Fin h, HomogMonomialIndex N (d j) → ℂ) ≃ₜ (TotalMonomIdx N d → ℂ) where
  toFun f p := f p.1 p.2
  invFun g j m := g ⟨j, m⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
  continuous_invFun := continuous_pi fun j ↦ continuous_pi fun m ↦
    continuous_apply (⟨j, m⟩ : TotalMonomIdx N d)

/-- Canonical homeomorphism splitting `HomogTupleSpace N d` into `BaseFib h × RestHyp N d`. -/
def tupleSplitHomeo (N : ℕ) {h : ℕ} (d : Fin h → ℕ) :
    HomogTupleSpace N d ≃ₜ BaseFib h × RestHyp N d :=
  (homogTupleSpaceHomeomorphCoeff N d).trans
    ((piSigmaHomeo N d).trans (totalToSplitCLE N d).toHomeomorph)

/-- Inverse of `tupleSplitHomeo`: reconstructs a homogeneous polynomial tuple from its split
coefficients `(a, x) ∈ BaseFib h × RestHyp N d`. -/
def tupleOfSplit {N h : ℕ} {d : Fin h → ℕ} (v : BaseFib h × RestHyp N d) :
    HomogTupleSpace N d :=
  (tupleSplitHomeo N d).symm v

/-- `(tupleSplitHomeo N d).symm` evaluates as `tupleOfSplit`. -/
@[simp]
lemma tupleSplitHomeo_symm_apply {N h : ℕ} {d : Fin h → ℕ} (v : BaseFib h × RestHyp N d) :
    (tupleSplitHomeo N d).symm v = tupleOfSplit v := by rfl

/-- `tupleSplitHomeo N d` is a left inverse to `tupleOfSplit`. -/
@[simp]
lemma tupleSplitHomeo_tupleOfSplit {N h : ℕ} {d : Fin h → ℕ} (v : BaseFib h × RestHyp N d) :
    tupleSplitHomeo N d (tupleOfSplit v) = v :=
  (tupleSplitHomeo N d).apply_symm_apply v

/-- `tupleOfSplit` is a left inverse to `tupleSplitHomeo N d`. -/
@[simp]
lemma tupleOfSplit_tupleSplitHomeo {N h : ℕ} {d : Fin h → ℕ} (F : HomogTupleSpace N d) :
    tupleOfSplit (tupleSplitHomeo N d F) = F :=
  (tupleSplitHomeo N d).symm_apply_apply F

/-- First coordinate of `tupleSplitHomeo N d F` is the `X₀^{d j}` coefficient of `F.component j`. -/
@[simp]
lemma tupleSplitHomeo_fst_apply {N h : ℕ} {d : Fin h → ℕ} (F : HomogTupleSpace N d) (j : Fin h) :
    (tupleSplitHomeo N d F).1 j = (F.component j).1.coeff (Finsupp.single 0 (d j)) :=
  homogTupleSpaceHomeomorphCoeff_apply N d F j (baseMonom N (d j))

/-- Second coordinate of `tupleSplitHomeo N d F` is the non-base monomial coefficients of `F`. -/
@[simp]
lemma tupleSplitHomeo_snd_apply {N h : ℕ} {d : Fin h → ℕ} (F : HomogTupleSpace N d)
    (r : RestMonomIdx N d) :
    (tupleSplitHomeo N d F).2 r = (F.component r.1.1).1.coeff r.1.2.1 :=
  homogTupleSpaceHomeomorphCoeff_apply N d F r.1.1 r.1.2

/-- Base-fiber coordinate of `tupleSplitHomeo N d F` vanishes iff `F ∈ baseZeroHyperplane N d`. -/
lemma tupleSplitHomeo_fst_eq_zero_iff {N h : ℕ} {d : Fin h → ℕ} (F : HomogTupleSpace N d) :
    (tupleSplitHomeo N d F).1 = 0 ↔ F ∈ baseZeroHyperplane N d := by
  rw [mem_baseZeroHyperplane_iff_coeff, funext_iff]
  simp only [tupleSplitHomeo_fst_apply, Pi.zero_apply]

/-- Monomial expansion of the `j`-th polynomial component of `tupleOfSplit v`. -/
lemma tupleOfSplit_component_eq_sum {N h : ℕ} {d : Fin h → ℕ} (v : BaseFib h × RestHyp N d)
    (j : Fin h) :
    ((tupleOfSplit v).component j).1 =
      ∑ s : HomogMonomialIndex N (d j),
        MvPolynomial.monomial s.1
          ((totalToSplitCLE N d).symm v ⟨j, s⟩) := by
  have h1 := congrArg Subtype.val
    ((homogSubmoduleEquivCoeff N (d j)).symm_apply_apply ((tupleOfSplit v).component j))
  rw [homogSubmoduleEquivCoeff_symm_apply] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [homogSubmoduleEquivCoeff_apply, ← homogTupleSpaceHomeomorphCoeff_apply]
  have h2 : piSigmaHomeo N d (homogTupleSpaceHomeomorphCoeff N d (tupleOfSplit v)) =
      (totalToSplitCLE N d).symm v := by
    apply (totalToSplitCLE N d).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact tupleSplitHomeo_tupleOfSplit v
  exact congrArg (MvPolynomial.monomial s.1) (congrFun h2 ⟨j, s⟩)

/-- `tupleOfSplit` is additive in each polynomial component. -/
lemma tupleOfSplit_add {N h : ℕ} {d : Fin h → ℕ} (v₁ v₂ : BaseFib h × RestHyp N d) (j : Fin h) :
    ((tupleOfSplit (v₁ + v₂)).component j).1 =
      ((tupleOfSplit v₁).component j).1 + ((tupleOfSplit v₂).component j).1 := by
  rw [tupleOfSplit_component_eq_sum, tupleOfSplit_component_eq_sum, tupleOfSplit_component_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_add, Pi.add_apply, map_add]

/-- `tupleOfSplit` commutes with real scalar multiplication in each polynomial component. -/
lemma tupleOfSplit_smul_real {N h : ℕ} {d : Fin h → ℕ} (t : ℝ) (v : BaseFib h × RestHyp N d)
    (j : Fin h) :
    ((tupleOfSplit (t • v)).component j).1 =
      (t : ℂ) • ((tupleOfSplit v).component j).1 := by
  rw [tupleOfSplit_component_eq_sum, tupleOfSplit_component_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, Pi.smul_apply, MvPolynomial.smul_monomial, Complex.real_smul, smul_eq_mul]

/-- Every split vector `(0, x)` with zero base fiber lies in `baseZeroHyperplane N d`. -/
lemma tupleOfSplit_zero_mem_baseZeroHyperplane {N h : ℕ} {d : Fin h → ℕ} (x : RestHyp N d) :
    tupleOfSplit (0, x) ∈ baseZeroHyperplane N d := by
  rw [← tupleSplitHomeo_fst_eq_zero_iff, tupleSplitHomeo_tupleOfSplit]

/-- The `sliceSet` of `tupleSplitHomeo N d '' S` consists of `x` with `tupleOfSplit (0, x) ∈ S`. -/
lemma sliceSet_image_tupleSplitHomeo {N h : ℕ} {d : Fin h → ℕ} (S : Set (HomogTupleSpace N d)) :
    sliceSet (tupleSplitHomeo N d '' S) = { x : RestHyp N d | tupleOfSplit (0, x) ∈ S } := by
  ext x
  constructor
  · rintro ⟨F, hFS, hFx⟩
    have hEq : F = tupleOfSplit (0, x) := by rw [← hFx, tupleOfSplit_tupleSplitHomeo]
    change tupleOfSplit (0, x) ∈ S; rwa [← hEq]
  · intro hx
    exact ⟨tupleOfSplit (0, x), hx, tupleSplitHomeo_tupleOfSplit (0, x)⟩

/-- Homeomorphism between `↥S` and `↥(tupleSplitHomeo N d '' S)`. -/
def subtypeHomeoTupleSplit {N h : ℕ} {d : Fin h → ℕ} (S : Set (HomogTupleSpace N d)) :
    ↥S ≃ₜ ↥(tupleSplitHomeo N d '' S) :=
  (tupleSplitHomeo N d).image S

/-- Homeomorphism between `↥(baseZeroSlice N d S)` and
`↥(sliceSet (tupleSplitHomeo N d '' S))`. -/
def baseZeroSliceHomeoSliceSet {N h : ℕ} {d : Fin h → ℕ} (S : Set (HomogTupleSpace N d)) :
    ↥(baseZeroSlice N d S) ≃ₜ ↥(sliceSet (tupleSplitHomeo N d '' S)) where
  toFun F := ⟨(tupleSplitHomeo N d F.1.1).2, by
    rw [sliceSet_image_tupleSplitHomeo]
    have h0 : (tupleSplitHomeo N d F.1.1).1 = 0 :=
      (tupleSplitHomeo_fst_eq_zero_iff F.1.1).2 ((mem_baseZeroSlice_iff F.1).1 F.2)
    have hEq : (0, (tupleSplitHomeo N d F.1.1).2) = tupleSplitHomeo N d F.1.1 :=
      Prod.ext h0.symm rfl
    change tupleOfSplit (0, (tupleSplitHomeo N d F.1.1).2) ∈ S
    rw [hEq, tupleOfSplit_tupleSplitHomeo]
    exact F.1.2⟩
  invFun x := ⟨⟨tupleOfSplit (0, x.1), by
      have hx : x.1 ∈ { y : RestHyp N d | tupleOfSplit (0, y) ∈ S } :=
        sliceSet_image_tupleSplitHomeo S ▸ x.2
      exact hx⟩,
    (mem_baseZeroSlice_iff _).2 (tupleOfSplit_zero_mem_baseZeroHyperplane x.1)⟩
  left_inv F := by
    apply Subtype.ext; apply Subtype.ext
    have h0 : (tupleSplitHomeo N d F.1.1).1 = 0 :=
      (tupleSplitHomeo_fst_eq_zero_iff F.1.1).2 ((mem_baseZeroSlice_iff F.1).1 F.2)
    have hEq : (0, (tupleSplitHomeo N d F.1.1).2) = tupleSplitHomeo N d F.1.1 :=
      Prod.ext h0.symm rfl
    change tupleOfSplit (0, (tupleSplitHomeo N d F.1.1).2) = F.1.1
    rw [hEq, tupleOfSplit_tupleSplitHomeo]
  right_inv x := by
    apply Subtype.ext
    change (tupleSplitHomeo N d (tupleOfSplit (0, x.1))).2 = x.1
    rw [tupleSplitHomeo_tupleOfSplit]
  continuous_toFun :=
    (continuous_snd.comp ((tupleSplitHomeo N d).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun :=
    (((tupleSplitHomeo N d).symm.continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _).subtype_mk _

/-- `baseZeroSliceHomeoSliceSet` intertwines `sliceIncl` with `subtypeHomeoTupleSplit`. -/
lemma subtypeHomeoTupleSplit_comm_sliceIncl {N h : ℕ} {d : Fin h → ℕ}
    (S : Set (HomogTupleSpace N d)) (F : ↥(baseZeroSlice N d S)) :
    sliceIncl (tupleSplitHomeo N d '' S) (baseZeroSliceHomeoSliceSet S F) =
      subtypeHomeoTupleSplit S F.1 := by
  rw [sliceIncl_apply]
  apply Subtype.ext
  have h0 : (tupleSplitHomeo N d F.1.1).1 = 0 :=
    (tupleSplitHomeo_fst_eq_zero_iff F.1.1).2 ((mem_baseZeroSlice_iff F.1).1 F.2)
  exact Prod.ext h0.symm rfl

end BaseSplitting


/-! ### Section 2: Hermitian Veronese Embedding `veroneseEmbed` -/

section HermitianVeronese

/-- Index type for the real coordinates of the Hermitian Veronese embedding of degree `M`. -/
abbrev VeroneseIdx (N M : ℕ) : Type :=
  HomogMonomialIndex N M × HomogMonomialIndex N M × Fin 2

/-- Ambient Euclidean space for the Hermitian Veronese embedding. -/
abbrev VerAmb (N M : ℕ) : Type := EuclideanSpace ℝ (VeroneseIdx N M)

/-- Real dimension of `VerAmb N M` is `2 * |HomogMonomialIndex N M|²`. -/
lemma finrank_VerAmb (N M : ℕ) :
    Module.finrank ℝ (VerAmb N M) = 2 * Fintype.card (HomogMonomialIndex N M) ^ 2 := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Lower bound `2 * (M + 1)² ≤ finrank ℝ (VerAmb N M)` for `1 ≤ N`. -/
lemma le_finrank_VerAmb {N M : ℕ} (hN : 1 ≤ N) :
    2 * (M + 1) ^ 2 ≤ Module.finrank ℝ (VerAmb N M) := by
  rw [finrank_VerAmb]
  apply Nat.mul_le_mul_left 2
  let i₁ : Fin (N + 1) := ⟨1, by omega⟩
  have hi₁0 : i₁ ≠ 0 := by intro h0; have := congrArg Fin.val h0; dsimp [i₁] at this; omega
  let emb : Fin (M + 1) → HomogMonomialIndex N M := fun k ↦
    ⟨Finsupp.single 0 (M - k.1) + Finsupp.single i₁ k.1, by
      rw [Finsupp.degree_eq_sum]
      simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hk := k.2; omega⟩
  have hinj : Function.Injective emb := fun k₁ k₂ h ↦ by
    have hval := congrArg (fun m : HomogMonomialIndex N M ↦ m.1 i₁) h
    simp only [emb, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hi₁0, zero_add] at hval
    exact Fin.ext hval
  have hle : M + 1 ≤ Fintype.card (HomogMonomialIndex N M) := by
    simpa using Fintype.card_le_of_injective emb hinj
  exact Nat.pow_le_pow_left hle 2

/-- Squared Hermitian Euclidean norm `∑ i, (re(z_i)^2 + im(z_i)^2)` of `z : Fin (N + 1) → ℂ`. -/
def vecNormSq {N : ℕ} (z : Fin (N + 1) → ℂ) : ℝ :=
  ∑ i : Fin (N + 1), ((z i).re ^ 2 + (z i).im ^ 2)

/-- Definitional sum formula for `vecNormSq z`. -/
lemma vecNormSq_eq_sum {N : ℕ} (z : Fin (N + 1) → ℂ) :
    vecNormSq z = ∑ i : Fin (N + 1), ((z i).re ^ 2 + (z i).im ^ 2) := by rfl

/-- `vecNormSq z` equals the sum of `Complex.normSq (z i)`. -/
lemma vecNormSq_eq_sum_normSq {N : ℕ} (z : Fin (N + 1) → ℂ) :
    vecNormSq z = ∑ i : Fin (N + 1), Complex.normSq (z i) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.normSq_apply]; ring

/-- `vecNormSq z` is nonnegative. -/
lemma vecNormSq_nonneg {N : ℕ} (z : Fin (N + 1) → ℂ) : 0 ≤ vecNormSq z :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- `vecNormSq z` is strictly positive whenever `z ≠ 0`. -/
lemma vecNormSq_pos {N : ℕ} {z : Fin (N + 1) → ℂ} (hz : z ≠ 0) : 0 < vecNormSq z := by
  rw [vecNormSq_eq_sum_normSq]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  exact Finset.sum_pos' (fun j _ ↦ Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ i, Complex.normSq_pos.2 hi⟩

/-- `vecNormSq` scales by `Complex.normSq c` under complex scalar multiplication. -/
lemma vecNormSq_smul {N : ℕ} (c : ℂ) (z : Fin (N + 1) → ℂ) :
    vecNormSq (c • z) = Complex.normSq c * vecNormSq z := by
  simp only [vecNormSq_eq_sum_normSq, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]

/-- `vecNormSq` is continuous on `Fin (N + 1) → ℂ`. -/
lemma continuous_vecNormSq (N : ℕ) : Continuous (vecNormSq (N := N)) := by
  change Continuous fun z : Fin (N + 1) → ℂ ↦ ∑ i : Fin (N + 1), ((z i).re ^ 2 + (z i).im ^ 2)
  exact continuous_finsetSum _ fun i _ ↦
    ((Complex.continuous_re.comp (continuous_apply i)).pow 2).add
      ((Complex.continuous_im.comp (continuous_apply i)).pow 2)

/-- The `(α, β)` complex entry of the Hermitian Veronese map:
`z^α * conj(z)^β / (‖z‖_2^2)^M`. -/
def veroneseEntry {N M : ℕ} (z : Fin (N + 1) → ℂ) (α β : HomogMonomialIndex N M) : ℂ :=
  ((∏ i : Fin (N + 1), z i ^ α.1 i) * starRingEnd ℂ (∏ i : Fin (N + 1), z i ^ β.1 i)) /
    ((vecNormSq z ^ M : ℝ) : ℂ)

/-- Definitional formula for `veroneseEntry z α β`. -/
lemma veroneseEntry_eq {N M : ℕ} (z : Fin (N + 1) → ℂ) (α β : HomogMonomialIndex N M) :
    veroneseEntry z α β =
      ((∏ i : Fin (N + 1), z i ^ α.1 i) * starRingEnd ℂ (∏ i : Fin (N + 1), z i ^ β.1 i)) /
        ((vecNormSq z ^ M : ℝ) : ℂ) := by rfl

/-- `veroneseEntry` is invariant under nonzero complex scalar multiplication. -/
lemma veroneseEntry_smul {N M : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (N + 1) → ℂ)
    (α β : HomogMonomialIndex N M) :
    veroneseEntry (c • z) α β = veroneseEntry z α β := by
  rw [veroneseEntry_eq, veroneseEntry_eq]
  have hprod : ∀ γ : HomogMonomialIndex N M,
      ∏ i : Fin (N + 1), (c * z i) ^ γ.1 i = c ^ M * ∏ i : Fin (N + 1), z i ^ γ.1 i := by
    intro γ
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ i : Fin (N + 1), γ.1 i = M := by
      have := γ.2; rwa [Finsupp.degree_eq_sum] at this
    rw [hsum]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hprod α, hprod β, map_mul, map_pow, vecNormSq_smul, mul_pow, Complex.ofReal_mul]
  simp only [Complex.ofReal_pow]
  have hcc : c ^ M * (starRingEnd ℂ c) ^ M = ((Complex.normSq c : ℝ) : ℂ) ^ M := by
    rw [← mul_pow, Complex.mul_conj]
  have hcnz : ((Complex.normSq c : ℝ) : ℂ) ^ M ≠ 0 :=
    pow_ne_zero M (Complex.ofReal_ne_zero.2 (Complex.normSq_pos.2 hc).ne')
  calc
    c ^ M * (∏ i, z i ^ α.1 i) * ((starRingEnd ℂ c) ^ M * starRingEnd ℂ (∏ i, z i ^ β.1 i)) /
        (((Complex.normSq c : ℝ) : ℂ) ^ M * ((vecNormSq z : ℝ) : ℂ) ^ M)
      = ((c ^ M * (starRingEnd ℂ c) ^ M) *
          ((∏ i, z i ^ α.1 i) * starRingEnd ℂ (∏ i, z i ^ β.1 i))) /
        (((Complex.normSq c : ℝ) : ℂ) ^ M * ((vecNormSq z : ℝ) : ℂ) ^ M) := by ring
    _ = (((Complex.normSq c : ℝ) : ℂ) ^ M *
          ((∏ i, z i ^ α.1 i) * starRingEnd ℂ (∏ i, z i ^ β.1 i))) /
        (((Complex.normSq c : ℝ) : ℂ) ^ M * ((vecNormSq z : ℝ) : ℂ) ^ M) := by rw [hcc]
    _ = (∏ i, z i ^ α.1 i) * starRingEnd ℂ (∏ i, z i ^ β.1 i) /
        ((vecNormSq z : ℝ) : ℂ) ^ M := mul_div_mul_left _ _ hcnz

/-- Elementary multinomial inequality `∑_α ∏_i a_i^{α_i} ≤ (∑_i a_i)^M` for `a_i ≥ 0`. -/
private lemma sum_monom_prod_le_pow {N : ℕ} :
    ∀ (M : ℕ) (a : Fin (N + 1) → ℝ), (∀ i, 0 ≤ a i) →
      ∑ α : HomogMonomialIndex N M, ∏ i : Fin (N + 1), a i ^ α.1 i ≤ (∑ i, a i) ^ M := by
  intro M
  induction M with
  | zero =>
    intro a _
    have hsub : ∀ α : HomogMonomialIndex N 0, α = ⟨0, by simp⟩ := fun ⟨s, hs⟩ ↦ by
      apply Subtype.ext; ext i
      rw [Finsupp.degree_eq_sum] at hs
      exact (Finset.sum_eq_zero_iff.1 hs i (Finset.mem_univ i))
    rw [Finset.sum_eq_single ⟨0, by simp⟩]
    · simp
    · intro α _ hne; exact absurd (hsub α) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ M ih =>
    intro a ha
    classical
    have hne : ∀ α : HomogMonomialIndex N (M + 1), α.1.support.Nonempty := fun α ↦ by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdeg := α.2
      rw [Finsupp.degree_eq_sum, ← Finset.sum_subset (Finset.subset_univ α.1.support)
        (fun i _ hi ↦ Finsupp.notMem_support_iff.1 hi), hempty, Finset.sum_empty] at hdeg
      omega
    let φ : HomogMonomialIndex N (M + 1) → Fin (N + 1) × HomogMonomialIndex N M := fun α ↦
      let i₀ := α.1.support.min' (hne α)
      have hi₀ : 1 ≤ α.1 i₀ :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (Finset.min'_mem _ (hne α)))
      let s' : Fin (N + 1) →₀ ℕ := α.1 - Finsupp.single i₀ 1
      have hs'_add : s' + Finsupp.single i₀ 1 = α.1 := by
        ext j
        simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hj : i₀ = j
        · subst hj; simp; omega
        · simp [hj]
      have hs'_deg : s'.degree = M := by
        have h1 := congrArg Finsupp.degree hs'_add
        rw [Finsupp.degree_eq_sum, α.2] at h1
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
        rw [Finsupp.degree_eq_sum]; omega
      (i₀, ⟨s', hs'_deg⟩)
    have hφ_inj : Function.Injective φ := fun α β h ↦ by
      have h1 : (φ α).1 = (φ β).1 := congrArg Prod.fst h
      have h2 : (φ α).2.1 = (φ β).2.1 := congrArg (fun p ↦ p.2.1) h
      apply Subtype.ext
      have hadd : ∀ γ : HomogMonomialIndex N (M + 1),
          (φ γ).2.1 + Finsupp.single (φ γ).1 1 = γ.1 := fun γ ↦ by
        ext j
        simp only [φ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hj : γ.1.support.min' (hne γ) = j
        · subst hj
          have hp : 1 ≤ γ.1 (γ.1.support.min' (hne γ)) :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (Finset.min'_mem _ (hne γ)))
          simp; omega
        · simp [hj]
      rw [← hadd α, ← hadd β, h1, h2]
    have hterm : ∀ α : HomogMonomialIndex N (M + 1),
        ∏ i : Fin (N + 1), a i ^ α.1 i =
          a (φ α).1 * ∏ i : Fin (N + 1), a i ^ (φ α).2.1 i := fun α ↦ by
      let i₀ := (φ α).1
      have hi₀ : 1 ≤ α.1 i₀ :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (Finset.min'_mem _ (hne α)))
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ a i ^ α.1 i) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ a i ^ (φ α).2.1 i) (Finset.mem_univ i₀),
        ← mul_assoc]
      have hpow : a i₀ ^ α.1 i₀ = a i₀ * a i₀ ^ (φ α).2.1 i₀ := by
        have hs' : (φ α).2.1 i₀ = α.1 i₀ - 1 := by simp [φ, i₀]
        rw [hs', ← pow_succ', Nat.sub_add_cancel hi₀]
      rw [hpow]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne' : i₀ ≠ j := (Finset.mem_erase.1 hj).1.symm
      have hs' : (φ α).2.1 j = α.1 j := by
        change α.1 j - Finsupp.single i₀ 1 j = α.1 j
        rw [Finsupp.single_eq_of_ne hne'.symm, Nat.sub_zero]
      rw [hs']
    calc
      ∑ α : HomogMonomialIndex N (M + 1), ∏ i, a i ^ α.1 i
        = ∑ α : HomogMonomialIndex N (M + 1), a (φ α).1 * ∏ i, a i ^ (φ α).2.1 i :=
          Finset.sum_congr rfl fun α _ ↦ hterm α
      _ = ∑ p ∈ Finset.univ.image φ, a p.1 * ∏ i, a i ^ p.2.1 i :=
          (Finset.sum_image (f := fun p : Fin (N + 1) × HomogMonomialIndex N M ↦
            a p.1 * ∏ i, a i ^ p.2.1 i) (fun α _ β _ h ↦ hφ_inj h)).symm
      _ ≤ ∑ p : Fin (N + 1) × HomogMonomialIndex N M, a p.1 * ∏ i, a i ^ p.2.1 i :=
          Finset.sum_le_univ_sum_of_nonneg fun p ↦
            mul_nonneg (ha p.1) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (ha i) _)
      _ = (∑ i : Fin (N + 1), a i) * ∑ β : HomogMonomialIndex N M, ∏ i, a i ^ β.1 i := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦
            (Finset.mul_sum Finset.univ (fun β : HomogMonomialIndex N M ↦ ∏ k, a k ^ β.1 k)
              (a i)).symm
      _ ≤ (∑ i : Fin (N + 1), a i) * (∑ i : Fin (N + 1), a i) ^ M :=
          mul_le_mul_of_nonneg_left (ih a ha) (Finset.sum_nonneg fun i _ ↦ ha i)
      _ = (∑ i : Fin (N + 1), a i) ^ (M + 1) := by rw [pow_succ']

/-- Hermitian Veronese vector in `VerAmb N M` associated to `z : Fin (N + 1) → ℂ`. -/
def hermitianVeroneseVec (N M : ℕ) (z : Fin (N + 1) → ℂ) : VerAmb N M :=
  WithLp.toLp 2 fun idx ↦
    if idx.2.2 = 0 then (veroneseEntry z idx.1 idx.2.1).re
    else (veroneseEntry z idx.1 idx.2.1).im

/-- Real-part coordinate `(α, β, 0)` of `hermitianVeroneseVec N M z`. -/
@[simp]
lemma hermitianVeroneseVec_apply_zero (N M : ℕ) (z : Fin (N + 1) → ℂ)
    (α β : HomogMonomialIndex N M) :
    hermitianVeroneseVec N M z (α, β, 0) = (veroneseEntry z α β).re := by rfl

/-- Imaginary-part coordinate `(α, β, 1)` of `hermitianVeroneseVec N M z`. -/
@[simp]
lemma hermitianVeroneseVec_apply_one (N M : ℕ) (z : Fin (N + 1) → ℂ)
    (α β : HomogMonomialIndex N M) :
    hermitianVeroneseVec N M z (α, β, 1) = (veroneseEntry z α β).im := by rfl

/-- `hermitianVeroneseVec N M` is invariant under nonzero complex scalar multiplication. -/
lemma hermitianVeroneseVec_smul {N M : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (N + 1) → ℂ) :
    hermitianVeroneseVec N M (c • z) = hermitianVeroneseVec N M z := by
  ext ⟨α, β, b⟩
  fin_cases b <;> simp [hermitianVeroneseVec, veroneseEntry_smul hc]

/-- `hermitianVeroneseVec N M` is continuous on `{z : Fin (N + 1) → ℂ | z ≠ 0}`. -/
lemma continuousOn_hermitianVeroneseVec (N M : ℕ) :
    ContinuousOn (hermitianVeroneseVec N M) { z : Fin (N + 1) → ℂ | z ≠ 0 } := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  rw [show Set.domRestrict { z : Fin (N + 1) → ℂ | z ≠ 0 } (hermitianVeroneseVec N M) =
      (WithLp.linearEquiv 2 ℝ (VeroneseIdx N M → ℝ)).symm.toContinuousLinearEquiv ∘
        (fun z : ↥{ z : Fin (N + 1) → ℂ | z ≠ 0 } ↦ fun idx : VeroneseIdx N M ↦
          if idx.2.2 = 0 then (veroneseEntry z.1 idx.1 idx.2.1).re
          else (veroneseEntry z.1 idx.1 idx.2.1).im) by rfl]
  refine (WithLp.linearEquiv 2 ℝ (VeroneseIdx N M → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun ⟨α, β, b⟩ ↦ ?_)
  have hentry : Continuous (fun z : ↥{ z : Fin (N + 1) → ℂ | z ≠ 0 } ↦
      veroneseEntry z.1 α β) := by
    simp_rw [veroneseEntry_eq]
    have hnum : Continuous (fun z : ↥{ z : Fin (N + 1) → ℂ | z ≠ 0 } ↦
        (∏ i, z.1 i ^ α.1 i) * starRingEnd ℂ (∏ i, z.1 i ^ β.1 i)) :=
      (continuous_finsetProd _ fun i _ ↦
        ((continuous_apply i).comp continuous_subtype_val).pow _).mul
        (Complex.continuous_conj.comp
          (continuous_finsetProd _ fun i _ ↦
            ((continuous_apply i).comp continuous_subtype_val).pow _))
    have hden : Continuous (fun z : ↥{ z : Fin (N + 1) → ℂ | z ≠ 0 } ↦
        ((vecNormSq z.1 ^ M : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (((continuous_vecNormSq N).comp continuous_subtype_val).pow M)
    exact hnum.div hden fun z ↦
      Complex.ofReal_ne_zero.2 (pow_ne_zero M (vecNormSq_pos z.2).ne')
  fin_cases b
  · exact Complex.continuous_re.comp hentry
  · exact Complex.continuous_im.comp hentry

/-- Every nonzero vector `z` satisfies `‖hermitianVeroneseVec N M z‖ ≤ 1`. -/
lemma norm_hermitianVeroneseVec_le_one {N M : ℕ} {z : Fin (N + 1) → ℂ} (hz : z ≠ 0) :
    ‖hermitianVeroneseVec N M z‖ ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [one_pow, EuclideanSpace.norm_sq_eq]
  have hsq_eq : ∑ idx : VeroneseIdx N M, ‖hermitianVeroneseVec N M z idx‖ ^ 2 =
      ∑ α : HomogMonomialIndex N M, ∑ β : HomogMonomialIndex N M,
        Complex.normSq (veroneseEntry z α β) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Fin.sum_univ_two, hermitianVeroneseVec_apply_zero, hermitianVeroneseVec_apply_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Complex.normSq_apply]
    ring
  rw [hsq_eq]
  have hden_pos : 0 < vecNormSq z ^ M := pow_pos (vecNormSq_pos hz) M
  have hentry_ns : ∀ α β : HomogMonomialIndex N M,
      Complex.normSq (veroneseEntry z α β) =
        ((∏ i, Complex.normSq (z i) ^ α.1 i) * (∏ i, Complex.normSq (z i) ^ β.1 i)) /
          (vecNormSq z ^ M) ^ 2 := by
    intro α β
    simp only [veroneseEntry, map_div₀, map_mul, Complex.normSq_conj, map_prod, map_pow,
      Complex.normSq_ofReal, sq]
  simp_rw [hentry_ns, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [div_le_one (pow_pos hden_pos 2), ← sq]
  have hle := sum_monom_prod_le_pow M (fun i ↦ Complex.normSq (z i))
    (fun i ↦ Complex.normSq_nonneg _)
  rw [← vecNormSq_eq_sum_normSq] at hle
  have hnn : 0 ≤ ∑ α : HomogMonomialIndex N M, ∏ i, Complex.normSq (z i) ^ α.1 i :=
    Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Complex.normSq_nonneg _) _
  nlinarith

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for `AlgebraicGeometry.hermitianVeroneseVec_apply_zero`. -/
lemma veroneseVec_apply_zero (N M : ℕ) (z : Fin (N + 1) → ℂ)
    (α β : HomogMonomialIndex N M) :
    hermitianVeroneseVec N M z (α, β, 0) = (veroneseEntry z α β).re :=
  hermitianVeroneseVec_apply_zero N M z α β

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for `AlgebraicGeometry.hermitianVeroneseVec_apply_one`. -/
lemma veroneseVec_apply_one (N M : ℕ) (z : Fin (N + 1) → ℂ)
    (α β : HomogMonomialIndex N M) :
    hermitianVeroneseVec N M z (α, β, 1) = (veroneseEntry z α β).im :=
  hermitianVeroneseVec_apply_one N M z α β

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for `AlgebraicGeometry.hermitianVeroneseVec_smul`. -/
lemma veroneseVec_smul {N M : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (N + 1) → ℂ) :
    hermitianVeroneseVec N M (c • z) = hermitianVeroneseVec N M z :=
  hermitianVeroneseVec_smul hc z

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for `AlgebraicGeometry.continuousOn_hermitianVeroneseVec`. -/
lemma continuousOn_veroneseVec (N M : ℕ) :
    ContinuousOn (hermitianVeroneseVec N M) { z : Fin (N + 1) → ℂ | z ≠ 0 } :=
  continuousOn_hermitianVeroneseVec N M

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for `AlgebraicGeometry.norm_hermitianVeroneseVec_le_one`. -/
lemma norm_veroneseVec_le_one {N M : ℕ} {z : Fin (N + 1) → ℂ} (hz : z ≠ 0) :
    ‖hermitianVeroneseVec N M z‖ ≤ 1 :=
  norm_hermitianVeroneseVec_le_one hz

/-- The Hermitian Veronese embedding `(ℙ^N_ℂ)^{an} → VerAmb N M`. -/
def veroneseEmbed (N M : ℕ) (p : (projectiveSpace ℂ N).Analytification ℂ) : VerAmb N M :=
  hermitianVeroneseVec N M (Classical.choose (exists_projPointOfVec_eq p))

/-- `veroneseEmbed N M` evaluated on `projPointOfVec z hz` equals `hermitianVeroneseVec N M z`. -/
@[simp]
lemma veroneseEmbed_projPointOfVec {N M : ℕ} {z : Fin (N + 1) → ℂ} (hz : z ≠ 0) :
    veroneseEmbed N M (projPointOfVec z hz) = hermitianVeroneseVec N M z := by
  dsimp only [veroneseEmbed]
  have hspec := Classical.choose_spec (exists_projPointOfVec_eq (projPointOfVec z hz))
  obtain ⟨c, hc, hcz⟩ := (projPointOfVec_eq_iff hspec.1 hz).1 hspec.2
  rw [hcz, hermitianVeroneseVec_smul hc]

/-- Every point in `(ℙ^N_ℂ)^{an}` satisfies `‖veroneseEmbed N M p‖ ≤ 1`. -/
lemma norm_veroneseEmbed_le_one (N M : ℕ) (p : (projectiveSpace ℂ N).Analytification ℂ) :
    ‖veroneseEmbed N M p‖ ≤ 1 := by
  obtain ⟨z, hz, rfl⟩ := exists_projPointOfVec_eq p
  rw [veroneseEmbed_projPointOfVec hz]
  exact norm_hermitianVeroneseVec_le_one hz

/-- The Hermitian Veronese embedding `veroneseEmbed N M` is continuous. -/
lemma continuous_veroneseEmbed (N M : ℕ) : Continuous (veroneseEmbed N M) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have hmem : p₀ ∈ ⋃ i : Fin (N + 1), Set.range (projectiveSpaceChartEmbedding ℂ N i) := by
    rw [iUnion_range_projectiveSpaceChartEmbedding ℂ N]; exact Set.mem_univ p₀
  obtain ⟨i, w₀, hw₀⟩ := Set.mem_iUnion.1 hmem
  let chart := projectiveSpaceChartEmbedding ℂ N i
  have hopen : IsOpenEmbedding chart := isOpenEmbedding_projectiveSpaceChartEmbedding ℂ N i
  let e : (Fin N → ℂ) ≃ₜ ↥(Set.range chart) := hopen.isEmbedding.toHomeomorph
  have hcont_on : ContinuousOn (veroneseEmbed N M) (Set.range chart) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hfun : Set.domRestrict (Set.range chart) (veroneseEmbed N M) =
        fun q : ↥(Set.range chart) ↦
          hermitianVeroneseVec N M (Fin.insertNth i 1 (e.symm q)) := by
      funext q
      have hq : chart (e.symm q) = q.1 := congrArg Subtype.val (e.apply_symm_apply q)
      change veroneseEmbed N M q.1 = _
      rw [← hq]
      dsimp only [chart]
      rw [← projPointOfVec_insertNth i (e.symm q),
        veroneseEmbed_projPointOfVec (insertNth_one_ne_zero i (e.symm q))]
    rw [hfun]
    have hins : Continuous (fun q : ↥(Set.range chart) ↦
        Fin.insertNth (α := fun _ ↦ ℂ) i 1 (e.symm q)) := by
      refine continuous_pi fun k ↦ ?_
      refine Fin.succAboveCases (i := i) ?_ ?_ k
      · simp only [Fin.insertNth_apply_same]; exact continuous_const
      · intro r; simp only [Fin.insertNth_apply_succAbove]
        exact (continuous_apply r).comp e.symm.continuous
    exact (continuousOn_hermitianVeroneseVec N M).comp_continuous hins fun q ↦
      insertNth_one_ne_zero i _
  exact hcont_on.continuousAt (hopen.isOpen_range.mem_nhds ⟨w₀, hw₀⟩)

/-- Private helper: given non-collinear `u, v ∈ ℂ^{N+1}` with `v ≠ 0`, construct a homogeneous
linear form `L` with `L(u) = 1` and `L(v) = 0`. -/
private lemma exists_linearForm_one_zero_local {N : ℕ} {u v : Fin (N + 1) → ℂ} (hv : v ≠ 0)
    (hnc : ∀ c : ℂ, u ≠ c • v) :
    ∃ L : MvPolynomial (Fin (N + 1)) ℂ, L.IsHomogeneous 1 ∧
      MvPolynomial.aeval u L = 1 ∧ MvPolynomial.aeval v L = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hne : u ≠ (u i / v i) • v := hnc (u i / v i)
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  simp only [Pi.smul_apply, smul_eq_mul] at hk
  have hdet : u k * v i - u i * v k ≠ 0 := by
    intro h0; apply hk; rw [div_mul_eq_mul_div, eq_div_iff hi]; linear_combination h0
  let c₁ : ℂ := v i / (u k * v i - u i * v k)
  let c₂ : ℂ := -v k / (u k * v i - u i * v k)
  refine ⟨MvPolynomial.C c₁ * MvPolynomial.X k + MvPolynomial.C c₂ * MvPolynomial.X i, ?_, ?_, ?_⟩
  · have h1 : (MvPolynomial.C c₁ * MvPolynomial.X k).IsHomogeneous 1 := by
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C _ c₁).mul (MvPolynomial.isHomogeneous_X ℂ k)
    have h2 : (MvPolynomial.C c₂ * MvPolynomial.X i).IsHomogeneous 1 := by
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C _ c₂).mul (MvPolynomial.isHomogeneous_X ℂ i)
    exact h1.add h2
  · simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply]
    have h1 : c₁ * u k + c₂ * u i = (u k * v i - u i * v k) / (u k * v i - u i * v k) := by
      dsimp only [c₁, c₂]; ring
    rw [h1, div_self hdet]
  · simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply, c₁, c₂]
    ring

/-- **General position of the Hermitian Veronese embedding**: any `s ≤ M + 1` distinct points in
`(ℙ^N_ℂ)^{an}` have `ℝ`-linearly independent images under `veroneseEmbed N M`. -/
theorem linearIndependent_veroneseEmbed {N M s : ℕ} (hs : s ≤ M + 1)
    {p : Fin s → (projectiveSpace ℂ N).Analytification ℂ} (hp : Function.Injective p) :
    LinearIndependent ℝ (fun a : Fin s ↦ veroneseEmbed N M (p a)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc a₀
  choose z hz hzp using fun a : Fin s ↦ exists_projPointOfVec_eq (p a)
  have hnc : ∀ a b : Fin s, a ≠ b → ∀ t : ℂ, z a ≠ t • z b := by
    intro a b hab t heq
    by_cases ht : t = 0
    · exact hz a (by rw [heq, ht, zero_smul])
    · apply hab; apply hp
      rw [← hzp a, ← hzp b, projPointOfVec_eq_iff (hz a) (hz b)]
      exact ⟨t, ht, heq⟩
  let S : Finset (Fin s) := Finset.univ.erase a₀
  have hcardS : S.card = s - 1 := by simp [S]
  have hchoose (b : { b : Fin s // b ∈ S }) :
      ∃ L : MvPolynomial (Fin (N + 1)) ℂ, L.IsHomogeneous 1 ∧
        MvPolynomial.aeval (z a₀) L = 1 ∧ MvPolynomial.aeval (z b.1) L = 0 :=
    exists_linearForm_one_zero_local (hz b.1) (hnc a₀ b.1 (Finset.ne_of_mem_erase b.2).symm)
  let L (b : Fin s) : MvPolynomial (Fin (N + 1)) ℂ :=
    if hb : b ∈ S then Classical.choose (hchoose ⟨b, hb⟩) else 1
  have hL_hom (b : Fin s) (hb : b ∈ S) : (L b).IsHomogeneous 1 := by
    rw [show L b = _ from dite_eq_left hb]; exact (Classical.choose_spec (hchoose ⟨b, hb⟩)).1
  have hL_one (b : Fin s) (hb : b ∈ S) : MvPolynomial.aeval (z a₀) (L b) = 1 := by
    rw [show L b = _ from dite_eq_left hb]; exact (Classical.choose_spec (hchoose ⟨b, hb⟩)).2.1
  have hL_zero (b : Fin s) (hb : b ∈ S) : MvPolynomial.aeval (z b) (L b) = 0 := by
    rw [show L b = _ from dite_eq_left hb]; exact (Classical.choose_spec (hchoose ⟨b, hb⟩)).2.2
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 (hz a₀)
  let L₀ : MvPolynomial (Fin (N + 1)) ℂ := MvPolynomial.C (z a₀ k₀)⁻¹ * MvPolynomial.X k₀
  have hL₀_hom : L₀.IsHomogeneous 1 := by
    simpa only [zero_add] using
      (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℂ k₀)
  have hL₀_one : MvPolynomial.aeval (z a₀) L₀ = 1 := by
    simp [L₀, inv_mul_cancel₀ hk₀]
  let P : MvPolynomial (Fin (N + 1)) ℂ := (∏ b ∈ S, L b) * L₀ ^ (M - (s - 1))
  have hP_hom : P.IsHomogeneous M := by
    have hprod : (∏ b ∈ S, L b).IsHomogeneous S.card := by
      simpa using MvPolynomial.IsHomogeneous.prod S L (fun _ ↦ 1) hL_hom
    have hpow : (L₀ ^ (M - (s - 1))).IsHomogeneous (M - (s - 1)) := by
      simpa using hL₀_hom.pow (M - (s - 1))
    have hmul := hprod.mul hpow
    rwa [hcardS, Nat.add_sub_of_le (by omega : s - 1 ≤ M)] at hmul
  have hP_one : MvPolynomial.aeval (z a₀) P = 1 := by
    simp only [P, map_mul, map_pow, map_prod, hL₀_one, one_pow, mul_one]
    exact Finset.prod_eq_one hL_one
  have hP_zero : ∀ b : Fin s, b ≠ a₀ → MvPolynomial.aeval (z b) P = 0 := by
    intro b hba
    have hbS : b ∈ S := Finset.mem_erase.2 ⟨hba, Finset.mem_univ b⟩
    simp only [P, map_mul, map_prod]
    rw [Finset.prod_eq_zero hbS (hL_zero b hbS), zero_mul]
  let pCoeff (α : HomogMonomialIndex N M) : ℂ := P.coeff α.1
  have haeval_P : ∀ w : Fin (N + 1) → ℂ,
      MvPolynomial.aeval w P =
        ∑ α : HomogMonomialIndex N M, pCoeff α * ∏ i : Fin (N + 1), w i ^ α.1 i := by
    intro w
    have hPeq := (homogSubmoduleEquivCoeff N M).symm_apply_apply
      ⟨P, (MvPolynomial.mem_homogeneousSubmodule M _).2 hP_hom⟩
    have hPsum : P = ∑ α : HomogMonomialIndex N M, MvPolynomial.monomial α.1 (pCoeff α) := by
      have hval := congrArg Subtype.val hPeq
      rw [homogSubmoduleEquivCoeff_symm_apply] at hval
      simp_rw [homogSubmoduleEquivCoeff_apply] at hval
      exact hval.symm
    conv_lhs => rw [hPsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
      Finsupp.prod_fintype _ _ (by simp)]
  let pair : VerAmb N M → ℂ := fun v ↦
    ∑ α : HomogMonomialIndex N M, ∑ β : HomogMonomialIndex N M,
      pCoeff α * starRingEnd ℂ (pCoeff β) * ⟨v (α, β, 0), v (α, β, 1)⟩
  have hpair_zero : pair 0 = 0 := by
    have h0 : ({ re := (0 : ℝ), im := (0 : ℝ) } : ℂ) = 0 := rfl
    simp [pair, h0]
  have hpair_sum : pair (∑ a : Fin s, c a • veroneseEmbed N M (p a)) =
      ∑ a : Fin s, (c a : ℂ) * pair (veroneseEmbed N M (p a)) := by
    simp only [pair, Finset.mul_sum]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext α
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hcoord : (⟨(∑ a : Fin s, c a • veroneseEmbed N M (p a)) (α, β, 0),
        (∑ a : Fin s, c a • veroneseEmbed N M (p a)) (α, β, 1)⟩ : ℂ) =
        ∑ a : Fin s, (c a : ℂ) * ⟨veroneseEmbed N M (p a) (α, β, 0),
          veroneseEmbed N M (p a) (α, β, 1)⟩ := by
      apply Complex.ext <;> simp [Finset.sum_apply, Complex.mul_re, Complex.mul_im]
    rw [hcoord, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hpair_emb : ∀ a : Fin s,
      pair (veroneseEmbed N M (p a)) =
        (MvPolynomial.aeval (z a) P * starRingEnd ℂ (MvPolynomial.aeval (z a) P)) /
          ((vecNormSq (z a) ^ M : ℝ) : ℂ) := by
    intro a
    rw [← hzp a, veroneseEmbed_projPointOfVec (hz a)]
    simp only [pair, hermitianVeroneseVec_apply_zero, hermitianVeroneseVec_apply_one,
      Complex.eta]
    rw [haeval_P (z a), map_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [veroneseEntry, map_mul]
    ring
  have h0 : ∑ a : Fin s, (c a : ℂ) * pair (veroneseEmbed N M (p a)) = 0 := by
    rw [← hpair_sum, hc, hpair_zero]
  rw [Finset.sum_eq_single a₀] at h0
  · rw [hpair_emb a₀, hP_one, map_one, mul_one] at h0
    have hden : ((vecNormSq (z a₀) ^ M : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (pow_ne_zero M (vecNormSq_pos (hz a₀)).ne')
    have hc0 : (c a₀ : ℂ) = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h (div_ne_zero one_ne_zero hden)
    exact Complex.ofReal_eq_zero.1 hc0
  · intro b _ hba
    rw [hpair_emb b, hP_zero b hba, zero_mul, zero_div, mul_zero]
  · intro h; exact absurd (Finset.mem_univ a₀) h

/-- **Simplex vertex uniqueness**: for `s₁ + s₂ ≤ M + 1`, two positive-weight convex combinations of
Hermitian Veronese points are equal only if their vertex sets coincide. -/
theorem veroneseEmbed_simplex_vertices_unique {N M s₁ s₂ : ℕ} (hs : s₁ + s₂ ≤ M + 1)
    {p : Fin s₁ → (projectiveSpace ℂ N).Analytification ℂ}
    {q : Fin s₂ → (projectiveSpace ℂ N).Analytification ℂ}
    (hp : Function.Injective p) (hq : Function.Injective q)
    {w₁ : Fin s₁ → ℝ} {w₂ : Fin s₂ → ℝ}
    (hw₁ : ∀ a, 0 < w₁ a) (hw₂ : ∀ b, 0 < w₂ b)
    (heq : ∑ a : Fin s₁, w₁ a • veroneseEmbed N M (p a) =
      ∑ b : Fin s₂, w₂ b • veroneseEmbed N M (q b)) :
    Set.range p = Set.range q := by
  classical
  let S : Finset ((projectiveSpace ℂ N).Analytification ℂ) :=
    Finset.image p Finset.univ ∪ Finset.image q Finset.univ
  have hScard : S.card ≤ M + 1 := by
    calc S.card ≤ (Finset.image p Finset.univ).card + (Finset.image q Finset.univ).card :=
          Finset.card_union_le _ _
      _ ≤ s₁ + s₂ := Nat.add_le_add (Finset.card_image_le.trans (by simp))
          (Finset.card_image_le.trans (by simp))
      _ ≤ M + 1 := hs
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hli := linearIndependent_veroneseEmbed hScard (Subtype.val_injective.comp e.injective)
  let f₁ : ↥S → ℝ := fun x ↦
    if hx : ∃ a : Fin s₁, p a = x.1 then w₁ (Classical.choose hx) else 0
  let f₂ : ↥S → ℝ := fun x ↦
    if hx : ∃ b : Fin s₂, q b = x.1 then w₂ (Classical.choose hx) else 0
  have hf₁_p : ∀ a : Fin s₁, f₁ ⟨p a, Finset.mem_union_left _ (Finset.mem_image_of_mem p
      (Finset.mem_univ a))⟩ = w₁ a := fun a ↦ by
    have hex : ∃ a' : Fin s₁, p a' = p a := ⟨a, rfl⟩
    rw [show f₁ _ = w₁ (Classical.choose hex) from dite_eq_left hex,
      hp (Classical.choose_spec hex)]
  have hf₂_q : ∀ b : Fin s₂, f₂ ⟨q b, Finset.mem_union_right _ (Finset.mem_image_of_mem q
      (Finset.mem_univ b))⟩ = w₂ b := fun b ↦ by
    have hex : ∃ b' : Fin s₂, q b' = q b := ⟨b, rfl⟩
    rw [show f₂ _ = w₂ (Classical.choose hex) from dite_eq_left hex,
      hq (Classical.choose_spec hex)]
  have hsum₁ : ∑ i : Fin S.card, f₁ (e i) • veroneseEmbed N M (e i).1 =
      ∑ a : Fin s₁, w₁ a • veroneseEmbed N M (p a) := by
    rw [Equiv.sum_comp e (fun x : ↥S ↦ f₁ x • veroneseEmbed N M x.1), Finset.univ_eq_attach]
    have hatt : ∑ x ∈ S.attach, f₁ x • veroneseEmbed N M x.1 =
        ∑ x ∈ S, if hx : x ∈ S then f₁ ⟨x, hx⟩ • veroneseEmbed N M x else 0 := by
      rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun x _ ↦ by rw [dite_eq_left x.2]
    rw [hatt]
    have hsub : Finset.image p Finset.univ ⊆ S := Finset.subset_union_left
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h ↦ hp h)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hm : p a ∈ S := hsub (Finset.mem_image_of_mem p (Finset.mem_univ a))
      rw [dite_eq_left hm, hf₁_p a]
    · intro x hxS hxnot
      rw [dite_eq_left hxS]
      have hnot : ¬ ∃ a : Fin s₁, p a = x := fun ⟨a, ha⟩ ↦
        hxnot (Finset.mem_image.2 ⟨a, Finset.mem_univ a, ha⟩)
      rw [show f₁ ⟨x, hxS⟩ = 0 from dite_eq_right hnot, zero_smul]
  have hsum₂ : ∑ i : Fin S.card, f₂ (e i) • veroneseEmbed N M (e i).1 =
      ∑ b : Fin s₂, w₂ b • veroneseEmbed N M (q b) := by
    rw [Equiv.sum_comp e (fun x : ↥S ↦ f₂ x • veroneseEmbed N M x.1), Finset.univ_eq_attach]
    have hatt : ∑ x ∈ S.attach, f₂ x • veroneseEmbed N M x.1 =
        ∑ x ∈ S, if hx : x ∈ S then f₂ ⟨x, hx⟩ • veroneseEmbed N M x else 0 := by
      rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun x _ ↦ by rw [dite_eq_left x.2]
    rw [hatt]
    have hsub : Finset.image q Finset.univ ⊆ S := Finset.subset_union_right
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h ↦ hq h)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hm : q b ∈ S := hsub (Finset.mem_image_of_mem q (Finset.mem_univ b))
      rw [dite_eq_left hm, hf₂_q b]
    · intro x hxS hxnot
      rw [dite_eq_left hxS]
      have hnot : ¬ ∃ b : Fin s₂, q b = x := fun ⟨b, hb⟩ ↦
        hxnot (Finset.mem_image.2 ⟨b, Finset.mem_univ b, hb⟩)
      rw [show f₂ ⟨x, hxS⟩ = 0 from dite_eq_right hnot, zero_smul]
  have hdiff : ∑ i : Fin S.card, (f₁ (e i) - f₂ (e i)) • veroneseEmbed N M (e i).1 = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hsum₁, hsum₂, heq, sub_self]
  have hfeq : ∀ x : ↥S, f₁ x = f₂ x := fun x ↦ by
    have h0 := Fintype.linearIndependent_iff.1 hli _ hdiff (e.symm x)
    rw [e.apply_symm_apply] at h0
    exact sub_eq_zero.1 h0
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    have hm : p a ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ a))
    have hpos : 0 < f₂ ⟨p a, hm⟩ := by rw [← hfeq, hf₁_p]; exact hw₁ a
    by_contra hnot
    have hnot' : ¬ ∃ b : Fin s₂, q b = p a := fun ⟨b, hb⟩ ↦ hnot ⟨b, hb⟩
    rw [show f₂ ⟨p a, hm⟩ = 0 from dite_eq_right hnot'] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨b, rfl⟩
    have hm : q b ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem q (Finset.mem_univ b))
    have hpos : 0 < f₁ ⟨q b, hm⟩ := by rw [hfeq, hf₂_q]; exact hw₂ b
    by_contra hnot
    have hnot' : ¬ ∃ a : Fin s₁, p a = q b := fun ⟨a, ha⟩ ↦ hnot ⟨a, ha⟩
    rw [show f₁ ⟨q b, hm⟩ = 0 from dite_eq_right hnot'] at hpos
    exact lt_irrefl 0 hpos

end HermitianVeronese


/-! ### Section 5: Canonical Global Order-2 Vanishing Linear Shear -/

section OrderTwoShear

/-- All non-zero coordinates `i.succ` of `baseVec N` vanish. -/
lemma baseVec_succ_eq_zero {N : ℕ} (i : Fin N) : baseVec N i.succ = 0 := by
  have h := aeval_baseVec_eq_coeff (MvPolynomial.isHomogeneous_X ℂ (i.succ : Fin (N + 1)))
  simp only [MvPolynomial.aeval_X, MvPolynomial.coeff_X] at h
  rw [h, ite_eq_right_iff]
  intro heq; exfalso
  have h0 := congrArg (fun f : Fin (N + 1) →₀ ℕ ↦ f 0) heq
  simp [Fin.succ_ne_zero] at h0

/-- Squared norm of the tail coordinates `(z 1, ..., z N)` of `z : Fin (N + 1) → ℂ`. -/
private def tailNormSq {N : ℕ} (z : Fin (N + 1) → ℂ) : ℝ :=
  ∑ i : Fin N, Complex.normSq (z i.succ)

private lemma tailNormSq_pos_of_ne_basePoint {N : ℕ} {z : Fin (N + 1) → ℂ} (hz : z ≠ 0)
    (hpb : projPointOfVec z hz ≠ basePoint N) : 0 < tailNormSq z := by
  by_contra hnot
  have hle : tailNormSq z ≤ 0 := not_lt.1 hnot
  have hge : 0 ≤ tailNormSq z := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have h0 : tailNormSq z = 0 := le_antisymm hle hge
  have htail0 : ∀ i : Fin N, z i.succ = 0 := fun i ↦
    Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ Complex.normSq_nonneg _)).1 h0 i (Finset.mem_univ i))
  have hz0 : z 0 ≠ 0 := by
    intro hzero; apply hz; ext k
    exact Fin.cases hzero htail0 k
  apply hpb
  rw [basePoint_eq_projPointOfVec, projPointOfVec_eq_iff hz (baseVec_ne_zero N)]
  refine ⟨z 0, hz0, funext fun k ↦ ?_⟩
  refine Fin.cases ?_ ?_ k
  · simp [baseVec_zero]
  · intro i; simp [baseVec_succ_eq_zero, htail0 i]

/-- Canonical `ℂˣ`-invariant degree-1 linear form `X₀ - (z₀ / ‖z_tail‖²) ∑_{i≥1} conj(z_i) X_i`
evaluating to `1` at `baseVec N` and `0` at `z`. -/
def baseLinearFormVec {N : ℕ} (z : Fin (N + 1) → ℂ) : MvPolynomial (Fin (N + 1)) ℂ :=
  MvPolynomial.X 0 -
    MvPolynomial.C (z 0 / ((tailNormSq z : ℝ) : ℂ)) *
      ∑ i : Fin N, MvPolynomial.C (starRingEnd ℂ (z i.succ)) * MvPolynomial.X i.succ

/-- Definitional formula for `baseLinearFormVec z`. -/
lemma baseLinearFormVec_eq {N : ℕ} (z : Fin (N + 1) → ℂ) :
    baseLinearFormVec z = MvPolynomial.X 0 -
      MvPolynomial.C (z 0 / ((∑ i : Fin N, Complex.normSq (z i.succ) : ℝ) : ℂ)) *
        ∑ i : Fin N, MvPolynomial.C (starRingEnd ℂ (z i.succ)) * MvPolynomial.X i.succ := by
  rfl

/-- `baseLinearFormVec z` is homogeneous of degree `1`. -/
lemma baseLinearFormVec_isHomogeneous {N : ℕ} (z : Fin (N + 1) → ℂ) :
    (baseLinearFormVec z).IsHomogeneous 1 := by
  refine (MvPolynomial.isHomogeneous_X ℂ 0).sub ?_
  simpa only [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul
    (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℂ i.succ))

/-- `baseLinearFormVec` is invariant under nonzero complex scalar multiplication. -/
lemma baseLinearFormVec_smul {N : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (N + 1) → ℂ) :
    baseLinearFormVec (c • z) = baseLinearFormVec z := by
  dsimp only [baseLinearFormVec]
  have htail : tailNormSq (c • z) = Complex.normSq c * tailNormSq z := by
    simp [tailNormSq, Finset.mul_sum]
  rw [htail]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.ofReal_mul, ← mul_assoc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoeff : c * z 0 / (((Complex.normSq c : ℝ) : ℂ) * ((tailNormSq z : ℝ) : ℂ)) *
      starRingEnd ℂ c = z 0 / ((tailNormSq z : ℝ) : ℂ) := by
    have hcnz : ((Complex.normSq c : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Complex.normSq_pos.2 hc).ne'
    have hcc : c * starRingEnd ℂ c = ((Complex.normSq c : ℝ) : ℂ) := Complex.mul_conj c
    calc
      c * z 0 / (((Complex.normSq c : ℝ) : ℂ) * ((tailNormSq z : ℝ) : ℂ)) * starRingEnd ℂ c
        = ((c * starRingEnd ℂ c) * z 0) /
          (((Complex.normSq c : ℝ) : ℂ) * ((tailNormSq z : ℝ) : ℂ)) := by ring
      _ = (((Complex.normSq c : ℝ) : ℂ) * z 0) /
          (((Complex.normSq c : ℝ) : ℂ) * ((tailNormSq z : ℝ) : ℂ)) := by rw [hcc]
      _ = z 0 / ((tailNormSq z : ℝ) : ℂ) := mul_div_mul_left _ _ hcnz
  rw [← map_mul, hcoeff]

/-- `baseLinearFormVec z` evaluates to `1` at `baseVec N`. -/
lemma aeval_baseVec_baseLinearFormVec {N : ℕ} (z : Fin (N + 1) → ℂ) :
    MvPolynomial.aeval (baseVec N) (baseLinearFormVec z) = 1 := by
  simp [baseLinearFormVec, baseVec_zero, baseVec_succ_eq_zero]

/-- `baseLinearFormVec z` vanishes at `z` whenever `projPointOfVec z hz ≠ basePoint N`. -/
lemma aeval_self_baseLinearFormVec {N : ℕ} {z : Fin (N + 1) → ℂ} (hz : z ≠ 0)
    (hpb : projPointOfVec z hz ≠ basePoint N) :
    MvPolynomial.aeval z (baseLinearFormVec z) = 0 := by
  have htpos : 0 < tailNormSq z := tailNormSq_pos_of_ne_basePoint hz hpb
  have htnz : ((tailNormSq z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 htpos.ne'
  simp only [baseLinearFormVec, map_sub, map_mul, map_sum, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  have hsum : ∑ i : Fin N, starRingEnd ℂ (z i.succ) * z i.succ = ((tailNormSq z : ℝ) : ℂ) := by
    simp only [tailNormSq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]; exact Complex.mul_conj (z i.succ)
  rw [hsum, div_mul_cancel₀ _ htnz, sub_self]

/-- Canonical global linear form `baseLinearForm p` on `ℙ^N_ℂ \ {basePoint N}`: evaluates to `1`
at `basePoint N` and `0` at `p`. -/
def baseLinearForm {N : ℕ} (p : (projectiveSpace ℂ N).Analytification ℂ) :
    MvPolynomial (Fin (N + 1)) ℂ :=
  baseLinearFormVec (Classical.choose (exists_projPointOfVec_eq p))

/-- `baseLinearForm (projPointOfVec z hz)` equals `baseLinearFormVec z`. -/
lemma baseLinearForm_projPointOfVec {N : ℕ} {z : Fin (N + 1) → ℂ} (hz : z ≠ 0) :
    baseLinearForm (projPointOfVec z hz) = baseLinearFormVec z := by
  dsimp only [baseLinearForm]
  have hspec := Classical.choose_spec (exists_projPointOfVec_eq (projPointOfVec z hz))
  obtain ⟨c, hc, hcz⟩ := (projPointOfVec_eq_iff hspec.1 hz).1 hspec.2
  rw [hcz, baseLinearFormVec_smul hc]

/-- `baseLinearForm p` is homogeneous of degree `1`. -/
lemma baseLinearForm_isHomogeneous {N : ℕ} (p : (projectiveSpace ℂ N).Analytification ℂ) :
    (baseLinearForm p).IsHomogeneous 1 :=
  baseLinearFormVec_isHomogeneous _

/-- `baseLinearForm p` evaluates to `1` at `baseVec N`. -/
lemma aeval_baseVec_baseLinearForm {N : ℕ} (p : (projectiveSpace ℂ N).Analytification ℂ) :
    MvPolynomial.aeval (baseVec N) (baseLinearForm p) = 1 :=
  aeval_baseVec_baseLinearFormVec _

/-- `baseLinearForm (projPointOfVec z hz)` vanishes at `z` away from `basePoint N`. -/
lemma aeval_self_baseLinearForm {N : ℕ} {z : Fin (N + 1) → ℂ} (hz : z ≠ 0)
    (hpb : projPointOfVec z hz ≠ basePoint N) :
    MvPolynomial.aeval z (baseLinearForm (projPointOfVec z hz)) = 0 := by
  rw [baseLinearForm_projPointOfVec hz]
  exact aeval_self_baseLinearFormVec hz hpb

/-- Canonical global order-2 vanishing homogeneous polynomial of degree `D ≥ 2 * S.card`
for any finite set `S ⊆ (ℙ^N_ℂ)^{an}`: `X₀^{D - 2|S|} * (∏_{p ∈ S} baseLinearForm p)^2`. -/
def canonicalOrderTwoPoly {N : ℕ} (D : ℕ)
    (S : Finset ((projectiveSpace ℂ N).Analytification ℂ)) :
    MvPolynomial (Fin (N + 1)) ℂ :=
  MvPolynomial.X 0 ^ (D - 2 * S.card) * (∏ p ∈ S, baseLinearForm p) ^ 2

/-- Definitional formula for `canonicalOrderTwoPoly D S`. -/
lemma canonicalOrderTwoPoly_eq {N : ℕ} (D : ℕ)
    (S : Finset ((projectiveSpace ℂ N).Analytification ℂ)) :
    canonicalOrderTwoPoly D S =
      MvPolynomial.X 0 ^ (D - 2 * S.card) * (∏ p ∈ S, baseLinearForm p) ^ 2 := by
  rfl

/-- `canonicalOrderTwoPoly D S` is homogeneous of degree `D` whenever `2 * S.card ≤ D`. -/
lemma canonicalOrderTwoPoly_isHomogeneous {N D : ℕ}
    {S : Finset ((projectiveSpace ℂ N).Analytification ℂ)} (hD : 2 * S.card ≤ D) :
    (canonicalOrderTwoPoly D S).IsHomogeneous D := by
  have h1 : (MvPolynomial.X (R := ℂ) (0 : Fin (N + 1)) ^ (D - 2 * S.card)).IsHomogeneous
      (D - 2 * S.card) := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (N + 1))).pow (D - 2 * S.card)
  have h2 : ((∏ p ∈ S, baseLinearForm p) ^ 2).IsHomogeneous (2 * S.card) := by
    have hp : (∏ p ∈ S, baseLinearForm p).IsHomogeneous S.card := by
      simpa using MvPolynomial.IsHomogeneous.prod S baseLinearForm (fun _ ↦ 1)
        (fun p _ ↦ baseLinearForm_isHomogeneous p)
    simpa [mul_comm] using hp.pow 2
  have hmul := h1.mul h2
  rwa [Nat.sub_add_cancel hD] at hmul

/-- `canonicalOrderTwoPoly D S` evaluates to `1` at `baseVec N`. -/
lemma aeval_baseVec_canonicalOrderTwoPoly {N D : ℕ}
    (S : Finset ((projectiveSpace ℂ N).Analytification ℂ)) :
    MvPolynomial.aeval (baseVec N) (canonicalOrderTwoPoly D S) = 1 := by
  simp only [canonicalOrderTwoPoly, map_mul, map_pow, map_prod, MvPolynomial.aeval_X,
    baseVec_zero, one_pow, one_mul, aeval_baseVec_baseLinearForm, Finset.prod_const_one]

/-- `canonicalOrderTwoPoly D S` vanishes at every point of `S` distinct from `basePoint N`. -/
lemma aeval_canonicalOrderTwoPoly_eq_zero {N D : ℕ}
    {S : Finset ((projectiveSpace ℂ N).Analytification ℂ)}
    {z : Fin (N + 1) → ℂ} (hz : z ≠ 0) (hpS : projPointOfVec z hz ∈ S)
    (hpb : projPointOfVec z hz ≠ basePoint N) :
    MvPolynomial.aeval z (canonicalOrderTwoPoly D S) = 0 := by
  simp only [canonicalOrderTwoPoly, map_mul, map_pow, map_prod]
  rw [Finset.prod_eq_zero hpS (aeval_self_baseLinearForm hz hpb), zero_pow (by decide), mul_zero]

/-- First partial derivatives of `canonicalOrderTwoPoly D S` vanish at `p ∈ S \ {basePoint N}`. -/
lemma pderiv_canonicalOrderTwoPoly_eq_zero {N D : ℕ}
    {S : Finset ((projectiveSpace ℂ N).Analytification ℂ)}
    {z : Fin (N + 1) → ℂ} (hz : z ≠ 0) (hpS : projPointOfVec z hz ∈ S)
    (hpb : projPointOfVec z hz ≠ basePoint N) (i : Fin (N + 1)) :
    MvPolynomial.aeval z (MvPolynomial.pderiv i (canonicalOrderTwoPoly D S)) = 0 := by
  have hp0 : MvPolynomial.aeval z (∏ p ∈ S, baseLinearForm p) = 0 := by
    rw [map_prod]; exact Finset.prod_eq_zero hpS (aeval_self_baseLinearForm hz hpb)
  simp only [canonicalOrderTwoPoly, sq, Derivation.leibniz, map_add, map_mul, smul_eq_mul, hp0,
    mul_zero, zero_mul, add_zero]

/-- Canonical `RestHyp N d` shear vector for `(S, a)`: `tupleOfSplit (a, orderTwoShear d S a)`
has `j`-th component `a j • canonicalOrderTwoPoly (d j) S`. -/
def orderTwoShear {N h : ℕ} (d : Fin h → ℕ)
    (S : Finset ((projectiveSpace ℂ N).Analytification ℂ)) (a : BaseFib h) : RestHyp N d :=
  fun r ↦ a r.1.1 * (canonicalOrderTwoPoly (d r.1.1) S).coeff r.1.2.1

/-- Coordinate evaluation formula for `orderTwoShear d S a`. -/
@[simp]
lemma orderTwoShear_apply {N h : ℕ} (d : Fin h → ℕ)
    (S : Finset ((projectiveSpace ℂ N).Analytification ℂ)) (a : BaseFib h)
    (r : RestMonomIdx N d) :
    orderTwoShear d S a r = a r.1.1 * (canonicalOrderTwoPoly (d r.1.1) S).coeff r.1.2.1 := by
  rfl

/-- The `j`-th polynomial component of the sheared split tuple `(a, orderTwoShear d S a)`. -/
lemma tupleOfSplit_orderTwoShear_component {N h : ℕ} {d : Fin h → ℕ}
    {S : Finset ((projectiveSpace ℂ N).Analytification ℂ)} (hd : ∀ j, 2 * S.card ≤ d j)
    (a : BaseFib h) (j : Fin h) :
    ((tupleOfSplit (a, orderTwoShear d S a)).component j).1 =
      a j • canonicalOrderTwoPoly (d j) S := by
  have hhom : (a j • canonicalOrderTwoPoly (d j) S).IsHomogeneous (d j) := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simpa only [zero_add] using
      (MvPolynomial.isHomogeneous_C _ (a j)).mul (canonicalOrderTwoPoly_isHomogeneous (hd j))
  let F : HomogTupleSpace N d := fun k ↦
    ⟨a k • canonicalOrderTwoPoly (d k) S, (MvPolynomial.mem_homogeneousSubmodule (d k) _).2 (by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C _ (a k)).mul (canonicalOrderTwoPoly_isHomogeneous (hd k)))⟩
  have hsplit : tupleSplitHomeo N d F = (a, orderTwoShear d S a) := by
    apply Prod.ext
    · ext k
      rw [tupleSplitHomeo_fst_apply]
      change (a k • canonicalOrderTwoPoly (d k) S).coeff (Finsupp.single 0 (d k)) = a k
      rw [← aeval_baseVec_eq_coeff (by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        simpa only [zero_add] using
          (MvPolynomial.isHomogeneous_C _ (a k)).mul (canonicalOrderTwoPoly_isHomogeneous (hd k))),
        map_smul, aeval_baseVec_canonicalOrderTwoPoly, smul_eq_mul, mul_one]
    · ext r
      rw [tupleSplitHomeo_snd_apply]
      change (a r.1.1 • canonicalOrderTwoPoly (d r.1.1) S).coeff r.1.2.1 =
        a r.1.1 * (canonicalOrderTwoPoly (d r.1.1) S).coeff r.1.2.1
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
  rw [← hsplit, tupleOfSplit_tupleSplitHomeo]; rfl

/-- Adding `(a, orderTwoShear d S a)` preserves singularity at every `p ∈ S \ {basePoint N}`. -/
lemma isSingularAt_add_orderTwoShear_iff {N h : ℕ} {d : Fin h → ℕ}
    {S : Finset ((projectiveSpace ℂ N).Analytification ℂ)} (hd : ∀ j, 2 * S.card ≤ d j)
    (b a : BaseFib h) (x : RestHyp N d)
    {p : (projectiveSpace ℂ N).Analytification ℂ} (hpS : p ∈ S) (hpb : p ≠ basePoint N) :
    isSingularAt (tupleOfSplit (b + a, x + orderTwoShear d S a)) p ↔
      isSingularAt (tupleOfSplit (b, x)) p := by
  obtain ⟨z, hz, rfl⟩ := exists_projPointOfVec_eq p
  rw [isSingularAt_projPointOfVec_iff _ hz, isSingularAt_projPointOfVec_iff _ hz]
  have hval : ∀ j : Fin h,
      MvPolynomial.aeval z ((tupleOfSplit (b + a, x + orderTwoShear d S a)).component j).1 =
        MvPolynomial.aeval z ((tupleOfSplit (b, x)).component j).1 := fun j ↦ by
    have hadd := tupleOfSplit_add (b, x) (a, orderTwoShear d S a) j
    change MvPolynomial.aeval z
      ((tupleOfSplit ((b, x) + (a, orderTwoShear d S a))).component j).1 = _
    rw [hadd, tupleOfSplit_orderTwoShear_component hd a j, map_add, map_smul,
      aeval_canonicalOrderTwoPoly_eq_zero hz hpS hpb, smul_zero, add_zero]
  have hjac : homogTupleJacobian (tupleOfSplit (b + a, x + orderTwoShear d S a)) z =
      homogTupleJacobian (tupleOfSplit (b, x)) z := by
    ext j i
    simp only [homogTupleJacobian_apply]
    have hadd := tupleOfSplit_add (b, x) (a, orderTwoShear d S a) j
    change MvPolynomial.aeval z (MvPolynomial.pderiv i
      ((tupleOfSplit ((b, x) + (a, orderTwoShear d S a))).component j).1) = _
    rw [hadd, tupleOfSplit_orderTwoShear_component hd a j, map_add, map_add,
      Algebra.smul_def, MvPolynomial.algebraMap_eq, Derivation.leibniz, MvPolynomial.pderiv_C,
      smul_zero, add_zero, smul_eq_mul, map_mul,
      pderiv_canonicalOrderTwoPoly_eq_zero hz hpS hpb i, mul_zero, add_zero]
  simp_rw [hval, hjac]

/-- Continuity of the coefficient `p ↦ (baseLinearForm p).coeff s` on `{p | p ≠ basePoint N}`. -/
lemma continuousOn_coeff_baseLinearForm {N : ℕ} (s : Fin (N + 1) →₀ ℕ) :
    ContinuousOn (fun p : (projectiveSpace ℂ N).Analytification ℂ ↦ (baseLinearForm p).coeff s)
      { p | p ≠ basePoint N } := by
  intro p₀ hp₀
  have hmem : p₀ ∈ ⋃ i : Fin (N + 1), Set.range (projectiveSpaceChartEmbedding ℂ N i) := by
    rw [iUnion_range_projectiveSpaceChartEmbedding ℂ N]; exact Set.mem_univ p₀
  obtain ⟨i, w₀, hw₀⟩ := Set.mem_iUnion.1 hmem
  let chart := projectiveSpaceChartEmbedding ℂ N i
  have hopen : IsOpenEmbedding chart := isOpenEmbedding_projectiveSpaceChartEmbedding ℂ N i
  let e : (Fin N → ℂ) ≃ₜ ↥(Set.range chart) := hopen.isEmbedding.toHomeomorph
  let U : Set ((projectiveSpace ℂ N).Analytification ℂ) :=
    Set.range chart ∩ { p | p ≠ basePoint N }
  have hU_open : IsOpen U := hopen.isOpen_range.inter isClosed_singleton.isOpen_compl
  have hcont_U : ContinuousOn
      (fun p : (projectiveSpace ℂ N).Analytification ℂ ↦ (baseLinearForm p).coeff s) U := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hfun : Set.domRestrict U (fun p ↦ (baseLinearForm p).coeff s) =
        fun q : ↥U ↦ (baseLinearFormVec (Fin.insertNth i 1 (e.symm ⟨q.1, q.2.1⟩))).coeff s := by
      funext q
      have hq : chart (e.symm ⟨q.1, q.2.1⟩) = q.1 :=
        congrArg Subtype.val (e.apply_symm_apply ⟨q.1, q.2.1⟩)
      change (baseLinearForm q.1).coeff s = _
      have hblf : baseLinearForm q.1 =
          baseLinearFormVec (Fin.insertNth i 1 (e.symm ⟨q.1, q.2.1⟩)) := by
        conv_lhs => rw [← hq]
        change baseLinearForm (projectiveSpaceChartEmbedding ℂ N i (e.symm ⟨q.1, q.2.1⟩)) = _
        rw [← projPointOfVec_insertNth i, baseLinearForm_projPointOfVec]
      rw [hblf]
    rw [hfun]
    have hins : Continuous (fun q : ↥U ↦
        Fin.insertNth (α := fun _ ↦ ℂ) i 1 (e.symm ⟨q.1, q.2.1⟩)) := by
      refine continuous_pi fun k ↦ ?_
      refine Fin.succAboveCases (i := i) ?_ ?_ k
      · simp only [Fin.insertNth_apply_same]; exact continuous_const
      · intro r; simp only [Fin.insertNth_apply_succAbove]
        exact (continuous_apply r).comp (e.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _))
    have hcoeff : ∀ q : ↥U,
        (baseLinearFormVec (Fin.insertNth i 1 (e.symm ⟨q.1, q.2.1⟩))).coeff s =
          (MvPolynomial.X (R := ℂ) (0 : Fin (N + 1))).coeff s -
            (Fin.insertNth (α := fun _ ↦ ℂ) i 1 (e.symm ⟨q.1, q.2.1⟩) 0 /
              ((tailNormSq (Fin.insertNth (α := fun _ ↦ ℂ) i 1 (e.symm ⟨q.1, q.2.1⟩)) : ℝ) : ℂ)) *
              ∑ r : Fin N, starRingEnd ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i 1
                (e.symm ⟨q.1, q.2.1⟩) r.succ) *
                (MvPolynomial.X (R := ℂ) r.succ).coeff s := fun q ↦ by
      simp [baseLinearFormVec, MvPolynomial.coeff_C_mul]
    simp_rw [hcoeff]
    have htail_cont : Continuous (fun q : ↥U ↦
        ((tailNormSq (Fin.insertNth (α := fun _ ↦ ℂ) i 1 (e.symm ⟨q.1, q.2.1⟩)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_finsetSum _ fun r _ ↦
        Complex.continuous_normSq.comp ((continuous_apply r.succ).comp hins))
    have htail_ne : ∀ q : ↥U,
        ((tailNormSq (Fin.insertNth (α := fun _ ↦ ℂ) i 1 (e.symm ⟨q.1, q.2.1⟩)) : ℝ) : ℂ) ≠ 0 := by
      intro q
      have hq : chart (e.symm ⟨q.1, q.2.1⟩) = q.1 :=
        congrArg Subtype.val (e.apply_symm_apply ⟨q.1, q.2.1⟩)
      have hpb : projPointOfVec (Fin.insertNth i 1 (e.symm ⟨q.1, q.2.1⟩))
          (insertNth_one_ne_zero i _) ≠ basePoint N := by
        rw [projPointOfVec_insertNth]
        change chart (e.symm ⟨q.1, q.2.1⟩) ≠ basePoint N
        rw [hq]; exact q.2.2
      exact Complex.ofReal_ne_zero.2 (tailNormSq_pos_of_ne_basePoint _ hpb).ne'
    exact continuous_const.sub ((((continuous_apply 0).comp hins).div htail_cont htail_ne).mul
      (continuous_finsetSum _ fun r _ ↦
        (Complex.continuous_conj.comp ((continuous_apply r.succ).comp hins)).mul continuous_const))
  exact (hcont_U.continuousAt (hU_open.mem_nhds ⟨⟨w₀, hw₀⟩, hp₀⟩)).continuousWithinAt

end OrderTwoShear


end AlgebraicGeometry
