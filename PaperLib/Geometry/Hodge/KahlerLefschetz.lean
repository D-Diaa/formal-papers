/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerWirtinger
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Finset.Sort

import Mathlib.Data.Fintype.Powerset

/-!
# Pointwise Kähler Lefschetz $\mathfrak{sl}_2$-Theory and Hermitian Metric Comparison

Pointwise algebraic Kähler geometry on $(p, q)$-forms on $\mathbb{C}^n$, formalizing:
Hermitian $(p, q)$-forms, Lefschetz operators $L_\omega, \Lambda_\omega$, the Kähler
$\mathfrak{sl}_2$ commutator, Hard Lefschetz, exact $(n, q)$-form curvature identities with
sharpness counterexamples, compound pullbacks (Cauchy–Binet), simultaneous congruence
diagonalization, volume-weighted Loewner monotonicity, the `TauCeti.hermMat` bridge, and
$\mathbb{C}^2$ witnesses.

## Main declarations

- `TauCeti.BidegreeIdx`, `TauCeti.BidegreeForm`, `TauCeti.bidegreeBasis`, `TauCeti.bidegreeCast`,
  `TauCeti.card_bidegreeIdx`, `TauCeti.finrank_bidegreeForm`, `TauCeti.insertSign`,
  `TauCeti.lefschetzElem`, `TauCeti.lefschetzElemAdjoint`, `TauCeti.lefschetzWedge`,
  `TauCeti.lefschetzAdjoint`, `TauCeti.lefschetzWedgePow`, `TauCeti.lefschetzAdjointPow`,
  `TauCeti.diagCurvatureWedge`, `TauCeti.diagAntiholWeight`.
- `TauCeti.lefschetz_sl2_commutator`, `TauCeti.lefschetzAdjoint_lefschetzWedge_of_zero`,
  `TauCeti.lefschetzAdjoint_lefschetzWedgePow_of_zero`,
  `TauCeti.lefschetzAdjoint_lefschetzWedgePow_top`, `TauCeti.not_lefschetzAdjoint_eq_mul_succ`,
  `TauCeti.inner_lefschetzWedgePow_top`, `TauCeti.norm_sq_lefschetzWedgePow_top`,
  `TauCeti.lefschetzTopEquiv`, `TauCeti.diagCurvatureWedge_lefschetzWedgePow_top`,
  `TauCeti.re_inner_diagCurvatureWedge_top`,
  `TauCeti.re_inner_diagCurvatureWedge_top_counterexample`.
- `TauCeti.bidegreePullback`, `TauCeti.bidegreeMetricNormSq`, `TauCeti.bidegreeVolumeNormSq`,
  `TauCeti.exists_simultaneous_congruence_of_posDef`, `TauCeti.bidegreeVolumeNormSq_top_zero_eq`,
  `TauCeti.bidegreeVolumeNormSq_top_le`, `TauCeti.bidegreeVolumeNormSq_zero_ge`,
  `TauCeti.hermMat_sub_posSemidef_iff`, `TauCeti.bidegreeVolumeNormSq_hermMat_top_zero_eq`,
  `TauCeti.bidegreeVolumeNormSq_hermMat_top_le`, `TauCeti.bidegreeVolumeNormSq_hermMat_zero_ge`,
  `TauCeti.bidegreeVolumeNormSq_diag_witness`.
-/

@[expose] public section
noncomputable section

open Finset Matrix TopologicalSpace
open scoped ComplexOrder InnerProductSpace Manifold Matrix

namespace TauCeti

/-! ### Part 1: Hermitian $(p, q)$-forms, standard basis, and degree casts -/

section BidegreeSpace

/-- Multi-index type for pointwise $(p, q)$-forms on $\mathbb{C}^n$. -/
abbrev BidegreeIdx (n p q : ℕ) :=
  {IJ : Finset (Fin n) × Finset (Fin n) // IJ.1.card = p ∧ IJ.2.card = q}

/-- Erase `k` from both components of a `(p + 1, q + 1)` multi-index. -/
abbrev BidegreeIdx.erase {n p q : ℕ} (IJ : BidegreeIdx n (p + 1) (q + 1)) (k : Fin n)
    (hk : k ∈ IJ.1.1 ∧ k ∈ IJ.1.2) : BidegreeIdx n p q :=
  ⟨(IJ.1.1.erase k, IJ.1.2.erase k), by rw [card_erase_of_mem hk.1, IJ.2.1]; simp,
    by rw [card_erase_of_mem hk.2, IJ.2.2]; simp⟩

/-- Insert `k` into both components of a `(p, q)` multi-index. -/
abbrev BidegreeIdx.insert {n p q : ℕ} (IJ : BidegreeIdx n p q) (k : Fin n)
    (hk : k ∉ IJ.1.1 ∧ k ∉ IJ.1.2) : BidegreeIdx n (p + 1) (q + 1) :=
  ⟨(Insert.insert k IJ.1.1, Insert.insert k IJ.1.2),
    by rw [card_insert_of_notMem hk.1, IJ.2.1], by rw [card_insert_of_notMem hk.2, IJ.2.2]⟩

@[simp] theorem BidegreeIdx.erase_insert {n p q : ℕ} (IJ : BidegreeIdx n p q) (k : Fin n)
    (hk : k ∉ IJ.1.1 ∧ k ∉ IJ.1.2) :
    (IJ.insert k hk).erase k ⟨mem_insert_self k _, mem_insert_self k _⟩ = IJ :=
  Subtype.ext (Prod.ext (Finset.erase_insert hk.1) (Finset.erase_insert hk.2))

@[simp] theorem BidegreeIdx.insert_erase {n p q : ℕ} (IJ : BidegreeIdx n (p + 1) (q + 1))
    (k : Fin n) (hk : k ∈ IJ.1.1 ∧ k ∈ IJ.1.2) :
    (IJ.erase k hk).insert k ⟨notMem_erase k _, notMem_erase k _⟩ = IJ :=
  Subtype.ext (Prod.ext (Finset.insert_erase hk.1) (Finset.insert_erase hk.2))

/-- Canonical finite-dimensional complex inner product space of pointwise $(p, q)$-forms. -/
abbrev BidegreeForm (n p q : ℕ) := EuclideanSpace ℂ (BidegreeIdx n p q)

/-- The standard orthonormal basis $\{e_{I, J}\}$ of `BidegreeForm n p q`. -/
def bidegreeBasis (n p q : ℕ) : OrthonormalBasis (BidegreeIdx n p q) ℂ (BidegreeForm n p q) :=
  EuclideanSpace.basisFun (BidegreeIdx n p q) ℂ

theorem bidegreeBasis_def (n p q : ℕ) :
    bidegreeBasis n p q = EuclideanSpace.basisFun (BidegreeIdx n p q) ℂ := rfl

@[simp] theorem bidegreeBasis_repr {n p q : ℕ} (u : BidegreeForm n p q) (IJ : BidegreeIdx n p q) :
    (bidegreeBasis n p q).repr u IJ = u IJ := rfl

@[simp] theorem bidegreeBasis_inner {n p q : ℕ} (u : BidegreeForm n p q) (IJ : BidegreeIdx n p q) :
    inner ℂ (bidegreeBasis n p q IJ) u = u IJ :=
  EuclideanSpace.basisFun_inner (BidegreeIdx n p q) ℂ u IJ

@[simp] theorem bidegreeBasis_apply_apply {n p q : ℕ} (IJ IJ' : BidegreeIdx n p q) :
    bidegreeBasis n p q IJ IJ' = if IJ' = IJ then 1 else 0 := by
  simp [bidegreeBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

/-- Number of bidegree multi-indices: $\binom{n}{p} \binom{n}{q}$. -/
theorem card_bidegreeIdx (n p q : ℕ) :
    Fintype.card (BidegreeIdx n p q) = n.choose p * n.choose q := by
  let e : BidegreeIdx n p q ≃
      (powersetCard p (univ : Finset (Fin n))) × (powersetCard q (univ : Finset (Fin n))) :=
    ⟨fun IJ ↦ (⟨IJ.1.1, mem_powersetCard.mpr ⟨subset_univ _, IJ.2.1⟩⟩,
        ⟨IJ.1.2, mem_powersetCard.mpr ⟨subset_univ _, IJ.2.2⟩⟩),
      fun P ↦ ⟨(P.1.1, P.2.1), (mem_powersetCard.mp P.1.2).2, (mem_powersetCard.mp P.2.2).2⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin]

/-- Complex dimension of `BidegreeForm n p q`. -/
theorem finrank_bidegreeForm (n p q : ℕ) :
    Module.finrank ℂ (BidegreeForm n p q) = n.choose p * n.choose q := by
  rw [finrank_euclideanSpace, card_bidegreeIdx]

/-- Canonical linear isometric cast between equal bidegrees. -/
def bidegreeCast {n p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    BidegreeForm n p₁ q₁ ≃ₗᵢ[ℂ] BidegreeForm n p₂ q₂ where
  toFun u := WithLp.toLp 2 fun IJ ↦ u ⟨IJ.1, hp ▸ IJ.2.1, hq ▸ IJ.2.2⟩
  invFun u := WithLp.toLp 2 fun IJ ↦ u ⟨IJ.1, hp ▸ IJ.2.1, hq ▸ IJ.2.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' _ := by subst hp; subst hq; rfl

theorem bidegreeCast_def {n p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (u : BidegreeForm n p₁ q₁) :
    bidegreeCast hp hq u = WithLp.toLp 2 fun IJ ↦ u ⟨IJ.1, hp ▸ IJ.2.1, hq ▸ IJ.2.2⟩ := rfl

@[simp] theorem bidegreeCast_apply {n p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (u : BidegreeForm n p₁ q₁) (IJ : BidegreeIdx n p₂ q₂) :
    bidegreeCast hp hq u IJ = u ⟨IJ.1, hp ▸ IJ.2.1, hq ▸ IJ.2.2⟩ := rfl

@[simp] theorem bidegreeCast_symm {n p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    (bidegreeCast (n := n) hp hq).symm = bidegreeCast hp.symm hq.symm := rfl

@[simp] theorem bidegreeCast_refl {n p q : ℕ} (u : BidegreeForm n p q) :
    bidegreeCast (rfl : p = p) (rfl : q = q) u = u := rfl

theorem bidegreeCast_trans {n p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} (hp₁ : p₁ = p₂) (hq₁ : q₁ = q₂)
    (hp₂ : p₂ = p₃) (hq₂ : q₂ = q₃) (u : BidegreeForm n p₁ q₁) :
    bidegreeCast hp₂ hq₂ (bidegreeCast hp₁ hq₁ u) =
      bidegreeCast (hp₁.trans hp₂) (hq₁.trans hq₂) u := rfl

end BidegreeSpace

/-! ### Part 2: Insertion signs, Lefschetz operators, and curvature wedge -/

section LefschetzOperators

/-- Insertion sign $\sigma(k, S) = (-1)^{|\{a \in S : a < k\}|} \in \mathbb{C}$. -/
def insertSign {n : ℕ} (k : Fin n) (S : Finset (Fin n)) : ℂ :=
  (-1 : ℂ) ^ (S.filter (· < k)).card

theorem insertSign_def {n : ℕ} (k : Fin n) (S : Finset (Fin n)) :
    insertSign k S = (-1 : ℂ) ^ (S.filter (· < k)).card := rfl

@[simp] theorem insertSign_mul_self {n : ℕ} (k : Fin n) (S : Finset (Fin n)) :
    insertSign k S * insertSign k S = 1 := by
  rw [insertSign_def, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

@[simp] theorem star_insertSign {n : ℕ} (k : Fin n) (S : Finset (Fin n)) :
    star (insertSign k S) = insertSign k S := by simp [insertSign_def]

@[simp] theorem insertSign_erase_self {n : ℕ} (k : Fin n) (S : Finset (Fin n)) :
    insertSign k (S.erase k) = insertSign k S := by
  simp only [insertSign_def]; congr 2; ext a; simp only [mem_filter, mem_erase]
  exact ⟨fun ⟨⟨_, ha⟩, h⟩ ↦ ⟨ha, h⟩, fun ⟨ha, h⟩ ↦ ⟨⟨ne_of_lt h, ha⟩, h⟩⟩

@[simp] theorem insertSign_insert_self {n : ℕ} (k : Fin n) (S : Finset (Fin n)) :
    insertSign k (insert k S) = insertSign k S := by
  simp only [insertSign_def]; congr 2; ext a; simp only [mem_filter, mem_insert]
  exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha.resolve_left (ne_of_lt h), h⟩, fun ⟨ha, h⟩ ↦ ⟨Or.inr ha, h⟩⟩

private lemma card_filter_lt_erase {n : ℕ} {a b : Fin n} (S : Finset (Fin n)) :
    (a < b → a ∈ S → ((S.erase a).filter (· < b)).card + 1 = (S.filter (· < b)).card) ∧
    (¬ a < b → ((S.erase a).filter (· < b)).card = (S.filter (· < b)).card) :=
  ⟨fun hab ha ↦ by rw [show (S.erase a).filter (· < b) = (S.filter (· < b)).erase a by
        ext; simp; tauto, card_erase_add_one (mem_filter.mpr ⟨ha, hab⟩)],
    fun hge ↦ congrArg card <| by ext x; simp only [mem_filter, mem_erase]; exact
      ⟨fun ⟨⟨_, hx⟩, h⟩ ↦ ⟨hx, h⟩, fun ⟨hx, h⟩ ↦ ⟨⟨fun he ↦ hge (he ▸ h), hx⟩, h⟩⟩⟩

private lemma card_filter_lt_insert {n : ℕ} {a b : Fin n} (S : Finset (Fin n)) :
    (a < b → a ∉ S → ((insert a S).filter (· < b)).card = (S.filter (· < b)).card + 1) ∧
    (¬ a < b → ((insert a S).filter (· < b)).card = (S.filter (· < b)).card) :=
  ⟨fun hab ha ↦ by rw [show (insert a S).filter (· < b) = insert a (S.filter (· < b)) by
        ext x; simp only [mem_filter, mem_insert]; exact
          ⟨fun ⟨h, hx⟩ ↦ h.elim Or.inl fun hs ↦ Or.inr ⟨hs, hx⟩,
            fun h ↦ h.elim (fun he ↦ ⟨Or.inl he, he ▸ hab⟩) fun ⟨hs, hx⟩ ↦ ⟨Or.inr hs, hx⟩⟩,
        card_insert_of_notMem (by simp [ha])],
    fun hge ↦ congrArg card <| by ext x; simp only [mem_filter, mem_insert]; exact
      ⟨fun ⟨h, hx⟩ ↦ ⟨h.resolve_left (fun he ↦ hge (he ▸ hx)), hx⟩, fun ⟨hx, h⟩ ↦ ⟨Or.inr hx, h⟩⟩⟩

/-- Erasing two distinct elements inside `S` anticommutes the insertion signs. -/
theorem insertSign_erase_comm {n : ℕ} {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂)
    {S : Finset (Fin n)} (hk₁ : k₁ ∈ S) (hk₂ : k₂ ∈ S) :
    insertSign k₁ S * insertSign k₂ (S.erase k₁) =
      -(insertSign k₂ S * insertSign k₁ (S.erase k₂)) := by
  rcases lt_or_gt_of_ne hne with hlt | hlt <;>
    simp only [insertSign_def, (card_filter_lt_erase S).2 (not_lt_of_gt hlt),
      ← (card_filter_lt_erase S).1 hlt (by assumption), pow_succ] <;> ring

/-- Inserting `k₁ ∉ S` and erasing `k₂ ∈ S` (`k₁ ≠ k₂`) anticommutes the insertion signs. -/
theorem insertSign_insert_erase_comm {n : ℕ} {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂)
    {S : Finset (Fin n)} (hk₁ : k₁ ∉ S) (hk₂ : k₂ ∈ S) :
    insertSign k₁ S * insertSign k₂ (insert k₁ S) =
      -(insertSign k₂ S * insertSign k₁ (S.erase k₂)) := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · simp only [insertSign_def, (card_filter_lt_insert S).1 hlt hk₁,
      (card_filter_lt_erase S).2 (not_lt_of_gt hlt), pow_succ]; ring
  · simp only [insertSign_def, (card_filter_lt_insert S).2 (not_lt_of_gt hlt),
      ← (card_filter_lt_erase S).1 hlt hk₂, pow_succ]; ring

/-- Elementary $(1, 1)$-wedge operator $E_k$ for $\mathrm{d}z_k \wedge \mathrm{d}\bar{z}_k$. -/
def lefschetzElem (n p q : ℕ) (k : Fin n) :
    BidegreeForm n p q →ₗ[ℂ] BidegreeForm n (p + 1) (q + 1) where
  toFun u := WithLp.toLp 2 fun IJ ↦ if hk : k ∈ IJ.1.1 ∧ k ∈ IJ.1.2 then
    insertSign k IJ.1.1 * insertSign k IJ.1.2 * u (IJ.erase k hk) else 0
  map_add' _ _ := by ext; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    ext; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem lefschetzElem_def (n p q : ℕ) (k : Fin n) (u : BidegreeForm n p q) :
    lefschetzElem n p q k u = WithLp.toLp 2 fun IJ ↦ if hk : k ∈ IJ.1.1 ∧ k ∈ IJ.1.2 then
      insertSign k IJ.1.1 * insertSign k IJ.1.2 * u (IJ.erase k hk) else 0 := rfl

@[simp] theorem lefschetzElem_apply {n p q : ℕ} (k : Fin n) (u : BidegreeForm n p q)
    (IJ : BidegreeIdx n (p + 1) (q + 1)) :
    lefschetzElem n p q k u IJ = if hk : k ∈ IJ.1.1 ∧ k ∈ IJ.1.2 then
      insertSign k IJ.1.1 * insertSign k IJ.1.2 * u (IJ.erase k hk) else 0 := rfl

/-- Elementary $(1, 1)$-contraction operator $E_k^*$, adjoint to `lefschetzElem`. -/
def lefschetzElemAdjoint (n p q : ℕ) (k : Fin n) :
    BidegreeForm n (p + 1) (q + 1) →ₗ[ℂ] BidegreeForm n p q where
  toFun u := WithLp.toLp 2 fun IJ ↦ if hk : k ∉ IJ.1.1 ∧ k ∉ IJ.1.2 then
    insertSign k IJ.1.1 * insertSign k IJ.1.2 * u (IJ.insert k hk) else 0
  map_add' _ _ := by ext; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    ext; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem lefschetzElemAdjoint_def (n p q : ℕ) (k : Fin n) (u : BidegreeForm n (p + 1) (q + 1)) :
    lefschetzElemAdjoint n p q k u = WithLp.toLp 2 fun IJ ↦ if hk : k ∉ IJ.1.1 ∧ k ∉ IJ.1.2 then
      insertSign k IJ.1.1 * insertSign k IJ.1.2 * u (IJ.insert k hk) else 0 := rfl

@[simp] theorem lefschetzElemAdjoint_apply {n p q : ℕ} (k : Fin n)
    (u : BidegreeForm n (p + 1) (q + 1)) (IJ : BidegreeIdx n p q) :
    lefschetzElemAdjoint n p q k u IJ = if hk : k ∉ IJ.1.1 ∧ k ∉ IJ.1.2 then
      insertSign k IJ.1.1 * insertSign k IJ.1.2 * u (IJ.insert k hk) else 0 := rfl

/-- Action of $E_k$ on the standard orthonormal basis $\{e_{I, J}\}$. -/
theorem lefschetzElem_bidegreeBasis {n p q : ℕ} (k : Fin n) (IJ : BidegreeIdx n p q) :
    lefschetzElem n p q k (bidegreeBasis n p q IJ) =
      if hk : k ∉ IJ.1.1 ∧ k ∉ IJ.1.2 then (insertSign k IJ.1.1 * insertSign k IJ.1.2) •
        bidegreeBasis n (p + 1) (q + 1) (IJ.insert k hk) else 0 := by
  ext IJ'; rw [lefschetzElem_apply]; split_ifs with hk' hk hk
  · simp only [PiLp.smul_apply, smul_eq_mul, bidegreeBasis_apply_apply]; split_ifs with h1 h2 h2
    · subst h2; simp
    · cases h1; exact (h2 (BidegreeIdx.insert_erase IJ' k hk').symm).elim
    · exact (h1 (by subst h2; exact BidegreeIdx.erase_insert IJ k hk)).elim
    · simp
  · simp only [bidegreeBasis_apply_apply, PiLp.zero_apply]; split_ifs with h1
    · exact (hk (h1 ▸ ⟨notMem_erase k _, notMem_erase k _⟩)).elim
    · simp
  · simp only [PiLp.smul_apply, smul_eq_mul, bidegreeBasis_apply_apply]; split_ifs with h2
    · exact (hk' (h2 ▸ ⟨mem_insert_self k _, mem_insert_self k _⟩)).elim
    · simp
  · simp

/-- `lefschetzElemAdjoint n p q k` is the Hilbert-space adjoint of `lefschetzElem n p q k`. -/
theorem adjoint_lefschetzElem (n p q : ℕ) (k : Fin n) :
    LinearMap.adjoint (lefschetzElem n p q k) = lefschetzElemAdjoint n p q k := by
  symm; rw [LinearMap.eq_adjoint_iff]; intro y x
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ IJ : BidegreeIdx n p q, x IJ * star (lefschetzElemAdjoint n p q k y IJ) =
    ∑ IJ' : BidegreeIdx n (p + 1) (q + 1), lefschetzElem n p q k x IJ' * star (y IJ')
  rw [← sum_subset (filter_subset (fun IJ : BidegreeIdx n p q ↦ k ∉ IJ.1.1 ∧ k ∉ IJ.1.2) univ)
      (fun IJ _ h ↦ by rw [lefschetzElemAdjoint_apply, dite_eq_right_of_eq_false
        (eq_false fun hk ↦ h (mem_filter.mpr ⟨mem_univ _, hk⟩)), star_zero, mul_zero]),
    ← sum_subset (filter_subset (fun IJ' : BidegreeIdx n (p + 1) (q + 1) ↦
        k ∈ IJ'.1.1 ∧ k ∈ IJ'.1.2) univ)
      (fun IJ' _ h ↦ by rw [lefschetzElem_apply, dite_eq_right_of_eq_false
        (eq_false fun hk ↦ h (mem_filter.mpr ⟨mem_univ _, hk⟩)), zero_mul])]
  refine sum_bij (fun IJ hIJ ↦ IJ.insert k (mem_filter.mp hIJ).2)
    (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, mem_insert_self k _, mem_insert_self k _⟩)
    (fun IJ₁ h₁ IJ₂ h₂ heq ↦ Subtype.ext (Prod.ext
      (by rw [← erase_insert (mem_filter.mp h₁).2.1,
        show insert k IJ₁.1.1 = insert k IJ₂.1.1 from congrArg (fun z ↦ z.1.1) heq,
        erase_insert (mem_filter.mp h₂).2.1])
      (by rw [← erase_insert (mem_filter.mp h₁).2.2,
        show insert k IJ₁.1.2 = insert k IJ₂.1.2 from congrArg (fun z ↦ z.1.2) heq,
        erase_insert (mem_filter.mp h₂).2.2])))
    (fun IJ' hIJ' ↦ ⟨IJ'.erase k (mem_filter.mp hIJ').2,
      mem_filter.mpr ⟨mem_univ _, notMem_erase k _, notMem_erase k _⟩,
      BidegreeIdx.insert_erase IJ' k _⟩)
    (fun IJ hIJ ↦ by
      have hk := (mem_filter.mp hIJ).2
      rw [lefschetzElemAdjoint_apply, dite_eq_left_of_eq_true (eq_true hk), lefschetzElem_apply,
        dite_eq_left_of_eq_true (eq_true ⟨mem_insert_self k _, mem_insert_self k _⟩),
        BidegreeIdx.erase_insert, insertSign_insert_self, insertSign_insert_self]
      simp only [star_mul', star_insertSign]; ring)

/-- The Lefschetz operator $L_\omega = \sum_{k=1}^n E_k$ on $(p, q)$-forms. -/
def lefschetzWedge (n p q : ℕ) : BidegreeForm n p q →ₗ[ℂ] BidegreeForm n (p + 1) (q + 1) :=
  ∑ k : Fin n, lefschetzElem n p q k

theorem lefschetzWedge_def (n p q : ℕ) :
    lefschetzWedge n p q = ∑ k : Fin n, lefschetzElem n p q k := rfl

@[simp] theorem lefschetzWedge_apply {n p q : ℕ} (u : BidegreeForm n p q) :
    lefschetzWedge n p q u = ∑ k : Fin n, lefschetzElem n p q k u := by simp [lefschetzWedge_def]

/-- The dual Lefschetz contraction operator $\Lambda_\omega = \sum_{k=1}^n E_k^*$. -/
def lefschetzAdjoint (n p q : ℕ) : BidegreeForm n (p + 1) (q + 1) →ₗ[ℂ] BidegreeForm n p q :=
  ∑ k : Fin n, lefschetzElemAdjoint n p q k

theorem lefschetzAdjoint_def (n p q : ℕ) :
    lefschetzAdjoint n p q = ∑ k : Fin n, lefschetzElemAdjoint n p q k := rfl

@[simp] theorem lefschetzAdjoint_apply {n p q : ℕ} (u : BidegreeForm n (p + 1) (q + 1)) :
    lefschetzAdjoint n p q u = ∑ k : Fin n, lefschetzElemAdjoint n p q k u := by
  simp [lefschetzAdjoint_def]

theorem lefschetzAdjoint_eq_adjoint (n p q : ℕ) :
    lefschetzAdjoint n p q = LinearMap.adjoint (lefschetzWedge n p q) := by
  rw [lefschetzAdjoint_def, lefschetzWedge_def, map_sum]
  exact sum_congr rfl fun k _ ↦ (adjoint_lefschetzElem n p q k).symm

/-- Iterated Lefschetz wedge power $L_\omega^r : \Lambda^{p, q} \to \Lambda^{p + r, q + r}$. -/
def lefschetzWedgePow (n p q : ℕ) :
    (r : ℕ) → BidegreeForm n p q →ₗ[ℂ] BidegreeForm n (p + r) (q + r)
  | 0 => LinearMap.id
  | r + 1 => (lefschetzWedge n (p + r) (q + r)).comp (lefschetzWedgePow n p q r)

@[simp] theorem lefschetzWedgePow_zero {n p q : ℕ} (u : BidegreeForm n p q) :
    lefschetzWedgePow n p q 0 u = u := rfl

@[simp] theorem lefschetzWedgePow_succ {n p q r : ℕ} (u : BidegreeForm n p q) :
    lefschetzWedgePow n p q (r + 1) u =
      lefschetzWedge n (p + r) (q + r) (lefschetzWedgePow n p q r u) := rfl

/-- Iterated dual Lefschetz contraction $\Lambda_\omega^r$. -/
def lefschetzAdjointPow (n p q : ℕ) :
    (r : ℕ) → BidegreeForm n (p + r) (q + r) →ₗ[ℂ] BidegreeForm n p q
  | 0 => LinearMap.id
  | r + 1 => (lefschetzAdjointPow n p q r).comp (lefschetzAdjoint n (p + r) (q + r))

@[simp] theorem lefschetzAdjointPow_zero {n p q : ℕ} (u : BidegreeForm n p q) :
    lefschetzAdjointPow n p q 0 u = u := rfl

@[simp] theorem lefschetzAdjointPow_succ {n p q r : ℕ}
    (u : BidegreeForm n (p + (r + 1)) (q + (r + 1))) :
    lefschetzAdjointPow n p q (r + 1) u =
      lefschetzAdjointPow n p q r (lefschetzAdjoint n (p + r) (q + r) u) := rfl

theorem lefschetzAdjointPow_eq_adjoint (n p q r : ℕ) :
    lefschetzAdjointPow n p q r = LinearMap.adjoint (lefschetzWedgePow n p q r) := by
  induction r with
  | zero => ext; simp [lefschetzAdjointPow, lefschetzWedgePow]
  | succ r ih =>
    change (lefschetzAdjointPow n p q r).comp (lefschetzAdjoint n (p + r) (q + r)) =
      LinearMap.adjoint ((lefschetzWedge n (p + r) (q + r)).comp (lefschetzWedgePow n p q r))
    rw [LinearMap.adjoint_comp, ← ih, ← lefschetzAdjoint_eq_adjoint]

/-- Diagonal curvature wedge $\Theta_\lambda \wedge \bullet = \sum_{k=1}^n \lambda_k E_k$. -/
def diagCurvatureWedge (n p q : ℕ) (eig : Fin n → ℝ) :
    BidegreeForm n p q →ₗ[ℂ] BidegreeForm n (p + 1) (q + 1) :=
  ∑ k : Fin n, (eig k : ℂ) • lefschetzElem n p q k

theorem diagCurvatureWedge_def (n p q : ℕ) (eig : Fin n → ℝ) :
    diagCurvatureWedge n p q eig = ∑ k : Fin n, (eig k : ℂ) • lefschetzElem n p q k := rfl

@[simp] theorem diagCurvatureWedge_apply {n p q : ℕ} (eig : Fin n → ℝ) (u : BidegreeForm n p q) :
    diagCurvatureWedge n p q eig u = ∑ k : Fin n, (eig k : ℂ) • lefschetzElem n p q k u := by
  simp [diagCurvatureWedge_def]

@[simp] theorem diagCurvatureWedge_const_one (n p q : ℕ) :
    diagCurvatureWedge n p q (fun _ ↦ (1 : ℝ)) = lefschetzWedge n p q := by
  simp [diagCurvatureWedge_def, lefschetzWedge_def]

/-- Diagonal antiholomorphic weight $D_\lambda(e_{I, J}) = (\sum_{j \in J} \lambda_j) e_{I, J}$. -/
def diagAntiholWeight (n p q : ℕ) (eig : Fin n → ℝ) :
    BidegreeForm n p q →ₗ[ℂ] BidegreeForm n p q where
  toFun u := WithLp.toLp 2 fun IJ ↦ (∑ j ∈ IJ.1.2, (eig j : ℂ)) * u IJ
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

theorem diagAntiholWeight_def (n p q : ℕ) (eig : Fin n → ℝ) (u : BidegreeForm n p q) :
    diagAntiholWeight n p q eig u =
      WithLp.toLp 2 fun IJ ↦ (∑ j ∈ IJ.1.2, (eig j : ℂ)) * u IJ := rfl

@[simp] theorem diagAntiholWeight_apply {n p q : ℕ} (eig : Fin n → ℝ) (u : BidegreeForm n p q)
    (IJ : BidegreeIdx n p q) :
    diagAntiholWeight n p q eig u IJ = (∑ j ∈ IJ.1.2, (eig j : ℂ)) * u IJ := rfl

@[simp] theorem diagAntiholWeight_zero_right {n p : ℕ} (eig : Fin n → ℝ) (v : BidegreeForm n p 0) :
    diagAntiholWeight n p 0 eig v = 0 := by ext IJ; simp [card_eq_zero.mp IJ.2.2]

/-- Real inner product of `diagAntiholWeight n p q eig u` with `u`. -/
theorem re_inner_diagAntiholWeight_self {n p q : ℕ} (eig : Fin n → ℝ) (u : BidegreeForm n p q) :
    (inner ℂ (diagAntiholWeight n p q eig u) u).re =
      ∑ IJ : BidegreeIdx n p q, (∑ j ∈ IJ.1.2, eig j) * ‖u IJ‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ IJ : BidegreeIdx n p q, u IJ * star (diagAntiholWeight n p q eig u IJ)).re = _
  simp only [diagAntiholWeight_apply, star_mul', star_sum, Complex.star_def, Complex.conj_ofReal,
    Complex.re_sum]
  refine sum_congr rfl fun IJ _ ↦ ?_
  rw [show (∑ j ∈ IJ.1.2, (eig j : ℂ)) = ((∑ j ∈ IJ.1.2, eig j : ℝ) : ℂ) by simp, mul_left_comm,
    mul_comm (u IJ), ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

end LefschetzOperators

/-! ### Part 3: Kähler $\mathfrak{sl}_2$ relations, Hard Lefschetz, and curvature identity -/

section KahlerSL2

/-- Pairwise commutativity $E_{k_1} E_{k_2} = E_{k_2} E_{k_1}$ of elementary wedge operators. -/
theorem lefschetzElem_comp_comm (n p q : ℕ) (k₁ k₂ : Fin n) :
    (lefschetzElem n (p + 1) (q + 1) k₁).comp (lefschetzElem n p q k₂) =
      (lefschetzElem n (p + 1) (q + 1) k₂).comp (lefschetzElem n p q k₁) := by
  ext u IJ; simp only [LinearMap.comp_apply, lefschetzElem_apply]
  by_cases h12 : k₁ = k₂
  · subst h12; rfl
  · by_cases h1 : k₁ ∈ IJ.1.1 ∧ k₁ ∈ IJ.1.2 <;> by_cases h2 : k₂ ∈ IJ.1.1 ∧ k₂ ∈ IJ.1.2
    · have h2' : k₂ ∈ (IJ.erase k₁ h1).1.1 ∧ k₂ ∈ (IJ.erase k₁ h1).1.2 :=
        ⟨mem_erase.mpr ⟨Ne.symm h12, h2.1⟩, mem_erase.mpr ⟨Ne.symm h12, h2.2⟩⟩
      have h1' : k₁ ∈ (IJ.erase k₂ h2).1.1 ∧ k₁ ∈ (IJ.erase k₂ h2).1.2 :=
        ⟨mem_erase.mpr ⟨h12, h1.1⟩, mem_erase.mpr ⟨h12, h1.2⟩⟩
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2'),
        dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h1'),
        show (IJ.erase k₁ h1).erase k₂ h2' = (IJ.erase k₂ h2).erase k₁ h1' from
          Subtype.ext (Prod.ext erase_right_comm erase_right_comm)]
      let c := u ((IJ.erase k₂ h2).erase k₁ h1')
      linear_combination (insertSign k₁ IJ.1.2 * insertSign k₂ (IJ.1.2.erase k₁) * c) *
          insertSign_erase_comm h12 h1.1 h2.1 -
        (insertSign k₂ IJ.1.1 * insertSign k₁ (IJ.1.1.erase k₂) * c) *
          insertSign_erase_comm h12 h1.2 h2.2
    · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2),
        dite_eq_right_of_eq_false (eq_false fun h ↦
          h2 ⟨mem_of_mem_erase h.1, mem_of_mem_erase h.2⟩), mul_zero]
    · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2),
        dite_eq_right_of_eq_false (eq_false fun h ↦
          h1 ⟨mem_of_mem_erase h.1, mem_of_mem_erase h.2⟩), mul_zero]
    · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

/-- Off-diagonal adjoint commutativity $E_{k_1}^* E_{k_2} = E_{k_2} E_{k_1}^*$ for
$k_1 \neq k_2$. -/
theorem lefschetzElemAdjoint_comp_lefschetzElem_of_ne (n p q : ℕ) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    (lefschetzElemAdjoint n (p + 1) (q + 1) k₁).comp (lefschetzElem n (p + 1) (q + 1) k₂) =
      (lefschetzElem n p q k₂).comp (lefschetzElemAdjoint n p q k₁) := by
  ext u IJ; simp only [LinearMap.comp_apply, lefschetzElem_apply, lefschetzElemAdjoint_apply]
  by_cases h1 : k₁ ∉ IJ.1.1 ∧ k₁ ∉ IJ.1.2 <;> by_cases h2 : k₂ ∈ IJ.1.1 ∧ k₂ ∈ IJ.1.2
  · have h2' : k₂ ∈ (IJ.insert k₁ h1).1.1 ∧ k₂ ∈ (IJ.insert k₁ h1).1.2 :=
      ⟨mem_insert_of_mem h2.1, mem_insert_of_mem h2.2⟩
    have h1' : k₁ ∉ (IJ.erase k₂ h2).1.1 ∧ k₁ ∉ (IJ.erase k₂ h2).1.2 :=
      ⟨fun h ↦ h1.1 (mem_of_mem_erase h), fun h ↦ h1.2 (mem_of_mem_erase h)⟩
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2'),
      dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h1'),
      show (IJ.insert k₁ h1).erase k₂ h2' = (IJ.erase k₂ h2).insert k₁ h1' from
        Subtype.ext (Prod.ext (erase_insert_of_ne hne) (erase_insert_of_ne hne))]
    let c := u ((IJ.erase k₂ h2).insert k₁ h1')
    linear_combination (insertSign k₁ IJ.1.2 * insertSign k₂ (insert k₁ IJ.1.2) * c) *
        insertSign_insert_erase_comm hne h1.1 h2.1 -
      (insertSign k₂ IJ.1.1 * insertSign k₁ (IJ.1.1.erase k₂) * c) *
        insertSign_insert_erase_comm hne h1.2 h2.2
  · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2),
      dite_eq_right_of_eq_false (eq_false fun h ↦ h2
        ⟨(mem_insert.mp h.1).resolve_left (Ne.symm hne),
         (mem_insert.mp h.2).resolve_left (Ne.symm hne)⟩), mul_zero]
  · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2),
      dite_eq_right_of_eq_false (eq_false fun h ↦ h1
        ⟨fun hm ↦ h.1 (mem_erase.mpr ⟨hne, hm⟩), fun hm ↦ h.2 (mem_erase.mpr ⟨hne, hm⟩)⟩),
      mul_zero]
  · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

private lemma lefschetzElemAdjoint_lefschetzElem_self_apply {n p q : ℕ} (k : Fin n)
    (u : BidegreeForm n p q) (IJ : BidegreeIdx n p q) :
    lefschetzElemAdjoint n p q k (lefschetzElem n p q k u) IJ =
      if k ∉ IJ.1.1 ∧ k ∉ IJ.1.2 then u IJ else 0 := by
  simp only [lefschetzElemAdjoint_apply, lefschetzElem_apply]; split_ifs with hk hmem
  · rw [BidegreeIdx.erase_insert, insertSign_insert_self, insertSign_insert_self,
      ← mul_assoc, mul_mul_mul_comm, insertSign_mul_self, insertSign_mul_self, one_mul, one_mul]
  · exact (hmem ⟨mem_insert_self k _, mem_insert_self k _⟩).elim
  · rfl

/-- Diagonal commutator $(E_k^* E_k - E_k E_k^*) u$ at coordinate $(I, J)$. -/
theorem lefschetzElem_diag_commutator (n p q : ℕ) (k : Fin n)
    (u : BidegreeForm n (p + 1) (q + 1)) (IJ : BidegreeIdx n (p + 1) (q + 1)) :
    (lefschetzElemAdjoint n (p + 1) (q + 1) k (lefschetzElem n (p + 1) (q + 1) k u) -
      lefschetzElem n p q k (lefschetzElemAdjoint n p q k u)) IJ =
      ((if k ∉ IJ.1.1 ∧ k ∉ IJ.1.2 then (1 : ℂ) else 0) -
        (if k ∈ IJ.1.1 ∧ k ∈ IJ.1.2 then (1 : ℂ) else 0)) * u IJ := by
  rw [PiLp.sub_apply, lefschetzElemAdjoint_lefschetzElem_self_apply]
  have h2 : lefschetzElem n p q k (lefschetzElemAdjoint n p q k u) IJ =
      if k ∈ IJ.1.1 ∧ k ∈ IJ.1.2 then u IJ else 0 := by
    simp only [lefschetzElem_apply, lefschetzElemAdjoint_apply]; split_ifs with hk hnot
    · rw [BidegreeIdx.insert_erase, insertSign_erase_self, insertSign_erase_self,
        ← mul_assoc, mul_mul_mul_comm, insertSign_mul_self, insertSign_mul_self, one_mul, one_mul]
    · exact (hnot ⟨notMem_erase k _, notMem_erase k _⟩).elim
    · rfl
  rw [h2]; split_ifs <;> ring

private lemma ofLp_sum_apply {n p q : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → BidegreeForm n p q) (IJ : BidegreeIdx n p q) :
    (∑ i ∈ s, f i) IJ = ∑ i ∈ s, f i IJ := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [sum_insert ha, ih]

/-- **Kähler $\mathfrak{sl}_2$ commutator**: $[\Lambda_\omega, L_\omega] u = (n - p - q - 2) u$. -/
theorem lefschetz_sl2_commutator (n p q : ℕ) (u : BidegreeForm n (p + 1) (q + 1)) :
    lefschetzAdjoint n (p + 1) (q + 1) (lefschetzWedge n (p + 1) (q + 1) u) -
      lefschetzWedge n p q (lefschetzAdjoint n p q u) =
      ((n : ℂ) - (p + 1 : ℂ) - (q + 1 : ℂ)) • u := by
  ext IJ
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, lefschetzAdjoint_apply,
    lefschetzWedge_apply, map_sum, ofLp_sum_apply]
  rw [sum_comm (f := fun k₂ k₁ ↦
      lefschetzElemAdjoint n (p + 1) (q + 1) k₁ (lefschetzElem n (p + 1) (q + 1) k₂ u) IJ),
    ← sum_sub_distrib]
  have hinner (k₁ : Fin n) : ∑ k₂ : Fin n,
      (lefschetzElemAdjoint n (p + 1) (q + 1) k₁ (lefschetzElem n (p + 1) (q + 1) k₂ u) IJ -
        lefschetzElem n p q k₂ (lefschetzElemAdjoint n p q k₁ u) IJ) =
      ((if k₁ ∉ IJ.1.1 ∧ k₁ ∉ IJ.1.2 then (1 : ℂ) else 0) -
        (if k₁ ∈ IJ.1.1 ∧ k₁ ∈ IJ.1.2 then (1 : ℂ) else 0)) * u IJ := by
    rw [sum_eq_single k₁]
    · exact lefschetzElem_diag_commutator n p q k₁ u IJ
    · intro k₂ _ hne
      have hc := congrArg (fun f ↦ f u IJ)
        (lefschetzElemAdjoint_comp_lefschetzElem_of_ne n p q (Ne.symm hne))
      simp only [LinearMap.comp_apply] at hc; rw [hc, sub_self]
    · intro h; exact (h (mem_univ _)).elim
  simp_rw [← sum_sub_distrib, hinner, ← sum_mul]; congr 1
  have hpt (k : Fin n) : (if k ∉ IJ.1.1 ∧ k ∉ IJ.1.2 then (1 : ℂ) else 0) -
      (if k ∈ IJ.1.1 ∧ k ∈ IJ.1.2 then (1 : ℂ) else 0) =
      1 - (if k ∈ IJ.1.1 then (1 : ℂ) else 0) - (if k ∈ IJ.1.2 then (1 : ℂ) else 0) := by
    by_cases h1 : k ∈ IJ.1.1 <;> by_cases h2 : k ∈ IJ.1.2 <;> simp [h1, h2]
  simp_rw [hpt, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, sum_boole,
    filter_mem_eq_inter, univ_inter, IJ.2.1, IJ.2.2, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one]

/-- **Kähler $\mathfrak{sl}_2$ on $(p, 0)$-forms**: $\Lambda_\omega (L_\omega v) = (n - p) v$. -/
theorem lefschetzAdjoint_lefschetzWedge_of_zero (n p : ℕ) (v : BidegreeForm n p 0) :
    lefschetzAdjoint n p 0 (lefschetzWedge n p 0 v) = ((n : ℂ) - (p : ℂ)) • v := by
  ext IJ; have hJ : IJ.1.2 = ∅ := card_eq_zero.mp IJ.2.2
  simp only [PiLp.smul_apply, smul_eq_mul, lefschetzAdjoint_apply, lefschetzWedge_apply,
    map_sum, ofLp_sum_apply]
  rw [sum_comm]
  have hinner (k₁ : Fin n) : ∑ k₂ : Fin n,
      lefschetzElemAdjoint n p 0 k₁ (lefschetzElem n p 0 k₂ v) IJ =
      (if k₁ ∉ IJ.1.1 then (1 : ℂ) else 0) * v IJ := by
    rw [sum_eq_single k₁]
    · rw [lefschetzElemAdjoint_lefschetzElem_self_apply]
      by_cases hk : k₁ ∉ IJ.1.1 <;> simp [hk, hJ]
    · intro k₂ _ hne; simp only [lefschetzElemAdjoint_apply, lefschetzElem_apply]
      split_ifs with hk₁ hk₂
      · exact (hne (by simpa [hJ] using hk₂.2)).elim
      · simp
      · rfl
    · intro h; exact (h (mem_univ _)).elim
  simp_rw [hinner, ← sum_mul]; congr 1
  have hpt (k : Fin n) : (if k ∉ IJ.1.1 then (1 : ℂ) else 0) =
      1 - (if k ∈ IJ.1.1 then (1 : ℂ) else 0) := by by_cases hk : k ∈ IJ.1.1 <;> simp [hk]
  simp_rw [hpt, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, sum_boole,
    filter_mem_eq_inter, univ_inter, IJ.2.1, nsmul_eq_mul, mul_one]

/-- Iterated $\mathfrak{sl}_2$ identity:
$\Lambda_\omega (L_\omega^{r + 1} v) = (r + 1)(n - p - r)\, L_\omega^r v$. -/
theorem lefschetzAdjoint_lefschetzWedgePow_of_zero (n p r : ℕ) (v : BidegreeForm n p 0) :
    lefschetzAdjoint n (p + r) (0 + r) (lefschetzWedgePow n p 0 (r + 1) v) =
      ((r + 1 : ℂ) * ((n : ℂ) - (p : ℂ) - (r : ℂ))) • lefschetzWedgePow n p 0 r v := by
  induction r with
  | zero => simpa [lefschetzWedgePow_succ, lefschetzWedgePow_zero] using
      lefschetzAdjoint_lefschetzWedge_of_zero n p v
  | succ r ih =>
    have hstep := eq_add_of_sub_eq
      (lefschetz_sl2_commutator n (p + r) (0 + r) (lefschetzWedgePow n p 0 (r + 1) v))
    change lefschetzAdjoint n (p + r + 1) (0 + r + 1)
      (lefschetzWedge n (p + r + 1) (0 + r + 1) (lefschetzWedgePow n p 0 (r + 1) v)) = _
    rw [hstep, ih, map_smul, ← lefschetzWedgePow_succ, ← add_smul]; congr 1; push_cast; ring

/-- Top-degree specialization ($1 \le q \le n$):
$\Lambda_\omega (L_\omega^q v) = q\, L_\omega^{q - 1} v$. -/
theorem lefschetzAdjoint_lefschetzWedgePow_top {n q : ℕ} (hq : 1 ≤ q) (hnq : q ≤ n)
    (v : BidegreeForm n (n - q) 0) :
    lefschetzAdjoint n (n - q + (q - 1)) (0 + (q - 1))
        (bidegreeCast (by omega) (by omega) (lefschetzWedgePow n (n - q) 0 q v)) =
      (q : ℂ) • lefschetzWedgePow n (n - q) 0 (q - 1) v := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  simp only [Nat.succ_sub_one, bidegreeCast_refl]
  rw [lefschetzAdjoint_lefschetzWedgePow_of_zero]; congr 1; rw [Nat.cast_sub hnq]; push_cast; ring

/-- Sharpness witness ($n = q = 1$):
$\Lambda_\omega(L_\omega^1 e_{\emptyset, \emptyset}) \neq 2 e_{\emptyset, \emptyset}$. -/
theorem not_lefschetzAdjoint_eq_mul_succ :
    let v : BidegreeForm 1 0 0 := bidegreeBasis 1 0 0 ⟨(∅, ∅), rfl, rfl⟩
    lefschetzAdjoint 1 0 0 (lefschetzWedgePow 1 0 0 1 v) ≠ ((1 * (1 + 1) : ℕ) : ℂ) • v := by
  intro v h
  have h1 : lefschetzAdjoint 1 0 0 (lefschetzWedgePow 1 0 0 1 v) = (1 : ℂ) • v := by
    simpa [lefschetzWedgePow_succ, lefschetzWedgePow_zero] using
      lefschetzAdjoint_lefschetzWedge_of_zero 1 0 v
  have hpt := congrArg (fun w : BidegreeForm 1 0 0 ↦ w ⟨(∅, ∅), rfl, rfl⟩) (h1.symm.trans h)
  simp only [v, PiLp.smul_apply, smul_eq_mul, bidegreeBasis_apply_apply, ↓reduceIte, mul_one,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hpt; norm_num at hpt

private lemma lefschetzAdjointPow_lefschetzWedgePow_of_zero (n p r : ℕ) (v : BidegreeForm n p 0) :
    lefschetzAdjointPow n p 0 r (lefschetzWedgePow n p 0 r v) =
      (∏ k ∈ range r, ((k + 1 : ℂ) * ((n : ℂ) - (p : ℂ) - (k : ℂ)))) • v := by
  induction r with
  | zero => simp
  | succ r ih => rw [lefschetzAdjointPow_succ, lefschetzAdjoint_lefschetzWedgePow_of_zero,
      map_smul, ih, smul_smul, prod_range_succ, mul_comm]

private lemma prod_factorial_sq_cast (q : ℕ) :
    (∏ k ∈ range q, ((k + 1 : ℂ) * ((q : ℂ) - (k : ℂ)))) = ((q.factorial : ℝ) ^ 2 : ℂ) := by
  have h1 (m : ℕ) : (∏ k ∈ range m, ((k + 1 : ℂ))) = (m.factorial : ℂ) := by
    induction m with
    | zero => simp
    | succ m ih => rw [prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, mul_comm]
  have h2 : (∏ k ∈ range q, ((q : ℂ) - (k : ℂ))) = (q.factorial : ℂ) := by
    rw [← h1 q, ← prod_range_reflect (fun k ↦ ((k + 1 : ℂ))) q]
    refine prod_congr rfl fun k hk ↦ ?_
    have hlt : k < q := mem_range.mp hk
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [prod_mul_distrib, h1 q, h2]; push_cast; ring

/-- Iterated contraction: $\Lambda_\omega^q (L_\omega^q v) = (q!)^2 v$ on $\Lambda^{n - q, 0}$. -/
theorem lefschetzAdjointPow_lefschetzWedgePow_top {n q : ℕ} (hnq : q ≤ n)
    (v : BidegreeForm n (n - q) 0) :
    lefschetzAdjointPow n (n - q) 0 q (lefschetzWedgePow n (n - q) 0 q v) =
      ((q.factorial : ℝ) ^ 2 : ℂ) • v := by
  rw [lefschetzAdjointPow_lefschetzWedgePow_of_zero, ← prod_factorial_sq_cast]
  congr 1; exact prod_congr rfl fun _ _ ↦ by rw [Nat.cast_sub hnq]; ring

/-- Pointwise $(q!)^2$ inner-product identity for $L_\omega^q$ on $\Lambda^{n - q, 0}$. -/
theorem inner_lefschetzWedgePow_top {n q : ℕ} (hnq : q ≤ n) (v₁ v₂ : BidegreeForm n (n - q) 0) :
    inner ℂ (lefschetzWedgePow n (n - q) 0 q v₁) (lefschetzWedgePow n (n - q) 0 q v₂) =
      ((q.factorial : ℝ) ^ 2 : ℂ) * inner ℂ v₁ v₂ := by
  rw [← LinearMap.adjoint_inner_right, ← lefschetzAdjointPow_eq_adjoint,
    lefschetzAdjointPow_lefschetzWedgePow_top hnq, inner_smul_right]

/-- Pointwise $(q!)^2$ squared-norm identity $\|L_\omega^q v\|^2 = (q!)^2 \|v\|^2$. -/
theorem norm_sq_lefschetzWedgePow_top {n q : ℕ} (hnq : q ≤ n) (v : BidegreeForm n (n - q) 0) :
    ‖lefschetzWedgePow n (n - q) 0 q v‖ ^ 2 = (q.factorial : ℝ) ^ 2 * ‖v‖ ^ 2 := by
  have h := congrArg Complex.re (inner_lefschetzWedgePow_top hnq v v)
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.mul_re, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq] at h; exact h

/-- **Pointwise Hard Lefschetz isomorphism** $L_\omega^q : \Lambda^{n - q, 0} \xrightarrow{\sim}
\Lambda^{n, q}$ for $q \le n$, with inverse $((q!)^2)^{-1} \Lambda_\omega^q$. -/
def lefschetzTopEquiv {n q : ℕ} (hnq : q ≤ n) :
    BidegreeForm n (n - q) 0 ≃ₗ[ℂ] BidegreeForm n n q where
  toFun v := bidegreeCast (Nat.sub_add_cancel hnq) (Nat.zero_add q)
    (lefschetzWedgePow n (n - q) 0 q v)
  invFun u := ((((q.factorial : ℝ) ^ 2 : ℂ))⁻¹) • lefschetzAdjointPow n (n - q) 0 q
    (bidegreeCast (Nat.sub_add_cancel hnq).symm (Nat.zero_add q).symm u)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv v := by
    have hne : (((q.factorial : ℝ) ^ 2 : ℂ)) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (Nat.factorial_ne_zero q)
    dsimp only; rw [bidegreeCast_trans, bidegreeCast_refl,
      lefschetzAdjointPow_lefschetzWedgePow_top hnq, smul_smul, inv_mul_cancel₀ hne, one_smul]
  right_inv u := by
    let fwd : BidegreeForm n (n - q) 0 →ₗ[ℂ] BidegreeForm n n q :=
      (bidegreeCast (Nat.sub_add_cancel hnq) (Nat.zero_add q)).toLinearMap.comp
        (lefschetzWedgePow n (n - q) 0 q)
    let bwd : BidegreeForm n n q → BidegreeForm n (n - q) 0 := fun x ↦
      ((((q.factorial : ℝ) ^ 2 : ℂ))⁻¹) • lefschetzAdjointPow n (n - q) 0 q
        (bidegreeCast (Nat.sub_add_cancel hnq).symm (Nat.zero_add q).symm x)
    have hleft : Function.LeftInverse bwd fwd := fun v ↦ by
      have hne : (((q.factorial : ℝ) ^ 2 : ℂ)) ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 (Nat.factorial_ne_zero q)
      change ((((q.factorial : ℝ) ^ 2 : ℂ))⁻¹) • lefschetzAdjointPow n (n - q) 0 q
        (bidegreeCast (Nat.sub_add_cancel hnq).symm (Nat.zero_add q).symm
          (bidegreeCast (Nat.sub_add_cancel hnq) (Nat.zero_add q)
            (lefschetzWedgePow n (n - q) 0 q v))) = v
      rw [bidegreeCast_trans, bidegreeCast_refl, lefschetzAdjointPow_lefschetzWedgePow_top hnq,
        smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hfin : Module.finrank ℂ (BidegreeForm n (n - q) 0) =
        Module.finrank ℂ (BidegreeForm n n q) := by
      rw [finrank_bidegreeForm, finrank_bidegreeForm, Nat.choose_zero_right, Nat.choose_self,
        mul_one, one_mul, Nat.choose_symm hnq]
    obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp
      hleft.injective u
    exact congrArg fwd (hleft v)

@[simp] theorem lefschetzTopEquiv_apply {n q : ℕ} (hnq : q ≤ n) (v : BidegreeForm n (n - q) 0) :
    lefschetzTopEquiv hnq v = bidegreeCast (Nat.sub_add_cancel hnq) (Nat.zero_add q)
      (lefschetzWedgePow n (n - q) 0 q v) := rfl

@[simp] theorem lefschetzTopEquiv_symm_apply {n q : ℕ} (hnq : q ≤ n) (u : BidegreeForm n n q) :
    (lefschetzTopEquiv hnq).symm u = ((((q.factorial : ℝ) ^ 2 : ℂ))⁻¹) •
      lefschetzAdjointPow n (n - q) 0 q
        (bidegreeCast (Nat.sub_add_cancel hnq).symm (Nat.zero_add q).symm u) := rfl

/-- Commutator $[D_\lambda, L_\omega] = \Theta_\lambda \wedge \bullet$ on $(p, q)$-forms. -/
theorem diagAntiholWeight_comm_lefschetzWedge (n p q : ℕ) (eig : Fin n → ℝ)
    (u : BidegreeForm n p q) :
    diagAntiholWeight n (p + 1) (q + 1) eig (lefschetzWedge n p q u) -
      lefschetzWedge n p q (diagAntiholWeight n p q eig u) =
      diagCurvatureWedge n p q eig u := by
  simp only [lefschetzWedge_apply, diagCurvatureWedge_apply, map_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  ext IJ; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, diagAntiholWeight_apply,
    lefschetzElem_apply]
  split_ifs with hk
  · rw [← add_sum_erase IJ.1.2 (fun j ↦ (eig j : ℂ)) hk.2]; ring
  · ring

/-- The diagonal curvature wedge commutes with $L_\omega$. -/
theorem diagCurvatureWedge_comp_lefschetzWedge (n p q : ℕ) (eig : Fin n → ℝ) :
    (diagCurvatureWedge n (p + 1) (q + 1) eig).comp (lefschetzWedge n p q) =
      (lefschetzWedge n (p + 1) (q + 1)).comp (diagCurvatureWedge n p q eig) := by
  ext u IJ; simp only [LinearMap.comp_apply, diagCurvatureWedge_apply, lefschetzWedge_apply,
    map_sum, map_smul, smul_sum]; rw [sum_comm]
  refine congrArg (fun w : BidegreeForm n (p + 1 + 1) (q + 1 + 1) ↦ w IJ)
    (sum_congr rfl fun k₁ _ ↦ sum_congr rfl fun k₂ _ ↦ ?_)
  have h := congrArg (fun f ↦ f u) (lefschetzElem_comp_comm n p q k₁ k₂)
  simp only [LinearMap.comp_apply] at h; rw [h]

/-- General $(p, 0)$ curvature wedge identity:
$(r + 1)\, \Theta_\lambda \wedge (L_\omega^r v) = D_\lambda (L_\omega^{r + 1} v)$. -/
theorem diagCurvatureWedge_lefschetzWedgePow_of_zero (n p r : ℕ) (eig : Fin n → ℝ)
    (v : BidegreeForm n p 0) :
    (((r + 1 : ℕ) : ℂ)) • diagCurvatureWedge n (p + r) (0 + r) eig (lefschetzWedgePow n p 0 r v) =
      diagAntiholWeight n (p + (r + 1)) (0 + (r + 1)) eig (lefschetzWedgePow n p 0 (r + 1) v) := by
  induction r with
  | zero =>
    have hc := diagAntiholWeight_comm_lefschetzWedge n p 0 eig v
    rw [diagAntiholWeight_zero_right, map_zero, sub_zero] at hc
    simpa [lefschetzWedgePow_zero, lefschetzWedgePow_succ] using hc.symm
  | succ r ih =>
    have hstep := eq_add_of_sub_eq (diagAntiholWeight_comm_lefschetzWedge n (p + (r + 1))
      (0 + (r + 1)) eig (lefschetzWedgePow n p 0 (r + 1) v))
    have hcomm : diagCurvatureWedge n (p + (r + 1)) (0 + (r + 1)) eig
          (lefschetzWedge n (p + r) (0 + r) (lefschetzWedgePow n p 0 r v)) =
        lefschetzWedge n (p + (r + 1)) (0 + (r + 1))
          (diagCurvatureWedge n (p + r) (0 + r) eig (lefschetzWedgePow n p 0 r v)) :=
      congrArg (fun f ↦ f (lefschetzWedgePow n p 0 r v))
        (diagCurvatureWedge_comp_lefschetzWedge n (p + r) (0 + r) eig)
    change _ = diagAntiholWeight n (p + (r + 1) + 1) (0 + (r + 1) + 1) eig
      (lefschetzWedge n (p + (r + 1)) (0 + (r + 1)) (lefschetzWedgePow n p 0 (r + 1) v))
    rw [hstep, ← ih, map_smul, ← hcomm, ← lefschetzWedgePow_succ, Nat.cast_add, Nat.cast_one,
      add_smul, one_smul]; exact add_comm _ _

/-- **Exact $(n, q)$-form curvature wedge identity** ($1 \le q \le n$):
$q\, \Theta_\lambda \wedge L_\omega^{q - 1} v = D_\lambda(L_\omega^q v)$ (coefficient $1$). -/
theorem diagCurvatureWedge_lefschetzWedgePow_top {n q : ℕ} (hq : 1 ≤ q) (hnq : q ≤ n)
    (eig : Fin n → ℝ) (v : BidegreeForm n (n - q) 0) :
    bidegreeCast (by omega) (by omega)
        ((q : ℂ) • diagCurvatureWedge n (n - q + (q - 1)) (0 + (q - 1)) eig
          (lefschetzWedgePow n (n - q) 0 (q - 1) v)) =
      diagAntiholWeight n n q eig (lefschetzTopEquiv hnq v) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  ext IJ; simp only [bidegreeCast_apply, diagAntiholWeight_apply, lefschetzTopEquiv_apply,
    Nat.succ_sub_one]
  exact congrArg (fun w ↦ w ⟨IJ.1, IJ.2.1.trans (Nat.sub_add_cancel hnq).symm,
    IJ.2.2.trans (Nat.zero_add (r + 1)).symm⟩)
    (diagCurvatureWedge_lefschetzWedgePow_of_zero n (n - (r + 1)) r eig v)

/-- **Exact $(n, q)$-form curvature inner-product identity** ($1 \le q \le n$):
$\mathrm{Re}\langle q\, \Theta_\lambda \wedge L_\omega^{q - 1} v, L_\omega^q v \rangle =
\sum_{I, J} \bigl(\sum_{j \in J} \lambda_j\bigr) \|u_{I, J}\|^2$ where $u = L_\omega^q v$. -/
theorem re_inner_diagCurvatureWedge_top {n q : ℕ} (hq : 1 ≤ q) (hnq : q ≤ n)
    (eig : Fin n → ℝ) (v : BidegreeForm n (n - q) 0) :
    (inner ℂ (bidegreeCast (by omega) (by omega)
        ((q : ℂ) • diagCurvatureWedge n (n - q + (q - 1)) (0 + (q - 1)) eig
          (lefschetzWedgePow n (n - q) 0 (q - 1) v)))
      (lefschetzTopEquiv hnq v)).re =
      ∑ IJ : BidegreeIdx n n q, (∑ j ∈ IJ.1.2, eig j) * ‖lefschetzTopEquiv hnq v IJ‖ ^ 2 := by
  rw [diagCurvatureWedge_lefschetzWedgePow_top hq hnq, re_inner_diagAntiholWeight_self]

/-- Sharpness witness ($n = q = 1, \lambda \equiv 1$): inner product equals $1 \neq 1/2$. -/
theorem re_inner_diagCurvatureWedge_top_counterexample :
    let v : BidegreeForm 1 0 0 := bidegreeBasis 1 0 0 ⟨(∅, ∅), rfl, rfl⟩
    let val : ℝ := (inner ℂ ((1 : ℂ) • diagCurvatureWedge 1 0 0 (fun _ ↦ (1 : ℝ))
      (lefschetzWedgePow 1 0 0 0 v)) (lefschetzWedgePow 1 0 0 1 v)).re
    val = 1 ∧ val ≠ (1 : ℝ) / ((1 : ℝ) + 1) := by
  intro v val
  have heq : val = 1 := by
    simp only [val, diagCurvatureWedge_const_one, one_smul, lefschetzWedgePow_zero]
    change (inner ℂ (lefschetzWedgePow 1 (1 - 1) 0 1 v) (lefschetzWedgePow 1 (1 - 1) 0 1 v)).re = 1
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq,
      norm_sq_lefschetzWedgePow_top (n := 1) (q := 1) le_rfl]; simp [v]
  exact ⟨heq, by rw [heq]; norm_num⟩

end KahlerSL2

/-! ### Part 4: Compound pullback, Cauchy–Binet, and Hermitian metric Loewner comparison -/

section MetricComparison

/-- The $k \times k$ minor of $T \in M_n(\mathbb{C})$ indexed by sorted subsets `I, J`. -/
abbrev bidegreeMinor {n k : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (I J : {S : Finset (Fin n) // S.card = k}) : ℂ :=
  (T.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det

private lemma bidegreeMinor_conjTranspose {n k : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (I J : {S : Finset (Fin n) // S.card = k}) :
    bidegreeMinor Tᴴ I J = star (bidegreeMinor T J I) := by
  change ((T.submatrix (J.1.orderEmbOfFin J.2) (I.1.orderEmbOfFin I.2))ᴴ).det = _
  rw [Matrix.det_conjTranspose]

private lemma bidegreeMinor_diagonal {n k : ℕ} (d : Fin n → ℂ)
    (I J : {S : Finset (Fin n) // S.card = k}) :
    bidegreeMinor (Matrix.diagonal d) I J = if I = J then ∏ i ∈ I.1, d i else 0 := by
  by_cases hIJ : I = J
  · subst hIJ; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]; dsimp only [bidegreeMinor]
    rw [show (Matrix.diagonal d).submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2) =
        Matrix.diagonal (d ∘ I.1.orderEmbOfFin I.2) by
        ext a b; simp [Matrix.diagonal_apply, (I.1.orderEmbOfFin I.2).injective.eq_iff],
      Matrix.det_diagonal]
    exact prod_bij (fun a _ ↦ I.1.orderEmbOfFin I.2 a) (fun a _ ↦ orderEmbOfFin_mem I.1 I.2 a)
      (fun _ _ _ _ h ↦ (I.1.orderEmbOfFin I.2).injective h) (fun x hx ↦ by
        obtain ⟨a, ha⟩ : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by rwa [range_orderEmbOfFin]
        exact ⟨a, mem_univ a, ha⟩) (fun _ _ ↦ rfl)
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hIJ h).elim)]
    have ⟨a, ha⟩ : ∃ a : Fin k, I.1.orderEmbOfFin I.2 a ∉ J.1 := by
      by_contra hall; push Not at hall
      refine hIJ (Subtype.ext (eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [I.2, J.2])))
      obtain ⟨a, rfl⟩ : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by rwa [range_orderEmbOfFin]
      exact hall a
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b ↦ ?_
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
    exact ite_eq_right_iff.mpr fun heq ↦ (ha (heq ▸ orderEmbOfFin_mem J.1 J.2 b)).elim

private lemma bidegreeMinor_mul {n k : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (I K : {S : Finset (Fin n) // S.card = k}) : bidegreeMinor (A * B) I K =
      ∑ J : {S : Finset (Fin n) // S.card = k}, bidegreeMinor A I J * bidegreeMinor B J K := by
  let eI := I.1.orderEmbOfFin I.2; let eK := K.1.orderEmbOfFin K.2
  have h1 : ((A * B).submatrix eI eK).det =
      ∑ f : Fin k → Fin n, (∏ i : Fin k, A (eI i) (f i)) * (B.submatrix f eK).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    have hexp (σ : Equiv.Perm (Fin k)) : ∏ i : Fin k, ((A * B).submatrix eI eK)ᵀ (σ i) i =
        ∑ f : Fin k → Fin n, (∏ i : Fin k, A (eI i) (f i)) * (∏ i : Fin k, B (f i) (eK (σ i))) := by
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      rw [Fintype.prod_sum]; exact sum_congr rfl fun _ _ ↦ prod_mul_distrib
    simp_rw [hexp, mul_sum]; rw [sum_comm]; refine sum_congr rfl fun f _ ↦ ?_
    rw [← Matrix.det_transpose (B.submatrix f eK), Matrix.det_apply', mul_sum]
    exact sum_congr rfl fun _ _ ↦ by
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply]; ring
  change ((A * B).submatrix eI eK).det = _
  rw [h1, ← sum_subset (filter_subset (fun f : Fin k → Fin n ↦ Function.Injective f) univ)
      (fun f _ hnot ↦ by
        have hni : ¬ Function.Injective f := fun h ↦ hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
        simp only [Function.Injective, not_forall] at hni; obtain ⟨_, _, hfeq, hne⟩ := hni
        rw [Matrix.det_zero_of_row_eq hne (funext fun _ ↦ by simp [hfeq]), mul_zero])]
  have hbij : ∑ p : {S : Finset (Fin n) // S.card = k} × Equiv.Perm (Fin k),
        (∏ i : Fin k, A (eI i) (p.1.1.orderEmbOfFin p.1.2 (p.2 i))) *
          (B.submatrix (p.1.1.orderEmbOfFin p.1.2 ∘ p.2) eK).det =
      ∑ f ∈ univ.filter (fun f : Fin k → Fin n ↦ Function.Injective f),
        (∏ i : Fin k, A (eI i) (f i)) * (B.submatrix f eK).det :=
    sum_bij (fun p _ ↦ (p.1.1.orderEmbOfFin p.1.2) ∘ p.2)
      (fun p _ ↦ mem_filter.mpr ⟨mem_univ _,
        (p.1.1.orderEmbOfFin p.1.2).injective.comp p.2.injective⟩)
      (fun ⟨J₁, τ₁⟩ _ ⟨J₂, τ₂⟩ _ heq ↦ by
        have hS : J₁ = J₂ := Subtype.ext <| by
          ext x
          have hr (J : {S : Finset (Fin n) // S.card = k}) (τ : Equiv.Perm (Fin k)) :
              x ∈ J.1 ↔ x ∈ Set.range ((J.1.orderEmbOfFin J.2) ∘ τ) := by
            rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, range_orderEmbOfFin]; rfl
          rw [hr J₁ τ₁, hr J₂ τ₂, heq]
        subst hS; congr 1
        exact Equiv.ext fun i ↦ (J₁.1.orderEmbOfFin J₁.2).injective (congrFun heq i))
      (fun f hf ↦ by
        have hinj := (mem_filter.mp hf).2
        let J : {S : Finset (Fin n) // S.card = k} :=
          ⟨univ.image f, by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]⟩
        let iso := J.1.orderIsoOfFin J.2
        let g : Fin k → Fin k := fun i ↦ iso.symm ⟨f i, mem_image_of_mem f (mem_univ i)⟩
        have hginj : Function.Injective g := fun _ _ h ↦
          hinj (by simpa [g] using congrArg (fun x ↦ (iso x).1) h)
        exact ⟨(J, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)), mem_univ _,
          funext fun i ↦ by change (iso (g i)).1 = f i; simp [g]⟩) (fun _ _ ↦ rfl)
  rw [← hbij, Fintype.sum_prod_type]; refine sum_congr rfl fun J _ ↦ ?_
  have hperm (τ : Equiv.Perm (Fin k)) : (B.submatrix (J.1.orderEmbOfFin J.2 ∘ τ) eK).det =
      (Equiv.Perm.sign τ : ℂ) * bidegreeMinor B J K := by
    change ((B.submatrix (J.1.orderEmbOfFin J.2) eK).submatrix τ id).det = _
    rw [Matrix.det_permute]
  have hA : bidegreeMinor A I J = ∑ τ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign τ : ℂ) * ∏ i : Fin k, A (eI i) (J.1.orderEmbOfFin J.2 (τ i)) := by
    change (A.submatrix eI (J.1.orderEmbOfFin J.2)).det = _
    rw [← Matrix.det_transpose, Matrix.det_apply']
    exact sum_congr rfl fun _ _ ↦ by simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
  simp_rw [hperm]; rw [hA, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring

/-- Compound pullback of $T \in M_n(\mathbb{C})$ on pointwise $(p, q)$-forms. -/
def bidegreePullback {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (p q : ℕ) :
    BidegreeForm n p q →ₗ[ℂ] BidegreeForm n p q where
  toFun u := WithLp.toLp 2 fun IJ ↦ ∑ IJ' : BidegreeIdx n p q,
    bidegreeMinor T ⟨IJ.1.1, IJ.2.1⟩ ⟨IJ'.1.1, IJ'.2.1⟩ *
      star (bidegreeMinor T ⟨IJ.1.2, IJ.2.2⟩ ⟨IJ'.1.2, IJ'.2.2⟩) * u IJ'
  map_add' _ _ := by ext; simp only [PiLp.add_apply, mul_add, sum_add_distrib]
  map_smul' _ _ := by
    ext; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring

theorem bidegreePullback_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (p q : ℕ)
    (u : BidegreeForm n p q) :
    bidegreePullback T p q u = WithLp.toLp 2 fun IJ ↦ ∑ IJ' : BidegreeIdx n p q,
      bidegreeMinor T ⟨IJ.1.1, IJ.2.1⟩ ⟨IJ'.1.1, IJ'.2.1⟩ *
        star (bidegreeMinor T ⟨IJ.1.2, IJ.2.2⟩ ⟨IJ'.1.2, IJ'.2.2⟩) * u IJ' := rfl

@[simp] theorem bidegreePullback_apply {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (p q : ℕ)
    (u : BidegreeForm n p q) (IJ : BidegreeIdx n p q) :
    bidegreePullback T p q u IJ = ∑ IJ' : BidegreeIdx n p q,
      bidegreeMinor T ⟨IJ.1.1, IJ.2.1⟩ ⟨IJ'.1.1, IJ'.2.1⟩ *
        star (bidegreeMinor T ⟨IJ.1.2, IJ.2.2⟩ ⟨IJ'.1.2, IJ'.2.2⟩) * u IJ' := rfl

/-- Diagonal matrices act diagonally by $\prod_{i \in I} d_i \prod_{j \in J} \bar{d}_j$. -/
theorem bidegreePullback_diagonal {n : ℕ} (d : Fin n → ℂ) (p q : ℕ)
    (u : BidegreeForm n p q) (IJ : BidegreeIdx n p q) :
    bidegreePullback (Matrix.diagonal d) p q u IJ =
      (∏ i ∈ IJ.1.1, d i) * (∏ j ∈ IJ.1.2, star (d j)) * u IJ := by
  rw [bidegreePullback_apply, sum_eq_single IJ]
  · rw [bidegreeMinor_diagonal, bidegreeMinor_diagonal]; simp [star_prod]
  · intro IJ' _ hne; rw [bidegreeMinor_diagonal, bidegreeMinor_diagonal]; split_ifs with h1 h2
    · exact (hne (Subtype.ext (Prod.ext (congrArg Subtype.val h1).symm
        (congrArg Subtype.val h2).symm))).elim
    all_goals simp
  · intro h; exact (h (mem_univ _)).elim

/-- The identity matrix acts as the identity on $(p, q)$-forms. -/
@[simp] theorem bidegreePullback_one (n p q : ℕ) :
    bidegreePullback (1 : Matrix (Fin n) (Fin n) ℂ) p q = LinearMap.id := by
  ext u IJ; rw [← Matrix.diagonal_one, bidegreePullback_diagonal]; simp

/-- Multiplicativity of compound pullback via Cauchy–Binet. -/
theorem bidegreePullback_mul {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) ℂ) (p q : ℕ) :
    bidegreePullback (T₁ * T₂) p q = (bidegreePullback T₁ p q).comp (bidegreePullback T₂ p q) := by
  ext u IJ; simp only [LinearMap.comp_apply, bidegreePullback_apply]
  let e : BidegreeIdx n p q ≃
      {S : Finset (Fin n) // S.card = p} × {S : Finset (Fin n) // S.card = q} :=
    ⟨fun K ↦ (⟨K.1.1, K.2.1⟩, ⟨K.1.2, K.2.2⟩), fun P ↦ ⟨(P.1.1, P.2.1), P.1.2, P.2.2⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
  conv_rhs => rw [sum_congr rfl fun K _ ↦ mul_sum _ _ _, sum_comm]
  refine sum_congr rfl fun IJ' _ ↦ ?_
  rw [bidegreeMinor_mul, bidegreeMinor_mul, star_sum, sum_mul_sum, sum_mul]
  simp_rw [sum_mul]; rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv e]
  intro K; simp only [e, Equiv.coe_fn_mk, star_mul']; ring

/-- The Hilbert-space adjoint of `bidegreePullback T p q` is `bidegreePullback Tᴴ p q`. -/
theorem bidegreePullback_conjTranspose {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (p q : ℕ) :
    LinearMap.adjoint (bidegreePullback T p q) = bidegreePullback Tᴴ p q := by
  symm; rw [LinearMap.eq_adjoint_iff]; intro x y
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ IJ' : BidegreeIdx n p q, y IJ' * star (bidegreePullback Tᴴ p q x IJ') =
    ∑ IJ : BidegreeIdx n p q, bidegreePullback T p q y IJ * star (x IJ)
  simp_rw [bidegreePullback_apply, star_sum, mul_sum, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun IJ _ ↦ sum_congr rfl fun IJ' _ ↦ ?_
  rw [bidegreeMinor_conjTranspose, bidegreeMinor_conjTranspose]
  simp only [star_mul', star_star]; ring

/-- Pointwise metric squared norm $|u|_G^2 = \mathrm{Re}\langle u, (G^{-1})^* u \rangle$. -/
def bidegreeMetricNormSq {n p q : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (u : BidegreeForm n p q) : ℝ :=
  (inner ℂ u (bidegreePullback G⁻¹ p q u)).re

theorem bidegreeMetricNormSq_def {n p q : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (u : BidegreeForm n p q) :
    bidegreeMetricNormSq G u = (inner ℂ u (bidegreePullback G⁻¹ p q u)).re := rfl

/-- Volume-weighted pointwise squared norm $|u|_G^2 \, \det G$. -/
def bidegreeVolumeNormSq {n p q : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (u : BidegreeForm n p q) : ℝ :=
  G.det.re * bidegreeMetricNormSq G u

theorem bidegreeVolumeNormSq_def {n p q : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (u : BidegreeForm n p q) :
    bidegreeVolumeNormSq G u = G.det.re * bidegreeMetricNormSq G u := rfl

@[simp] theorem bidegreeMetricNormSq_one {n p q : ℕ} (u : BidegreeForm n p q) :
    bidegreeMetricNormSq (1 : Matrix (Fin n) (Fin n) ℂ) u = ‖u‖ ^ 2 := by
  rw [bidegreeMetricNormSq_def, Matrix.inv_eq_right_inv (Matrix.mul_one 1), bidegreePullback_one,
    LinearMap.id_apply, ← RCLike.re_to_complex, inner_self_eq_norm_sq]

@[simp] theorem bidegreeVolumeNormSq_one {n p q : ℕ} (u : BidegreeForm n p q) :
    bidegreeVolumeNormSq (1 : Matrix (Fin n) (Fin n) ℂ) u = ‖u‖ ^ 2 := by
  simp [bidegreeVolumeNormSq_def]

private lemma posDef_det_re_pos {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) :
    0 < G.det.re := by
  rw [hG.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_prod, Complex.ofReal_re]
  exact prod_pos fun i _ ↦ hG.eigenvalues_pos i

private lemma exists_cholesky_factor_of_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosDef) : ∃ A : Matrix (Fin n) (Fin n) ℂ, IsUnit A ∧ G = A * Aᴴ := by
  let U : Matrix (Fin n) (Fin n) ℂ := hG.isHermitian.eigenvectorUnitary
  let D : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i ↦ (Real.sqrt (hG.isHermitian.eigenvalues i) : ℂ))
  have hD_unit : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr <| by
    rw [Matrix.det_diagonal]; exact isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ ↦
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hG.eigenvalues_pos i)).ne')
  refine ⟨U * D, Unitary.isUnit_coe.mul hD_unit, ?_⟩
  have hspec := hG.isHermitian.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    RCLike.ofReal_eq_complex_ofReal] at hspec
  have hDD : D * Dᴴ = Matrix.diagonal (Complex.ofReal ∘ hG.isHermitian.eigenvalues) := by
    rw [show Dᴴ = D by ext i j; by_cases h : i = j <;> simp [D, h, Ne.symm],
      Matrix.diagonal_mul_diagonal]
    congr 1; ext i; simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hG.eigenvalues_pos i).le]
  calc G = U * (D * Dᴴ) * Uᴴ := by rw [hDD]; exact hspec
    _ = (U * D) * (U * D)ᴴ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- Nonnegativity of `bidegreeMetricNormSq` for a positive definite Hermitian matrix `G`. -/
theorem bidegreeMetricNormSq_nonneg {n p q : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosDef) (u : BidegreeForm n p q) : 0 ≤ bidegreeMetricNormSq G u := by
  obtain ⟨A, _, hinv⟩ := exists_cholesky_factor_of_posDef hG.inv
  rw [bidegreeMetricNormSq_def, hinv, bidegreePullback_mul, LinearMap.comp_apply,
    show bidegreePullback A p q = LinearMap.adjoint (bidegreePullback Aᴴ p q) by
      rw [bidegreePullback_conjTranspose, Matrix.conjTranspose_conjTranspose],
    LinearMap.adjoint_inner_right, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Nonnegativity of `bidegreeVolumeNormSq` for a positive definite Hermitian matrix `G`. -/
theorem bidegreeVolumeNormSq_nonneg {n p q : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosDef) (u : BidegreeForm n p q) : 0 ≤ bidegreeVolumeNormSq G u :=
  mul_nonneg (posDef_det_re_pos hG).le (bidegreeMetricNormSq_nonneg hG u)

/-- **Simultaneous congruence diagonalization** of $G_1 \ge G_2 > 0$: there exist invertible $P$
and $\mu_i \ge 1$ with $G_2 = P P^*$ and $G_1 = P \,\mathrm{diag}(\mu)\, P^*$. -/
theorem exists_simultaneous_congruence_of_posDef {n : ℕ} {G₁ G₂ : Matrix (Fin n) (Fin n) ℂ}
    (hG₁ : G₁.PosDef) (hG₂ : G₂.PosDef) (hGe : (G₁ - G₂).PosSemidef) :
    ∃ (P : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℝ), IsUnit P ∧ (∀ i, 1 ≤ μ i) ∧
      G₂ = P * Pᴴ ∧ G₁ = P * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Pᴴ := by
  obtain ⟨A, hA_unit, hG₂_eq⟩ := exists_cholesky_factor_of_posDef hG₂
  have hAdet := (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
  have hAinv_unit : IsUnit A⁻¹ := (Matrix.isUnit_iff_isUnit_det A⁻¹).mpr <| by
    rw [Matrix.det_nonsing_inv]; exact hAdet.ringInverse
  have hAAinv := Matrix.mul_nonsing_inv A hAdet; have hAinvA := Matrix.nonsing_inv_mul A hAdet
  let M : Matrix (Fin n) (Fin n) ℂ := A⁻¹ * G₁ * A⁻¹ᴴ
  have hM_pd : M.PosDef := by simpa [M, Matrix.star_eq_conjTranspose] using
    (hAinv_unit.posDef_star_right_conjugate_iff (x := G₁)).mpr hG₁
  have hM_sub_psd : (M - 1).PosSemidef := by
    rw [show M - 1 = A⁻¹ * (G₁ - G₂) * A⁻¹ᴴ by
      rw [Matrix.mul_sub, Matrix.sub_mul, hG₂_eq, ← Matrix.mul_assoc, hAinvA, Matrix.one_mul,
        ← Matrix.conjTranspose_mul, hAinvA, Matrix.conjTranspose_one]]
    simpa [Matrix.star_eq_conjTranspose] using
      (hAinv_unit.posSemidef_star_right_conjugate_iff (x := G₁ - G₂)).mpr hGe
  let V : Matrix (Fin n) (Fin n) ℂ := hM_pd.isHermitian.eigenvectorUnitary
  let μ : Fin n → ℝ := hM_pd.isHermitian.eigenvalues
  have hM_spec : M = V * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Vᴴ := by
    simpa [V, μ, Function.comp_def, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal] using hM_pd.isHermitian.spectral_theorem
  have hVV : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hM_pd.isHermitian.eigenvectorUnitary.2
  have hμ_ge_one (i : Fin n) : 1 ≤ μ i := by
    have hV_unit : IsUnit Vᴴ := by simpa [Matrix.star_eq_conjTranspose] using
      (Unitary.isUnit_coe (U := hM_pd.isHermitian.eigenvectorUnitary)).star
    have hdiag_psd : (Matrix.diagonal (fun j ↦ ((μ j - 1 : ℝ) : ℂ))).PosSemidef := by
      rw [show Matrix.diagonal (fun j ↦ ((μ j - 1 : ℝ) : ℂ)) = Vᴴ * (M - 1) * V by
        calc _ = Matrix.diagonal (fun j ↦ (μ j : ℂ)) - Matrix.diagonal (fun _ ↦ (1 : ℂ)) := by
              ext a b; by_cases h : a = b <;> simp [h]
          _ = (Vᴴ * V) * Matrix.diagonal (fun j ↦ (μ j : ℂ)) * (Vᴴ * V) - Vᴴ * V := by
              rw [hVV, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_one]
          _ = Vᴴ * (M - 1) * V := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hM_spec]
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hVV]]
      simpa [Matrix.star_eq_conjTranspose] using
        (hV_unit.posSemidef_star_right_conjugate_iff (x := M - 1)).mpr hM_sub_psd
    have hnn := hdiag_psd.re_dotProduct_nonneg (Pi.single i (1 : ℂ))
    simp only [Matrix.mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero, dotProduct,
      Pi.star_apply, star_one, sum_ite_eq', mem_univ, ↓reduceIte, RCLike.re_to_complex, one_mul,
      Complex.ofReal_re] at hnn; linarith
  have hVV_conj : V * Vᴴ = 1 :=
    Unitary.mul_star_self_of_mem hM_pd.isHermitian.eigenvectorUnitary.2
  refine ⟨A * V, μ, hA_unit.mul Unitary.isUnit_coe, hμ_ge_one, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V, hVV_conj, Matrix.one_mul, hG₂_eq]
  · calc G₁ = (A * A⁻¹) * G₁ * (A * A⁻¹)ᴴ := by
          rw [hAAinv, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      _ = A * (V * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Vᴴ) * Aᴴ := by
          rw [← hM_spec, Matrix.conjTranspose_mul]; simp only [M, Matrix.mul_assoc]
      _ = (A * V) * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * (A * V)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

private lemma bidegreeVolumeNormSq_simultaneous_formula {n p q : ℕ}
    {G₁ G₂ P : Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℝ} (hP : IsUnit P) (hμ : ∀ i, 1 ≤ μ i)
    (h2 : G₂ = P * Pᴴ) (h1 : G₁ = P * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Pᴴ)
    (u : BidegreeForm n p q) :
    let w : BidegreeForm n p q := bidegreePullback P⁻¹ p q u
    bidegreeVolumeNormSq G₂ u = G₂.det.re * ∑ IJ : BidegreeIdx n p q, ‖w IJ‖ ^ 2 ∧
    bidegreeVolumeNormSq G₁ u = G₂.det.re * ∑ IJ : BidegreeIdx n p q,
      ((∏ k : Fin n, μ k) * (∏ i ∈ IJ.1.1, (μ i)⁻¹) * (∏ j ∈ IJ.1.2, (μ j)⁻¹)) * ‖w IJ‖ ^ 2 := by
  intro w
  have hPdet := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPPinv := Matrix.mul_nonsing_inv P hPdet; have hPinvP := Matrix.nonsing_inv_mul P hPdet
  have hinv (d : Fin n → ℂ) (hd : ∀ i, d i ≠ 0) :
      (P * Matrix.diagonal d * Pᴴ)⁻¹ = P⁻¹ᴴ * Matrix.diagonal (fun i ↦ (d i)⁻¹) * P⁻¹ :=
    Matrix.inv_eq_right_inv <| by
      have hDD : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; ext i; exact mul_inv_cancel₀ (hd i)
      calc P * Matrix.diagonal d * Pᴴ * (P⁻¹ᴴ * Matrix.diagonal (fun i ↦ (d i)⁻¹) * P⁻¹)
          = P * Matrix.diagonal d * (P⁻¹ * P)ᴴ * Matrix.diagonal (fun i ↦ (d i)⁻¹) * P⁻¹ := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = P * (Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * P⁻¹ := by
            rw [hPinvP, Matrix.conjTranspose_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hDD, Matrix.mul_one, hPPinv]
  have hG₂inv : G₂⁻¹ = P⁻¹ᴴ * P⁻¹ := by
    simpa [h2, Matrix.diagonal_one] using hinv (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
  let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i ↦ ((μ i)⁻¹ : ℂ))
  have hG₁inv : G₁⁻¹ = P⁻¹ᴴ * Dinv * P⁻¹ := by
    simpa [h1, Dinv] using hinv (fun i ↦ (μ i : ℂ)) fun i ↦
      Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (hμ i)).ne'
  have hdet₁ : G₁.det.re = G₂.det.re * ∏ k : Fin n, μ k := by
    rw [show G₁.det = G₂.det * (∏ k : Fin n, μ k : ℝ) by
        rw [h1, h2, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
        push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hw2 : bidegreeMetricNormSq G₂ u = ∑ IJ : BidegreeIdx n p q, ‖w IJ‖ ^ 2 := by
    rw [bidegreeMetricNormSq_def, hG₂inv, bidegreePullback_mul, LinearMap.comp_apply,
      ← bidegreePullback_conjTranspose, LinearMap.adjoint_inner_right, ← RCLike.re_to_complex,
      inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  have hw1 : bidegreeMetricNormSq G₁ u = ∑ IJ : BidegreeIdx n p q,
      ((∏ i ∈ IJ.1.1, (μ i)⁻¹) * (∏ j ∈ IJ.1.2, (μ j)⁻¹)) * ‖w IJ‖ ^ 2 := by
    rw [bidegreeMetricNormSq_def, hG₁inv, Matrix.mul_assoc, bidegreePullback_mul,
      bidegreePullback_mul, LinearMap.comp_apply, LinearMap.comp_apply,
      ← bidegreePullback_conjTranspose, LinearMap.adjoint_inner_right]
    change (inner ℂ w (bidegreePullback Dinv p q w)).re = _
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ IJ : BidegreeIdx n p q, bidegreePullback Dinv p q w IJ * star (w IJ)).re = _
    simp only [Dinv, bidegreePullback_diagonal, Complex.star_def, map_inv₀, Complex.conj_ofReal,
      Complex.re_sum]
    refine sum_congr rfl fun IJ _ ↦ ?_
    rw [show (∏ i ∈ IJ.1.1, ((μ i)⁻¹ : ℂ)) = ((∏ i ∈ IJ.1.1, (μ i)⁻¹ : ℝ) : ℂ) by simp,
      show (∏ j ∈ IJ.1.2, ((μ j)⁻¹ : ℂ)) = ((∏ j ∈ IJ.1.2, (μ j)⁻¹ : ℝ) : ℂ) by simp,
      ← Complex.ofReal_mul, mul_assoc, mul_comm (w IJ), ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨by rw [bidegreeVolumeNormSq_def, hw2], ?_⟩
  rw [bidegreeVolumeNormSq_def, hdet₁, hw1, mul_assoc, mul_sum]
  congr 1; exact sum_congr rfl fun _ _ ↦ by ring

section LoewnerMonotonicity
variable {n : ℕ} {G₁ G₂ : Matrix (Fin n) (Fin n) ℂ}

/-- **Hermitian metric Loewner invariance on $(n, 0)$-forms**:
$|u|_{G_1}^2 \det G_1 = |u|_{G_2}^2 \det G_2$ for $G_1 \ge G_2 > 0$. -/
theorem bidegreeVolumeNormSq_top_zero_eq (hG₁ : G₁.PosDef) (hG₂ : G₂.PosDef)
    (hGe : (G₁ - G₂).PosSemidef) (u : BidegreeForm n n 0) :
    bidegreeVolumeNormSq G₁ u = bidegreeVolumeNormSq G₂ u := by
  obtain ⟨P, μ, hP, hμ, h2, h1⟩ := exists_simultaneous_congruence_of_posDef hG₁ hG₂ hGe
  obtain ⟨hw2, hw1⟩ := bidegreeVolumeNormSq_simultaneous_formula hP hμ h2 h1 u
  rw [hw1, hw2]; congr 1; refine sum_congr rfl fun IJ _ ↦ ?_
  have hne : (∏ k : Fin n, μ k) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ ↦ (lt_of_lt_of_le zero_lt_one (hμ k)).ne'
  rw [eq_univ_of_card IJ.1.1 (by simpa using IJ.2.1), card_eq_zero.mp IJ.2.2, prod_empty, mul_one,
    prod_inv_distrib, mul_inv_cancel₀ hne, one_mul]

/-- **Hermitian metric Loewner monotonicity on $(n, q)$-forms**:
$|u|_{G_1}^2 \det G_1 \le |u|_{G_2}^2 \det G_2$ for $G_1 \ge G_2 > 0$. -/
theorem bidegreeVolumeNormSq_top_le {q : ℕ} (hG₁ : G₁.PosDef) (hG₂ : G₂.PosDef)
    (hGe : (G₁ - G₂).PosSemidef) (u : BidegreeForm n n q) :
    bidegreeVolumeNormSq G₁ u ≤ bidegreeVolumeNormSq G₂ u := by
  obtain ⟨P, μ, hP, hμ, h2, h1⟩ := exists_simultaneous_congruence_of_posDef hG₁ hG₂ hGe
  obtain ⟨hw2, hw1⟩ := bidegreeVolumeNormSq_simultaneous_formula hP hμ h2 h1 u
  rw [hw1, hw2]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun IJ _ ↦ ?_) (posDef_det_re_pos hG₂).le
  have hne : (∏ k : Fin n, μ k) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ ↦ (lt_of_lt_of_le zero_lt_one (hμ k)).ne'
  rw [eq_univ_of_card IJ.1.1 (by simpa using IJ.2.1), prod_inv_distrib, mul_inv_cancel₀ hne,
    one_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) <| by
    simpa using prod_le_prod₀ (s := IJ.1.2)
      (fun j _ ↦ inv_nonneg.mpr (lt_of_lt_of_le zero_lt_one (hμ j)).le)
      (fun j _ ↦ inv_le_one_of_one_le₀ (hμ j))

/-- **Hermitian metric Loewner monotonicity on $(p, 0)$-forms**:
$|u|_{G_2}^2 \det G_2 \le |u|_{G_1}^2 \det G_1$ for $G_1 \ge G_2 > 0$. -/
theorem bidegreeVolumeNormSq_zero_ge {p : ℕ} (hG₁ : G₁.PosDef) (hG₂ : G₂.PosDef)
    (hGe : (G₁ - G₂).PosSemidef) (u : BidegreeForm n p 0) :
    bidegreeVolumeNormSq G₂ u ≤ bidegreeVolumeNormSq G₁ u := by
  obtain ⟨P, μ, hP, hμ, h2, h1⟩ := exists_simultaneous_congruence_of_posDef hG₁ hG₂ hGe
  obtain ⟨hw2, hw1⟩ := bidegreeVolumeNormSq_simultaneous_formula hP hμ h2 h1 u
  rw [hw1, hw2]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun IJ _ ↦ ?_) (posDef_det_re_pos hG₂).le
  have hI_ne : (∏ i ∈ IJ.1.1, μ i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ (lt_of_lt_of_le zero_lt_one (hμ i)).ne'
  have hfac : (∏ k : Fin n, μ k) * (∏ i ∈ IJ.1.1, (μ i)⁻¹) = ∏ k ∈ IJ.1.1ᶜ, μ k := by
    rw [show (∏ k : Fin n, μ k) = (∏ i ∈ IJ.1.1, μ i) * (∏ k ∈ IJ.1.1ᶜ, μ k) by
        rw [← prod_union disjoint_compl_right, union_compl],
      prod_inv_distrib, mul_comm (∏ i ∈ IJ.1.1, μ i), mul_assoc, mul_inv_cancel₀ hI_ne, mul_one]
  rw [card_eq_zero.mp IJ.2.2, prod_empty, mul_one, hfac]
  exact le_mul_of_one_le_left (sq_nonneg _) <| by
    simpa using prod_le_prod₀ (s := IJ.1.1ᶜ) (f := fun _ ↦ (1 : ℝ)) (g := μ)
      (fun _ _ ↦ zero_le_one) (fun k _ ↦ hμ k)
end LoewnerMonotonicity

/-! ### Part 5: Manifold bridge to Kähler forms and concrete strict-inequality witnesses -/

section KahlerManifoldBridge
variable {n : ℕ} {U : Opens (Fin n → ℂ)} {ω₁ ω₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}

/-- Loewner dominance of Hermitian matrices of `J`-invariant `2`-forms equals quadratic-form
dominance. -/
theorem hermMat_sub_posSemidef_iff
    (hω₁ : ω₁.Invariant (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U))
    (hω₂ : ω₂.Invariant (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U)) (z : U) :
    (hermMat ω₁ z - hermMat ω₂ z).PosSemidef ↔
      ∀ v : Fin n → ℂ, ω₂.eval₂ z v (Complex.I • v) ≤ ω₁.eval₂ z v (Complex.I • v) := by
  have hq (v : Fin n → ℂ) : star v ⬝ᵥ ((hermMat ω₁ z - hermMat ω₂ z) *ᵥ v) =
      ((ω₁.eval₂ z v (Complex.I • v) - ω₂.eval₂ z v (Complex.I • v) : ℝ) : ℂ) := by
    have h0₁ : ω₁.eval₂ z v v = 0 := SmoothBundleForm.eval₂_self ω₁ z v
    have h0₂ : ω₂.eval₂ z v v = 0 := SmoothBundleForm.eval₂_self ω₂ z v
    rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_star_hermMat_mulVec hω₁ z v v,
      dotProduct_star_hermMat_mulVec hω₂ z v v, h0₁, h0₂]; simp
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hp⟩ v ↦ sub_nonneg.mp (RCLike.nonneg_iff.mp (hq v ▸ hp v)).1, fun hle ↦
    ⟨(hermMat_isHermitian hω₁ z).sub (hermMat_isHermitian hω₂ z), fun v ↦ by
      rw [hq]; exact RCLike.nonneg_iff.mpr ⟨by simpa using sub_nonneg.mpr (hle v), by simp⟩⟩⟩

/-- Pointwise $(n, 0)$-form volume-norm invariance for Kähler forms $\omega_1 \ge \omega_2$. -/
theorem bidegreeVolumeNormSq_hermMat_top_zero_eq
    (hω₁ : ω₁.IsKahler (Fin n → ℂ)) (hω₂ : ω₂.IsKahler (Fin n → ℂ)) (z : U)
    (hle : ∀ v : Fin n → ℂ, ω₂.eval₂ z v (Complex.I • v) ≤ ω₁.eval₂ z v (Complex.I • v))
    (u : BidegreeForm n n 0) :
    bidegreeVolumeNormSq (hermMat ω₁ z) u = bidegreeVolumeNormSq (hermMat ω₂ z) u :=
  bidegreeVolumeNormSq_top_zero_eq (hermMat_posDef hω₁ z) (hermMat_posDef hω₂ z)
    ((hermMat_sub_posSemidef_iff hω₁.invariant hω₂.invariant z).mpr hle) u

/-- Pointwise $(n, q)$-form volume-norm monotonicity for Kähler forms $\omega_1 \ge \omega_2$. -/
theorem bidegreeVolumeNormSq_hermMat_top_le {q : ℕ}
    (hω₁ : ω₁.IsKahler (Fin n → ℂ)) (hω₂ : ω₂.IsKahler (Fin n → ℂ)) (z : U)
    (hle : ∀ v : Fin n → ℂ, ω₂.eval₂ z v (Complex.I • v) ≤ ω₁.eval₂ z v (Complex.I • v))
    (u : BidegreeForm n n q) :
    bidegreeVolumeNormSq (hermMat ω₁ z) u ≤ bidegreeVolumeNormSq (hermMat ω₂ z) u :=
  bidegreeVolumeNormSq_top_le (hermMat_posDef hω₁ z) (hermMat_posDef hω₂ z)
    ((hermMat_sub_posSemidef_iff hω₁.invariant hω₂.invariant z).mpr hle) u

/-- Pointwise $(p, 0)$-form volume-norm monotonicity for Kähler forms $\omega_1 \ge \omega_2$. -/
theorem bidegreeVolumeNormSq_hermMat_zero_ge {p : ℕ}
    (hω₁ : ω₁.IsKahler (Fin n → ℂ)) (hω₂ : ω₂.IsKahler (Fin n → ℂ)) (z : U)
    (hle : ∀ v : Fin n → ℂ, ω₂.eval₂ z v (Complex.I • v) ≤ ω₁.eval₂ z v (Complex.I • v))
    (u : BidegreeForm n p 0) :
    bidegreeVolumeNormSq (hermMat ω₂ z) u ≤ bidegreeVolumeNormSq (hermMat ω₁ z) u :=
  bidegreeVolumeNormSq_zero_ge (hermMat_posDef hω₁ z) (hermMat_posDef hω₂ z)
    ((hermMat_sub_posSemidef_iff hω₁.invariant hω₂.invariant z).mpr hle) u
end KahlerManifoldBridge

/-- Strict-inequality and invariance witnesses on $\mathbb{C}^2$
($G_1 = \mathrm{diag}(2, 3), G_2 = I_2$). -/
theorem bidegreeVolumeNormSq_diag_witness :
    let G₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (![(2 : ℂ), (3 : ℂ)])
    let G₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let u₂₀ : BidegreeForm 2 2 0 := bidegreeBasis 2 2 0 ⟨(univ, ∅), by decide, rfl⟩
    let u₂₁ : BidegreeForm 2 2 1 := bidegreeBasis 2 2 1 ⟨(univ, {0}), by decide, by decide⟩
    let u₁₀ : BidegreeForm 2 1 0 := bidegreeBasis 2 1 0 ⟨({0}, ∅), by decide, rfl⟩
    G₁.PosDef ∧ G₂.PosDef ∧ (G₁ - G₂).PosSemidef ∧
      bidegreeVolumeNormSq G₁ u₂₀ = bidegreeVolumeNormSq G₂ u₂₀ ∧
      bidegreeVolumeNormSq G₁ u₂₁ < bidegreeVolumeNormSq G₂ u₂₁ ∧
      bidegreeVolumeNormSq G₂ u₁₀ < bidegreeVolumeNormSq G₁ u₁₀ := by
  intro G₁ G₂ u₂₀ u₂₁ u₁₀
  have hG₁ : G₁.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> exact RCLike.pos_iff.mpr ⟨by norm_num, by simp⟩
  have hGe : (G₁ - G₂).PosSemidef := by
    rw [show G₁ - G₂ = Matrix.diagonal (![(1 : ℂ), (2 : ℂ)]) by
        ext i j; fin_cases i <;> fin_cases j <;> simp [G₁, G₂] <;> norm_num,
      Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> exact RCLike.nonneg_iff.mpr ⟨by norm_num, by simp⟩
  have hG₁_inv : G₁⁻¹ = Matrix.diagonal (![((2 : ℂ))⁻¹, ((3 : ℂ))⁻¹]) :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [G₁])
  have hG₁_det : G₁.det.re = 6 := by
    simp only [G₁, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hv {p q : ℕ} (IJ : BidegreeIdx 2 p q) : bidegreeMetricNormSq G₁ (bidegreeBasis 2 p q IJ) =
      ((∏ i ∈ IJ.1.1, (![((2 : ℂ))⁻¹, ((3 : ℂ))⁻¹] i)) *
        (∏ j ∈ IJ.1.2, star (![((2 : ℂ))⁻¹, ((3 : ℂ))⁻¹] j))).re := by
    rw [bidegreeMetricNormSq_def, hG₁_inv, bidegreeBasis_inner, bidegreePullback_diagonal,
      bidegreeBasis_apply_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one]
  refine ⟨hG₁, Matrix.PosDef.one, hGe,
    bidegreeVolumeNormSq_top_zero_eq hG₁ Matrix.PosDef.one hGe u₂₀,
    by rw [bidegreeVolumeNormSq_def G₁, hG₁_det, hv]; simp [G₂, u₂₁, Fin.prod_univ_two]; norm_num,
    by rw [bidegreeVolumeNormSq_def G₁, hG₁_det, hv]; simp [G₂, u₁₀]; norm_num⟩

end MetricComparison
end TauCeti
end
