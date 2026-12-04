/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Quiver.RadicalLayering

/-!
# Block Upper Triangular Criteria, Fiber Dimensions, and Complementarity

Building on `PaperLib.RepresentationTheory.Quiver.RadicalLayering`, this module establishes
structural criteria for radical and socle layerings on finite-dimensional quiver representation
spaces `TauCeti.dimensionRepSpace k Q d` over a field `k`:

1. **Block strictly upper triangular characterization**: a block strictly upper triangular
   representation `x : dimensionRepSpace k Q d` has radical layering `dv` if and only if its
   `(j + 1, j)`-th superdiagonal blocks jointly surject at every vertex and step.
2. **Relation-bundle fiber dimension formula**: the kernel dimension of a homogeneous relation
   bundle morphism `relFiberMap` decomposes across vertices `a : Q` as
   `∑ a, ((∑ b, |a ⟶ b| * d' b) - finrank (range (vertexRelMap ... a))) * d₀ a`.
3. **Radical–socle complementarity and minimality**: when `radPowSubmodule x m a = ⊥` for all
   vertices `a`, reversing `radLayerDim x m` is bounded above by `socLayerDim x m` in `LayerVec`,
   dually for `socLayerDim`, and equality yields minimality in `LayerVec m Q × LayerVec m Q`.
4. **Concrete Jordan-block witness**: the `2 × 2` nilpotent Jordan block on `TauCeti.Quiver.OneLoop`
   over `ℚ` attains `(1, 1)` for both radical and socle layerings.

All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `QuiverLayering.blockTailDim`, `QuiverLayering.blockTailSubmodule`: tail block sizes and flag
  subspaces indexed by a layer decomposition `dv`.
* `QuiverLayering.blockSliceIncl`, `QuiverLayering.blockSliceProj`: linear inclusion and projection
  between vertex spaces and individual block summands.
* `QuiverLayering.IsBlockUpperTriangular`, `QuiverLayering.superdiagBlock`: block strictly upper
  triangular representations and `(j + 1, j)`-th superdiagonal transition blocks.
* `QuiverLayering.relFiberMap`, `QuiverLayering.vertexRelMap`: homogeneous relation-bundle fiber
  morphism and its single-column vertex specialization.
* `QuiverLayering.oneLoopJordan2Point`: concrete `2 × 2` nilpotent Jordan block representation on
  `TauCeti.Quiver.OneLoop` over `ℚ`.

## Main results

* `QuiverLayering.blockTailDim_def`, `QuiverLayering.mem_blockTailSubmodule_iff`,
  `QuiverLayering.blockTailDim_zero`, `QuiverLayering.blockTailDim_of_ge`,
  `QuiverLayering.blockTailDim_eq_add_succ`, `QuiverLayering.blockTailDim_le_d`,
  `QuiverLayering.blockTailSubmodule_zero`, `QuiverLayering.blockTailSubmodule_of_ge`,
  `QuiverLayering.finrank_blockTailSubmodule`: basic arithmetic, boundary values, and dimensions of
  block tail filtrations.
* `QuiverLayering.blockSliceIncl_apply`, `QuiverLayering.blockSliceProj_apply`,
  `QuiverLayering.blockSliceProj_comp_incl`, `QuiverLayering.blockSliceIncl_mem_blockTail`,
  `QuiverLayering.sub_blockSliceIncl_proj_mem_succ`,
  `QuiverLayering.blockSliceProj_eq_zero_of_mem_succ`: block-slice projections and inclusions.
* `QuiverLayering.isBlockUpperTriangular_def`, `QuiverLayering.superdiagBlock_apply`,
  `QuiverLayering.radPowSubmodule_le_blockTailSubmodule`,
  `QuiverLayering.radLayerDim_eq_iff_superdiagBlock_surjective`: block strictly upper triangular
  characterization of radical layerings.
* `QuiverLayering.relFiberMap_apply`, `QuiverLayering.vertexRelMap_apply`,
  `QuiverLayering.finrank_ker_relFiberMap`: vertexwise kernel dimension formula for homogeneous
  relation bundles.
* `QuiverLayering.radPowSubmodule_le_socPowSubmodule_of_eq_bot`,
  `QuiverLayering.rev_radLayerDim_le_socLayerDim`,
  `QuiverLayering.forall_radPowSubmodule_eq_bot_iff_socPowSubmodule_eq_top`,
  `QuiverLayering.rev_socLayerDim_le_radLayerDim`,
  `QuiverLayering.minimal_radSocPair_of_rev_radLayerDim_eq_socLayerDim`: radical–socle
  complementarity and minimality criteria.
* `QuiverLayering.oneLoopJordan2Point_mem_boundRepVariety`,
  `QuiverLayering.radLayerDim_oneLoopJordan2Point`,
  `QuiverLayering.socLayerDim_oneLoopJordan2Point`: verification that the `2 × 2` nilpotent Jordan
  block attains `(1, 1)` in `LayerVec 2 OneLoop`.

## Implementation notes

tex` for the companion
mathematical exposition with 1-to-1 `\lean{...}` declaration anchors.

## References

* K. Bongartz and B. Huisgen-Zimmermann, *Varieties of uniserial representations IV. Kinship to
  geometric quotients*, Trans. Amer. Math. Soc. **353** (2001), no. 5, 2091–2113,
  doi:10.1090/s0002-9947-01-02712-x.
* I. Assem, D. Simson, and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1: Techniques of Representation Theory*, London Math. Soc. Student Texts 65,
  Cambridge University Press, 2006, doi:10.1017/cbo9780511614309, ISBN 978-0-521-58423-4.
* H. Derksen and J. Weyman, *An Introduction to Quiver Representations*, Graduate Studies in
  Mathematics 184, American Mathematical Society, 2017, doi:10.1090/gsm/184,
  ISBN 978-1-4704-2556-2.

## Tags

quiver representation, radical layering, socle layering, block upper triangular, representation
variety, fiber dimension
-/

public section

namespace QuiverLayering

open scoped BigOperators
open TauCeti (dimensionRepSpace RepSpace arrowIdeal mem_arrowIdeal_pow
  pathSpan_eq_span_image_basis)
open TauCeti.PathAlgebra
open TauCeti.RepSpace (evalPath_cons)

universe u v w

private theorem fin_eq_sum_single {k : Type*} [Semiring k] {n : ℕ} (u : Fin n → k) :
    u = ∑ c : Fin n, u c • Pi.single c (1 : k) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

private theorem sum_filter_le_zero {m : ℕ} (f : Fin m → ℕ) (h0 : 0 < m) :
    (∑ i ∈ Finset.univ.filter (· ≤ (⟨0, h0⟩ : Fin m)), f i) = f ⟨0, h0⟩ := by
  have hset : Finset.univ.filter (· ≤ (⟨0, h0⟩ : Fin m)) = {⟨0, h0⟩} := by
    ext i; simp [Fin.le_def, Fin.ext_iff]
  rw [hset, Finset.sum_singleton]

private theorem sum_filter_le_succ {m : ℕ} (f : Fin m → ℕ) (n : ℕ) (hn : n + 1 < m) :
    (∑ i ∈ Finset.univ.filter (· ≤ (⟨n + 1, hn⟩ : Fin m)), f i) =
      (∑ i ∈ Finset.univ.filter (· ≤ (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin m)), f i) +
        f ⟨n + 1, hn⟩ := by
  have hdisj : (⟨n + 1, hn⟩ : Fin m) ∉
      Finset.univ.filter (· ≤ (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin m)) := by simp [Fin.le_def]
  have hset : Finset.univ.filter (· ≤ (⟨n + 1, hn⟩ : Fin m)) =
      insert ⟨n + 1, hn⟩ (Finset.univ.filter (· ≤ (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin m))) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.ext_iff]; omega
  rw [hset, Finset.sum_insert hdisj, add_comm]

/-! ### Block strictly upper triangular characterization -/

section BlockUpperTriangular

section BlockSubmodules

variable {k : Type u} {Q : Type v} [Field k] {d : Q → ℕ} {m : ℕ}

/-- Tail block size $D_i(a) = \sum_{j \ge i} \mathrm{dv}_j(a)$ of a layer dimension tuple `dv`. -/
@[expose] def blockTailDim (dv : Fin m → Q → ℕ) (i : ℕ) (a : Q) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j.1), dv j a

/-- Defining formula for `blockTailDim`. -/
theorem blockTailDim_def (dv : Fin m → Q → ℕ) (i : ℕ) (a : Q) :
    blockTailDim dv i a = ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j.1), dv j a := rfl

/-- The `i`-th block filtration subspace `blockTailSubmodule dv hd i a ⊆ (Fin (d a) → k)`,
spanned by coordinates `t < blockTailDim dv i a` (so `i = 0` is `⊤` and `i ≥ m` is `⊥`). -/
@[expose] def blockTailSubmodule (dv : Fin m → Q → ℕ) (_hd : ∀ a, ∑ i, dv i a = d a)
    (i : ℕ) (a : Q) : Submodule k (Fin (d a) → k) where
  carrier := {v | ∀ t : Fin (d a), blockTailDim dv i a ≤ t.1 → v t = 0}
  add_mem' ha hb t ht := by simp [ha t ht, hb t ht]
  zero_mem' _ _ := rfl
  smul_mem' c _ hv t ht := by simp [hv t ht]

/-- Membership characterization for `blockTailSubmodule`: `v` vanishes on coordinates
`t ≥ blockTailDim dv i a`. -/
@[simp, grind =]
theorem mem_blockTailSubmodule_iff {dv : Fin m → Q → ℕ} {hd : ∀ a, ∑ i, dv i a = d a}
    {i : ℕ} {a : Q} {v : Fin (d a) → k} :
    v ∈ blockTailSubmodule (k := k) dv hd i a ↔
      ∀ t : Fin (d a), blockTailDim dv i a ≤ t.1 → v t = 0 := Iff.rfl

/-- At step `0`, `blockTailDim dv 0 a` equals `d a`. -/
theorem blockTailDim_zero (dv : Fin m → Q → ℕ) (hd : ∀ a, ∑ i, dv i a = d a) (a : Q) :
    blockTailDim dv 0 a = d a := by simp [blockTailDim, hd a]

/-- For `m ≤ i`, `blockTailDim dv i a` equals `0`. -/
theorem blockTailDim_of_ge (dv : Fin m → Q → ℕ) {i : ℕ} (hi : m ≤ i) (a : Q) :
    blockTailDim dv i a = 0 := by
  have hempty : Finset.univ.filter (fun j : Fin m ↦ i ≤ j.1) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  simp [blockTailDim, hempty]

/-- Step-splitting formula `blockTailDim dv i a = dv ⟨i, hi⟩ a + blockTailDim dv (i + 1) a`. -/
theorem blockTailDim_eq_add_succ (dv : Fin m → Q → ℕ) {i : ℕ} (hi : i < m) (a : Q) :
    blockTailDim dv i a = dv ⟨i, hi⟩ a + blockTailDim dv (i + 1) a := by
  have hmem : (⟨i, hi⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m ↦ i + 1 ≤ j.1) := by simp
  have hset : Finset.univ.filter (fun j : Fin m ↦ i ≤ j.1) =
      insert ⟨i, hi⟩ (Finset.univ.filter (fun j : Fin m ↦ i + 1 ≤ j.1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [blockTailDim, hset, Finset.sum_insert hmem]; rfl

/-- Ambient upper bound `blockTailDim dv i a ≤ d a`. -/
theorem blockTailDim_le_d (dv : Fin m → Q → ℕ) (hd : ∀ a, ∑ i, dv i a = d a)
    (i : ℕ) (a : Q) : blockTailDim dv i a ≤ d a := by
  rw [← hd a]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- At step `0`, `blockTailSubmodule dv hd 0 a` equals `⊤`. -/
@[simp]
theorem blockTailSubmodule_zero (dv : Fin m → Q → ℕ) (hd : ∀ a, ∑ i, dv i a = d a) (a : Q) :
    blockTailSubmodule (k := k) dv hd 0 a = ⊤ := by
  ext v; simp only [mem_blockTailSubmodule_iff, blockTailDim_zero dv hd a, Submodule.mem_top,
    iff_true]; intro t ht; omega

/-- For `m ≤ i`, `blockTailSubmodule dv hd i a` equals `⊥`. -/
theorem blockTailSubmodule_of_ge (dv : Fin m → Q → ℕ) (hd : ∀ a, ∑ i, dv i a = d a)
    {i : ℕ} (hi : m ≤ i) (a : Q) :
    blockTailSubmodule (k := k) dv hd i a = ⊥ := by
  ext v; simp only [mem_blockTailSubmodule_iff, blockTailDim_of_ge dv hi a, Nat.zero_le,
    forall_const, Submodule.mem_bot]
  exact ⟨fun h ↦ funext h, fun h t ↦ by rw [h]; rfl⟩

/-- Dimension formula `Module.finrank k (blockTailSubmodule dv hd i a) = blockTailDim dv i a`. -/
theorem finrank_blockTailSubmodule (dv : Fin m → Q → ℕ) (hd : ∀ a, ∑ i, dv i a = d a)
    (i : ℕ) (a : Q) :
    Module.finrank k (blockTailSubmodule (k := k) dv hd i a) = blockTailDim dv i a := by
  have hle : blockTailDim dv i a ≤ d a := blockTailDim_le_d dv hd i a
  let e : (Fin (blockTailDim dv i a) → k) ≃ₗ[k] blockTailSubmodule (k := k) dv hd i a :=
    { toFun := fun w ↦ ⟨fun t ↦ if ht : t.1 < blockTailDim dv i a then w ⟨t.1, ht⟩ else 0,
        (mem_blockTailSubmodule_iff (k := k)).2 fun t ht ↦ dite_eq_right (by omega)⟩
      invFun := fun v t ↦ v.1 ⟨t.1, lt_of_lt_of_le t.2 hle⟩
      left_inv := fun w ↦ by ext ⟨t, ht⟩; simp [ht]
      right_inv := fun v ↦ by
        apply Subtype.ext; ext ⟨t, ht⟩
        change (if h : t < blockTailDim dv i a then v.1 ⟨t, lt_of_lt_of_le h hle⟩ else 0) =
          v.1 ⟨t, ht⟩
        by_cases h : t < blockTailDim dv i a
        · rw [dite_eq_left h]
        · rw [dite_eq_right h]; exact (v.2 ⟨t, ht⟩ (not_lt.1 h)).symm
      map_add' := fun u w ↦ by
        apply Subtype.ext; ext ⟨t, ht⟩; by_cases h : t < blockTailDim dv i a <;> simp [h]
      map_smul' := fun c w ↦ by
        apply Subtype.ext; ext ⟨t, ht⟩; by_cases h : t < blockTailDim dv i a <;> simp [h] }
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Linear inclusion of the `j`-th block summand into the vertex space `Fin (d a) → k`. -/
@[expose] def blockSliceIncl (dv : Fin m → Q → ℕ) (_hd : ∀ a, ∑ i, dv i a = d a)
    (j : Fin m) (a : Q) : (Fin (dv j a) → k) →ₗ[k] (Fin (d a) → k) where
  toFun w t := if ht : blockTailDim dv (j.1 + 1) a ≤ t.1 ∧ t.1 < blockTailDim dv j.1 a then
      w ⟨t.1 - blockTailDim dv (j.1 + 1) a, by
        have hsplit := blockTailDim_eq_add_succ dv j.2 a
        rw [show (⟨j.1, j.2⟩ : Fin m) = j from Fin.eta j j.2] at hsplit; omega⟩
    else 0
  map_add' u w := by
    ext t; by_cases ht : blockTailDim dv (j.1 + 1) a ≤ t.1 ∧ t.1 < blockTailDim dv j.1 a <;>
      simp [ht]
  map_smul' c w := by
    ext t; by_cases ht : blockTailDim dv (j.1 + 1) a ≤ t.1 ∧ t.1 < blockTailDim dv j.1 a <;>
      simp [ht]

/-- Evaluation formula for `blockSliceIncl`. -/
theorem blockSliceIncl_apply (dv : Fin m → Q → ℕ) (hd : ∀ a, ∑ i, dv i a = d a)
    (j : Fin m) (a : Q) (w : Fin (dv j a) → k) (t : Fin (d a)) :
    blockSliceIncl (k := k) dv hd j a w t =
      if ht : blockTailDim dv (j.1 + 1) a ≤ t.1 ∧ t.1 < blockTailDim dv j.1 a then
        w ⟨t.1 - blockTailDim dv (j.1 + 1) a, by
          have hsplit := blockTailDim_eq_add_succ dv j.2 a
          rw [show (⟨j.1, j.2⟩ : Fin m) = j from Fin.eta j j.2] at hsplit; omega⟩
      else 0 := rfl

/-- Linear projection from the vertex space `Fin (d a) → k` onto its `j`-th block summand. -/
@[expose] def blockSliceProj (dv : Fin m → Q → ℕ) (hd : ∀ a, ∑ i, dv i a = d a)
    (j : Fin m) (a : Q) : (Fin (d a) → k) →ₗ[k] (Fin (dv j a) → k) where
  toFun v r := v ⟨blockTailDim dv (j.1 + 1) a + r.1, by
    have hsplit := blockTailDim_eq_add_succ dv j.2 a
    rw [show (⟨j.1, j.2⟩ : Fin m) = j from Fin.eta j j.2] at hsplit
    have hle := blockTailDim_le_d dv hd j.1 a; omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation formula for `blockSliceProj`. -/
theorem blockSliceProj_apply (dv : Fin m → Q → ℕ) (hd : ∀ a, ∑ i, dv i a = d a)
    (j : Fin m) (a : Q) (v : Fin (d a) → k) (r : Fin (dv j a)) :
    blockSliceProj (k := k) dv hd j a v r =
      v ⟨blockTailDim dv (j.1 + 1) a + r.1, by
        have hsplit := blockTailDim_eq_add_succ dv j.2 a
        rw [show (⟨j.1, j.2⟩ : Fin m) = j from Fin.eta j j.2] at hsplit
        have hle := blockTailDim_le_d dv hd j.1 a; omega⟩ := rfl

/-- Left inverse relation between `blockSliceProj` and `blockSliceIncl`. -/
theorem blockSliceProj_comp_incl (dv : Fin m → Q → ℕ) (hd : ∀ a, ∑ i, dv i a = d a)
    (j : Fin m) (a : Q) (w : Fin (dv j a) → k) :
    blockSliceProj (k := k) dv hd j a (blockSliceIncl (k := k) dv hd j a w) = w := by
  ext ⟨r, hr⟩
  have hsplit := blockTailDim_eq_add_succ dv j.2 a
  rw [show (⟨j.1, j.2⟩ : Fin m) = j from Fin.eta j j.2] at hsplit
  change (if ht : blockTailDim dv (j.1 + 1) a ≤ blockTailDim dv (j.1 + 1) a + r ∧
      blockTailDim dv (j.1 + 1) a + r < blockTailDim dv j.1 a then w _ else 0) = w ⟨r, hr⟩
  rw [dite_eq_left (by omega)]; congr 1; ext; dsimp; omega

/-- Every vector in the image of `blockSliceIncl` belongs to `blockTailSubmodule dv hd j.1 a`. -/
theorem blockSliceIncl_mem_blockTail (dv : Fin m → Q → ℕ) (hd : ∀ a, ∑ i, dv i a = d a)
    (j : Fin m) (a : Q) (w : Fin (dv j a) → k) :
    blockSliceIncl (k := k) dv hd j a w ∈ blockTailSubmodule (k := k) dv hd j.1 a := by
  intro t ht
  change (if _ : blockTailDim dv (j.1 + 1) a ≤ t.1 ∧ t.1 < blockTailDim dv j.1 a then
    w _ else 0) = 0
  rw [dite_eq_right (by omega)]

/-- Subtracting the `j`-th slice projection-inclusion of `v ∈ blockTailSubmodule dv hd j.1 a`
lands in `blockTailSubmodule dv hd (j.1 + 1) a`. -/
theorem sub_blockSliceIncl_proj_mem_succ (dv : Fin m → Q → ℕ)
    (hd : ∀ a, ∑ i, dv i a = d a) (j : Fin m) (a : Q) {v : Fin (d a) → k}
    (hv : v ∈ blockTailSubmodule (k := k) dv hd j.1 a) :
    v - blockSliceIncl (k := k) dv hd j a (blockSliceProj (k := k) dv hd j a v) ∈
      blockTailSubmodule (k := k) dv hd (j.1 + 1) a := by
  intro t ht
  have hsplit := blockTailDim_eq_add_succ dv j.2 a
  rw [show (⟨j.1, j.2⟩ : Fin m) = j from Fin.eta j j.2] at hsplit
  have _hle := blockTailDim_le_d dv hd j.1 a
  change v t - (if h : blockTailDim dv (j.1 + 1) a ≤ t.1 ∧ t.1 < blockTailDim dv j.1 a then
      v ⟨blockTailDim dv (j.1 + 1) a + (t.1 - blockTailDim dv (j.1 + 1) a), _⟩ else 0) = 0
  by_cases hlt : t.1 < blockTailDim dv j.1 a
  · rw [dite_eq_left ⟨ht, hlt⟩]
    have heq : (⟨blockTailDim dv (j.1 + 1) a + (t.1 - blockTailDim dv (j.1 + 1) a),
        by omega⟩ : Fin (d a)) = t := by ext; dsimp; omega
    rw [heq, sub_self]
  · rw [dite_eq_right (by omega), hv t (by omega), sub_zero]

/-- `blockSliceProj dv hd j a` vanishes on `blockTailSubmodule dv hd (j.1 + 1) a`. -/
theorem blockSliceProj_eq_zero_of_mem_succ (dv : Fin m → Q → ℕ)
    (hd : ∀ a, ∑ i, dv i a = d a) (j : Fin m) (a : Q) {v : Fin (d a) → k}
    (hv : v ∈ blockTailSubmodule (k := k) dv hd (j.1 + 1) a) :
    blockSliceProj (k := k) dv hd j a v = 0 := by ext ⟨r, hr⟩; exact hv _ (Nat.le_add_right _ _)

end BlockSubmodules

section BlockUpperTriangularCriterion

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q] {d : Q → ℕ} {m : ℕ}

/-- A representation `x : dimensionRepSpace k Q d` is *block strictly upper triangular* with
respect to the layer decomposition `dv` if every arrow maps `blockTailSubmodule dv hd i a` into
`blockTailSubmodule dv hd (i + 1) b` for every `i : Fin m`. -/
def IsBlockUpperTriangular (dv : Fin m → Q → ℕ) (hd : ∀ a, ∑ i, dv i a = d a)
    (x : dimensionRepSpace k Q d) : Prop :=
  ∀ (a b : Q) (f : a ⟶ b) (i : Fin m),
    (blockTailSubmodule (k := k) dv hd i.1 a).map (x a b f) ≤
      blockTailSubmodule (k := k) dv hd (i.1 + 1) b

/-- Equivalence characterization for `IsBlockUpperTriangular`. -/
theorem isBlockUpperTriangular_def (dv : Fin m → Q → ℕ) (hd : ∀ a, ∑ i, dv i a = d a)
    (x : dimensionRepSpace k Q d) :
    IsBlockUpperTriangular dv hd x ↔
      ∀ (a b : Q) (f : a ⟶ b) (i : Fin m),
        (blockTailSubmodule (k := k) dv hd i.1 a).map (x a b f) ≤
          blockTailSubmodule (k := k) dv hd (i.1 + 1) b := Iff.rfl

/-- The `(j + 1, j)`-th superdiagonal block linear map of `x a b f`, mapping the `j`-th slice
`Fin (dv ⟨j, _⟩ a) → k` to the `(j + 1)`-th slice `Fin (dv ⟨j + 1, hj⟩ b) → k`. -/
@[expose] def superdiagBlock (x : dimensionRepSpace k Q d) (dv : Fin m → Q → ℕ)
    (hd : ∀ a, ∑ i, dv i a = d a) {a b : Q} (f : a ⟶ b) (j : ℕ) (hj : j + 1 < m) :
    (Fin (dv ⟨j, Nat.lt_of_succ_lt hj⟩ a) → k) →ₗ[k] (Fin (dv ⟨j + 1, hj⟩ b) → k) :=
  (blockSliceProj dv hd ⟨j + 1, hj⟩ b).comp
    ((x a b f).comp (blockSliceIncl dv hd ⟨j, Nat.lt_of_succ_lt hj⟩ a))

/-- Evaluation formula for `superdiagBlock`. -/
@[simp, grind =]
theorem superdiagBlock_apply (x : dimensionRepSpace k Q d) (dv : Fin m → Q → ℕ)
    (hd : ∀ a, ∑ i, dv i a = d a) {a b : Q} (f : a ⟶ b) (j : ℕ) (hj : j + 1 < m)
    (w : Fin (dv ⟨j, Nat.lt_of_succ_lt hj⟩ a) → k) :
    superdiagBlock x dv hd f j hj w =
      blockSliceProj dv hd ⟨j + 1, hj⟩ b
        (x a b f (blockSliceIncl dv hd ⟨j, Nat.lt_of_succ_lt hj⟩ a w)) := rfl

/-- For a block strictly upper triangular representation `x`, `radPowSubmodule x i a` is always
contained in `blockTailSubmodule dv hd i a`. -/
theorem radPowSubmodule_le_blockTailSubmodule {dv : Fin m → Q → ℕ}
    {hd : ∀ a, ∑ i, dv i a = d a} {x : dimensionRepSpace k Q d}
    (hx : IsBlockUpperTriangular dv hd x) (i : ℕ) (a : Q) :
    radPowSubmodule x i a ≤ blockTailSubmodule (k := k) dv hd i a := by
  induction i generalizing a with
  | zero => simp
  | succ i ih =>
    rw [radPowSubmodule_succ]
    refine iSup_le fun b ↦ iSup_le fun f ↦ ?_
    by_cases hi : i < m
    · exact (Submodule.map_mono (ih b)).trans
        ((isBlockUpperTriangular_def dv hd x).1 hx b a f ⟨i, hi⟩)
    · have hbot : blockTailSubmodule (k := k) dv hd i b = ⊥ :=
        blockTailSubmodule_of_ge dv hd (by omega) b
      have hrb : radPowSubmodule x i b = ⊥ := eq_bot_iff.2 (hbot ▸ ih b)
      simp [hrb]

omit [_root_.Quiver.{w} Q] in
private theorem mem_iSup_iSup_map_exists
    {α : Q → Type*} {W : Type*} [AddCommGroup W] [Module k W]
    {F : ∀ b : Q, α b → Submodule k W} {P : W → Prop}
    (hadd : ∀ w₁ w₂, P w₁ → P w₂ → P (w₁ + w₂)) (hzero : P 0)
    (hmem : ∀ b f w, w ∈ F b f → P w) {u : W} (hu : u ∈ ⨆ (b : Q) (f : α b), F b f) :
    P u := by
  induction hu using Submodule.iSup_induction' with
  | mem b w hw =>
    induction hw using Submodule.iSup_induction' with
    | mem f w hw => exact hmem b f w hw
    | zero => exact hzero
    | add _ _ _ _ h₁ h₂ => exact hadd _ _ h₁ h₂
  | zero => exact hzero
  | add _ _ _ _ h₁ h₂ => exact hadd _ _ h₁ h₂

private theorem proj_x_add_tail_eq
    {d : Q → ℕ} {m : ℕ} {dv : Fin m → Q → ℕ} {hd : ∀ a, ∑ i, dv i a = d a}
    {x : dimensionRepSpace k Q d} (hx : IsBlockUpperTriangular dv hd x)
    {b a : Q} (f : b ⟶ a) {j : ℕ} (hj : j + 1 < m)
    {t : Fin (d b) → k} (ht : t ∈ blockTailSubmodule (k := k) dv hd (j + 1) b) :
    blockSliceProj (k := k) dv hd ⟨j + 1, hj⟩ a (x b a f t) = 0 :=
  blockSliceProj_eq_zero_of_mem_succ dv hd ⟨j + 1, hj⟩ a
    ((isBlockUpperTriangular_def dv hd x).1 hx b a f ⟨j + 1, hj⟩ ⟨t, ht, rfl⟩)

private theorem radPowSubmodule_eq_blockTail_of_superdiag {dv : Fin m → Q → ℕ}
    {hd : ∀ a, ∑ i, dv i a = d a} {x : dimensionRepSpace k Q d}
    (hx : IsBlockUpperTriangular dv hd x)
    (hsurj : ∀ (a : Q) (j : ℕ) (hj : j + 1 < m),
      dv ⟨j + 1, hj⟩ a = Module.finrank k
        (⨆ (b : Q) (f : b ⟶ a),
          LinearMap.range (superdiagBlock x dv hd f j hj) :
            Submodule k (Fin (dv ⟨j + 1, hj⟩ a) → k))) :
    ∀ (i : ℕ) (a : Q), radPowSubmodule x i a = blockTailSubmodule (k := k) dv hd i a := by
  -- Step 1: Joint surjectivity of superdiagonal blocks yields `S = ⊤` at every vertex and step.
  have htop_range (a : Q) (j : ℕ) (hj : j + 1 < m) :
      (⨆ (b : Q) (f : b ⟶ a), LinearMap.range (superdiagBlock x dv hd f j hj) :
        Submodule k (Fin (dv ⟨j + 1, hj⟩ a) → k)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [← hsurj a j hj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  -- Step 2: Forward induction proves `W_j(a) ≤ (rad^j x)(a) ⊔ W_{j+1}(a)` for all `j < m`.
  have hstep : ∀ (j : ℕ) (_hj : j < m) (a : Q), blockTailSubmodule (k := k) dv hd j a ≤
      radPowSubmodule x j a ⊔ blockTailSubmodule (k := k) dv hd (j + 1) a := by
    intro j; induction j with
    | zero => intro _ a; simp
    | succ j ih =>
      intro hj a v hv
      let S : Submodule k (Fin (dv ⟨j + 1, hj⟩ a) → k) :=
        ⨆ b : Q, ⨆ f : b ⟶ a, LinearMap.range (superdiagBlock x dv hd f j hj)
      have hproj_mem : blockSliceProj (k := k) dv hd ⟨j + 1, hj⟩ a v ∈ S := by
        rw [show S = ⊤ from htop_range a j hj]; trivial
      have hex : ∃ u ∈ radPowSubmodule x (j + 1) a,
          blockSliceProj (k := k) dv hd ⟨j + 1, hj⟩ a u =
            blockSliceProj (k := k) dv hd ⟨j + 1, hj⟩ a v := by
        refine mem_iSup_iSup_map_exists
          (F := fun b f ↦ LinearMap.range (superdiagBlock x dv hd f j hj))
          (P := fun w ↦ ∃ u ∈ radPowSubmodule x (j + 1) a,
            blockSliceProj (k := k) dv hd ⟨j + 1, hj⟩ a u = w)
          (fun _ _ ⟨u₁, hu₁, e₁⟩ ⟨u₂, hu₂, e₂⟩ ↦
            ⟨u₁ + u₂, Submodule.add_mem _ hu₁ hu₂, by rw [map_add, e₁, e₂]⟩)
          ⟨0, Submodule.zero_mem _, map_zero _⟩ (fun b f _ hw ↦ ?_) hproj_mem
        rcases hw with ⟨y, rfl⟩
        obtain ⟨r, hr_rad, t, ht_tail, hrt⟩ := Submodule.mem_sup.1 (ih (Nat.lt_of_succ_lt hj) b
          (blockSliceIncl_mem_blockTail dv hd ⟨j, Nat.lt_of_succ_lt hj⟩ b y))
        refine ⟨x b a f r, ?_, ?_⟩
        · rw [radPowSubmodule_succ]
          exact Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem f ⟨r, hr_rad, rfl⟩)
        · have hpt := proj_x_add_tail_eq hx f hj ht_tail
          rw [superdiagBlock_apply, ← hrt, map_add, map_add, hpt, add_zero]
      obtain ⟨u, hu_rad, hu_proj⟩ := hex
      have hdiff_tail : v - u ∈ blockTailSubmodule (k := k) dv hd (j + 2) a := by
        have hv_sub := sub_blockSliceIncl_proj_mem_succ dv hd ⟨j + 1, hj⟩ a hv
        have hu_sub := sub_blockSliceIncl_proj_mem_succ dv hd ⟨j + 1, hj⟩ a
          (radPowSubmodule_le_blockTailSubmodule hx (j + 1) a hu_rad)
        have heq : v - u = (v - blockSliceIncl (k := k) dv hd ⟨j + 1, hj⟩ a
            (blockSliceProj (k := k) dv hd ⟨j + 1, hj⟩ a v)) -
            (u - blockSliceIncl (k := k) dv hd ⟨j + 1, hj⟩ a
              (blockSliceProj (k := k) dv hd ⟨j + 1, hj⟩ a u)) := by rw [hu_proj]; abel
        rw [heq]; exact Submodule.sub_mem _ hv_sub hu_sub
      exact Submodule.mem_sup.2 ⟨u, hu_rad, v - u, hdiff_tail, add_sub_cancel u v⟩
  -- Step 3: Downward induction from `m` removes the trailing `W_{i+1}(a)` summand.
  have hge' : ∀ (r i : ℕ), i + r = m → ∀ a : Q,
      blockTailSubmodule (k := k) dv hd i a ≤ radPowSubmodule x i a := by
    intro r; induction r with
    | zero => intro i hi a; rw [blockTailSubmodule_of_ge dv hd (by omega) a]; exact bot_le
    | succ r ih =>
      intro i hi a
      calc blockTailSubmodule (k := k) dv hd i a
          ≤ radPowSubmodule x i a ⊔ blockTailSubmodule (k := k) dv hd (i + 1) a :=
            hstep i (by omega) a
        _ ≤ radPowSubmodule x i a ⊔ radPowSubmodule x (i + 1) a :=
            sup_le_sup_left (ih (i + 1) (by omega) a) _
        _ = radPowSubmodule x i a := sup_eq_left.2 (radPowSubmodule_succ_le x i a)
  intro i a; apply le_antisymm (radPowSubmodule_le_blockTailSubmodule hx i a)
  by_cases hi : i ≤ m
  · exact hge' (m - i) i (by omega) a
  · rw [blockTailSubmodule_of_ge dv hd (by omega) a]; exact bot_le

/-- **Block strictly upper triangular characterization**: for a block strictly upper
triangular representation `x : dimensionRepSpace k Q d` with layer sizes `dv` summing to `d`, the
radical layering satisfies `radLayerDim x m = dv` if and only if for every vertex `a` and every
`j` with `j + 1 < m`, the superdiagonal blocks `superdiagBlock x dv hd f j hj` over all incoming
arrows `f : b ⟶ a` jointly surject onto `Fin (dv ⟨j + 1, hj⟩ a) → k`. -/
theorem radLayerDim_eq_iff_superdiagBlock_surjective {dv : Fin m → Q → ℕ}
    {hd : ∀ a, ∑ i, dv i a = d a} {x : dimensionRepSpace k Q d}
    (hx : IsBlockUpperTriangular dv hd x) :
    radLayerDim x m = dv ↔
      ∀ (a : Q) (j : ℕ) (hj : j + 1 < m),
        dv ⟨j + 1, hj⟩ a = Module.finrank k
          (⨆ (b : Q) (f : b ⟶ a),
            LinearMap.range (superdiagBlock x dv hd f j hj) :
              Submodule k (Fin (dv ⟨j + 1, hj⟩ a) → k)) := by
  constructor
  · -- Step 1: Equality of layer dimensions forces `rad^i x = W_i` by dimension counting.
    intro hrad a j hj
    have heq_sub : ∀ (i : ℕ) (a' : Q),
        radPowSubmodule x i a' = blockTailSubmodule (k := k) dv hd i a' := by
      intro i a'; cases i with
      | zero => simp
      | succ i =>
        by_cases hi : i < m
        · refine Submodule.eq_of_le_of_finrank_eq
            (radPowSubmodule_le_blockTailSubmodule hx (i + 1) a') ?_
          have hsum := sum_radLayerDim_le x m ⟨i, hi⟩ a'; rw [hrad] at hsum; dsimp only at hsum
          have hcompl : (∑ t ∈ Finset.univ.filter (· ≤ (⟨i, hi⟩ : Fin m)), dv t a') +
              blockTailDim dv (i + 1) a' = d a' := by
            rw [← hd a', blockTailDim, show Finset.univ.filter (fun t : Fin m ↦ i + 1 ≤ t.1) =
                Finset.univ.filter (fun t : Fin m ↦ ¬ t ≤ ⟨i, hi⟩) from by
              ext t; simp [Fin.le_def, not_le]]
            exact Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ (⟨i, hi⟩ : Fin m)) _
          have hle := finrank_radPowSubmodule_le_d x (i + 1) a'
          rw [finrank_blockTailSubmodule]; omega
        · have hge : m ≤ i + 1 := by omega
          rw [blockTailSubmodule_of_ge (k := k) dv hd hge a']
          exact eq_bot_iff.2 (blockTailSubmodule_of_ge (k := k) dv hd hge a' ▸
            radPowSubmodule_le_blockTailSubmodule hx (i + 1) a')
    -- Step 2: Project `rad^(j+1) x(a)` along `blockSliceProj` to span `Fin (dv_{j+1} a) → k`.
    let S : Submodule k (Fin (dv ⟨j + 1, hj⟩ a) → k) :=
      ⨆ (b : Q) (f : b ⟶ a), LinearMap.range (superdiagBlock x dv hd f j hj)
    have htop : S = ⊤ := by
      rw [eq_top_iff]; intro w _
      have hw_mem : blockSliceIncl (k := k) dv hd ⟨j + 1, hj⟩ a w ∈
          radPowSubmodule x (j + 1) a := by
        rw [heq_sub (j + 1) a]; exact blockSliceIncl_mem_blockTail dv hd ⟨j + 1, hj⟩ a w
      rw [radPowSubmodule_succ] at hw_mem
      have hres := mem_iSup_iSup_map_exists (F := fun b f ↦ (radPowSubmodule x j b).map (x b a f))
        (P := fun u ↦ blockSliceProj (k := k) dv hd ⟨j + 1, hj⟩ a u ∈ S)
        (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun b f _ hw ↦ by
          rcases hw with ⟨v, hv, rfl⟩; rw [heq_sub j b] at hv
          let v₀ := blockSliceProj (k := k) dv hd ⟨j, Nat.lt_of_succ_lt hj⟩ b v
          have hproj0 := proj_x_add_tail_eq hx f hj
            (sub_blockSliceIncl_proj_mem_succ dv hd ⟨j, Nat.lt_of_succ_lt hj⟩ b hv)
          rw [map_sub, map_sub, sub_eq_zero] at hproj0
          rw [hproj0]; exact Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem f ⟨v₀, rfl⟩))
        hw_mem
      rwa [blockSliceProj_comp_incl] at hres
    change dv ⟨j + 1, hj⟩ a = Module.finrank k S
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  · intro hsurj
    have heq := radPowSubmodule_eq_blockTail_of_superdiag hx hsurj
    ext i a
    rw [radLayerDim_def, heq i.1 a, heq (i.1 + 1) a, finrank_blockTailSubmodule,
      finrank_blockTailSubmodule, blockTailDim_eq_add_succ dv i.2 a,
      show (⟨i.1, i.2⟩ : Fin m) = i from Fin.eta i i.2, Nat.add_sub_cancel]

end BlockUpperTriangularCriterion

end BlockUpperTriangular

/-! ### Bundle fiber dimension formula -/

section FiberDimension

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q]
variable [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]

/-- The bundle-morphism fiber linear map
`N ↦ fun r ↦ ∑ b, ∑ f : rSrc r ⟶ b, toMatrix' (coeffMap r b f) * N (rSrc r) b f`
arising from homogeneous quiver relations starting at `rSrc r` and ending at `rTgt r`. -/
@[expose] def relFiberMap (d' d₀ : Q → ℕ) {R : Type*} (rSrc rTgt : R → Q)
    (coeffMap : ∀ (r : R) (b : Q), (rSrc r ⟶ b) → (Fin (d' b) → k) →ₗ[k] (Fin (d' (rTgt r)) → k)) :
    (∀ a b : Q, (a ⟶ b) → Matrix (Fin (d' b)) (Fin (d₀ a)) k) →ₗ[k]
      (∀ r : R, Matrix (Fin (d' (rTgt r))) (Fin (d₀ (rSrc r))) k) where
  toFun N r := ∑ b : Q, ∑ f : rSrc r ⟶ b, LinearMap.toMatrix' (coeffMap r b f) * N (rSrc r) b f
  map_add' N₁ N₂ := by
    ext r i j; simp only [Pi.add_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.mul_apply,
      mul_add, Finset.sum_add_distrib]
  map_smul' c N := by
    ext r i j
    simp only [Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluation formula for `relFiberMap`. -/
@[simp, grind =]
theorem relFiberMap_apply (d' d₀ : Q → ℕ) {R : Type*} (rSrc rTgt : R → Q)
    (coeffMap : ∀ (r : R) (b : Q), (rSrc r ⟶ b) → (Fin (d' b) → k) →ₗ[k] (Fin (d' (rTgt r)) → k))
    (N : ∀ a b : Q, (a ⟶ b) → Matrix (Fin (d' b)) (Fin (d₀ a)) k) (r : R) :
    relFiberMap d' d₀ rSrc rTgt coeffMap N r =
      ∑ b : Q, ∑ f : rSrc r ⟶ b, LinearMap.toMatrix' (coeffMap r b f) * N (rSrc r) b f := rfl

/-- The single-column relation linear map at vertex `a : Q`, mapping a family of vectors indexed by
outgoing arrows `(b, f : a ⟶ b)` to the tuple of relation outputs indexed by
`{r : R // rSrc r = a}`. -/
@[expose] def vertexRelMap (d' : Q → ℕ) {R : Type*} (rSrc rTgt : R → Q)
    (coeffMap : ∀ (r : R) (b : Q), (rSrc r ⟶ b) → (Fin (d' b) → k) →ₗ[k] (Fin (d' (rTgt r)) → k))
    (a : Q) :
    (∀ f : Σ b : Q, a ⟶ b, Fin (d' f.1) → k) →ₗ[k]
      (∀ r : {r : R // rSrc r = a}, Fin (d' (rTgt r.1)) → k) where
  toFun v r := ∑ b : Q, ∑ f : a ⟶ b, coeffMap r.1 b (r.2.symm ▸ f) (v ⟨b, f⟩)
  map_add' u v := by ext r i; simp [map_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext r i; simp only [Pi.smul_apply, Finset.sum_apply, map_smul, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]

/-- Evaluation formula for `vertexRelMap`. -/
@[simp, grind =]
theorem vertexRelMap_apply (d' : Q → ℕ) {R : Type*} (rSrc rTgt : R → Q)
    (coeffMap : ∀ (r : R) (b : Q),
      (rSrc r ⟶ b) → (Fin (d' b) → k) →ₗ[k] (Fin (d' (rTgt r)) → k))
    (a : Q) (v : ∀ f : Σ b : Q, a ⟶ b, Fin (d' f.1) → k) (r : {r : R // rSrc r = a}) :
    vertexRelMap d' rSrc rTgt coeffMap a v r =
      ∑ b : Q, ∑ f : a ⟶ b, coeffMap r.1 b (r.2.symm ▸ f) (v ⟨b, f⟩) := rfl

private theorem relFiberMap_col_eval
    (d' d₀ : Q → ℕ) {R : Type*} (rSrc rTgt : R → Q)
    (coeffMap : ∀ (r : R) (b : Q), (rSrc r ⟶ b) → (Fin (d' b) → k) →ₗ[k] (Fin (d' (rTgt r)) → k))
    (N : ∀ a b : Q, (a ⟶ b) → Matrix (Fin (d' b)) (Fin (d₀ a)) k)
    (a : Q) (r : {r : R // rSrc r = a}) (c : Fin (d₀ a)) :
    vertexRelMap d' rSrc rTgt coeffMap a (fun f i ↦ N a f.1 f.2 i c) r =
      fun i ↦ relFiberMap d' d₀ rSrc rTgt coeffMap N r.1 i (r.2.symm ▸ c) := by
  obtain ⟨r, rfl⟩ := r; ext i
  simp only [vertexRelMap_apply, relFiberMap_apply, Finset.sum_apply, Matrix.sum_apply,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  conv_lhs => rw [fin_eq_sum_single (fun j ↦ N (rSrc r) b f j c), map_sum]
  simp [Finset.sum_apply, LinearMap.toMatrix'_apply, mul_comm]

/-- **Fiber dimension formula**: the kernel of `relFiberMap` decomposes across
vertices `a : Q` and columns `c : Fin (d₀ a)` into copies of `LinearMap.ker (vertexRelMap ... a)`.
-/
theorem finrank_ker_relFiberMap (d' d₀ : Q → ℕ) {R : Type*} (rSrc rTgt : R → Q)
    (coeffMap : ∀ (r : R) (b : Q),
      (rSrc r ⟶ b) → (Fin (d' b) → k) →ₗ[k] (Fin (d' (rTgt r)) → k)) :
    Module.finrank k (LinearMap.ker (relFiberMap d' d₀ rSrc rTgt coeffMap)) =
      ∑ a : Q, ((∑ b : Q, Fintype.card (a ⟶ b) * d' b) -
        Module.finrank k (LinearMap.range (vertexRelMap d' rSrc rTgt coeffMap a))) * d₀ a := by
  classical
  -- Step 1: Decompose `ker (relFiberMap)` columnwise across `(a : Q)` and `c : Fin (d₀ a)`.
  let e : LinearMap.ker (relFiberMap d' d₀ rSrc rTgt coeffMap) ≃ₗ[k]
      (∀ a : Q, Fin (d₀ a) → LinearMap.ker (vertexRelMap d' rSrc rTgt coeffMap a)) :=
    { toFun := fun ⟨N, hN⟩ a c ↦ ⟨fun f i ↦ N a f.1 f.2 i c, by
        rw [LinearMap.mem_ker]; ext r i
        rw [relFiberMap_col_eval d' d₀ rSrc rTgt coeffMap N a r c]; simp [congrFun hN r.1]⟩
      invFun := fun M ↦ ⟨fun a b f ↦ Matrix.of fun i c ↦ (M a c).1 ⟨b, f⟩ i, by
        rw [LinearMap.mem_ker]; ext r i c
        have hker := congrFun (congrFun (LinearMap.mem_ker.1 (M (rSrc r) c).2) ⟨r, rfl⟩) i
        exact (congrFun (relFiberMap_col_eval d' d₀ rSrc rTgt coeffMap
          (fun a b f ↦ Matrix.of fun i c ↦ (M a c).1 ⟨b, f⟩ i) (rSrc r) ⟨r, rfl⟩ c) i).symm.trans
          hker⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext a b f i c; rfl
      right_inv := fun _ ↦ by ext a c f i; rfl
      map_add' := fun _ _ ↦ by ext a c f i; rfl
      map_smul' := fun _ _ ↦ by ext a c f i; rfl }
  -- Step 2: Apply rank–nullity to `vertexRelMap ... a` at each vertex.
  rw [e.finrank_eq, Module.finrank_pi_fintype k]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Module.finrank_pi_fintype k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm]
  congr 1
  have hrn := LinearMap.finrank_range_add_finrank_ker (vertexRelMap d' rSrc rTgt coeffMap a)
  have hdom : Module.finrank k (∀ f : Σ b : Q, a ⟶ b, Fin (d' f.1) → k) =
      ∑ b : Q, Fintype.card (a ⟶ b) * d' b := by
    rw [Module.finrank_pi_fintype k]; simp_rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun b _ ↦ by simp
  omega

end FiberDimension

/-! ### Radical--socle complementarity and minimality -/

section RadicalSocleComplement

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q] {d : Q → ℕ}

/-- Key filtration inclusion: if `radPowSubmodule x m a = ⊥` for all `a`, then for every `j ≤ m`
and every vertex `a`, `radPowSubmodule x (m - j) a ≤ socPowSubmodule x j a`. -/
theorem radPowSubmodule_le_socPowSubmodule_of_eq_bot (x : dimensionRepSpace k Q d) {m : ℕ}
    (hbot : ∀ a, radPowSubmodule x m a = ⊥) {j : ℕ} (hj : j ≤ m) (a : Q) :
    radPowSubmodule x (m - j) a ≤ socPowSubmodule x j a := by
  intro v hv
  rw [mem_socPowSubmodule_iff]
  intro b p hp
  have hmem : x.evalPath p v ∈ radPowSubmodule x (m - j + p.length) b :=
    map_evalPath_radPowSubmodule_le x (m - j) p ⟨v, hv, rfl⟩
  have hlen : m - j + p.length = m := by omega
  rw [hlen, hbot b, Submodule.mem_bot] at hmem
  exact hmem

private theorem rev_radLayerDim_prefix_sum (x : dimensionRepSpace k Q d) {m : ℕ}
    (hbot : ∀ a, radPowSubmodule x m a = ⊥) (j : Fin m) (a : Q) :
    (∑ i ∈ Finset.univ.filter (· ≤ j), radLayerDim x m i.rev a) =
      Module.finrank k (radPowSubmodule x (m - (j.1 + 1)) a) := by
  obtain ⟨n, hn⟩ := j
  induction n with
  | zero =>
    rw [sum_filter_le_zero _ hn, radLayerDim_def]
    have hrev0 : (⟨0, hn⟩ : Fin m).rev.1 = m - 1 := by simp [Fin.val_rev]
    rw [hrev0, show m - 1 + 1 = m by omega, hbot a, finrank_bot, Nat.sub_zero]
  | succ n ih =>
    rw [sum_filter_le_succ _ n hn, ih (Nat.lt_of_succ_lt hn), radLayerDim_def]; dsimp only
    have hrev : (⟨n + 1, hn⟩ : Fin m).rev.1 = m - (n + 2) := by rw [Fin.val_rev]
    rw [hrev, show m - (n + 2) + 1 = m - (n + 1) by omega]
    have hsub_le : Module.finrank k (radPowSubmodule x (m - (n + 1)) a) ≤
        Module.finrank k (radPowSubmodule x (m - (n + 2)) a) :=
      Submodule.finrank_mono (radPowSubmodule_anti x a (by omega))
    change Module.finrank k (radPowSubmodule x (m - (n + 1)) a) +
        (Module.finrank k (radPowSubmodule x (m - (n + 2)) a) -
          Module.finrank k (radPowSubmodule x (m - (n + 1)) a)) =
      Module.finrank k (radPowSubmodule x (m - (n + 2)) a)
    omega

/-- **Radical--socle complement inequality (first half)**: if
`radPowSubmodule x m a = ⊥` for all `a`, then reversing `radLayerDim x m` is bounded above by
`socLayerDim x m` in the dominance order `LayerVec m Q`. -/
theorem rev_radLayerDim_le_socLayerDim (x : dimensionRepSpace k Q d) {m : ℕ}
    (hbot : ∀ a, radPowSubmodule x m a = ⊥) :
    (⟨fun i ↦ radLayerDim x m i.rev⟩ : LayerVec m Q) ≤ ⟨socLayerDim x m⟩ := by
  rw [LayerVec.le_iff]
  intro j a
  rw [sum_socLayerDim_le, rev_radLayerDim_prefix_sum x hbot j a]
  exact Submodule.finrank_mono
    (radPowSubmodule_le_socPowSubmodule_of_eq_bot x hbot (Nat.succ_le_of_lt j.2) a)

/-- Nilpotence of the radical and socle filtrations at step `m` are equivalent:
`(∀ a, radPowSubmodule x m a = ⊥) ↔ (∀ a, socPowSubmodule x m a = ⊤)`. -/
theorem forall_radPowSubmodule_eq_bot_iff_socPowSubmodule_eq_top (x : dimensionRepSpace k Q d)
    (m : ℕ) :
    (∀ a, radPowSubmodule x m a = ⊥) ↔ (∀ a, socPowSubmodule x m a = ⊤) := by
  constructor
  · intro hbot a
    have h := radPowSubmodule_le_socPowSubmodule_of_eq_bot x hbot le_rfl a
    rw [Nat.sub_self, radPowSubmodule_zero] at h; exact top_le_iff.1 h
  · intro htop a
    rw [radPowSubmodule_def]
    refine eq_bot_iff.2 (iSup_le fun b ↦ iSup_le fun p ↦ iSup_le fun hp ↦ ?_)
    rintro _ ⟨v, rfl⟩; rw [Submodule.mem_bot]
    exact (mem_socPowSubmodule_iff x m b v).1 (by rw [htop b]; trivial) a p hp

private theorem rev_socLayerDim_prefix_sum (x : dimensionRepSpace k Q d) {m : ℕ}
    (htop : ∀ a, socPowSubmodule x m a = ⊤) (j : Fin m) (a : Q) :
    (∑ i ∈ Finset.univ.filter (· ≤ j), socLayerDim x m i.rev a) =
      d a - Module.finrank k (socPowSubmodule x (m - (j.1 + 1)) a) := by
  obtain ⟨n, hn⟩ := j
  induction n with
  | zero =>
    rw [sum_filter_le_zero _ hn, socLayerDim_def]
    have hrev0 : (⟨0, hn⟩ : Fin m).rev.1 = m - 1 := by simp [Fin.val_rev]
    rw [hrev0, show m - 1 + 1 = m by omega, htop a, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  | succ n ih =>
    rw [sum_filter_le_succ _ n hn, ih (Nat.lt_of_succ_lt hn), socLayerDim_def]; dsimp only
    have hrev : (⟨n + 1, hn⟩ : Fin m).rev.1 = m - (n + 2) := by rw [Fin.val_rev]
    rw [hrev, show m - (n + 2) + 1 = m - (n + 1) by omega]
    have hle1 : Module.finrank k (socPowSubmodule x (m - (n + 2)) a) ≤
        Module.finrank k (socPowSubmodule x (m - (n + 1)) a) :=
      Submodule.finrank_mono (socPowSubmodule_mono x a (by omega))
    have hle2 : Module.finrank k (socPowSubmodule x (m - (n + 1)) a) ≤ d a := by
      simpa [Module.finrank_fintype_fun_eq_card] using
        Submodule.finrank_le (socPowSubmodule x (m - (n + 1)) a)
    change (d a - Module.finrank k (socPowSubmodule x (m - (n + 1)) a)) +
        (Module.finrank k (socPowSubmodule x (m - (n + 1)) a) -
          Module.finrank k (socPowSubmodule x (m - (n + 2)) a)) =
      d a - Module.finrank k (socPowSubmodule x (m - (n + 2)) a)
    omega

/-- **Radical--socle complement inequality (second half)**: if
`socPowSubmodule x m a = ⊤` for all `a`, then reversing `socLayerDim x m` is bounded above by
`radLayerDim x m` in the dominance order `LayerVec m Q`. -/
theorem rev_socLayerDim_le_radLayerDim (x : dimensionRepSpace k Q d) {m : ℕ}
    (htop : ∀ a, socPowSubmodule x m a = ⊤) :
    (⟨fun i ↦ socLayerDim x m i.rev⟩ : LayerVec m Q) ≤ ⟨radLayerDim x m⟩ := by
  have hbot : ∀ a, radPowSubmodule x m a = ⊥ :=
    (forall_radPowSubmodule_eq_bot_iff_socPowSubmodule_eq_top x m).2 htop
  rw [LayerVec.le_iff]
  intro j a
  rw [sum_radLayerDim_le, rev_socLayerDim_prefix_sum x htop j a]
  have hsub : radPowSubmodule x (j.1 + 1) a ≤ socPowSubmodule x (m - (j.1 + 1)) a := by
    have h := radPowSubmodule_le_socPowSubmodule_of_eq_bot x hbot (j := m - (j.1 + 1)) (by omega) a
    rwa [show m - (m - (j.1 + 1)) = j.1 + 1 by omega] at h
  have hfin := Submodule.finrank_mono hsub; omega

omit [_root_.Quiver Q] in
private theorem rev_le_rev_of_le_of_sum_eq {m : ℕ} {u v : LayerVec m Q}
    (huv : u ≤ v) (hsum : ∀ a : Q, ∑ i : Fin m, u.val i a = ∑ i : Fin m, v.val i a) :
    (⟨fun i ↦ v.val i.rev⟩ : LayerVec m Q) ≤ ⟨fun i ↦ u.val i.rev⟩ := by
  rw [LayerVec.le_iff]
  intro j a
  have hsplit (w : LayerVec m Q) :
      (∑ i ∈ Finset.univ.filter (· ≤ j), w.val i.rev a) +
        (∑ i ∈ Finset.univ.filter (fun t : Fin m ↦ t.1 < m - (j.1 + 1)), w.val i a) =
        ∑ i : Fin m, w.val i a := by
    have hbij : (∑ i ∈ Finset.univ.filter (· ≤ j), w.val i.rev a) =
        ∑ i ∈ Finset.univ.filter (fun t : Fin m ↦ m - (j.1 + 1) ≤ t.1), w.val i a :=
      Finset.sum_bij (fun i _ ↦ i.rev)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi ⊢
          rw [Fin.val_rev]; omega)
        (fun _ _ _ _ h ↦ Fin.rev_injective h)
        (fun t ht ↦ ⟨t.rev, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at ht ⊢
          rw [Fin.val_rev]; omega, Fin.rev_rev t⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, show Finset.univ.filter (fun t : Fin m ↦ t.1 < m - (j.1 + 1)) =
        Finset.univ.filter (fun t : Fin m ↦ ¬ (m - (j.1 + 1) ≤ t.1)) from by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ _ _
  have hcompl_le :
      (∑ i ∈ Finset.univ.filter (fun t : Fin m ↦ t.1 < m - (j.1 + 1)), u.val i a) ≤
        (∑ i ∈ Finset.univ.filter (fun t : Fin m ↦ t.1 < m - (j.1 + 1)), v.val i a) := by
    by_cases h0 : m - (j.1 + 1) = 0
    · simp [h0]
    · let j' : Fin m := ⟨m - (j.1 + 1) - 1, by omega⟩
      have hfilt : Finset.univ.filter (fun t : Fin m ↦ t.1 < m - (j.1 + 1)) =
          Finset.univ.filter (· ≤ j') := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, j']; omega
      rw [hfilt]; exact (LayerVec.le_iff.1 huv) j' a
  change (∑ i ∈ Finset.univ.filter (· ≤ j), v.val i.rev a) ≤
    (∑ i ∈ Finset.univ.filter (· ≤ j), u.val i.rev a)
  have hsu := hsplit u; have hsv := hsplit v; have htot := hsum a; omega

/-- **Minimality criterion**: if `radPowSubmodule x m a = ⊥` for all
`a` and `radLayerDim x m` reversed equals `socLayerDim x m`, then the pair
`(⟨radLayerDim x m⟩, ⟨socLayerDim x m⟩)` is minimal among all representations `y` with
`∀ a, radPowSubmodule y m a = ⊥`. -/
theorem minimal_radSocPair_of_rev_radLayerDim_eq_socLayerDim (x : dimensionRepSpace k Q d) {m : ℕ}
    (hbotx : ∀ a, radPowSubmodule x m a = ⊥)
    (heq : (fun i ↦ radLayerDim x m i.rev) = socLayerDim x m)
    {y : dimensionRepSpace k Q d} (hboty : ∀ a, radPowSubmodule y m a = ⊥)
    (hle : ((⟨radLayerDim y m⟩, ⟨socLayerDim y m⟩) : LayerVec m Q × LayerVec m Q) ≤
      (⟨radLayerDim x m⟩, ⟨socLayerDim x m⟩)) :
    radLayerDim y m = radLayerDim x m ∧ socLayerDim y m = socLayerDim x m := by
  have hsum_rad : ∀ a, ∑ i : Fin m, radLayerDim y m i a = ∑ i : Fin m, radLayerDim x m i a :=
    fun a ↦ by
      rw [sum_radLayerDim_eq_of_eq_bot y (hboty a), sum_radLayerDim_eq_of_eq_bot x (hbotx a)]
  have hrev_le := rev_le_rev_of_le_of_sum_eq hle.1 hsum_rad
  have heq_lv : (⟨socLayerDim x m⟩ : LayerVec m Q) = ⟨fun i ↦ radLayerDim x m i.rev⟩ := by
    ext i a; exact (congrFun (congrFun heq i) a).symm
  have hsoc_eq : (⟨socLayerDim y m⟩ : LayerVec m Q) = ⟨socLayerDim x m⟩ :=
    le_antisymm hle.2 (heq_lv.le.trans (hrev_le.trans (rev_radLayerDim_le_socLayerDim y hboty)))
  have hrev_y_eq_x : (⟨fun i ↦ radLayerDim y m i.rev⟩ : LayerVec m Q) =
      ⟨fun i ↦ radLayerDim x m i.rev⟩ :=
    le_antisymm ((rev_radLayerDim_le_socLayerDim y hboty).trans (hsoc_eq.trans heq_lv).le) hrev_le
  refine ⟨?_, congrArg LayerVec.val hsoc_eq⟩
  ext i a; simpa using congrFun (congrFun (congrArg LayerVec.val hrev_y_eq_x) i.rev) a

end RadicalSocleComplement

section Witnesses

open TauCeti.Quiver

/-- Concrete `2 × 2` nilpotent Jordan-block representation on `TauCeti.Quiver.OneLoop`
over `ℚ`, sending `(v₀, v₁) ↦ (v₁, 0)`. -/
@[expose] def oneLoopJordan2Point : RepSpace.{0, 0, 0, 0} ℚ OneLoop (fun _ ↦ Fin 2 → ℚ) :=
  fun _ _ _ ↦
    { toFun := fun v i ↦ if i = 0 then v 1 else 0
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }

private theorem oneLoopJordan2Point_sq_eq_zero :
    (oneLoopJordan2Point .vertex .vertex OneLoop.loop).comp
      (oneLoopJordan2Point .vertex .vertex OneLoop.loop) = 0 := by
  apply LinearMap.ext; intro v; ext i; fin_cases i <;> simp [oneLoopJordan2Point]

/-- `oneLoopJordan2Point` lies in
`boundRepVariety ℚ OneLoop (arrowIdeal ℚ OneLoop ^ 2) (fun _ ↦ 2)`. -/
theorem oneLoopJordan2Point_mem_boundRepVariety :
    oneLoopJordan2Point ∈
      boundRepVariety ℚ OneLoop (arrowIdeal ℚ OneLoop ^ 2) (fun _ ↦ 2) := by
  rw [mem_boundRepVariety_iff, TauCeti.QuiverRep.annihilatesIdeal_iff_toEnd]
  have hpath2 : ∀ (a b : OneLoop) (p : _root_.Quiver.Path a b),
      2 ≤ p.length → oneLoopJordan2Point.evalPath p = 0 := by
    intro a b p hp
    rcases p with _ | @⟨b₁, _, p₁, e₁⟩; · simp at hp
    rcases p₁ with _ | @⟨b₂, _, q, e₂⟩; · simp at hp
    cases a; cases b; cases b₁; cases b₂
    obtain rfl : e₁ = OneLoop.loop := Subsingleton.elim _ _
    obtain rfl : e₂ = OneLoop.loop := Subsingleton.elim _ _
    rw [evalPath_cons, evalPath_cons, ← LinearMap.comp_assoc, oneLoopJordan2Point_sq_eq_zero,
      LinearMap.zero_comp]
  intro r hr; rw [mem_arrowIdeal_pow, pathSpan_eq_span_image_basis] at hr
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hr
  rintro _ ⟨⟨a, b, p⟩, hp, rfl⟩
  rw [TauCeti.coe_pathAlgebraBasis, TauCeti.QuiverRep.toEnd_ofPath_mk]
  refine LinearMap.ext fun z ↦ ?_; simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  have hmap : TauCeti.QuiverRep.mapₗ ℚ OneLoop oneLoopJordan2Point.toQuiverRep p = 0 := by
    rw [TauCeti.RepSpace.mapₗ_toQuiverRep]; exact hpath2 a b p hp
  rw [hmap, LinearMap.zero_apply, map_zero]

private theorem radPowSubmodule_oneLoopJordan2Point_one :
    radPowSubmodule oneLoopJordan2Point 1 .vertex =
      LinearMap.range (oneLoopJordan2Point .vertex .vertex OneLoop.loop) := by
  rw [radPowSubmodule_succ]
  refine le_antisymm (iSup_le fun b ↦ iSup_le fun f ↦ ?_)
    (le_iSup_of_le OneLoop.vertex (le_iSup_of_le OneLoop.loop ?_))
  · cases b; obtain rfl : f = OneLoop.loop := Subsingleton.elim _ _
    rw [radPowSubmodule_zero, Submodule.map_top]
  · rw [radPowSubmodule_zero, Submodule.map_top]

private theorem finrank_radPowSubmodule_oneLoopJordan2Point_one :
    Module.finrank ℚ (radPowSubmodule oneLoopJordan2Point 1 .vertex) = 1 := by
  rw [radPowSubmodule_oneLoopJordan2Point_one]
  let e : ℚ ≃ₗ[ℚ] LinearMap.range (oneLoopJordan2Point .vertex .vertex OneLoop.loop) :=
    { toFun := fun q ↦ ⟨fun i ↦ if i = 0 then q else 0,
        ⟨fun _ ↦ q, by ext i; fin_cases i <;> simp [oneLoopJordan2Point]⟩⟩
      invFun := fun v ↦ v.1 0, left_inv := fun q ↦ by simp
      right_inv := fun ⟨_, ⟨_, hw⟩⟩ ↦ Subtype.ext <| funext fun i ↦ by
        fin_cases i <;> simp [← hw, oneLoopJordan2Point]
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun i ↦ by fin_cases i <;> simp
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun i ↦ by fin_cases i <;> simp }
  rw [← e.finrank_eq, Module.finrank_self]

private theorem finrank_socPowSubmodule_oneLoopJordan2Point_one :
    Module.finrank ℚ (socPowSubmodule oneLoopJordan2Point 1 .vertex) = 1 := by
  have hsoc1 : socPowSubmodule oneLoopJordan2Point 1 .vertex =
      LinearMap.ker (oneLoopJordan2Point .vertex .vertex OneLoop.loop) := by
    rw [socPowSubmodule_succ]
    refine le_antisymm (iInf_le_of_le OneLoop.vertex (iInf_le_of_le OneLoop.loop ?_))
      (le_iInf fun b ↦ le_iInf fun f ↦ ?_)
    · rw [socPowSubmodule_zero, Submodule.comap_bot]
    · cases b; obtain rfl : f = OneLoop.loop := Subsingleton.elim _ _
      rw [socPowSubmodule_zero, Submodule.comap_bot]
  rw [hsoc1]
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (oneLoopJordan2Point .vertex .vertex OneLoop.loop)
  rw [← radPowSubmodule_oneLoopJordan2Point_one, finrank_radPowSubmodule_oneLoopJordan2Point_one,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  dsimp only at hrn; omega

/-- Concrete witness value: `radLayerDim oneLoopJordan2Point 2` equals `(1, 1)`. -/
theorem radLayerDim_oneLoopJordan2Point (i : Fin 2) (a : OneLoop) :
    radLayerDim oneLoopJordan2Point 2 i a = 1 := by
  cases a
  have hbot : radPowSubmodule oneLoopJordan2Point 2 .vertex = ⊥ :=
    radPowSubmodule_eq_bot_of_arrowIdeal_pow_le le_rfl oneLoopJordan2Point_mem_boundRepVariety _
  fin_cases i
  · rw [radLayerDim_def]; dsimp only
    rw [radPowSubmodule_zero, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      finrank_radPowSubmodule_oneLoopJordan2Point_one]
  · rw [radLayerDim_def]; dsimp only
    rw [finrank_radPowSubmodule_oneLoopJordan2Point_one, hbot, finrank_bot]

/-- Concrete witness value: `socLayerDim oneLoopJordan2Point 2` equals `(1, 1)`. -/
theorem socLayerDim_oneLoopJordan2Point (i : Fin 2) (a : OneLoop) :
    socLayerDim oneLoopJordan2Point 2 i a = 1 := by
  cases a
  have htop : socPowSubmodule oneLoopJordan2Point 2 .vertex = ⊤ :=
    socPowSubmodule_eq_top_of_arrowIdeal_pow_le le_rfl oneLoopJordan2Point_mem_boundRepVariety _
  fin_cases i
  · rw [socLayerDim_def]; dsimp only
    rw [socPowSubmodule_zero, finrank_bot, finrank_socPowSubmodule_oneLoopJordan2Point_one]
  · rw [socLayerDim_def]; dsimp only
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      finrank_socPowSubmodule_oneLoopJordan2Point_one]

end Witnesses

end QuiverLayering
