/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalPermutation

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Subset Flattenings, Determinantal Rank Loci, and the Carlini--Kleppe Theorem

This module develops classical-decidability-free subset flattenings and subset flattening ranks on
indexed tensor products `⨂[K] i, V i`, Zariski and normed topology properties of determinantal
rank loci and multilinear maps on finite-dimensional vector spaces, the Carlini--Kleppe theorem
characterizing realizable tuples of mode flattening ranks over arbitrary fields, effective
multilinear rank genericity, and finite/infinite-field sharpness witnesses. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PiTensorProduct.subsetSplitEquiv`: canonical `R`-linear splitting equivalence across `(S, Sᶜ)`
  without requiring `[DecidablePred (· ∈ S)]`.
* `PiTensorProduct.subsetFlattening`: bundled `R`-linear subset flattening homomorphism
  `(⨂[R] i, V i) →ₗ[R] Module.Dual R (⨂[R] j : S, V j) →ₗ[R] ⨂[R] k : (Sᶜ : Set ι), V k`.
* `PiTensorProduct.subsetFlatteningRank`: `S`-flattening rank of a tensor `T : ⨂[K] i, V i` over
  a field `K`, defined via binary tensor rank across `(S, Sᶜ)`.

## Main results

* `PiTensorProduct.subsetFlatteningRank_eq_finrank_range`,
  `PiTensorProduct.subsetFlatteningRank_le_iff_exists_sum`,
  `PiTensorProduct.subsetFlatteningRank_compl`, `PiTensorProduct.subsetFlatteningRank_singleton`,
  `PiTensorProduct.subsetFlatteningRank_map_le`,
  `PiTensorProduct.subsetFlatteningRank_map_of_injective`,
  `PiTensorProduct.subsetFlatteningRank_braidCongr`,
  `PiTensorProduct.subsetFlatteningRank_le_finprod_finrank`: operator-rank, decomposition,
  complement-symmetry, functoriality, reindexing, and dimension-product bounds.
* `Module.isClosed_zariski_finrank_range_le`, `Module.isOpen_zariski_le_finrank_range`,
  `Module.isOpen_zariski_finrank_range_eq_of_eq_left`,
  `Module.isOpen_zariski_finrank_range_eq_of_eq_right`: determinantal Zariski closedness and
  openness of operator rank loci.
* `Module.isClosed_of_isClosed_zariski`, `Module.isOpen_of_isOpen_zariski`,
  `Module.dense_of_isOpen_zariski_nonempty`, `MultilinearMap.continuous_zariski`,
  `MultilinearMap.isIrreducible_zariski_range`: Zariski-versus-norm comparisons and Zariski
  continuity/range irreducibility of multilinear maps.
* `PiTensorProduct.exists_subsetFlatteningRank_singleton_eq_iff`,
  `PiTensorProduct.exists_flatteningRank_eq_iff`: the Carlini--Kleppe realizability theorem over
  arbitrary fields.
* `PiTensorProduct.isClosed_zariski_subsetFlatteningRank_le`,
  `PiTensorProduct.isOpen_zariski_le_subsetFlatteningRank`,
  `PiTensorProduct.isOpen_zariski_forall_subsetFlatteningRank_singleton_eq_finrank`,
  `PiTensorProduct.nonempty_forall_subsetFlatteningRank_singleton_eq_finrank_iff`,
  `PiTensorProduct.nonempty_forall_subsetFlatteningRank_singleton_eq_finrank_of_le_mul`,
  `PiTensorProduct.dense_zariski_forall_subsetFlatteningRank_singleton_eq_finrank`: Zariski rank
  loci and effective multilinear full-rank genericity.
* `PiTensorProduct.nonempty_and_isOpen_and_not_dense_zariski_modeRanks_two_two_three_zmodTwo`,
  `PiTensorProduct.nonempty_and_isOpen_and_dense_zariski_modeRanks_two_two_three_rat`,
  `PiTensorProduct.modeRanks_two_two_five_eq_empty_rat`: finite-field (`ZMod 2`) non-density,
  infinite-field (`ℚ`) density, and unbalanced emptiness witnesses.

## References

* E. Carlini and J. Kleppe, *Ranks derived from multilinear maps*, J. Pure Appl. Algebra (2010),
  doi:10.1016/j.jpaa.2010.11.010.
* J. M. Landsberg, *Tensors: Geometry and Applications*, Graduate Studies in Mathematics 128,
  American Mathematical Society, 2011, doi:10.1090/gsm/128.
* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer, 2012,
  doi:10.1007/978-3-642-28027-6.

## Tags

tensor product, subset flattening, multilinear rank, determinantal locus, Zariski topology,
Carlini--Kleppe theorem
-/

public section

open scoped TensorProduct

namespace PiTensorProduct

/-! ### Subset flattenings and subset flattening rank -/

section SubsetFlatteningHelpers

open TensorProduct

variable {R V₁ V₂ W₁ W₂ : Type*} [CommSemiring R] [AddCommMonoid V₁] [Module R V₁]
  [AddCommMonoid V₂] [Module R V₂] [AddCommMonoid W₁] [Module R W₁] [AddCommMonoid W₂] [Module R W₂]

private lemma tmulRank_map_le (f₁ : V₁ →ₗ[R] W₁) (f₂ : V₂ →ₗ[R] W₂) (z : V₁ ⊗[R] V₂) :
    tmulRank R W₁ W₂ (TensorProduct.map f₁ f₂ z) ≤ tmulRank R V₁ V₂ z := by
  obtain ⟨x, y, hxy⟩ := tmulRank_le_iff.mp (le_refl (tmulRank R V₁ V₂ z))
  exact tmulRank_le_iff.mpr
    ⟨fun a ↦ f₁ (x a), fun a ↦ f₂ (y a), by simp [← hxy, map_sum]⟩

private lemma tmulRank_congr (e₁ : V₁ ≃ₗ[R] W₁) (e₂ : V₂ ≃ₗ[R] W₂) (z : V₁ ⊗[R] V₂) :
    tmulRank R W₁ W₂ (TensorProduct.congr e₁ e₂ z) = tmulRank R V₁ V₂ z := by
  refine le_antisymm (tmulRank_map_le e₁.toLinearMap e₂.toLinearMap z) ?_
  have hinv : TensorProduct.map e₁.symm.toLinearMap e₂.symm.toLinearMap
      (TensorProduct.congr e₁ e₂ z) = z :=
    TensorProduct.inductionOn z (fun _ _ ↦ by simp) (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])
  calc tmulRank R V₁ V₂ z = tmulRank R V₁ V₂ (TensorProduct.map e₁.symm.toLinearMap
          e₂.symm.toLinearMap (TensorProduct.congr e₁ e₂ z)) := by rw [hinv]
    _ ≤ tmulRank R W₁ W₂ (TensorProduct.congr e₁ e₂ z) :=
        tmulRank_map_le e₁.symm.toLinearMap e₂.symm.toLinearMap _

private lemma tmulRank_comm_le (z : V₁ ⊗[R] V₂) :
    tmulRank R V₂ V₁ (TensorProduct.comm R V₁ V₂ z) ≤ tmulRank R V₁ V₂ z := by
  obtain ⟨x, y, hxy⟩ := tmulRank_le_iff.mp (le_refl (tmulRank R V₁ V₂ z))
  exact tmulRank_le_iff.mpr ⟨y, x, by simp [← hxy, map_sum]⟩

private lemma tmulRank_comm (z : V₁ ⊗[R] V₂) :
    tmulRank R V₂ V₁ (TensorProduct.comm R V₁ V₂ z) = tmulRank R V₁ V₂ z :=
  le_antisymm (tmulRank_comm_le z) (by simpa using tmulRank_comm_le (TensorProduct.comm R V₁ V₂ z))

end SubsetFlatteningHelpers

section SubsetFlattening

variable (R : Type*) [CommSemiring R] {ι : Type*} (V : ι → Type*)
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]

/-- Canonical `R`-linear splitting equivalence across `(S, Sᶜ)` without `[DecidablePred (· ∈ S)]`.
-/
@[expose] noncomputable def subsetSplitEquiv (S : Set ι) :
    (⨂[R] i, V i) ≃ₗ[R] (⨂[R] j : S, V j) ⊗[R] (⨂[R] k : (Sᶜ : Set ι), V k) :=
  have : DecidablePred (· ∈ S) := Classical.decPred _
  (subsetInsertEquiv R V S).symm

/-- Unfolding identity for `PiTensorProduct.subsetSplitEquiv`. -/
theorem subsetSplitEquiv_def (S : Set ι) :
    subsetSplitEquiv R V S = (@subsetInsertEquiv R _ ι V _ _ S (Classical.decPred _)).symm := rfl

/-- When a `[DecidablePred (· ∈ S)]` instance is in scope, `subsetSplitEquiv R V S` agrees with
`(subsetInsertEquiv R V S).symm`. -/
@[simp] theorem subsetSplitEquiv_eq_subsetInsertEquiv_symm (S : Set ι) [DecidablePred (· ∈ S)] :
    subsetSplitEquiv R V S = (subsetInsertEquiv R V S).symm := by
  apply LinearEquiv.toLinearMap_injective
  ext m
  simp [subsetSplitEquiv_def]

/-- Bundled `R`-linear subset flattening map across `(S, Sᶜ)`. -/
@[expose] noncomputable def subsetFlattening (S : Set ι) :
    (⨂[R] i, V i) →ₗ[R] Module.Dual R (⨂[R] j : S, V j) →ₗ[R] ⨂[R] k : (Sᶜ : Set ι), V k where
  toFun T :=
    have : DecidablePred (· ∈ S) := Classical.decPred _
    TensorProduct.dualEvalLeft R (⨂[R] j : S, V j) (⨂[R] k : (Sᶜ : Set ι), V k)
      ((subsetInsertEquiv R V S).symm T)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Unfolding identity for `PiTensorProduct.subsetFlattening`. -/
theorem subsetFlattening_def (S : Set ι) (T : ⨂[R] i, V i) :
    subsetFlattening R V S T = TensorProduct.dualEvalLeft R (⨂[R] j : S, V j)
      (⨂[R] k : (Sᶜ : Set ι), V k) (subsetSplitEquiv R V S T) := rfl

variable {R V}

/-- Action of `PiTensorProduct.subsetSplitEquiv` on a pure tensor `⨂ₜ[R] i, m i`. -/
@[simp, grind =] theorem subsetSplitEquiv_tprod (S : Set ι) (m : ∀ i, V i) :
    subsetSplitEquiv R V S (⨂ₜ[R] i, m i) =
      (⨂ₜ[R] j : S, m j) ⊗ₜ[R] (⨂ₜ[R] k : (Sᶜ : Set ι), m k) := by
  let _ : DecidablePred (· ∈ S) := Classical.decPred _
  rw [subsetSplitEquiv_eq_subsetInsertEquiv_symm, subsetInsertEquiv_symm_tprod]

/-- Evaluation of `PiTensorProduct.subsetFlattening` on a pure tensor `⨂ₜ[R] i, m i`. -/
@[simp, grind =] theorem subsetFlattening_tprod (S : Set ι) (m : ∀ i, V i)
    (φ : Module.Dual R (⨂[R] j : S, V j)) :
    subsetFlattening R V S (⨂ₜ[R] i, m i) φ =
      φ (⨂ₜ[R] j : S, m j) • ⨂ₜ[R] k : (Sᶜ : Set ι), m k := by
  rw [subsetFlattening_def, subsetSplitEquiv_tprod, TensorProduct.dualEvalLeft_tmul]

end SubsetFlattening

section SubsetFlatteningRankDef

variable (K : Type*) [Field K] {ι : Type*} (V : ι → Type*)
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- The `S`-flattening rank of `T : ⨂[K] i, V i` across `(S, Sᶜ)`. -/
@[expose] noncomputable def subsetFlatteningRank (S : Set ι) (T : ⨂[K] i, V i) : ℕ :=
  have : DecidablePred (· ∈ S) := Classical.decPred _
  TensorProduct.tmulRank K (⨂[K] j : S, V j) (⨂[K] k : (Sᶜ : Set ι), V k)
    ((subsetInsertEquiv K V S).symm T)

/-- Unfolding identity for `PiTensorProduct.subsetFlatteningRank`. -/
theorem subsetFlatteningRank_def (S : Set ι) (T : ⨂[K] i, V i) :
    subsetFlatteningRank K V S T = TensorProduct.tmulRank K (⨂[K] j : S, V j)
      (⨂[K] k : (Sᶜ : Set ι), V k) (subsetSplitEquiv K V S T) := rfl

end SubsetFlatteningRankDef

section SubsetFlatteningRankAPI

variable {K ι : Type*} [Field K] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- Unconditional finite-dimensionality of `LinearMap.range (subsetFlattening K V S T)`. -/
theorem finiteDimensional_range_subsetFlattening (S : Set ι) (T : ⨂[K] i, V i) :
    FiniteDimensional K (LinearMap.range (subsetFlattening K V S T)) := by
  rw [subsetFlattening_def]
  exact TensorProduct.finiteDimensional_range_dualEvalLeft _

/-- `subsetFlatteningRank K V S T` equals `finrank K (range (subsetFlattening K V S T))`. -/
theorem subsetFlatteningRank_eq_finrank_range (S : Set ι) (T : ⨂[K] i, V i) :
    subsetFlatteningRank K V S T =
      Module.finrank K (LinearMap.range (subsetFlattening K V S T)) := by
  rw [subsetFlatteningRank_def, subsetFlattening_def,
    TensorProduct.tmulRank_eq_finrank_range_dualEvalLeft]

/-- Characterization of `subsetFlatteningRank K V S T ≤ r` via a sum of `r` pure binary tensors. -/
theorem subsetFlatteningRank_le_iff_exists_sum (S : Set ι) (T : ⨂[K] i, V i) (r : ℕ) :
    subsetFlatteningRank K V S T ≤ r ↔
      ∃ (x : Fin r → ⨂[K] j : S, V j) (y : Fin r → ⨂[K] k : (Sᶜ : Set ι), V k),
        ∑ a : Fin r, (subsetSplitEquiv K V S).symm (x a ⊗ₜ[K] y a) = T := by
  rw [subsetFlatteningRank_def, TensorProduct.tmulRank_le_iff, TensorProduct.hasTmulRankAtMost_iff]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ ?_
  rw [← (subsetSplitEquiv K V S).symm.injective.eq_iff, map_sum, LinearEquiv.symm_apply_apply]

/-- The `S`-flattening rank of `0` is `0`. -/
@[simp] theorem subsetFlatteningRank_zero (S : Set ι) :
    subsetFlatteningRank K V S (0 : ⨂[K] i, V i) = 0 := by
  simp [subsetFlatteningRank_def]

/-- `subsetFlatteningRank K V S T = 0` holds if and only if `T = 0`. -/
@[simp] theorem subsetFlatteningRank_eq_zero_iff (S : Set ι) (T : ⨂[K] i, V i) :
    subsetFlatteningRank K V S T = 0 ↔ T = 0 := by
  rw [subsetFlatteningRank_def, TensorProduct.tmulRank_eq_zero_iff, LinearEquiv.map_eq_zero_iff]

/-- Every pure tensor `⨂ₜ[K] i, m i` has `subsetFlatteningRank` at most `1`. -/
theorem subsetFlatteningRank_tprod_le_one (S : Set ι) (m : ∀ i, V i) :
    subsetFlatteningRank K V S (⨂ₜ[K] i, m i) ≤ 1 := by
  rw [subsetFlatteningRank_def, subsetSplitEquiv_tprod, TensorProduct.tmulRank_le_iff,
    TensorProduct.hasTmulRankAtMost_iff]
  exact ⟨fun _ ↦ ⨂ₜ[K] j : S, m j, fun _ ↦ ⨂ₜ[K] k : (Sᶜ : Set ι), m k, by simp⟩

/-- Symmetry of `PiTensorProduct.subsetFlatteningRank` under set complementation `S ↦ Sᶜ`. -/
@[simp] theorem subsetFlatteningRank_compl (S : Set ι) (T : ⨂[K] i, V i) :
    subsetFlatteningRank K V Sᶜ T = subsetFlatteningRank K V S T := by
  rw [subsetFlatteningRank_def, subsetFlatteningRank_def]
  let ec : (Sᶜᶜ : Set ι) ≃ S :=
    ⟨fun x ↦ ⟨x.1, not_not.mp x.2⟩, fun x ↦ ⟨x.1, not_not.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₂ := reindex K (fun k : (Sᶜᶜ : Set ι) ↦ V k) ec
  have H : (TensorProduct.comm K (⨂[K] j : (Sᶜ : Set ι), V j) (⨂[K] j : S, V j)).toLinearMap ∘ₗ
      (TensorProduct.congr (LinearEquiv.refl K _) e₂).toLinearMap ∘ₗ
        (subsetSplitEquiv K V Sᶜ).toLinearMap = (subsetSplitEquiv K V S).toLinearMap := by
    ext m; simp [e₂, ec]
  have hsplit := LinearMap.congr_fun H T
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hsplit
  rw [← hsplit, tmulRank_comm, tmulRank_congr]

/-- On a singleton `{j}`, `subsetFlatteningRank` coincides with `flatteningRank K V j T`. -/
theorem subsetFlatteningRank_singleton [DecidableEq ι] (j : ι) (T : ⨂[K] i, V i) :
    subsetFlatteningRank K V {j} T = flatteningRank K V j T := by
  have : Subsingleton ({j} : Set ι) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
  let e₁ := subsingletonEquiv (R := K) (s := fun i : ({j} : Set ι) ↦ V i) ⟨j, rfl⟩
  have H : (TensorProduct.congr e₁ (LinearEquiv.refl K _)).toLinearMap ∘ₗ
      (subsetSplitEquiv K V {j}).toLinearMap = (singleSlotInsertEquiv K V j).symm.toLinearMap := by
    ext m; simp [e₁]
  have hsplit := LinearMap.congr_fun H T
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hsplit
  have hmode : modeFlattening K V j T = TensorProduct.dualEvalLeft K (V j)
      (⨂[K] i : ({j}ᶜ : Set ι), V i) ((singleSlotInsertEquiv K V j).symm T) := by
    ext φ; rw [modeFlattening_def, TensorProduct.dualEvalLeft_def]
  rw [flatteningRank_def, hmode, ← TensorProduct.tmulRank_eq_finrank_range_dualEvalLeft,
    ← hsplit, tmulRank_congr, subsetFlatteningRank_def]

/-- Factorwise linear maps do not increase `subsetFlatteningRank`. -/
theorem subsetFlatteningRank_map_le {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (φ : ∀ i, V i →ₗ[K] W i) (S : Set ι) (T : ⨂[K] i, V i) :
    subsetFlatteningRank K W S (PiTensorProduct.map φ T) ≤ subsetFlatteningRank K V S T := by
  rw [subsetFlatteningRank_def, subsetFlatteningRank_def]
  have H : (subsetSplitEquiv K W S).toLinearMap ∘ₗ PiTensorProduct.map φ =
      TensorProduct.map (PiTensorProduct.map fun j : S ↦ φ j)
        (PiTensorProduct.map fun k : (Sᶜ : Set ι) ↦ φ k) ∘ₗ
        (subsetSplitEquiv K V S).toLinearMap := by
    ext m; simp
  have hsplit : subsetSplitEquiv K W S (PiTensorProduct.map φ T) =
      TensorProduct.map (PiTensorProduct.map fun j : S ↦ φ j)
        (PiTensorProduct.map fun k : (Sᶜ : Set ι) ↦ φ k) (subsetSplitEquiv K V S T) := by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun H T
  rw [hsplit]
  exact tmulRank_map_le _ _ _

/-- Factorwise injective linear maps over a field preserve `subsetFlatteningRank`. -/
theorem subsetFlatteningRank_map_of_injective {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module K (W i)] {φ : ∀ i, V i →ₗ[K] W i} (hφ : ∀ i, Function.Injective (φ i))
    (S : Set ι) (T : ⨂[K] i, V i) :
    subsetFlatteningRank K W S (PiTensorProduct.map φ T) = subsetFlatteningRank K V S T := by
  choose ψ hψ using fun i ↦ (φ i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hφ i))
  refine le_antisymm (subsetFlatteningRank_map_le φ S T) ?_
  have hret : PiTensorProduct.map ψ (PiTensorProduct.map φ T) = T := by
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
      show (fun i ↦ (ψ i).comp (φ i)) = fun _ ↦ LinearMap.id from funext hψ,
      PiTensorProduct.map_id, LinearMap.id_apply]
  calc subsetFlatteningRank K V S T
      = subsetFlatteningRank K V S (PiTensorProduct.map ψ (PiTensorProduct.map φ T)) := by rw [hret]
    _ ≤ subsetFlatteningRank K W S (PiTensorProduct.map φ T) := subsetFlatteningRank_map_le ψ S _

/-- Factorwise linear equivalences preserve `subsetFlatteningRank`. -/
@[simp] theorem subsetFlatteningRank_map_equiv {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module K (W i)] (e : ∀ i, V i ≃ₗ[K] W i) (S : Set ι) (T : ⨂[K] i, V i) :
    subsetFlatteningRank K W S (PiTensorProduct.map (fun i ↦ (e i).toLinearMap) T) =
      subsetFlatteningRank K V S T :=
  subsetFlatteningRank_map_of_injective (fun i ↦ (e i).injective) S T

/-- Braided slot reindexing `braidCongr` transports `subsetFlatteningRank` from `S` to `e '' S`. -/
theorem subsetFlatteningRank_braidCongr {κ : Type*} {M : κ → Type*} [∀ k, AddCommGroup (M k)]
    [∀ k, Module K (M k)] (e : κ ≃ ι) (ϕ : ∀ i : ι, M (e.symm i) ≃ₗ[K] V i) (S : Set κ)
    (T : ⨂[K] k, M k) : subsetFlatteningRank K V (e '' S) (braidCongr K M V e.symm ϕ T) =
      subsetFlatteningRank K M S T := by
  rw [subsetFlatteningRank_def, subsetFlatteningRank_def]
  let eS : (e '' S : Set ι) ≃ S :=
    ⟨fun x ↦ ⟨e.symm x.1, by rcases x.2 with ⟨k, hk, hek⟩; simpa [← hek] using hk⟩,
     fun y ↦ ⟨e y.1, ⟨y.1, y.2, rfl⟩⟩,
     fun x ↦ Subtype.ext (e.apply_symm_apply x.1), fun y ↦ Subtype.ext (e.symm_apply_apply y.1)⟩
  let eC : ((e '' S)ᶜ : Set ι) ≃ (Sᶜ : Set κ) :=
    ⟨fun x ↦ ⟨e.symm x.1, fun h ↦ x.2 ⟨e.symm x.1, h, e.apply_symm_apply x.1⟩⟩,
     fun y ↦ ⟨e y.1, fun ⟨k, hk, hek⟩ ↦ y.2 (e.injective hek ▸ hk)⟩,
     fun x ↦ Subtype.ext (e.apply_symm_apply x.1), fun y ↦ Subtype.ext (e.symm_apply_apply y.1)⟩
  let φ₁ := braidCongr K (fun j : S ↦ M j.1) (fun j : (e '' S : Set ι) ↦ V j.1) eS fun j ↦ ϕ j.1
  let φ₂ := braidCongr K (fun k : (Sᶜ : Set κ) ↦ M k.1) (fun k : ((e '' S)ᶜ : Set ι) ↦ V k.1) eC
    fun k ↦ ϕ k.1
  have H : (subsetSplitEquiv K V (e '' S)).toLinearMap ∘ₗ
      (braidCongr K M V e.symm ϕ).toLinearMap =
      (TensorProduct.congr φ₁ φ₂).toLinearMap ∘ₗ (subsetSplitEquiv K M S).toLinearMap := by
    ext m; simp [φ₁, φ₂, eS, eC]
  have hsplit := LinearMap.congr_fun H T
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hsplit
  rw [hsplit, tmulRank_congr]

/-- Over a finite subset of finite-dimensional factors, `subsetFlatteningRank K V S T` is at most
`∏ᶠ j ∈ S, Module.finrank K (V j)`. -/
theorem subsetFlatteningRank_le_finprod_finrank (S : Set ι) [Finite S]
    [∀ j : S, FiniteDimensional K (V j)] (T : ⨂[K] i, V i) :
    subsetFlatteningRank K V S T ≤ ∏ᶠ j ∈ S, Module.finrank K (V j) := by
  classical
  cases nonempty_fintype S
  have hle : subsetFlatteningRank K V S T ≤ ∏ j : S, Module.finrank K (V j) := by
    rw [subsetFlatteningRank_eq_finrank_range]
    exact (LinearMap.finrank_range_le _).trans_eq
      (by rw [Subspace.dual_finrank_eq, finrank_piTensorProduct])
  rw [finprod_mem_eq_finite_toFinset_prod _ S.toFinite]
  exact hle.trans_eq (Finset.prod_bij (fun (j : S) _ ↦ j.1)
    (fun j _ ↦ S.toFinite.mem_toFinset.mpr j.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, S.toFinite.mem_toFinset.mp hi⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl))

/-- For a finite-dimensional slot `V j`, `subsetFlatteningRank K V {j} T ≤ Module.finrank K (V j)`.
-/
theorem subsetFlatteningRank_singleton_le_finrank (j : ι) [FiniteDimensional K (V j)]
    (T : ⨂[K] i, V i) : subsetFlatteningRank K V {j} T ≤ Module.finrank K (V j) := by
  have : ∀ k : ({j} : Set ι), FiniteDimensional K (V k) := by rintro ⟨k, rfl⟩; infer_instance
  simpa using subsetFlatteningRank_le_finprod_finrank (K := K) (V := V) {j} T

end SubsetFlatteningRankAPI

end PiTensorProduct

/-! ### Determinantal rank loci and normed Zariski comparison -/

namespace Module

section DeterminantalRankLoci

variable {K M W₁ W₂ : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [AddCommGroup W₁] [Module K W₁] [FiniteDimensional K W₁]
  [AddCommGroup W₂] [Module K W₂] [FiniteDimensional K W₂]

/-- **Determinantal Zariski closedness of upper-bounded operator rank loci.** -/
theorem isClosed_zariski_finrank_range_le (L : M →ₗ[K] W₁ →ₗ[K] W₂) (r : ℕ) :
    @IsClosed M (zariskiTopology K M) {x : M | Module.finrank K (LinearMap.range (L x)) ≤ r} := by
  let _ : TopologicalSpace M := zariskiTopology K M
  let bM := Module.finBasis K M
  let b₁ := Module.finBasis K W₁
  let b₂ := Module.finBasis K W₂
  -- Step 1: Represent `x ↦ L x` as a matrix `Apoly` of homogeneous linear polynomials.
  let Apoly : Matrix (Fin (Module.finrank K W₂)) (Fin (Module.finrank K W₁))
      (MvPolynomial (Fin (Module.finrank K M)) K) :=
    Matrix.of fun i j ↦
      ∑ s, MvPolynomial.C (LinearMap.toMatrix b₁ b₂ (L (bM s)) i j) * MvPolynomial.X s
  have hA (x : M) :
      Apoly.map (MvPolynomial.eval (bM.equivFun x)) = LinearMap.toMatrix b₁ b₂ (L x) := by
    ext i j
    simp only [Apoly, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    conv_rhs => rw [← bM.sum_equivFun x]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  -- Step 2: Express `{x | finrank (range (L x)) ≤ r}` as the common vanishing locus of
  -- `(r + 1) × (r + 1)` minors of `Apoly`.
  rw [show {x : M | Module.finrank K (LinearMap.range (L x)) ≤ r} =
      ⋂ (f : Fin (r + 1) ↪ Fin (Module.finrank K W₂))
        (g : Fin (r + 1) ↪ Fin (Module.finrank K W₁)),
        {x : M | MvPolynomial.eval (bM.equivFun x) ((Apoly.submatrix f g).det) ≠ 0}ᶜ by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, not_not,
      ← LinearMap.rank_toMatrix (L x) b₁ b₂, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ by rw [← hA x, RingHom.map_det]; rfl]
  exact isClosed_iInter fun f ↦ isClosed_iInter fun g ↦
    (isOpen_zariski_principal bM (Apoly.submatrix f g).det).isClosed_compl

/-- **Zariski openness of lower-bounded operator rank loci.** -/
theorem isOpen_zariski_le_finrank_range (L : M →ₗ[K] W₁ →ₗ[K] W₂) (r : ℕ) :
    @IsOpen M (zariskiTopology K M) {x : M | r ≤ Module.finrank K (LinearMap.range (L x))} := by
  let _ : TopologicalSpace M := zariskiTopology K M
  rcases r with _ | k
  · simp [isOpen_univ]
  · rw [show {x : M | k + 1 ≤ Module.finrank K (LinearMap.range (L x))} =
        {x : M | Module.finrank K (LinearMap.range (L x)) ≤ k}ᶜ by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega]
    exact (isClosed_zariski_finrank_range_le L k).isOpen_compl

/-- When `r = Module.finrank K W₁`, `{x | finrank K (range (L x)) = r}` is Zariski-open in `M`. -/
theorem isOpen_zariski_finrank_range_eq_of_eq_left (L : M →ₗ[K] W₁ →ₗ[K] W₂) {r : ℕ}
    (hr : r = Module.finrank K W₁) :
    @IsOpen M (zariskiTopology K M) {x : M | Module.finrank K (LinearMap.range (L x)) = r} := by
  subst hr
  rw [show {x : M | Module.finrank K (LinearMap.range (L x)) = Module.finrank K W₁} =
      {x : M | Module.finrank K W₁ ≤ Module.finrank K (LinearMap.range (L x))} by
    ext x; exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (LinearMap.finrank_range_le (L x)) h⟩]
  exact isOpen_zariski_le_finrank_range L _

/-- When `r = Module.finrank K W₂`, `{x | finrank K (range (L x)) = r}` is Zariski-open in `M`. -/
theorem isOpen_zariski_finrank_range_eq_of_eq_right (L : M →ₗ[K] W₁ →ₗ[K] W₂) {r : ℕ}
    (hr : r = Module.finrank K W₂) :
    @IsOpen M (zariskiTopology K M) {x : M | Module.finrank K (LinearMap.range (L x)) = r} := by
  subst hr
  rw [show {x : M | Module.finrank K (LinearMap.range (L x)) = Module.finrank K W₂} =
      {x : M | Module.finrank K W₂ ≤ Module.finrank K (LinearMap.range (L x))} by
    ext x; exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (Submodule.finrank_le _) h⟩]
  exact isOpen_zariski_le_finrank_range L _

end DeterminantalRankLoci

section NormedZariskiComparison

variable {K M : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup M] [NormedSpace K M] [FiniteDimensional K M]

/-- Over a complete nontrivially normed field `K`, every Zariski-closed subset of `M` is closed. -/
theorem isClosed_of_isClosed_zariski [CompleteSpace K] {C : Set M}
    (hC : @IsClosed M (zariskiTopology K M) C) : IsClosed C := by
  let b := Module.finBasis K M
  rw [zariskiTopology_def] at hC
  obtain ⟨S, hS, rfl⟩ := (@isClosed_induced_iff M (Fin (Module.finrank K M) → K)
    (AlgebraicGeometry.affineZariskiTopology K _) C b.equivFun).mp hC
  obtain ⟨I, rfl⟩ := AlgebraicGeometry.isClosed_affineZariski_iff.mp hS
  refine (show IsClosed (MvPolynomial.zeroLocus K I) by
    rw [show MvPolynomial.zeroLocus K I =
        ⋂ p ∈ I, (fun y : Fin (Module.finrank K M) → K ↦ MvPolynomial.eval y p) ⁻¹' {0} by
      ext y; simp [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]]
    exact isClosed_biInter fun p _ ↦ isClosed_singleton.preimage
      (MvPolynomial.continuous_eval p)).preimage (continuous_equivFun_basis b)

/-- Over a complete nontrivially normed field `K`, every Zariski-open subset of `M` is open. -/
theorem isOpen_of_isOpen_zariski [CompleteSpace K] {U : Set M}
    (hU : @IsOpen M (zariskiTopology K M) U) : IsOpen U :=
  isClosed_compl_iff.mp (isClosed_of_isClosed_zariski (@IsOpen.isClosed_compl M
    (zariskiTopology K M) U hU))

/-- Over any nontrivially normed field `K`, every nonempty Zariski-open `U ⊆ M` is dense. -/
theorem dense_of_isOpen_zariski_nonempty {U : Set M}
    (hU : @IsOpen M (zariskiTopology K M) U) (hne : U.Nonempty) : Dense U := by
  rw [dense_iff_inter_open]
  intro V hV ⟨v₀, hv₀⟩
  let b := Module.finBasis K M
  have hW_open : IsOpen (b.equivFun.symm ⁻¹' V) := hV.preimage (by
    rw [show (b.equivFun.symm : (Fin (Module.finrank K M) → K) → M) =
      fun y ↦ ∑ i, y i • b i from funext b.equivFun_symm_apply]; fun_prop)
  have hW_dense := MvPolynomial.dense_affineZariski_of_nonempty_interior
    (S := b.equivFun.symm ⁻¹' V)
    (by rw [hW_open.interior_eq]; exact ⟨b.equivFun v₀, by simpa using hv₀⟩)
  rw [zariskiTopology_def] at hU
  obtain ⟨U₀, hU₀, rfl⟩ := (@isOpen_induced_iff M (Fin (Module.finrank K M) → K)
    (AlgebraicGeometry.affineZariskiTopology K _) U b.equivFun).mp hU
  obtain ⟨u₀, hu₀⟩ := hne
  let _ : TopologicalSpace (Fin (Module.finrank K M) → K) :=
    AlgebraicGeometry.affineZariskiTopology K _
  obtain ⟨y, hyU, hyV⟩ := Dense.inter_open_nonempty hW_dense U₀ hU₀ ⟨b.equivFun u₀, hu₀⟩
  exact ⟨b.equivFun.symm y, hyV, show b.equivFun (b.equivFun.symm y) ∈ U₀ by
    rwa [b.equivFun.apply_symm_apply]⟩

end NormedZariskiComparison

end Module

/-! ### Zariski continuity and range irreducibility of multilinear maps -/

namespace MultilinearMap

section ZariskiContinuity

variable {K ι : Type*} [Field K] [Finite ι]
  {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, FiniteDimensional K (M i)]
  {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]

/-- Every `K`-multilinear map `f : MultilinearMap K M N` over a finite index type `ι` between
finite-dimensional `K`-vector spaces is continuous for `Module.zariskiTopology`. -/
theorem continuous_zariski (f : MultilinearMap (RingHom.id K) M N) :
    @Continuous (∀ i, M i) N (Module.zariskiTopology K (∀ i, M i))
      (Module.zariskiTopology K N) f := by
  classical
  cases nonempty_fintype ι
  -- Step 1: Identify `∀ i, M i` with `σ → K` via factorwise finite bases.
  let bM : ∀ i, Module.Basis (Fin (Module.finrank K (M i))) K (M i) := fun i ↦ Module.finBasis K _
  let bN := Module.finBasis K N
  let σ := Σ i : ι, Fin (Module.finrank K (M i))
  let eM : (∀ i, M i) ≃ₗ[K] (σ → K) :=
    { toFun := fun m p ↦ (bM p.1).equivFun (m p.1) p.2
      invFun := fun y i ↦ (bM i).equivFun.symm (fun k ↦ y ⟨i, k⟩)
      left_inv := fun m ↦ funext fun i ↦ (bM i).equivFun.symm_apply_apply (m i)
      right_inv := fun y ↦ funext fun ⟨i, k⟩ ↦
        congrFun ((bM i).equivFun.apply_symm_apply (fun j ↦ y ⟨i, j⟩)) k
      map_add' := fun _ _ ↦ by ext p; simp
      map_smul' := fun _ _ ↦ by ext p; simp }
  -- Step 2: Express `f` in coordinates as a family of multilinear polynomials `P`.
  let P : Fin (Module.finrank K N) → MvPolynomial σ K := fun t ↦
    ∑ g : (∀ i, Fin (Module.finrank K (M i))),
      MvPolynomial.C (bN.equivFun (f fun i ↦ bM i (g i)) t) * ∏ i : ι, MvPolynomial.X ⟨i, g i⟩
  have hpoly : ∀ y : σ → K, bN.equivFun (f (eM.symm y)) = fun t ↦ MvPolynomial.aeval y (P t) := by
    intro y; ext t
    rw [show eM.symm y = fun i ↦ ∑ k, y ⟨i, k⟩ • bM i k from
      funext fun i ↦ (bM i).equivFun_symm_apply (fun k ↦ y ⟨i, k⟩),
      f.map_sum_finset, _root_.map_sum, Finset.sum_apply, MvPolynomial.aeval_eq_eval]
    simp only [P, _root_.map_sum, _root_.map_mul, MvPolynomial.eval_C, _root_.map_prod,
      MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [f.map_smul_univ, _root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    simp only [RingHom.id_apply]
  -- Step 3: Conclude Zariski continuity via polynomial preservation of Zariski closures.
  let _ : TopologicalSpace (∀ i, M i) := Module.zariskiTopology K (∀ i, M i)
  let _ : TopologicalSpace N := Module.zariskiTopology K N
  let _ : TopologicalSpace (σ → K) := AlgebraicGeometry.affineZariskiTopology K σ
  let _ : TopologicalSpace (Fin (Module.finrank K N) → K) :=
    AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K N))
  have hP_cont : Continuous (fun y : σ → K ↦ fun t ↦ MvPolynomial.aeval y (P t)) := by
    rw [continuous_iff_image_closure_subset_closure_image]; intro S
    rw [AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure,
      AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure]
    exact MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image P S
  rw [show (f : (∀ i, M i) → N) =
      bN.equivFun.symm ∘ (fun y : σ → K ↦ fun t ↦ MvPolynomial.aeval y (P t)) ∘ eM by
    ext m; rw [Function.comp_apply, Function.comp_apply, ← hpoly (eM m), eM.symm_apply_apply,
      bN.equivFun.symm_apply_apply]]
  exact (Module.zariskiHomeomorph bN.equivFun).symm.continuous.comp
    (hP_cont.comp (Module.zariskiHomeomorph eM).continuous)

/-- Over an infinite field `K`, `Set.range f` is irreducible in `Module.zariskiTopology K N`. -/
theorem isIrreducible_zariski_range [Infinite K] (f : MultilinearMap (RingHom.id K) M N) :
    @IsIrreducible N (Module.zariskiTopology K N) (Set.range f) := by
  let _ : TopologicalSpace (∀ i, M i) := Module.zariskiTopology K (∀ i, M i)
  let _ : TopologicalSpace N := Module.zariskiTopology K N
  have : IrreducibleSpace (∀ i, M i) := Module.irreducibleSpace_zariski
  simpa only [Set.image_univ] using
    (IrreducibleSpace.isIrreducible_univ (X := ∀ i, M i)).image f f.continuous_zariski.continuousOn

end ZariskiContinuity

end MultilinearMap

/-! ### Carlini--Kleppe realizability theorem and effective multilinear rank genericity -/

namespace PiTensorProduct

section CarliniKleppeHelpers

private lemma dualEvalLeft_injective {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] : Function.Injective (TensorProduct.dualEvalLeft K X Y) := by
  intro z₁ z₂ h
  have h0 : TensorProduct.dualEvalLeft K X Y (z₁ - z₂) = 0 := by
    rw [sub_eq_add_neg, ← one_smul K z₂, ← neg_smul, TensorProduct.dualEvalLeft_add,
      TensorProduct.dualEvalLeft_smul, h]; ext φ; simp
  have hrank : TensorProduct.tmulRank K X Y (z₁ - z₂) = 0 := by
    rw [TensorProduct.tmulRank_eq_finrank_range_dualEvalLeft, h0, LinearMap.range_zero, finrank_bot]
  exact sub_eq_zero.mp (TensorProduct.tmulRank_eq_zero_iff.mp hrank)

private lemma subsetFlatteningRank_singleton_le_finprod_compl {K ι : Type*} [Field K] [Finite ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (T : ⨂[K] i, V i) (i : ι) :
    subsetFlatteningRank K V {i} T ≤ ∏ᶠ j ∈ ({i}ᶜ : Set ι), subsetFlatteningRank K V {j} T := by
  classical
  cases nonempty_fintype ι
  -- Step 1: Identify each complement-of-complement flattening image with a subspace `W j ≤ V j`.
  have hsub (j : ι) : Subsingleton (({j}ᶜ)ᶜ : Set ι) :=
    ⟨fun a b ↦ Subtype.ext ((not_not.mp a.2).trans (not_not.mp b.2).symm)⟩
  let ej (j : ι) := subsingletonEquiv (R := K) (s := fun l : (({j}ᶜ)ᶜ : Set ι) ↦ V l) ⟨j, by simp⟩
  let W (j : ι) :=
    Submodule.map (ej j).toLinearMap (LinearMap.range (subsetFlattening K V ({j}ᶜ) T))
  have hfinW (j : ι) : FiniteDimensional K (W j) := by
    have := finiteDimensional_range_subsetFlattening ({j}ᶜ) T; exact Module.Finite.map _ _
  have hdimW (j : ι) : Module.finrank K (W j) = subsetFlatteningRank K V {j} T := by
    rw [← subsetFlatteningRank_compl, subsetFlatteningRank_eq_finrank_range]
    exact LinearEquiv.finrank_map_eq (ej j) _
  -- Step 2: Project `V j` onto `W j` and show each single-slot projector `q j` fixes `T`.
  choose C hC using fun j ↦ (W j).exists_isCompl
  let p (j : ι) : V j →ₗ[K] W j := Submodule.projectionOnto (W j) (C j) (hC j)
  let q (j : ι) : V j →ₗ[K] V j := (W j).subtype.comp (p j)
  have hq_fix (j : ι) {v : V j} (hv : v ∈ W j) : q j v = v := by
    simpa [q, p] using congrArg Subtype.val (Submodule.projectionOnto_apply_left (hC j) ⟨v, hv⟩)
  have hsingle (j : ι) :
      PiTensorProduct.map (fun k ↦ if k = j then q k else LinearMap.id) T = T := by
    let X := ⨂[K] k : ({j}ᶜ : Set ι), V k
    let Φ := (subsetSplitEquiv K V ({j}ᶜ)).trans (LinearEquiv.lTensor X (ej j))
    apply Φ.injective
    have H : Φ.toLinearMap ∘ₗ PiTensorProduct.map (fun k ↦ if k = j then q k else LinearMap.id) =
        TensorProduct.map LinearMap.id (q j) ∘ₗ Φ.toLinearMap := by
      ext m
      simp only [Φ, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.trans_apply, map_tprod, subsetSplitEquiv_tprod,
        LinearEquiv.lTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
      exact congrArg₂ _ (by congr 1; funext ⟨k, hk⟩; simp [show k ≠ j by simpa using hk])
        (by simp [ej])
    rw [show Φ (PiTensorProduct.map _ T) = TensorProduct.map LinearMap.id (q j) (Φ T) from
      LinearMap.congr_fun H T]
    apply dualEvalLeft_injective; ext φ
    have heval_map : ∀ z : X ⊗[K] V j,
        TensorProduct.dualEvalLeft K X (V j) (TensorProduct.map LinearMap.id (q j) z) φ =
          q j (TensorProduct.dualEvalLeft K X (V j) z φ) := fun z ↦
      TensorProduct.inductionOn z (fun _ _ ↦ by simp) (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])
    have hcomm : ∀ w : X ⊗[K] (⨂[K] l : (({j}ᶜ)ᶜ : Set ι), V l),
        (ej j) (TensorProduct.dualEvalLeft K X _ w φ) =
          TensorProduct.dualEvalLeft K X (V j) (LinearEquiv.lTensor X (ej j) w) φ := fun w ↦
      TensorProduct.inductionOn w (fun _ _ ↦ by simp) (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])
    rw [heval_map]
    exact hq_fix j
      ⟨subsetFlattening K V ({j}ᶜ) T φ, ⟨φ, rfl⟩, hcomm (subsetSplitEquiv K V ({j}ᶜ) T)⟩
  -- Step 3: Compose the slot projections across `Finset.univ` to lift `T` to `⨂[K] j, W j`.
  have hcomp_all : ∀ s : Finset ι,
      PiTensorProduct.map (fun k ↦ if k ∈ s then q k else LinearMap.id) T = T := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [PiTensorProduct.map_id]
    | insert j s hjs ih =>
      rw [show (fun k ↦ if k ∈ insert j s then q k else LinearMap.id) =
          fun k ↦ (if k ∈ s then q k else LinearMap.id).comp (if k = j then q k else LinearMap.id)
        by ext k v; by_cases hkj : k = j <;> simp [hkj, hjs],
        PiTensorProduct.map_comp, LinearMap.comp_apply, hsingle j, ih]
  let T₀ : ⨂[K] j, W j := PiTensorProduct.map p T
  have hT₀ : PiTensorProduct.map (fun j ↦ (W j).subtype) T₀ = T := by
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    simpa [q] using hcomp_all Finset.univ
  calc subsetFlatteningRank K V {i} T
      = subsetFlatteningRank K V {i} (PiTensorProduct.map (fun j ↦ (W j).subtype) T₀) := by rw [hT₀]
    _ ≤ subsetFlatteningRank K (fun j ↦ W j) {i} T₀ := subsetFlatteningRank_map_le _ _ _
    _ = subsetFlatteningRank K (fun j ↦ W j) ({i}ᶜ) T₀ := (subsetFlatteningRank_compl _ _).symm
    _ ≤ ∏ᶠ j ∈ ({i}ᶜ : Set ι), Module.finrank K (W j) :=
        subsetFlatteningRank_le_finprod_finrank ({i}ᶜ) T₀
    _ = ∏ᶠ j ∈ ({i}ᶜ : Set ι), subsetFlatteningRank K V {j} T :=
        finprod_mem_congr rfl fun j _ ↦ hdimW j

private lemma exists_coord_tensor_of_sorted_fin_succ_succ (K : Type*) [Field K] {q : ℕ}
    (d : Fin (q + 2) → ℕ) (hmono : Monotone d) (hd : ∀ j, 1 ≤ d j)
    (hprod : ∀ j : Fin (q + 2), d j ≤ ∏ k ∈ ({j}ᶜ : Finset (Fin (q + 2))), d k) :
    ∃ T : ⨂[K] j : Fin (q + 2), (Fin (d j) → K),
      ∀ j : Fin (q + 2), subsetFlatteningRank K (fun i ↦ Fin (d i) → K) {j} T = d j := by
  classical
  -- Step 1: Extend the modular-wrapping injection `u₀ : Fin Dprev ↪ P` to `u : Fin Dlast → P`.
  let lastIdx : Fin (q + 2) := Fin.last (q + 1)
  let Dlast := d lastIdx
  let Dprev := d (Fin.castSucc (Fin.last q))
  let P := ∀ k : Fin (q + 1), Fin (d (Fin.castSucc k))
  have hprev_le_last : Dprev ≤ Dlast := hmono (Fin.le_last _)
  have hlast_le_P : Dlast ≤ Fintype.card P := by
    have hcard : Fintype.card P = ∏ k ∈ ({lastIdx}ᶜ : Finset (Fin (q + 2))), d k := by
      rw [Fintype.card_pi]; simp only [Fintype.card_fin]
      rw [show ({lastIdx}ᶜ : Finset (Fin (q + 2))) = Finset.univ.map Fin.castSuccEmb by
        ext j
        simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_map, Finset.mem_univ,
          Fin.castSuccEmb_apply, true_and, lastIdx]
        exact ⟨fun hj ↦ ⟨j.castPred hj, Fin.castSucc_castPred j hj⟩,
          fun ⟨k, hk⟩ ↦ hk ▸ Fin.castSucc_ne_last k⟩, Finset.prod_map]
      rfl
    exact hcard ▸ hprod lastIdx
  let u₀ : Fin Dprev ↪ P :=
    { toFun := fun t k ↦ ⟨t.1 % d (Fin.castSucc k),
        Nat.mod_lt t.1 (Nat.pos_of_ne_zero (by have := hd (Fin.castSucc k); omega))⟩
      inj' := fun t₁ t₂ ht ↦ by
        have hlast := congrArg Fin.val (congrFun ht (Fin.last q))
        dsimp only at hlast
        rw [Nat.mod_eq_of_lt t₁.2, Nat.mod_eq_of_lt t₂.2] at hlast
        exact Fin.ext hlast }
  let A : Finset P := Finset.univ.map u₀
  have hcard_sdiff : Dlast - Dprev ≤ (Finset.univ \ A : Finset P).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; simp [A]; omega
  let eCompl : Fin ((Finset.univ \ A : Finset P).card) ≃ ↥(Finset.univ \ A : Finset P) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let u : Fin Dlast → P := fun t ↦
    if ht : t.1 < Dprev then u₀ ⟨t.1, ht⟩ else (eCompl ⟨t.1 - Dprev, by omega⟩).1
  have hu_inj : Function.Injective u := fun t₁ t₂ ht ↦ by
    by_cases h₁ : t₁.1 < Dprev <;> by_cases h₂ : t₂.1 < Dprev <;>
      simp only [u, h₁, h₂, ↓reduceDIte] at ht
    · exact Fin.ext (by simpa using congrArg (fun x : Fin Dprev ↦ x.1) (u₀.injective ht))
    · exact False.elim ((Finset.mem_sdiff.mp (eCompl ⟨t₂.1 - Dprev, by omega⟩).2).2
        (ht ▸ Finset.mem_map_of_mem u₀ (Finset.mem_univ _)))
    · exact False.elim ((Finset.mem_sdiff.mp (eCompl ⟨t₁.1 - Dprev, by omega⟩).2).2
        (ht.symm ▸ Finset.mem_map_of_mem u₀ (Finset.mem_univ _)))
    · have heq := congrArg (fun x : Fin ((Finset.univ \ A : Finset P).card) ↦ x.1)
        (eCompl.injective (Subtype.ext ht))
      dsimp only at heq
      exact Fin.ext (by omega)
  -- Step 2: Assemble `T₀` and isolate each basis vector in `LinearMap.range (Ψ i)`.
  let V₀ : Fin (q + 2) → Type _ := fun j ↦ Fin (d j) → K
  let idx (t : Fin Dlast) : ∀ j : Fin (q + 2), Fin (d j) := Fin.lastCases t (fun k ↦ u t k)
  let T₀ : ⨂[K] j : Fin (q + 2), V₀ j := ∑ t : Fin Dlast, ⨂ₜ[K] j, Pi.single (idx t j) (1 : K)
  have hsub (i : Fin (q + 2)) : Subsingleton (({i}ᶜ)ᶜ : Set (Fin (q + 2))) :=
    ⟨fun a b ↦ Subtype.ext ((not_not.mp a.2).trans (not_not.mp b.2).symm)⟩
  let ej (i : Fin (q + 2)) :=
    subsingletonEquiv (R := K) (s := fun l : (({i}ᶜ)ᶜ : Set (Fin (q + 2))) ↦ V₀ l) ⟨i, by simp⟩
  let Ψ (i : Fin (q + 2)) := (ej i).toLinearMap.comp (subsetFlattening K V₀ ({i}ᶜ) T₀)
  have hΨ_isolate : ∀ (i : Fin (q + 2)) (t₀ : Fin Dlast),
      (∀ t : Fin Dlast, t ≠ t₀ → ∃ l : ({i}ᶜ : Set (Fin (q + 2))), idx t₀ l.1 ≠ idx t l.1) →
      (Pi.single (idx t₀ i) (1 : K) : V₀ i) ∈ LinearMap.range (Ψ i) := fun i t₀ hiso ↦ by
    let x : ∀ l : ({i}ᶜ : Set (Fin (q + 2))), Fin (d l) := fun l ↦ idx t₀ l.1
    refine ⟨(LinearMap.proj x).comp
      (piFunEquiv (R := K) (fun l : ({i}ᶜ : Set _) ↦ Fin (d l))).toLinearMap, ?_⟩
    simp only [Ψ, ej, T₀, map_sum, LinearMap.sum_apply, LinearMap.comp_apply,
      subsetFlattening_tprod, map_smul, LinearEquiv.coe_coe, subsingletonEquiv_apply_tprod,
      LinearMap.proj_apply, piFunEquiv_tprod_apply]
    rw [Finset.sum_eq_single t₀]
    · simp [x]
    · intro t _ htt₀
      obtain ⟨l₀, hl₀⟩ := hiso t htt₀
      rw [Finset.prod_eq_zero (Finset.mem_univ l₀) (Pi.single_eq_of_ne hl₀ 1), zero_smul]
    · intro ht₀
      exact (ht₀ (Finset.mem_univ t₀)).elim
  -- Step 3: Verify surjectivity of `Ψ j` in both the last mode and earlier modes `Fin.castSucc k₀`.
  refine ⟨T₀, fun j ↦ le_antisymm
    (by simpa [V₀, Module.finrank_fin_fun] using
      subsetFlatteningRank_singleton_le_finrank (K := K) (V := V₀) j T₀) ?_⟩
  rw [← subsetFlatteningRank_compl, subsetFlatteningRank_eq_finrank_range,
    ← LinearEquiv.finrank_map_eq (ej j), ← LinearMap.range_comp]
  change d j ≤ Module.finrank K (LinearMap.range (Ψ j))
  suffices hsurj : LinearMap.range (Ψ j) = ⊤ by rw [hsurj, finrank_top]; simp [V₀]
  rw [eq_top_iff]
  refine (show ⊤ ≤ Submodule.span K (Set.range fun a : Fin (d j) ↦ Pi.single a (1 : K)) from
    fun v _ ↦ by
      rw [show v = ∑ a : Fin (d j), v a • Pi.single a (1 : K) by ext b; simp [Pi.single_apply]]
      exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    ).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨a, rfl⟩
  refine Fin.lastCases (motive := fun i : Fin (q + 2) ↦
      ∀ a : Fin (d i), (Pi.single a (1 : K) : V₀ i) ∈ LinearMap.range (Ψ i)) (?_) (?_) j a
  · intro a
    simpa [idx, lastIdx] using hΨ_isolate lastIdx a fun t hta ↦ by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp (fun h ↦ hta (hu_inj h) : u t ≠ u a)
      exact ⟨⟨Fin.castSucc k, Fin.castSucc_ne_last k⟩, by simpa [idx] using hk.symm⟩
  · intro k₀ a
    have ha_prev : a.1 < Dprev :=
      lt_of_lt_of_le a.2 (hmono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last k₀)))
    let t₀ : Fin Dlast := ⟨a.1, lt_of_lt_of_le ha_prev hprev_le_last⟩
    have hidx_a : idx t₀ (Fin.castSucc k₀) = a := by
      simp only [idx, Fin.lastCases_castSucc, u]
      split_ifs with h
      · exact Fin.ext (Nat.mod_eq_of_lt a.2)
      · exact (h ha_prev).elim
    rw [← hidx_a]
    exact hΨ_isolate (Fin.castSucc k₀) t₀ fun t htt₀ ↦
      ⟨⟨lastIdx, (Fin.castSucc_ne_last k₀).symm⟩, by simpa [idx, lastIdx] using htt₀.symm⟩

private lemma exists_coord_tensor_of_sorted_fin (K : Type*) [Field K] :
    ∀ {m : ℕ} (d : Fin m → ℕ), Monotone d → (∀ j, 1 ≤ d j) →
      (∀ j : Fin m, d j ≤ ∏ k ∈ ({j}ᶜ : Finset (Fin m)), d k) →
      ∃ T : ⨂[K] j : Fin m, (Fin (d j) → K),
        ∀ j : Fin m, subsetFlatteningRank K (fun i ↦ Fin (d i) → K) {j} T = d j
  | 0, _, _, _, _ => ⟨0, fun j ↦ Fin.elim0 j⟩
  | 1, d, _, hd, hprod => by
    have hd0 : d 0 = 1 := by
      have h1 := hd 0; have hle := hprod 0
      rw [show ({(0 : Fin 1)}ᶜ : Finset (Fin 1)) = ∅ by decide, Finset.prod_empty] at hle
      omega
    let v : ∀ j : Fin 1, Fin (d j) → K := fun j ↦ Pi.single ⟨0, hd j⟩ (1 : K)
    refine ⟨⨂ₜ[K] j, v j, fun j ↦ ?_⟩
    fin_cases j
    have hne : (⨂ₜ[K] i : Fin 1, v i) ≠ 0 := tprod_ne_zero_pi_tensor_product fun i hz ↦
      (one_ne_zero (α := K)) (by simpa [v] using congrFun hz ⟨0, hd i⟩)
    have hpos :
        1 ≤ subsetFlatteningRank K (fun i ↦ Fin (d i) → K) {(0 : Fin 1)} (⨂ₜ[K] i, v i) :=
      Nat.one_le_iff_ne_zero.mpr ((subsetFlatteningRank_eq_zero_iff _ _).not.mpr hne)
    have hle1 := subsetFlatteningRank_tprod_le_one (K := K) (V := fun i : Fin 1 ↦ Fin (d i) → K)
      {(0 : Fin 1)} v
    change subsetFlatteningRank K (fun i ↦ Fin (d i) → K) {(0 : Fin 1)} (⨂ₜ[K] i, v i) = d 0
    omega
  | _ + 2, d, hmono, hd, hprod =>
    exists_coord_tensor_of_sorted_fin_succ_succ K d hmono hd hprod

end CarliniKleppeHelpers

section CarliniKleppe

variable {K ι : Type*} [Field K] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]

/-- **Carlini--Kleppe Theorem over an arbitrary field.** -/
theorem exists_subsetFlatteningRank_singleton_eq_iff [Finite ι] (r : ι → ℕ) :
    (∃ T : ⨂[K] i, V i, ∀ i, subsetFlatteningRank K V {i} T = r i) ↔
      (∀ i, r i ≤ Module.finrank K (V i)) ∧ (∀ i, r i ≤ ∏ᶠ j ∈ ({i}ᶜ : Set ι), r j) := by
  classical
  cases nonempty_fintype ι
  have hfinprod : ∀ (f : ι → ℕ) (i : ι),
      (∏ᶠ j ∈ ({i}ᶜ : Set ι), f j) = ∏ j ∈ ({i}ᶜ : Finset ι), f j := fun f i ↦ by
    rw [← Finset.coe_singleton, ← Finset.coe_compl, finprod_mem_coe_finset]
  -- Step 1: Necessity from dimension bounds and the complement product bound.
  refine ⟨fun ⟨T, hT⟩ ↦ ⟨fun i ↦ hT i ▸ subsetFlatteningRank_singleton_le_finrank i T, fun i ↦ by
      simpa only [hT] using subsetFlatteningRank_singleton_le_finprod_compl T i⟩,
    fun ⟨hdim, hprod⟩ ↦ ?_⟩
  -- Step 2: Handle the degenerate case where some `r i₀ = 0`, forcing all `r i = 0`.
  by_cases hzero : ∃ i₀, r i₀ = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hall0 : ∀ i, r i = 0 := fun i ↦ by
      by_cases hii₀ : i = i₀
      · exact hii₀ ▸ hi₀
      · have hle := hprod i; rw [hfinprod, Finset.prod_eq_zero (by simp [Ne.symm hii₀]) hi₀] at hle
        omega
    exact ⟨0, fun i ↦ by simp [hall0 i]⟩
  -- Step 3: For strictly positive `r`, sort indices, build a coordinate tensor, and embed into `V`.
  · have hr_pos : ∀ i, 1 ≤ r i := fun i ↦ by
      by_contra! hlt
      exact hzero ⟨i, Nat.lt_one_iff.mp hlt⟩
    let e₀ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let e : Fin (Fintype.card ι) ≃ ι := (Tuple.sort (r ∘ e₀)).trans e₀
    let d : Fin (Fintype.card ι) → ℕ := r ∘ e
    have hd_prod : ∀ k, d k ≤ ∏ j ∈ ({k}ᶜ : Finset (Fin (Fintype.card ι))), d j := fun k ↦ by
      have h1 := hprod (e k)
      rw [hfinprod] at h1
      refine h1.trans_eq (Finset.prod_bij (fun j _ ↦ e j)
        (fun j hj ↦ by simpa [e.injective.eq_iff] using hj) (fun _ _ _ _ h ↦ e.injective h)
        (fun i hi ↦ ⟨e.symm i, ?_, e.apply_symm_apply i⟩) (fun _ _ ↦ rfl)).symm
      simp only [Finset.mem_compl, Finset.mem_singleton] at hi ⊢
      exact fun h ↦ hi (by rw [← h, e.apply_symm_apply])
    obtain ⟨T_coord, hT_coord⟩ := exists_coord_tensor_of_sorted_fin K d
      (Tuple.monotone_sort (r ∘ e₀)) (fun k ↦ hr_pos (e k)) hd_prod
    let ϕ (i : ι) : (Fin (d (e.symm i)) → K) ≃ₗ[K] (Fin (r i) → K) :=
      LinearEquiv.funCongrLeft K K (finCongr (by simp [d]))
    let T_reidx := braidCongr K (fun k ↦ Fin (d k) → K) (fun i ↦ Fin (r i) → K) e.symm ϕ T_coord
    let bV (i : ι) := Module.finBasis K (V i)
    let φ (i : ι) : (Fin (r i) → K) →ₗ[K] V i :=
      { toFun := fun c ↦ ∑ a : Fin (r i), c a • bV i (Fin.castLE (hdim i) a)
        map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
    have hφ_inj (i : ι) : Function.Injective (φ i) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro c hc; ext a
      exact Fintype.linearIndependent_iff.mp
        ((bV i).linearIndependent.comp _ (Fin.castLE_injective (hdim i))) c
        (LinearMap.mem_ker.mp hc) a
    refine ⟨PiTensorProduct.map φ T_reidx, fun i ↦ ?_⟩
    rw [subsetFlatteningRank_map_of_injective hφ_inj,
      show ({i} : Set ι) = e '' {e.symm i} by simp,
      subsetFlatteningRank_braidCongr e ϕ {e.symm i} T_coord]
    exact (hT_coord (e.symm i)).trans (by simp [d])

/-- `Fintype` counterpart of `exists_subsetFlatteningRank_singleton_eq_iff`. -/
theorem exists_flatteningRank_eq_iff [Fintype ι] [DecidableEq ι] (r : ι → ℕ) :
    (∃ T : ⨂[K] i, V i, ∀ i, flatteningRank K V i T = r i) ↔
      (∀ i, r i ≤ Module.finrank K (V i)) ∧ (∀ i, r i ≤ ∏ j ∈ ({i}ᶜ : Finset ι), r j) := by
  simp_rw [← subsetFlatteningRank_singleton, exists_subsetFlatteningRank_singleton_eq_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ by
    rw [← Finset.coe_singleton, ← Finset.coe_compl, finprod_mem_coe_finset]

/-- Upper-bounded subset-flattening rank loci `{T | subsetFlatteningRank K V S T ≤ r}` are Zariski
closed. -/
theorem isClosed_zariski_subsetFlatteningRank_le [Finite ι] (S : Set ι) (r : ℕ) :
    @IsClosed (⨂[K] i, V i) (Module.zariskiTopology K (⨂[K] i, V i))
      {T : ⨂[K] i, V i | subsetFlatteningRank K V S T ≤ r} := by
  simp_rw [subsetFlatteningRank_eq_finrank_range]
  exact Module.isClosed_zariski_finrank_range_le (subsetFlattening K V S) r

/-- Lower-bounded subset-flattening rank loci `{T | r ≤ subsetFlatteningRank K V S T}` are Zariski
open. -/
theorem isOpen_zariski_le_subsetFlatteningRank [Finite ι] (S : Set ι) (r : ℕ) :
    @IsOpen (⨂[K] i, V i) (Module.zariskiTopology K (⨂[K] i, V i))
      {T : ⨂[K] i, V i | r ≤ subsetFlatteningRank K V S T} := by
  simp_rw [subsetFlatteningRank_eq_finrank_range]
  exact Module.isOpen_zariski_le_finrank_range (subsetFlattening K V S) r

/-- The locus achieving full mode rank on every `j ∈ J` is Zariski open over any field `K`. -/
theorem isOpen_zariski_forall_subsetFlatteningRank_singleton_eq_finrank [Finite ι] (J : Set ι) :
    @IsOpen (⨂[K] i, V i) (Module.zariskiTopology K (⨂[K] i, V i))
      {T : ⨂[K] i, V i | ∀ j ∈ J, subsetFlatteningRank K V {j} T = Module.finrank K (V j)} := by
  let _ : TopologicalSpace (⨂[K] i, V i) := Module.zariskiTopology K (⨂[K] i, V i)
  rw [show {T : ⨂[K] i, V i | ∀ j ∈ J, subsetFlatteningRank K V {j} T = Module.finrank K (V j)} =
      ⋂ j ∈ J, {T : ⨂[K] i, V i | subsetFlatteningRank K V {j} T = Module.finrank K (V j)} by
    ext T; simp]
  refine J.toFinite.isOpen_biInter fun j _ ↦ ?_
  simp_rw [subsetFlatteningRank_eq_finrank_range]
  have : Subsingleton ({j} : Set ι) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
  refine Module.isOpen_zariski_finrank_range_eq_of_eq_left (subsetFlattening K V {j}) ?_
  rw [Subspace.dual_finrank_eq]
  exact (subsingletonEquiv (s := fun k : ({j} : Set ι) ↦ V k) ⟨j, rfl⟩).finrank_eq.symm

/-- **Partial-mode (effective multilinear rank) existence equivalence.** -/
theorem nonempty_forall_subsetFlatteningRank_singleton_eq_finrank_iff [Finite ι] (J : Set ι) :
    {T : ⨂[K] i, V i | ∀ j ∈ J, subsetFlatteningRank K V {j} T = Module.finrank K (V j)}.Nonempty ↔
      ∀ j ∈ J, Module.finrank K (V j) ≤ ∏ᶠ k ∈ ({j}ᶜ : Set ι), Module.finrank K (V k) := by
  classical
  cases nonempty_fintype ι
  let d : ι → ℕ := fun i ↦ Module.finrank K (V i)
  have hfinprod : ∀ (f : ι → ℕ) (i : ι),
      (∏ᶠ k ∈ ({i}ᶜ : Set ι), f k) = ∏ k ∈ ({i}ᶜ : Finset ι), f k := fun f i ↦ by
    rw [← Finset.coe_singleton, ← Finset.coe_compl, finprod_mem_coe_finset]
  -- Step 1: Necessity follows from Carlini--Kleppe necessity and ambient dimension bounds.
  refine ⟨fun ⟨T, hT⟩ j hj ↦ ?_, fun hJ ↦ ?_⟩
  · have hnec := subsetFlatteningRank_singleton_le_finprod_compl T j
    rw [hT j hj, hfinprod] at hnec
    rw [hfinprod]
    exact hnec.trans (Finset.prod_le_prod fun k _ ↦ subsetFlatteningRank_singleton_le_finrank k T)
  -- Step 2: Handle empty `J` or any zero-dimensional factor `d i₀ = 0`.
  · rcases J.eq_empty_or_nonempty with rfl | hJne
    · exact ⟨0, by simp⟩
    · by_cases hzero : ∃ i₀, d i₀ = 0
      · obtain ⟨i₀, hi₀⟩ := hzero
        have hallJ0 : ∀ j ∈ J, Module.finrank K (V j) = 0 := fun j hj ↦ by
          by_cases hji₀ : j = i₀
          · exact hji₀ ▸ hi₀
          · have hle := hJ j hj; rw [hfinprod] at hle
            rw [Finset.prod_eq_zero (by simp [Ne.symm hji₀]) hi₀] at hle
            omega
        exact ⟨0, fun j hj ↦ by rw [subsetFlatteningRank_zero, hallJ0 j hj]⟩
      -- Step 3: When all `d i ≥ 1` and `J.Nonempty`, take a minimal-sum tuple `r` matching `d` on
      -- `J` and satisfying the product bound at a maximizer `jmax ∈ J`.
      · have hd_pos : ∀ i, 1 ≤ d i := fun i ↦ by
          by_contra! hlt
          exact hzero ⟨i, Nat.lt_one_iff.mp hlt⟩
        obtain ⟨jmax, hjmax_mem, hjmax_ge⟩ :=
          J.toFinite.toFinset.exists_max_image d (by rwa [Set.Finite.toFinset_nonempty])
        have hjmaxJ : jmax ∈ J := (J.toFinite.mem_toFinset).mp hjmax_mem
        let P (r : ι → ℕ) : Prop := (∀ j ∈ J, r j = d j) ∧ (∀ i, 1 ≤ r i ∧ r i ≤ d i) ∧
          d jmax ≤ ∏ k ∈ ({jmax}ᶜ : Finset ι), r k
        let Ssum : Set ℕ := {s : ℕ | ∃ r : ι → ℕ, P r ∧ ∑ i, r i = s}
        obtain ⟨r, ⟨hrJ, hr_bounds, hr_jmax⟩, hr_sum⟩ := Nat.sInf_mem (s := Ssum)
          ⟨∑ i, d i, d, ⟨fun _ _ ↦ rfl, fun i ↦ ⟨hd_pos i, le_rfl⟩,
            by have h1 := hJ jmax hjmaxJ; rwa [hfinprod] at h1⟩, rfl⟩
        -- Step 4: Verify all Carlini--Kleppe inequalities for `r` and construct `T`.
        have hr_ck : ∀ i, r i ≤ ∏ k ∈ ({i}ᶜ : Finset ι), r k := fun i ↦ by
          by_cases hiJ : i ∈ J
          · by_cases hij : i = jmax
            · subst hij; rw [hrJ i hiJ]; exact hr_jmax
            · rw [hrJ i hiJ]; exact (hjmax_ge i ((J.toFinite.mem_toFinset).mpr hiJ)).trans
                ((hrJ jmax hjmaxJ).symm.trans_le
                  (Finset.single_le_prod (fun k _ ↦ (hr_bounds k).1) (by simp [Ne.symm hij])))
          · by_cases hri1 : r i = 1
            · rw [hri1]; exact Finset.one_le_prod fun k _ ↦ (hr_bounds k).1
            · have hri2 : 2 ≤ r i := by have := (hr_bounds i).1; omega
              let r' : ι → ℕ := Function.update r i (r i - 1)
              have hr'_sum : ∑ k, r' k < sInf Ssum := by
                have hadd1 := Finset.add_sum_erase Finset.univ r (Finset.mem_univ i)
                have hadd2 := Finset.add_sum_erase Finset.univ r' (Finset.mem_univ i)
                have herase : ∑ k ∈ Finset.univ.erase i, r' k = ∑ k ∈ Finset.univ.erase i, r k :=
                  Finset.sum_congr rfl fun k hk ↦ by simp [r', Finset.ne_of_mem_erase hk]
                have hr'i : r' i = r i - 1 := Function.update_self i (r i - 1) r
                rw [hr'i, herase] at hadd2; omega
              have hr'_bounds : ∀ k, 1 ≤ r' k ∧ r' k ≤ d k := fun k ↦ by
                by_cases hki : k = i
                · subst hki; have := (hr_bounds k).2; simp only [r', Function.update_self]; omega
                · simpa [r', hki] using hr_bounds k
              have hlt_prod : ∏ k ∈ ({jmax}ᶜ : Finset ι), r' k < d jmax := by
                by_contra! hge
                have := Nat.sInf_le (s := Ssum) ⟨r', ⟨fun j hj ↦ by
                  simp [r', show j ≠ i from fun h ↦ hiJ (h ▸ hj), hrJ j hj], hr'_bounds, hge⟩, rfl⟩
                omega
              have hijmax : i ∈ ({jmax}ᶜ : Finset ι) := by
                simp [show i ≠ jmax from fun h ↦ hiJ (h ▸ hjmaxJ)]
              have hge_sub : r i - 1 ≤ ∏ k ∈ ({jmax}ᶜ : Finset ι), r' k := by
                rw [← Finset.mul_prod_erase _ _ hijmax]; simp only [r', Function.update_self]
                exact le_mul_of_one_le_right (Nat.zero_le _)
                  (Finset.one_le_prod fun k _ ↦ (hr'_bounds k).1)
              have hri_le : r i ≤ r jmax := by rw [hrJ jmax hjmaxJ]; omega
              exact hri_le.trans (Finset.single_le_prod (fun k _ ↦ (hr_bounds k).1)
                (by simp [show jmax ≠ i from fun h ↦ hiJ (h ▸ hjmaxJ)]))
        obtain ⟨T, hT⟩ := (exists_subsetFlatteningRank_singleton_eq_iff (K := K) (V := V) r).mpr
          ⟨fun i ↦ (hr_bounds i).2, fun i ↦ by rw [hfinprod]; exact hr_ck i⟩
        exact ⟨T, fun j hj ↦ (hT j).trans (hrJ j hj)⟩

/-- Factored-product form of `nonempty_forall_subsetFlatteningRank_singleton_eq_finrank_iff`. -/
theorem nonempty_forall_subsetFlatteningRank_singleton_eq_finrank_of_le_mul [Finite ι] (J : Set ι)
    (hJ : ∀ j ∈ J, Module.finrank K (V j) ≤ (∏ᶠ k ∈ (Jᶜ : Set ι), Module.finrank K (V k)) *
      (∏ᶠ k ∈ J \ {j}, Module.finrank K (V k))) :
    {T : ⨂[K] i, V i | ∀ j ∈ J,
      subsetFlatteningRank K V {j} T = Module.finrank K (V j)}.Nonempty := by
  classical
  cases nonempty_fintype ι
  refine (nonempty_forall_subsetFlatteningRank_singleton_eq_finrank_iff J).mpr fun j hj ↦
    (hJ j hj).trans_eq ?_
  let s₁ := (Jᶜ : Set ι).toFinite.toFinset
  let s₂ := (J \ {j}).toFinite.toFinset
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦
    ((Jᶜ : Set ι).toFinite.mem_toFinset.mp hk₁) (((J \ {j}).toFinite.mem_toFinset.mp hk₂).1)
  have hunion : (s₁ ∪ s₂ : Finset ι) = ({j}ᶜ : Set ι).toFinite.toFinset := by
    ext k
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_compl_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, s₁, s₂]
    exact ⟨fun h ↦ h.elim (fun hkJ hkj ↦ hkJ (hkj ▸ hj)) And.right,
      fun hkj ↦ if hkJ : k ∈ J then Or.inr ⟨hkJ, hkj⟩ else Or.inl hkJ⟩
  rw [finprod_mem_eq_finite_toFinset_prod _ (Jᶜ : Set ι).toFinite,
    finprod_mem_eq_finite_toFinset_prod _ (J \ {j}).toFinite,
    finprod_mem_eq_finite_toFinset_prod _ ({j}ᶜ : Set ι).toFinite, ← Finset.prod_union hdisj,
    hunion]

/-- **Zariski density of effective multilinear full-rank loci over infinite fields.** -/
theorem dense_zariski_forall_subsetFlatteningRank_singleton_eq_finrank [Infinite K] [Finite ι]
    (J : Set ι) (hJ : ∀ j ∈ J, Module.finrank K (V j) ≤
      (∏ᶠ k ∈ (Jᶜ : Set ι), Module.finrank K (V k)) * (∏ᶠ k ∈ J \ {j}, Module.finrank K (V k))) :
    @Dense (⨂[K] i, V i) (Module.zariskiTopology K (⨂[K] i, V i))
      {T : ⨂[K] i, V i | ∀ j ∈ J, subsetFlatteningRank K V {j} T = Module.finrank K (V j)} :=
  Module.dense_of_isOpen_zariski
    (isOpen_zariski_forall_subsetFlatteningRank_singleton_eq_finrank J)
    (nonempty_forall_subsetFlatteningRank_singleton_eq_finrank_of_le_mul J hJ)

end CarliniKleppe

/-! ### Finite-field, infinite-field, and unbalanced sharpness witnesses -/

section Witnesses

private lemma nonempty_and_isOpen_two_two_three (K : Type*) [Field K] :
    let V : Fin 3 → Type _ := fun i ↦ Fin (![2, 2, 3] i) → K
    let U := {T : ⨂[K] i, V i | ∀ i, subsetFlatteningRank K V {i} T = (![2, 2, 3] : Fin 3 → ℕ) i}
    U.Nonempty ∧ @IsOpen (⨂[K] i, V i) (Module.zariskiTopology K (⨂[K] i, V i)) U := by
  intro V U
  have hdim : ∀ i : Fin 3, Module.finrank K (V i) = (![2, 2, 3] : Fin 3 → ℕ) i :=
    fun _ ↦ Module.finrank_fin_fun K
  refine ⟨(exists_subsetFlatteningRank_singleton_eq_iff (K := K) (V := V) ![2, 2, 3]).mpr
    ⟨fun i ↦ (hdim i).symm.le, fun i ↦ ?_⟩, ?_⟩
  · rw [← Finset.coe_singleton, ← Finset.coe_compl, finprod_mem_coe_finset]; fin_cases i <;> decide
  · rw [show U = {T : ⨂[K] i, V i | ∀ j ∈ (Set.univ : Set (Fin 3)),
        subsetFlatteningRank K V {j} T = Module.finrank K (V j)} by ext T; simp [U, hdim]]
    exact isOpen_zariski_forall_subsetFlatteningRank_singleton_eq_finrank Set.univ

/-- **Finite-field sharpness witness (`K = ZMod 2`, dimensions `(2, 2, 3)`).** -/
theorem nonempty_and_isOpen_and_not_dense_zariski_modeRanks_two_two_three_zmodTwo :
    let V : Fin 3 → Type := fun i ↦ Fin (![2, 2, 3] i) → ZMod 2
    let U := {T : ⨂[ZMod 2] i, V i |
      ∀ i, subsetFlatteningRank (ZMod 2) V {i} T = (![2, 2, 3] : Fin 3 → ℕ) i}
    U.Nonempty ∧ @IsOpen (⨂[ZMod 2] i, V i) (Module.zariskiTopology (ZMod 2) _) U ∧
      ¬ @Dense (⨂[ZMod 2] i, V i) (Module.zariskiTopology (ZMod 2) _) U := by
  intro V U
  obtain ⟨hne, hopen⟩ := nonempty_and_isOpen_two_two_three (ZMod 2)
  refine ⟨hne, hopen, fun hdense ↦ ?_⟩
  let _ : TopologicalSpace (⨂[ZMod 2] i, V i) := Module.zariskiTopology (ZMod 2) _
  let b := Module.finBasis (ZMod 2) (⨂[ZMod 2] i, V i)
  let _ : TopologicalSpace (Fin (Module.finrank (ZMod 2) (⨂[ZMod 2] i, V i)) → ZMod 2) :=
    AlgebraicGeometry.affineZariskiTopology (ZMod 2) _
  have : T1Space (Fin (Module.finrank (ZMod 2) (⨂[ZMod 2] i, V i)) → ZMod 2) :=
    AlgebraicGeometry.t1Space_affineZariski
  have : T1Space (⨂[ZMod 2] i, V i) := (Module.zariskiHomeomorph b.equivFun).symm.t1Space
  have : Finite (⨂[ZMod 2] i, V i) := Finite.of_equiv _ b.equivFun.symm.toEquiv
  have huniv : U = Set.univ := by rw [← U.toFinite.isClosed.closure_eq, hdense.closure_eq]
  have h00 := (huniv ▸ Set.mem_univ (0 : ⨂[ZMod 2] i, V i)) 0
  simp at h00

/-- **Infinite-field genericity witness (`K = ℚ`, dimensions `(2, 2, 3)`).** -/
theorem nonempty_and_isOpen_and_dense_zariski_modeRanks_two_two_three_rat :
    let V : Fin 3 → Type := fun i ↦ Fin (![2, 2, 3] i) → ℚ
    let U := {T : ⨂[ℚ] i, V i | ∀ i, subsetFlatteningRank ℚ V {i} T = (![2, 2, 3] : Fin 3 → ℕ) i}
    U.Nonempty ∧ @IsOpen (⨂[ℚ] i, V i) (Module.zariskiTopology ℚ (⨂[ℚ] i, V i)) U ∧
      @Dense (⨂[ℚ] i, V i) (Module.zariskiTopology ℚ (⨂[ℚ] i, V i)) U := by
  obtain ⟨hne, hopen⟩ := nonempty_and_isOpen_two_two_three ℚ
  exact ⟨hne, hopen, Module.dense_of_isOpen_zariski hopen hne⟩

/-- **Unbalanced emptiness witness (`K = ℚ`, dimensions `(2, 2, 5)`).** -/
theorem modeRanks_two_two_five_eq_empty_rat :
    {T : ⨂[ℚ] i : Fin 3, (Fin (![2, 2, 5] i) → ℚ) |
      ∀ i : Fin 3, subsetFlatteningRank ℚ (fun j ↦ Fin (![2, 2, 5] j) → ℚ) {i} T =
        (![2, 2, 5] : Fin 3 → ℕ) i} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro T hT
  have h2 := ((exists_subsetFlatteningRank_singleton_eq_iff (K := ℚ)
    (V := fun j : Fin 3 ↦ Fin (![2, 2, 5] j) → ℚ) ![2, 2, 5]).mp ⟨T, hT⟩).2 2
  rw [← Finset.coe_singleton, ← Finset.coe_compl, finprod_mem_coe_finset] at h2
  have h4 : (∏ j ∈ ({(2 : Fin 3)}ᶜ : Finset (Fin 3)), (![2, 2, 5] : Fin 3 → ℕ) j) = 4 := by decide
  rw [h4] at h2
  norm_num at h2

end Witnesses

end PiTensorProduct
