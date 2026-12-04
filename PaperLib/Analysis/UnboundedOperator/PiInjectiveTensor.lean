/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Analysis.Normed.Module.TensorProduct.Completion

import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Finite-Family Injective Tensor Completion, Dual Contraction, and Partition Assembly

This module develops the injective tensor norm and Banach completion for finite families of normed
spaces `E : ι → Type*` (`[Fintype ι]`, `[RCLike 𝕜]`), together with elementary-dual contraction and
point-separation (`peelOff_eq_zero`), functoriality (`mapL`), index relabeling (`reindex`), binary
`CompletedInjectiveTensor` contraction and peel-off APIs, and continuous multilinear partition
assembly (`partitionAssemble`) along `Finpartition (Finset.univ : Finset (Fin n))`.

## Main definitions

* `PaperLib.PiTensorProduct.toDualMultilinear`, `PaperLib.PiTensorProduct.injSeminorm`: canonical
  multilinear dual map and injective seminorm on `⨂[𝕜] i, E i`.
* `PaperLib.PiTensorProduct.PiInjectiveTensor`,
  `PaperLib.PiTensorProduct.CompletedPiInjectiveTensor`: algebraic finite-family tensor product
  with the injective norm and its Banach completion.
* `PaperLib.PiTensorProduct.CompletedPiInjectiveTensor.tprodL`, `toDualMultilinearL`,
  `contractExcept`, `mapL`, `reindex`, `partitionAssemble`: pure-tensor map, dual embedding,
  contraction, functoriality, reindexing, and partition assembly.
* `PaperLib.InjectiveTensor.tmulL`, `PaperLib.InjectiveTensor.contractStrongDualLI`,
  `PaperLib.CompletedInjectiveTensor.tmulL`, `dualEvalL`, `contractLeft`, `contractRight`: binary
  injective tensor bilinear maps and dual contractions.

## Main results

* `PaperLib.PiTensorProduct.injSeminorm_tprod`, `injSeminorm_le_projectiveSeminorm`,
  `injSeminorm_eq_zero_iff`: cross-norm identity, projective comparison, and definiteness.
* `PaperLib.PiTensorProduct.CompletedPiInjectiveTensor.peelOff_eq_zero`,
  `PaperLib.CompletedInjectiveTensor.peelOff_eq_zero`: elementary-dual point-separation for
  finite-family and binary completed injective tensor products.

## References

* R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer Monographs in
  Mathematics, Springer (2002), `doi:10.1007/978-1-4471-3903-4`.
* T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer (2016), `doi:10.1007/978-3-319-48520-1`.
-/

public section

noncomputable section

open scoped TensorProduct
open UniformSpace

namespace PaperLib.PiTensorProduct

open _root_.PiTensorProduct

section Seminormed

variable (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [Fintype ι]
  (E : ι → Type*) [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
/-- The continuous multilinear pairing `(x, φ) ↦ ∏ i, φ i (x i)` between vectors `x i : E i` and
continuous dual functionals `φ i : StrongDual 𝕜 (E i)`. -/
def dualEvalMultilinear :
    ContinuousMultilinearMap 𝕜 E (ContinuousMultilinearMap 𝕜 (fun i ↦ StrongDual 𝕜 (E i)) 𝕜) :=
  ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear 𝕜
      (fun i ↦ StrongDual 𝕜 (E i)) (fun _ ↦ 𝕜) 𝕜).flipLinear
    (ContinuousMultilinearMap.mkPiAlgebra 𝕜 ι 𝕜)).compContinuousLinearMap
      fun i ↦ NormedSpace.inclusionInDoubleDual 𝕜 (E i)
/-- The canonical linear map from `⨂[𝕜] i, E i` to continuous multilinear forms on the strong duals
`∀ i, StrongDual 𝕜 (E i)`, sending `⨂ₜ[𝕜] i, x i` to `φ ↦ ∏ i, φ i (x i)`. -/
def toDualMultilinear :
    (⨂[𝕜] i, E i) →ₗ[𝕜] ContinuousMultilinearMap 𝕜 (fun i ↦ StrongDual 𝕜 (E i)) 𝕜 :=
  _root_.PiTensorProduct.lift (dualEvalMultilinear 𝕜 E).toMultilinearMap

variable {𝕜 E}
/-- Definitional unfolding of `dualEvalMultilinear`. -/
theorem dualEvalMultilinear_def :
    dualEvalMultilinear 𝕜 E =
      ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear 𝕜
          (fun i ↦ StrongDual 𝕜 (E i)) (fun _ ↦ 𝕜) 𝕜).flipLinear
        (ContinuousMultilinearMap.mkPiAlgebra 𝕜 ι 𝕜)).compContinuousLinearMap
          fun i ↦ NormedSpace.inclusionInDoubleDual 𝕜 (E i) := (rfl)

@[simp, grind =]
theorem dualEvalMultilinear_apply (x : ∀ i, E i) (φ : ∀ i, StrongDual 𝕜 (E i)) :
    dualEvalMultilinear 𝕜 E x φ = ∏ i, φ i (x i) := (rfl)
/-- Definitional unfolding of `toDualMultilinear` as the tensor lift of `dualEvalMultilinear`. -/
theorem toDualMultilinear_def :
    toDualMultilinear 𝕜 E =
      _root_.PiTensorProduct.lift (dualEvalMultilinear 𝕜 E).toMultilinearMap := (rfl)

@[simp, grind =]
theorem toDualMultilinear_tprod_apply (x : ∀ i, E i) (φ : ∀ i, StrongDual 𝕜 (E i)) :
    toDualMultilinear 𝕜 E (⨂ₜ[𝕜] i, x i) φ = ∏ i, φ i (x i) := by
  simp [toDualMultilinear]
/-- Operator norm bound `‖dualEvalMultilinear 𝕜 E‖ ≤ 1`. -/
theorem norm_dualEvalMultilinear_le : ‖dualEvalMultilinear 𝕜 E‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.prod_nonneg fun i _ ↦ norm_nonneg (x i))
    fun φ ↦ ?_
  rw [dualEvalMultilinear_apply, norm_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
    rw [mul_comm]; exact (φ i).le_opNorm (x i)
/-- Operator norm bound `‖toDualMultilinear 𝕜 E (⨂ₜ[𝕜] i, x i)‖ ≤ ∏ i, ‖x i‖` on pure tensors. -/
theorem norm_toDualMultilinear_tprod_le (x : ∀ i, E i) :
    ‖toDualMultilinear 𝕜 E (⨂ₜ[𝕜] i, x i)‖ ≤ ∏ i, ‖x i‖ := by
  simpa only [toDualMultilinear_def, lift.tprod, ContinuousMultilinearMap.coe_coe, one_mul] using
    (dualEvalMultilinear 𝕜 E).le_of_opNorm_le norm_dualEvalMultilinear_le x

variable (𝕜 E) in
/-- The **injective seminorm** on a finite-family tensor product `⨂[𝕜] i, E i`, defined as the
operator norm of `toDualMultilinear 𝕜 E u` on `∀ i, StrongDual 𝕜 (E i)`. -/
def injSeminorm : Seminorm 𝕜 (⨂[𝕜] i, E i) :=
  (normSeminorm 𝕜 (ContinuousMultilinearMap 𝕜 (fun i ↦ StrongDual 𝕜 (E i)) 𝕜)).comp
    (toDualMultilinear 𝕜 E)
/-- Definitional unfolding of `injSeminorm`. -/
theorem injSeminorm_def :
    injSeminorm 𝕜 E =
      (normSeminorm 𝕜 (ContinuousMultilinearMap 𝕜 (fun i ↦ StrongDual 𝕜 (E i)) 𝕜)).comp
        (toDualMultilinear 𝕜 E) := (rfl)

@[grind =]
theorem injSeminorm_apply (u : ⨂[𝕜] i, E i) :
    injSeminorm 𝕜 E u = ‖toDualMultilinear 𝕜 E u‖ := (rfl)
/-- Evaluation of `toDualMultilinear 𝕜 E u` on `φ` is bounded by `injSeminorm 𝕜 E u * ∏ i, ‖φ i‖`.
-/
theorem norm_toDualMultilinear_apply_le (u : ⨂[𝕜] i, E i) (φ : ∀ i, StrongDual 𝕜 (E i)) :
    ‖toDualMultilinear 𝕜 E u φ‖ ≤ injSeminorm 𝕜 E u * ∏ i, ‖φ i‖ :=
  (toDualMultilinear 𝕜 E u).le_opNorm φ

/-- The injective seminorm of a pure tensor is at most the product of the norms of its factors. -/
theorem injSeminorm_tprod_le (x : ∀ i, E i) :
    injSeminorm 𝕜 E (⨂ₜ[𝕜] i, x i) ≤ ∏ i, ‖x i‖ :=
  norm_toDualMultilinear_tprod_le x

/-- The injective seminorm is a cross norm: on `⨂ₜ[𝕜] i, x i` it equals `∏ i, ‖x i‖`. -/
@[simp, grind =]
theorem injSeminorm_tprod (x : ∀ i, E i) :
    injSeminorm 𝕜 E (⨂ₜ[𝕜] i, x i) = ∏ i, ‖x i‖ := by
  refine le_antisymm (injSeminorm_tprod_le x) ?_
  choose φ hφ_norm hφ_val using fun i ↦ exists_dual_vector'' 𝕜 (x i)
  calc ∏ i, ‖x i‖
      = ‖∏ i, (‖x i‖ : 𝕜)‖ := by
        rw [norm_prod]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    _ = ‖toDualMultilinear 𝕜 E (⨂ₜ[𝕜] i, x i) φ‖ := by
        rw [toDualMultilinear_tprod_apply]
        exact congrArg norm (Finset.prod_congr rfl fun i _ ↦ (hφ_val i).symm)
    _ ≤ injSeminorm 𝕜 E (⨂ₜ[𝕜] i, x i) * ∏ i, ‖φ i‖ := norm_toDualMultilinear_apply_le _ φ
    _ ≤ injSeminorm 𝕜 E (⨂ₜ[𝕜] i, x i) * ∏ _i : ι, (1 : ℝ) := by gcongr; exact hφ_norm _
    _ = injSeminorm 𝕜 E (⨂ₜ[𝕜] i, x i) := by simp

/-- The injective seminorm is bounded above by the projective seminorm on `⨂[𝕜] i, E i`. -/
theorem injSeminorm_le_projectiveSeminorm :
    injSeminorm 𝕜 E ≤ projectiveSeminorm (𝕜 := 𝕜) (E := E) := fun u ↦
  calc injSeminorm 𝕜 E u
      = ‖lift (dualEvalMultilinear 𝕜 E).toMultilinearMap u‖ := (rfl)
    _ ≤ ‖dualEvalMultilinear 𝕜 E‖ * ‖u‖ :=
        norm_eval_le_projectiveSeminorm (dualEvalMultilinear 𝕜 E) u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right norm_dualEvalMultilinear_le (norm_nonneg u)
    _ = ‖u‖ := one_mul _

/-- Naturality of `toDualMultilinear` under `_root_.PiTensorProduct.map`. -/
theorem toDualMultilinear_map {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)]
    [∀ i, NormedSpace 𝕜 (F i)] (f : ∀ i, E i →L[𝕜] F i) (u : ⨂[𝕜] i, E i) :
    toDualMultilinear 𝕜 F (_root_.PiTensorProduct.map (fun i ↦ (f i).toLinearMap) u) =
      (toDualMultilinear 𝕜 E u).compContinuousLinearMap
        (fun i ↦ ContinuousLinearMap.precomp 𝕜 (f i)) := by
  induction u using _root_.PiTensorProduct.induction_on with
  | smul_tprod c x => ext φ; simp
  | add u v hu hv => ext φ; simp [hu, hv]

/-- The injective seminorm of `PiTensorProduct.map f u` is bounded by `(∏ i, ‖f i‖)` times the
injective seminorm of `u`. -/
theorem injSeminorm_map_le {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)]
    [∀ i, NormedSpace 𝕜 (F i)] (f : ∀ i, E i →L[𝕜] F i) (u : ⨂[𝕜] i, E i) :
    injSeminorm 𝕜 F (_root_.PiTensorProduct.map (fun i ↦ (f i).toLinearMap) u) ≤
      (∏ i, ‖f i‖) * injSeminorm 𝕜 E u := by
  rw [injSeminorm_apply, injSeminorm_apply, toDualMultilinear_map]
  refine ((toDualMultilinear 𝕜 E u).norm_compContinuousLinearMap_le _).trans ?_
  rw [mul_comm]
  gcongr with i
  exact ContinuousLinearMap.norm_precomp_le (f i)

private def castCLM {α : Type*} {G : α → Type*} [∀ a, SeminormedAddCommGroup (G a)]
    [∀ a, NormedSpace 𝕜 (G a)] {a₁ a₂ : α} (h : a₁ = a₂) : G a₁ →L[𝕜] G a₂ :=
  h ▸ ContinuousLinearMap.id 𝕜 (G a₁)

private theorem castCLM_eq_self {α : Type*} {G : α → Type*} [∀ a, SeminormedAddCommGroup (G a)]
    [∀ a, NormedSpace 𝕜 (G a)] (x : ∀ a, G a) {a₁ a₂ : α} (h : a₁ = a₂) :
    castCLM (𝕜 := 𝕜) h (x a₁) = x a₂ := by
  subst h; rfl

private theorem norm_castCLM_le {α : Type*} {G : α → Type*} [∀ a, SeminormedAddCommGroup (G a)]
    [∀ a, NormedSpace 𝕜 (G a)] {a₁ a₂ : α} (h : a₁ = a₂) :
    ‖castCLM (𝕜 := 𝕜) (G := G) h‖ ≤ 1 := by
  subst h; exact ContinuousLinearMap.norm_id_le

private theorem injSeminorm_reindex_le {κ : Type*} [Fintype κ] (e : ι ≃ κ) (u : ⨂[𝕜] i, E i) :
    injSeminorm 𝕜 (fun k ↦ E (e.symm k)) (_root_.PiTensorProduct.reindex 𝕜 E e u) ≤
      injSeminorm 𝕜 E u := by
  rw [injSeminorm_apply]
  refine ContinuousMultilinearMap.opNorm_le_bound (apply_nonneg (injSeminorm 𝕜 E) u) fun ψ ↦ ?_
  let ψ' : ∀ i, StrongDual 𝕜 (E i) :=
    fun i ↦ (ψ (e i)).comp (castCLM (e.symm_apply_apply i).symm)
  have hval : toDualMultilinear 𝕜 (fun k ↦ E (e.symm k)) (reindex 𝕜 E e u) ψ =
      toDualMultilinear 𝕜 E u ψ' := by
    induction u using _root_.PiTensorProduct.induction_on with
    | smul_tprod c x =>
      simp only [map_smul, reindex_tprod, smul_apply, toDualMultilinear_tprod_apply, smul_eq_mul]
      congr 1
      rw [← e.prod_comp (fun k ↦ ψ k (x (e.symm k)))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [ψ', ContinuousLinearMap.comp_apply]
      rw [castCLM_eq_self x (e.symm_apply_apply i).symm]
    | add u₁ u₂ hu₁ hu₂ => simp [hu₁, hu₂]
  rw [hval]
  refine (norm_toDualMultilinear_apply_le u ψ').trans ?_
  gcongr
  rw [← e.prod_comp (fun k ↦ ‖ψ k‖)]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (norm_castCLM_le (e.symm_apply_apply i).symm) (norm_nonneg _)

/-- Reindexing factors along an equivalence preserves the injective seminorm. -/
@[simp, grind =]
theorem injSeminorm_reindex {κ : Type*} [Fintype κ] (e : ι ≃ κ) (u : ⨂[𝕜] i, E i) :
    injSeminorm 𝕜 (fun k ↦ E (e.symm k)) (_root_.PiTensorProduct.reindex 𝕜 E e u) =
      injSeminorm 𝕜 E u := by
  refine le_antisymm (injSeminorm_reindex_le e u) ?_
  let f : ∀ i, E (e.symm (e.symm.symm i)) →L[𝕜] E i :=
    fun i ↦ castCLM (G := E) (by simp : e.symm (e.symm.symm i) = i)
  have hrec : _root_.PiTensorProduct.map (fun i ↦ (f i).toLinearMap)
      (_root_.PiTensorProduct.reindex 𝕜 (fun k ↦ E (e.symm k)) e.symm
        (_root_.PiTensorProduct.reindex 𝕜 E e u)) = u := by
    induction u using _root_.PiTensorProduct.induction_on with
    | smul_tprod c x =>
      simp only [map_smul, reindex_tprod, map_tprod]
      congr 1; apply congrArg (_root_.PiTensorProduct.tprod 𝕜); ext i; dsimp only [f]
      exact castCLM_eq_self x (by simp)
    | add u₁ u₂ hu₁ hu₂ => simp [hu₁, hu₂]
  calc injSeminorm 𝕜 E u
      = injSeminorm 𝕜 E (_root_.PiTensorProduct.map (fun i ↦ (f i).toLinearMap)
          (_root_.PiTensorProduct.reindex 𝕜 (fun k ↦ E (e.symm k)) e.symm
            (_root_.PiTensorProduct.reindex 𝕜 E e u))) := by rw [hrec]
    _ ≤ (∏ i, ‖f i‖) * injSeminorm 𝕜 (fun i ↦ E (e.symm (e.symm.symm i)))
          (_root_.PiTensorProduct.reindex 𝕜 (fun k ↦ E (e.symm k)) e.symm
            (_root_.PiTensorProduct.reindex 𝕜 E e u)) := injSeminorm_map_le f _
    _ ≤ (∏ _i : ι, (1 : ℝ)) *
          injSeminorm 𝕜 (fun k ↦ E (e.symm k)) (_root_.PiTensorProduct.reindex 𝕜 E e u) := by
        gcongr
        · exact norm_castCLM_le _
        · exact injSeminorm_reindex_le (E := fun k ↦ E (e.symm k)) e.symm
            (_root_.PiTensorProduct.reindex 𝕜 E e u)
    _ = injSeminorm 𝕜 (fun k ↦ E (e.symm k)) (_root_.PiTensorProduct.reindex 𝕜 E e u) := by simp

end Seminormed

section Normed

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

/-- Every tensor `u : ⨂[𝕜] i, E i` lies in the image of `PiTensorProduct.mapIncl M` for a family
of finite-dimensional submodules `M i ≤ E i`. -/
private theorem exists_finiteDimensional_submodule_of_elem (u : ⨂[𝕜] i, E i) :
    ∃ (M : ∀ i, Submodule 𝕜 (E i)), (∀ i, FiniteDimensional 𝕜 (M i)) ∧
      ∃ u₀ : ⨂[𝕜] i, M i, _root_.PiTensorProduct.mapIncl M u₀ = u := by
  classical
  obtain ⟨p, hp⟩ := nonempty_lifts u
  let S : ∀ i, Finset (E i) := fun i ↦ p.toList.toFinset.image (fun a ↦ a.2 i)
  let M : ∀ i, Submodule 𝕜 (E i) := fun i ↦ Submodule.span 𝕜 (S i : Set (E i))
  refine ⟨M, fun i ↦ FiniteDimensional.span_of_finite 𝕜 (S i).finite_toSet, ?_⟩
  rw [mem_lifts_iff] at hp
  have hmem : ∀ a ∈ p.toList, ∀ i, a.2 i ∈ M i := fun a ha i ↦
    Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha, rfl⟩))
  suffices ∀ (L : List (𝕜 × ∀ i, E i)), (∀ a ∈ L, ∀ i, a.2 i ∈ M i) →
      ∃ u₀ : ⨂[𝕜] i, M i,
        _root_.PiTensorProduct.mapIncl M u₀ = (L.map fun a ↦ a.1 • ⨂ₜ[𝕜] i, a.2 i).sum by
    obtain ⟨u₀, hu₀⟩ := this p.toList hmem
    exact ⟨u₀, hu₀.trans hp⟩
  intro L hL
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨uL, huL⟩ := ih (fun b hb ↦ hL b (List.mem_cons_of_mem a hb))
    refine ⟨a.1 • (⨂ₜ[𝕜] i, (⟨a.2 i, hL a List.mem_cons_self i⟩ : M i)) + uL, ?_⟩
    rw [map_add, map_smul, huL, List.map_cons, List.sum_cons, mapIncl, map_tprod]; rfl

variable [Fintype ι]

/-- Over `ℝ` or `ℂ`, a tensor in `⨂[𝕜] i, E i` with normed factors is uniquely determined by the
continuous multilinear form it induces on `∀ i, StrongDual 𝕜 (E i)`. -/
theorem toDualMultilinear_injective : Function.Injective (toDualMultilinear 𝕜 E) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu ↦ ?_
  obtain ⟨M, hfin, u₀, rfl⟩ := exists_finiteDimensional_submodule_of_elem u
  let b : ∀ i, Module.Basis (Fin (Module.finrank 𝕜 (M i))) 𝕜 (M i) :=
    fun i ↦ Module.finBasis 𝕜 (M i)
  suffices u₀ = 0 by simp [this]
  refine (Basis.piTensorProduct b).repr.injective <| Finsupp.ext fun p ↦ ?_
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  choose φ hφ _ using fun i ↦
    exists_extension_norm_eq (M i) (LinearMap.toContinuousLinearMap ((b i).coord (p i)))
  have heval : ∀ v : ⨂[𝕜] i, M i,
      (Basis.piTensorProduct b).repr v p =
        toDualMultilinear 𝕜 E (_root_.PiTensorProduct.mapIncl M v) φ := fun v ↦ by
    induction v using _root_.PiTensorProduct.induction_on with
    | smul_tprod c x =>
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Basis.piTensorProduct_repr_tprod_apply,
        mapIncl, map_tprod, toDualMultilinear_tprod_apply, smul_apply, smul_eq_mul]
      exact congrArg (c * ·) (Finset.prod_congr rfl fun i _ ↦ (hφ i (x i)).symm)
    | add v₁ v₂ hv₁ hv₂ => simp [hv₁, hv₂]
  rw [heval u₀, hu, zero_apply]

/-- Over `ℝ` or `ℂ`, the injective seminorm on a finite-family tensor product of normed spaces is
definite (`injSeminorm 𝕜 E u = 0 ↔ u = 0`). -/
@[simp, grind =]
theorem injSeminorm_eq_zero_iff {u : ⨂[𝕜] i, E i} : injSeminorm 𝕜 E u = 0 ↔ u = 0 := by
  rw [injSeminorm_apply, ContinuousMultilinearMap.opNorm_zero_iff,
    toDualMultilinear_injective.eq_iff' (map_zero _)]

end Normed

/-- The algebraic finite-family tensor product `⨂[𝕜] i, E i` equipped with the injective tensor
seminorm (and norm when each `E i` is a normed space). -/
structure PiInjectiveTensor (𝕜 : Type*) {ι : Type*} (E : ι → Type*) [RCLike 𝕜]
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] where
  /-- The underlying algebraic tensor in `⨂[𝕜] i, E i`. -/
  toPiTensorProduct : ⨂[𝕜] i, E i

namespace PiInjectiveTensor

section Algebraic

variable (𝕜 : Type*) {ι : Type*} (E : ι → Type*) [RCLike 𝕜]
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

/-- Equivalence forgetting the injective-norm wrapper on `⨂[𝕜] i, E i`. -/
def equiv : PiInjectiveTensor 𝕜 E ≃ ⨂[𝕜] i, E i where
  toFun := toPiTensorProduct
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (PiInjectiveTensor 𝕜 E) := (equiv 𝕜 E).addCommGroup

/-- Additive equivalence forgetting the injective-norm wrapper on `⨂[𝕜] i, E i`. -/
def addEquiv : PiInjectiveTensor 𝕜 E ≃+ ⨂[𝕜] i, E i where
  toEquiv := equiv 𝕜 E
  map_add' _ _ := rfl

instance instModule : Module 𝕜 (PiInjectiveTensor 𝕜 E) := (addEquiv 𝕜 E).module 𝕜

/-- Linear equivalence between `PiInjectiveTensor 𝕜 E` and `⨂[𝕜] i, E i`. -/
def linearEquiv : PiInjectiveTensor 𝕜 E ≃ₗ[𝕜] ⨂[𝕜] i, E i where
  toAddEquiv := addEquiv 𝕜 E
  map_smul' _ _ := rfl

variable {𝕜 E}

@[simp, grind =] theorem linearEquiv_apply (u : PiInjectiveTensor 𝕜 E) :
    linearEquiv 𝕜 E u = u.toPiTensorProduct := (rfl)
@[simp, grind =] theorem linearEquiv_symm_apply (u : ⨂[𝕜] i, E i) :
    (linearEquiv 𝕜 E).symm u = ⟨u⟩ := (rfl)
@[simp] theorem mk_zero : (mk 0 : PiInjectiveTensor 𝕜 E) = 0 := (rfl)
@[simp] theorem mk_add (u v : ⨂[𝕜] i, E i) :
    (mk (u + v) : PiInjectiveTensor 𝕜 E) = mk u + mk v := (rfl)
@[simp] theorem mk_neg (u : ⨂[𝕜] i, E i) :
    (mk (-u) : PiInjectiveTensor 𝕜 E) = -mk u := (rfl)
@[simp] theorem mk_sub (u v : ⨂[𝕜] i, E i) :
    (mk (u - v) : PiInjectiveTensor 𝕜 E) = mk u - mk v := (rfl)
@[simp] theorem mk_smul (a : 𝕜) (u : ⨂[𝕜] i, E i) :
    (mk (a • u) : PiInjectiveTensor 𝕜 E) = a • mk u := (rfl)

/-- Two elements of `PiInjectiveTensor 𝕜 E` are equal iff their underlying tensors are equal. -/
@[ext]
theorem ext {u v : PiInjectiveTensor 𝕜 E} (h : u.toPiTensorProduct = v.toPiTensorProduct) : u = v :=
  (equiv 𝕜 E).injective h

end Algebraic

section Seminormed

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

/-- Seminormed additive group instance on `PiInjectiveTensor 𝕜 E` induced by
`PiTensorProduct.injSeminorm`. -/
instance instSeminormedAddCommGroup : SeminormedAddCommGroup (PiInjectiveTensor 𝕜 E) :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    ((PiTensorProduct.injSeminorm 𝕜 E).comp (linearEquiv 𝕜 E).toLinearMap).toAddGroupSeminorm

/-- The norm of `u : PiInjectiveTensor 𝕜 E` is `PiTensorProduct.injSeminorm 𝕜 E` of its tensor. -/
theorem norm_def (u : PiInjectiveTensor 𝕜 E) :
    ‖u‖ = PiTensorProduct.injSeminorm 𝕜 E u.toPiTensorProduct := (rfl)

/-- Normed space structure on `PiInjectiveTensor 𝕜 E`. -/
instance instNormedSpace : NormedSpace 𝕜 (PiInjectiveTensor 𝕜 E) where
  norm_smul_le a u := by simp only [norm_def]; exact (map_smul_eq_mul _ a u.toPiTensorProduct).le

@[simp, grind =]
theorem norm_mk_tprod (x : ∀ i, E i) :
    ‖(⟨⨂ₜ[𝕜] i, x i⟩ : PiInjectiveTensor 𝕜 E)‖ = ∏ i, ‖x i‖ :=
  (norm_def _).trans (PiTensorProduct.injSeminorm_tprod x)

/-- Two continuous linear maps out of `PiInjectiveTensor 𝕜 E` agree when they agree on pure
tensors. -/
@[ext]
theorem continuousLinearMap_ext {M : Type*} [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
    {l l' : PiInjectiveTensor 𝕜 E →L[𝕜] M}
    (h : ∀ x : ∀ i, E i, l ⟨⨂ₜ[𝕜] i, x i⟩ = l' ⟨⨂ₜ[𝕜] i, x i⟩) : l = l' := by
  ext ⟨u⟩
  induction u using _root_.PiTensorProduct.induction_on with
  | smul_tprod c x => simp only [mk_smul, map_smul, h x]
  | add u v hu hv => simp only [mk_add, map_add, hu, hv]

variable (𝕜 E) in
/-- Canonical pure-tensor continuous multilinear map into `PiInjectiveTensor 𝕜 E`. -/
def tprodL : ContinuousMultilinearMap 𝕜 E (PiInjectiveTensor 𝕜 E) :=
  MultilinearMap.mkContinuous
    ((linearEquiv 𝕜 E).symm.toLinearMap.compMultilinearMap (_root_.PiTensorProduct.tprod 𝕜)) 1
    fun _ ↦ by simp

@[simp, grind =]
theorem tprodL_apply (x : ∀ i, E i) : tprodL 𝕜 E x = ⟨⨂ₜ[𝕜] i, x i⟩ := (rfl)

/-- Operator norm bound `‖tprodL 𝕜 E‖ ≤ 1`. -/
theorem norm_tprodL_le : ‖tprodL 𝕜 E‖ ≤ 1 :=
  MultilinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Isometric linear map from `PiInjectiveTensor 𝕜 E` into continuous multilinear forms on the
strong duals `∀ i, StrongDual 𝕜 (E i)`. -/
def toDualMultilinearLI :
    PiInjectiveTensor 𝕜 E →ₗᵢ[𝕜]
      ContinuousMultilinearMap 𝕜 (fun i ↦ StrongDual 𝕜 (E i)) 𝕜 where
  toLinearMap := (PiTensorProduct.toDualMultilinear 𝕜 E).comp (linearEquiv 𝕜 E).toLinearMap
  norm_map' _ := (rfl)

@[simp, grind =]
theorem toDualMultilinearLI_apply (u : PiInjectiveTensor 𝕜 E) :
    toDualMultilinearLI u = PiTensorProduct.toDualMultilinear 𝕜 E u.toPiTensorProduct := (rfl)

/-- Functorial action of bounded linear maps `f i : E i →L[𝕜] F i` on `PiInjectiveTensor`. -/
def mapL {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
    (f : ∀ i, E i →L[𝕜] F i) : PiInjectiveTensor 𝕜 E →L[𝕜] PiInjectiveTensor 𝕜 F :=
  LinearMap.mkContinuous
    ((linearEquiv 𝕜 F).symm.toLinearMap ∘ₗ
      _root_.PiTensorProduct.map (fun i ↦ (f i).toLinearMap) ∘ₗ (linearEquiv 𝕜 E).toLinearMap)
    (∏ i, ‖f i‖) fun u ↦ by
      simpa [norm_def] using PiTensorProduct.injSeminorm_map_le f u.toPiTensorProduct

@[simp, grind =]
theorem mapL_apply {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
    (f : ∀ i, E i →L[𝕜] F i) (u : PiInjectiveTensor 𝕜 E) :
    mapL f u = ⟨_root_.PiTensorProduct.map (fun i ↦ (f i).toLinearMap) u.toPiTensorProduct⟩ := (rfl)

/-- Operator norm bound `‖mapL f‖ ≤ ∏ i, ‖f i‖` on `PiInjectiveTensor`. -/
theorem norm_mapL_le {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
    (f : ∀ i, E i →L[𝕜] F i) : ‖mapL f‖ ≤ ∏ i, ‖f i‖ :=
  LinearMap.mkContinuous_norm_le _ (Finset.prod_nonneg fun i _ ↦ norm_nonneg (f i)) _

/-- Isometric relabeling of factors of `PiInjectiveTensor` along `e : ι ≃ κ`. -/
def reindex {κ : Type*} [Fintype κ] (e : ι ≃ κ) :
    PiInjectiveTensor 𝕜 E ≃ₗᵢ[𝕜] PiInjectiveTensor 𝕜 (fun k ↦ E (e.symm k)) where
  toLinearEquiv :=
    (linearEquiv 𝕜 E).trans
      ((_root_.PiTensorProduct.reindex 𝕜 E e).trans (linearEquiv 𝕜 (fun k ↦ E (e.symm k))).symm)
  norm_map' u := PiTensorProduct.injSeminorm_reindex e u.toPiTensorProduct

@[simp, grind =]
theorem reindex_apply {κ : Type*} [Fintype κ] (e : ι ≃ κ) (u : PiInjectiveTensor 𝕜 E) :
    reindex e u = ⟨_root_.PiTensorProduct.reindex 𝕜 E e u.toPiTensorProduct⟩ := (rfl)

@[simp, grind =]
theorem reindex_symm_apply {κ : Type*} [Fintype κ] (e : ι ≃ κ)
    (u : PiInjectiveTensor 𝕜 (fun k ↦ E (e.symm k))) :
    (reindex e).symm u = ⟨(_root_.PiTensorProduct.reindex 𝕜 E e).symm u.toPiTensorProduct⟩ := (rfl)

end Seminormed

section Normed

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

/-- Normed additive group instance on `PiInjectiveTensor 𝕜 E` when all factors `E i` are normed
spaces. -/
instance instNormedAddCommGroup : NormedAddCommGroup (PiInjectiveTensor 𝕜 E) :=
  NormedAddCommGroup.ofSeparation fun _ hu ↦
    (linearEquiv 𝕜 E).map_eq_zero_iff.mp <| PiTensorProduct.injSeminorm_eq_zero_iff.mp hu

end Normed

end PiInjectiveTensor

/-- The Banach completion of the finite-family injective tensor product `PiInjectiveTensor 𝕜 E`. -/
abbrev CompletedPiInjectiveTensor (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (E : ι → Type*) [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] :=
  Completion (PiInjectiveTensor 𝕜 E)

namespace CompletedPiInjectiveTensor

section Seminormed

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

/-- Two continuous linear maps from `CompletedPiInjectiveTensor 𝕜 E` into a Hausdorff topological
module agree when they agree on pure tensors. -/
@[ext]
theorem continuousLinearMap_ext {M : Type*} [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
    [T2Space M] {l l' : CompletedPiInjectiveTensor 𝕜 E →L[𝕜] M}
    (h : ∀ x : ∀ i, E i, l (⟨⨂ₜ[𝕜] i, x i⟩ : PiInjectiveTensor 𝕜 E) =
      l' (⟨⨂ₜ[𝕜] i, x i⟩ : PiInjectiveTensor 𝕜 E)) : l = l' := by
  have h' : l ∘L Completion.toComplL = l' ∘L Completion.toComplL :=
    PiInjectiveTensor.continuousLinearMap_ext fun x ↦ by simpa using h x
  exact DFunLike.coe_injective <|
    Completion.ext l.continuous l'.continuous fun u ↦ by simpa using congr($h' u)

variable (𝕜 E) in
/-- Canonical continuous multilinear pure-tensor map into `CompletedPiInjectiveTensor 𝕜 E`. -/
def tprodL : ContinuousMultilinearMap 𝕜 E (CompletedPiInjectiveTensor 𝕜 E) :=
  ContinuousLinearMap.compContinuousMultilinearMap
    (Completion.toComplL : PiInjectiveTensor 𝕜 E →L[𝕜] CompletedPiInjectiveTensor 𝕜 E)
    (PiInjectiveTensor.tprodL 𝕜 E)

/-- Definitional unfolding of `tprodL`. -/
theorem tprodL_def :
    tprodL 𝕜 E =
      ContinuousLinearMap.compContinuousMultilinearMap
        (Completion.toComplL : PiInjectiveTensor 𝕜 E →L[𝕜] CompletedPiInjectiveTensor 𝕜 E)
        (PiInjectiveTensor.tprodL 𝕜 E) := (rfl)

@[grind =]
theorem tprodL_apply (x : ∀ i, E i) :
    tprodL 𝕜 E x = ((⟨⨂ₜ[𝕜] i, x i⟩ : PiInjectiveTensor 𝕜 E) : CompletedPiInjectiveTensor 𝕜 E) := by
  simp [tprodL]

/-- Exact cross-norm identity for completed pure tensors: `‖tprodL 𝕜 E x‖ = ∏ i, ‖x i‖`. -/
@[simp, grind =]
theorem norm_tprodL_apply (x : ∀ i, E i) : ‖tprodL 𝕜 E x‖ = ∏ i, ‖x i‖ := by
  rw [tprodL_apply, Completion.norm_coe, PiInjectiveTensor.norm_mk_tprod]

/-- Upper bound `‖tprodL 𝕜 E x‖ ≤ ∏ i, ‖x i‖` for completed pure tensors. -/
theorem norm_tprodL_apply_le (x : ∀ i, E i) : ‖tprodL 𝕜 E x‖ ≤ ∏ i, ‖x i‖ :=
  (norm_tprodL_apply x).le

/-- The pure-tensor multilinear map `tprodL 𝕜 E` has operator norm at most `1`. -/
theorem norm_tprodL_le : ‖tprodL 𝕜 E‖ ≤ 1 :=
  ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun x ↦ by
    simpa only [one_mul] using norm_tprodL_apply_le x

/-- Two continuous linear maps from `CompletedPiInjectiveTensor 𝕜 E` into a Hausdorff space agree
when they agree on `tprodL 𝕜 E x` for all `x`. -/
theorem continuousLinearMap_ext_tprodL {M : Type*} [AddCommGroup M] [Module 𝕜 M]
    [TopologicalSpace M] [T2Space M] {l l' : CompletedPiInjectiveTensor 𝕜 E →L[𝕜] M}
    (h : ∀ x : ∀ i, E i, l (tprodL 𝕜 E x) = l' (tprodL 𝕜 E x)) : l = l' :=
  continuousLinearMap_ext fun x ↦ by simpa only [tprodL_apply] using h x

/-- Isometric linear embedding of `CompletedPiInjectiveTensor 𝕜 E` into the Banach space of scalar
continuous multilinear forms on `∀ i, StrongDual 𝕜 (E i)`. -/
def toDualMultilinearL :
    CompletedPiInjectiveTensor 𝕜 E →ₗᵢ[𝕜]
      ContinuousMultilinearMap 𝕜 (fun i ↦ StrongDual 𝕜 (E i)) 𝕜 :=
  (PiInjectiveTensor.toDualMultilinearLI (𝕜 := 𝕜) (E := E)).fromCompletion

/-- Definitional unfolding of `toDualMultilinearL`. -/
theorem toDualMultilinearL_def :
    toDualMultilinearL (𝕜 := 𝕜) (E := E) =
      (PiInjectiveTensor.toDualMultilinearLI (𝕜 := 𝕜) (E := E)).fromCompletion := (rfl)

@[simp, grind =]
theorem toDualMultilinearL_coe (u : PiInjectiveTensor 𝕜 E) :
    toDualMultilinearL u = PiTensorProduct.toDualMultilinear 𝕜 E u.toPiTensorProduct :=
  LinearIsometry.fromCompletion_apply_coe _ u

@[simp, grind =]
theorem toDualMultilinearL_tprodL (x : ∀ i, E i) (φ : ∀ i, StrongDual 𝕜 (E i)) :
    toDualMultilinearL (tprodL 𝕜 E x) φ = ∏ i, φ i (x i) := by
  rw [tprodL_apply, toDualMultilinearL_coe, PiTensorProduct.toDualMultilinear_tprod_apply]

/-- `toDualMultilinearL` is injective on `CompletedPiInjectiveTensor 𝕜 E`. -/
theorem toDualMultilinearL_injective :
    Function.Injective (toDualMultilinearL (𝕜 := 𝕜) (E := E)) :=
  (toDualMultilinearL (𝕜 := 𝕜) (E := E)).injective

/-- Extensionality of elements of `CompletedPiInjectiveTensor 𝕜 E` via `toDualMultilinearL`. -/
theorem ext_toDualMultilinearL {w₁ w₂ : CompletedPiInjectiveTensor 𝕜 E}
    (h : ∀ φ : ∀ i, StrongDual 𝕜 (E i), toDualMultilinearL w₁ φ = toDualMultilinearL w₂ φ) :
    w₁ = w₂ :=
  toDualMultilinearL_injective (ContinuousMultilinearMap.ext h)

/-- An element `w : CompletedPiInjectiveTensor 𝕜 E` vanishes if `toDualMultilinearL w φ = 0` for
every tuple of continuous linear functionals `φ`. -/
theorem eq_zero_of_forall_toDualMultilinearL_eq_zero {w : CompletedPiInjectiveTensor 𝕜 E}
    (h : ∀ φ : ∀ i, StrongDual 𝕜 (E i), toDualMultilinearL w φ = 0) : w = 0 :=
  ext_toDualMultilinearL fun φ ↦ by simp [h φ]

/-- Functorial action of bounded linear maps `f i : E i →L[𝕜] F i` on
`CompletedPiInjectiveTensor`. -/
def mapL {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
    (f : ∀ i, E i →L[𝕜] F i) :
    CompletedPiInjectiveTensor 𝕜 E →L[𝕜] CompletedPiInjectiveTensor 𝕜 F :=
  (PiInjectiveTensor.mapL f).completion

/-- Definitional unfolding of `CompletedPiInjectiveTensor.mapL`. -/
theorem mapL_def {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
    (f : ∀ i, E i →L[𝕜] F i) : mapL f = (PiInjectiveTensor.mapL f).completion := (rfl)

@[simp, grind =]
theorem mapL_coe {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
    (f : ∀ i, E i →L[𝕜] F i) (u : PiInjectiveTensor 𝕜 E) :
    mapL f u = PiInjectiveTensor.mapL f u :=
  ContinuousLinearMap.completion_apply_coe _ u

@[simp, grind =]
theorem mapL_tprodL {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
    (f : ∀ i, E i →L[𝕜] F i) (x : ∀ i, E i) :
    mapL f (tprodL 𝕜 E x) = tprodL 𝕜 F (fun i ↦ f i (x i)) := by
  simp [tprodL_apply]

/-- Operator norm bound `‖mapL f‖ ≤ ∏ i, ‖f i‖` for `CompletedPiInjectiveTensor.mapL`. -/
theorem norm_mapL_le {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
    (f : ∀ i, E i →L[𝕜] F i) : ‖mapL f‖ ≤ ∏ i, ‖f i‖ :=
  (ContinuousLinearMap.norm_completion _).trans_le (PiInjectiveTensor.norm_mapL_le f)

@[simp, grind =]
theorem mapL_id :
    mapL (fun i ↦ ContinuousLinearMap.id 𝕜 (E i)) =
      ContinuousLinearMap.id 𝕜 (CompletedPiInjectiveTensor 𝕜 E) :=
  continuousLinearMap_ext fun _ ↦ by simp

/-- Functorial composition law for `CompletedPiInjectiveTensor.mapL`. -/
theorem mapL_comp {F G : ι → Type*}
    [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
    [∀ i, SeminormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]
    (g : ∀ i, F i →L[𝕜] G i) (f : ∀ i, E i →L[𝕜] F i) :
    mapL (fun i ↦ g i ∘L f i) = mapL g ∘L mapL f :=
  continuousLinearMap_ext fun _ ↦ by simp

@[simp, grind =]
theorem toDualMultilinearL_mapL_apply {F : ι → Type*}
    [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
    (f : ∀ i, E i →L[𝕜] F i) (w : CompletedPiInjectiveTensor 𝕜 E)
    (ψ : ∀ i, StrongDual 𝕜 (F i)) :
    toDualMultilinearL (mapL f w) ψ = toDualMultilinearL w (fun i ↦ ψ i ∘L f i) := by
  have hclm : ((ContinuousMultilinearMap.apply 𝕜 (fun i ↦ StrongDual 𝕜 (F i)) 𝕜 ψ).comp
        toDualMultilinearL.toContinuousLinearMap).comp (mapL f) =
      (ContinuousMultilinearMap.apply 𝕜 (fun i ↦ StrongDual 𝕜 (E i)) 𝕜
        (fun i ↦ ψ i ∘L f i)).comp toDualMultilinearL.toContinuousLinearMap :=
    continuousLinearMap_ext fun _ ↦ by simp
  exact congr($hclm w)

/-- Isometric equivalence relabeling the factors of `CompletedPiInjectiveTensor 𝕜 E` along `e`. -/
def reindex {κ : Type*} [Fintype κ] (e : ι ≃ κ) :
    CompletedPiInjectiveTensor 𝕜 E ≃ₗᵢ[𝕜] CompletedPiInjectiveTensor 𝕜 (fun k ↦ E (e.symm k)) :=
  (PiInjectiveTensor.reindex (𝕜 := 𝕜) (E := E) e).completion

/-- Definitional unfolding of `CompletedPiInjectiveTensor.reindex`. -/
theorem reindex_def {κ : Type*} [Fintype κ] (e : ι ≃ κ) :
    reindex (𝕜 := 𝕜) (E := E) e = (PiInjectiveTensor.reindex (𝕜 := 𝕜) (E := E) e).completion :=
  (rfl)

@[simp, grind =]
theorem reindex_coe {κ : Type*} [Fintype κ] (e : ι ≃ κ) (u : PiInjectiveTensor 𝕜 E) :
    reindex e (u : CompletedPiInjectiveTensor 𝕜 E) =
      (PiInjectiveTensor.reindex e u : CompletedPiInjectiveTensor 𝕜 (fun k ↦ E (e.symm k))) :=
  LinearIsometryEquiv.completion_apply_coe _ u

@[simp, grind =]
theorem reindex_symm_coe {κ : Type*} [Fintype κ] (e : ι ≃ κ)
    (u : PiInjectiveTensor 𝕜 (fun k ↦ E (e.symm k))) :
    (reindex e).symm (u : CompletedPiInjectiveTensor 𝕜 (fun k ↦ E (e.symm k))) =
      ((PiInjectiveTensor.reindex e).symm u : CompletedPiInjectiveTensor 𝕜 E) :=
  LinearIsometryEquiv.completion_symm_apply_coe _ u

@[simp, grind =]
theorem reindex_tprodL {κ : Type*} [Fintype κ] (e : ι ≃ κ) (x : ∀ i, E i) :
    reindex e (tprodL 𝕜 E x) = tprodL 𝕜 (fun k ↦ E (e.symm k)) (fun k ↦ x (e.symm k)) := by
  simp [tprodL_apply]

/-- Inverse action of `reindex e` on pure tensors. -/
theorem reindex_symm_tprodL {κ : Type*} [Fintype κ] (e : ι ≃ κ) (x : ∀ i, E i) :
    (reindex e).symm (tprodL 𝕜 (fun k ↦ E (e.symm k)) (fun k ↦ x (e.symm k))) = tprodL 𝕜 E x :=
  (reindex e).injective (by simp)

end Seminormed

section ContractionAndPeelOff

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

private def contractExceptBidual (j : ι) (φ : ∀ i, StrongDual 𝕜 (E i)) :
    CompletedPiInjectiveTensor 𝕜 E →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 (E j)) := by
  classical
  let mkDual : CompletedPiInjectiveTensor 𝕜 E → ∀ ψ : StrongDual 𝕜 (E j), 𝕜 :=
    fun w ψ ↦ toDualMultilinearL w (Function.update φ j ψ)
  let evalW (w : CompletedPiInjectiveTensor 𝕜 E) : StrongDual 𝕜 (E j) →ₗ[𝕜] 𝕜 :=
    { toFun := mkDual w
      map_add' := fun ψ₁ ψ₂ ↦ (toDualMultilinearL w).map_update_add φ j ψ₁ ψ₂
      map_smul' := fun c ψ ↦ (toDualMultilinearL w).map_update_smul φ j c ψ }
  have hevalW_bound : ∀ (w : CompletedPiInjectiveTensor 𝕜 E) (ψ : StrongDual 𝕜 (E j)),
      ‖evalW w ψ‖ ≤ (‖w‖ * ∏ i ∈ Finset.univ.erase j, ‖φ i‖) * ‖ψ‖ := fun w ψ ↦ by
    calc ‖toDualMultilinearL w (Function.update φ j ψ)‖
        ≤ ‖toDualMultilinearL w‖ * ∏ i, ‖Function.update φ j ψ i‖ :=
          (toDualMultilinearL w).le_opNorm _
      _ = ‖w‖ * (‖ψ‖ * ∏ i ∈ Finset.univ.erase j, ‖φ i‖) := by
          rw [toDualMultilinearL.norm_map w]; congr 1
          rw [← Finset.mul_prod_erase Finset.univ
            (fun i ↦ ‖Function.update φ j ψ i‖) (Finset.mem_univ j), Function.update_self]
          refine congrArg (‖ψ‖ * ·) (Finset.prod_congr rfl fun i hi ↦ ?_)
          exact congrArg norm (Function.update_of_ne (Finset.ne_of_mem_erase hi) ψ φ)
      _ = (‖w‖ * ∏ i ∈ Finset.univ.erase j, ‖φ i‖) * ‖ψ‖ := by ring
  let inner : CompletedPiInjectiveTensor 𝕜 E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 (E j)) :=
    { toFun := fun w ↦
        (evalW w).mkContinuous (‖w‖ * ∏ i ∈ Finset.univ.erase j, ‖φ i‖) (hevalW_bound w)
      map_add' := fun w₁ w₂ ↦ by ext ψ; simp [evalW, mkDual]
      map_smul' := fun c w ↦ by ext ψ; simp [evalW, mkDual] }
  exact inner.mkContinuous (∏ i ∈ Finset.univ.erase j, ‖φ i‖) fun w ↦
    (LinearMap.mkContinuous_norm_le (evalW w)
      (mul_nonneg (norm_nonneg w) (Finset.prod_nonneg fun i _ ↦ norm_nonneg (φ i)))
      (hevalW_bound w)).trans_eq (mul_comm _ _)

private theorem contractExceptBidual_tprodL (j : ι) (φ : ∀ i, StrongDual 𝕜 (E i))
    (x : ∀ i, E i) :
    contractExceptBidual j φ (tprodL 𝕜 E x) =
      let _ := Classical.decEq ι
      NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E j)
        ((∏ i ∈ Finset.univ.erase j, φ i (x i)) • x j) := by
  classical
  ext ψ
  change toDualMultilinearL (tprodL 𝕜 E x) (Function.update φ j ψ) =
    ψ ((∏ i ∈ Finset.univ.erase j, φ i (x i)) • x j)
  rw [toDualMultilinearL_tprodL, map_smul, smul_eq_mul,
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ Function.update φ j ψ i (x i)) (Finset.mem_univ j),
    Function.update_self, mul_comm]
  refine congrArg (· * ψ (x j)) (Finset.prod_congr rfl fun i hi ↦ ?_)
  exact congrFun (congrArg DFunLike.coe (Function.update_of_ne (Finset.ne_of_mem_erase hi) ψ φ))
    (x i)

private theorem contractExceptBidual_mem_range (j : ι) [CompleteSpace (E j)]
    (φ : ∀ i, StrongDual 𝕜 (E i)) (w : CompletedPiInjectiveTensor 𝕜 E) :
    contractExceptBidual j φ w ∈
      LinearMap.range (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E j)).toLinearMap := by
  let emb := NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E j)
  have hclosed : IsClosed (Set.range emb) :=
    emb.isometry.isUniformInducing.isComplete_range.isClosed
  induction w using Completion.induction_on with
  | hp => exact hclosed.preimage (contractExceptBidual j φ).continuous
  | ih u =>
    rcases u with ⟨v⟩
    induction v using _root_.PiTensorProduct.induction_on with
    | smul_tprod c x =>
      rw [PiInjectiveTensor.mk_smul, Completion.coe_smul, map_smul]
      refine Submodule.smul_mem _ c ?_
      classical
      rw [← tprodL_apply, contractExceptBidual_tprodL]
      exact LinearMap.mem_range_self _ _
    | add v₁ v₂ hv₁ hv₂ =>
      rw [PiInjectiveTensor.mk_add, Completion.coe_add, map_add]
      exact Submodule.add_mem _ hv₁ hv₂

/-- Contraction of a completed injective tensor `w : CompletedPiInjectiveTensor 𝕜 E` against
continuous linear functionals `φ i` in every slot `i ≠ j`, producing a vector in the Banach space
`E j`. The value `φ j` at the uncontracted index `j` is unused. -/
def contractExcept (j : ι) [CompleteSpace (E j)] (φ : ∀ i, StrongDual 𝕜 (E i)) :
    CompletedPiInjectiveTensor 𝕜 E →L[𝕜] E j :=
  let emb := NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E j)
  emb.equivRange.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((contractExceptBidual j φ).codRestrict (LinearMap.range emb.toLinearMap)
      (contractExceptBidual_mem_range j φ))

/-- Applying any functional `ψ : StrongDual 𝕜 (E j)` to `contractExcept j φ w` evaluates
`toDualMultilinearL w` at `Function.update φ j ψ`. -/
@[simp, grind =]
theorem apply_contractExcept [DecidableEq ι] (j : ι) [CompleteSpace (E j)]
    (φ : ∀ i, StrongDual 𝕜 (E i)) (w : CompletedPiInjectiveTensor 𝕜 E) (ψ : StrongDual 𝕜 (E j)) :
    ψ (contractExcept j φ w) = toDualMultilinearL w (Function.update φ j ψ) := by
  dsimp only [contractExcept]
  let emb := NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E j)
  have happ : emb (emb.equivRange.symm ⟨contractExceptBidual j φ w,
      contractExceptBidual_mem_range j φ w⟩) = contractExceptBidual j φ w :=
    congrArg Subtype.val
      (emb.equivRange.apply_symm_apply ⟨contractExceptBidual j φ w,
        contractExceptBidual_mem_range j φ w⟩)
  change emb (emb.equivRange.symm ⟨contractExceptBidual j φ w,
    contractExceptBidual_mem_range j φ w⟩) ψ = _
  rw [happ]
  change toDualMultilinearL w (@Function.update _ _ (Classical.decEq ι) φ j ψ) =
    toDualMultilinearL w (Function.update φ j ψ)
  congr 2
  exact Subsingleton.elim _ _

@[simp, grind =]
theorem contractExcept_tprodL [DecidableEq ι] (j : ι) [CompleteSpace (E j)]
    (φ : ∀ i, StrongDual 𝕜 (E i)) (x : ∀ i, E i) :
    contractExcept j φ (tprodL 𝕜 E x) = (∏ i ∈ Finset.univ.erase j, φ i (x i)) • x j := by
  apply (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E j)).injective
  ext ψ
  change ψ (contractExcept j φ (tprodL 𝕜 E x)) = ψ ((∏ i ∈ Finset.univ.erase j, φ i (x i)) • x j)
  rw [apply_contractExcept, toDualMultilinearL_tprodL, map_smul, smul_eq_mul,
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ Function.update φ j ψ i (x i)) (Finset.mem_univ j),
    Function.update_self, mul_comm]
  refine congrArg (· * ψ (x j)) (Finset.prod_congr rfl fun i hi ↦ ?_)
  exact congrFun (congrArg DFunLike.coe (Function.update_of_ne (Finset.ne_of_mem_erase hi) ψ φ))
    (x i)

/-- Norm bound `‖contractExcept j φ‖ ≤ ∏ i ∈ Finset.univ.erase j, ‖φ i‖`. -/
theorem norm_contractExcept_le [DecidableEq ι] (j : ι) [CompleteSpace (E j)]
    (φ : ∀ i, StrongDual 𝕜 (E i)) :
    ‖contractExcept j φ‖ ≤ ∏ i ∈ Finset.univ.erase j, ‖φ i‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.prod_nonneg fun i _ ↦ norm_nonneg (φ i)) fun w ↦ ?_
  refine NormedSpace.norm_le_dual_bound 𝕜 (contractExcept j φ w)
    (mul_nonneg (Finset.prod_nonneg fun i _ ↦ norm_nonneg (φ i)) (norm_nonneg w)) fun ψ ↦ ?_
  rw [apply_contractExcept]
  calc ‖toDualMultilinearL w (Function.update φ j ψ)‖
      ≤ ‖toDualMultilinearL w‖ * ∏ i, ‖Function.update φ j ψ i‖ :=
        (toDualMultilinearL w).le_opNorm _
    _ = ‖w‖ * (‖ψ‖ * ∏ i ∈ Finset.univ.erase j, ‖φ i‖) := by
        rw [toDualMultilinearL.norm_map w]; congr 1
        rw [← Finset.mul_prod_erase Finset.univ
          (fun i ↦ ‖Function.update φ j ψ i‖) (Finset.mem_univ j), Function.update_self]
        refine congrArg (‖ψ‖ * ·) (Finset.prod_congr rfl fun i hi ↦ ?_)
        exact congrArg norm (Function.update_of_ne (Finset.ne_of_mem_erase hi) ψ φ)
    _ = (∏ i ∈ Finset.univ.erase j, ‖φ i‖) * ‖w‖ * ‖ψ‖ := by ring

/-- **Unconditional elementary-dual point-separation (`peelOff_eq_zero`).**
If each Banach space `E i` carries a point-separating family `L i : Set (StrongDual 𝕜 (E i))`
(meaning `∀ y : E i, (∀ ψ ∈ L i, ψ y = 0) → y = 0`), then any completed injective tensor
`w : CompletedPiInjectiveTensor 𝕜 E` that vanishes on all elementary dual tuples `φ` with
`∀ i, φ i ∈ L i` is zero (`w = 0`). -/
theorem peelOff_eq_zero [∀ i, CompleteSpace (E i)]
    {L : ∀ i, Set (StrongDual 𝕜 (E i))}
    (hsep : ∀ (i : ι) (y : E i), (∀ ψ ∈ L i, ψ y = 0) → y = 0)
    {w : CompletedPiInjectiveTensor 𝕜 E}
    (hw : ∀ φ : ∀ i, StrongDual 𝕜 (E i), (∀ i, φ i ∈ L i) → toDualMultilinearL w φ = 0) :
    w = 0 := by
  classical
  suffices ∀ (s : Finset ι) (φ : ∀ i, StrongDual 𝕜 (E i)),
      (∀ i, i ∉ s → φ i ∈ L i) → toDualMultilinearL w φ = 0 from
    eq_zero_of_forall_toDualMultilinearL_eq_zero fun φ ↦
      this Finset.univ φ fun i hi ↦ absurd (Finset.mem_univ i) hi
  intro s
  induction s using Finset.induction with
  | empty => exact fun φ hφ ↦ hw φ fun i ↦ hφ i (Finset.notMem_empty i)
  | insert j s _ ih =>
    intro φ hφ
    have hzero_vec : contractExcept j φ w = 0 := by
      refine hsep j (contractExcept j φ w) fun ψ hψ ↦ ?_
      rw [apply_contractExcept]
      refine ih (Function.update φ j ψ) fun i hi ↦ ?_
      by_cases hij : i = j
      · subst hij; simpa only [Function.update_self] using hψ
      · rw [Function.update_of_ne hij]
        exact hφ i fun hmem ↦ (Finset.mem_insert.mp hmem).elim hij hi
    have heval := apply_contractExcept j φ w (φ j)
    rw [hzero_vec, map_zero, Function.update_eq_self] at heval
    exact heval.symm

end ContractionAndPeelOff

section PartitionAssemble

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
  {E : Fin n → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

private theorem partitionDualProduct_update_coord
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (w : ∀ S : P.parts, CompletedPiInjectiveTensor 𝕜 (fun i : S.1 ↦ E i.1))
    (φ : ∀ i : Fin n, StrongDual 𝕜 (E i)) (j : Fin n) (g : StrongDual 𝕜 (E j)) :
    (∏ S : P.parts, toDualMultilinearL (w S) (fun i ↦ Function.update φ j g i.1)) =
      toDualMultilinearL (w ⟨P.part j, P.part_mem.mpr (Finset.mem_univ j)⟩)
          (Function.update (fun i : P.part j ↦ φ i.1) ⟨j, P.mem_part (Finset.mem_univ j)⟩ g) *
        ∏ S ∈ Finset.univ.erase ⟨P.part j, P.part_mem.mpr (Finset.mem_univ j)⟩,
          toDualMultilinearL (w S) (fun i ↦ φ i.1) := by
  let S₀ : P.parts := ⟨P.part j, P.part_mem.mpr (Finset.mem_univ j)⟩
  have hjS₀ : j ∈ S₀.1 := P.mem_part (Finset.mem_univ j)
  rw [← Finset.mul_prod_erase Finset.univ
    (fun S : P.parts ↦ toDualMultilinearL (w S) (fun i ↦ Function.update φ j g i.1))
    (Finset.mem_univ S₀)]
  congr 1
  · congr 1; ext ⟨i, hi⟩
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i, hi⟩ : S₀.1) ≠ ⟨j, hjS₀⟩ := fun h ↦ hij (congrArg Subtype.val h)
      rw [Function.update_of_ne hij, Function.update_of_ne hne]
  · refine Finset.prod_congr rfl fun S hS ↦ ?_
    have hne : S ≠ S₀ := Finset.ne_of_mem_erase hS
    congr 1; ext i : 1
    have hij : i.1 ≠ j := fun h ↦ hne (Subtype.ext (P.part_eq_of_mem S.2 (h ▸ i.2)).symm)
    exact Function.update_of_ne hij g φ

private theorem partitionDualProduct_update_part
    (P : Finpartition (Finset.univ : Finset (Fin n))) [instP : DecidableEq P.parts]
    (w : ∀ S : P.parts, CompletedPiInjectiveTensor 𝕜 (fun i : S.1 ↦ E i.1))
    (S₀ : P.parts) (u : CompletedPiInjectiveTensor 𝕜 (fun i : S₀.1 ↦ E i.1))
    (φ : ∀ i : Fin n, StrongDual 𝕜 (E i)) :
    (∏ S : P.parts, toDualMultilinearL (Function.update w S₀ u S) (fun i ↦ φ i.1)) =
      toDualMultilinearL u (fun i ↦ φ i.1) *
        ∏ S ∈ Finset.univ.erase S₀, toDualMultilinearL (w S) (fun i ↦ φ i.1) := by
  rw [← Finset.mul_prod_erase Finset.univ
    (fun S : P.parts ↦ toDualMultilinearL (Function.update w S₀ u S) (fun i ↦ φ i.1))
    (Finset.mem_univ S₀), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun S hS ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hS)]

private theorem norm_prod_toDualMultilinearL_le
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (w : ∀ S : P.parts, CompletedPiInjectiveTensor 𝕜 (fun i : S.1 ↦ E i.1))
    (φ : ∀ i : Fin n, StrongDual 𝕜 (E i)) :
    ‖∏ S : P.parts, toDualMultilinearL (w S) (fun i ↦ φ i.1)‖ ≤
      (∏ S : P.parts, ‖w S‖) * ∏ i : Fin n, ‖φ i‖ := by
  rw [norm_prod]
  calc ∏ S : P.parts, ‖toDualMultilinearL (w S) (fun i ↦ φ i.1)‖
      ≤ ∏ S : P.parts, (‖w S‖ * ∏ i : S.1, ‖φ i.1‖) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun S _ ↦ by
          rw [← toDualMultilinearL.norm_map (w S)]
          exact (toDualMultilinearL (w S)).le_opNorm _
    _ = (∏ S : P.parts, ‖w S‖) * ∏ S : P.parts, ∏ i : S.1, ‖φ i.1‖ := Finset.prod_mul_distrib
    _ = (∏ S : P.parts, ‖w S‖) * ∏ i : Fin n, ‖φ i‖ := by
        congr 1
        let e : (Σ S : P.parts, S.1) ≃ Fin n :=
          P.equivSigmaParts.symm.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
        rw [← e.prod_comp (fun i ↦ ‖φ i‖), Fintype.prod_sigma]; rfl

/-- Continuous multilinear functional on `∀ i : Fin n, StrongDual 𝕜 (E i)` given by the
product of `toDualMultilinearL (w S)` over the parts `S` of `P`. -/
private def partitionDualProductBlock (P : Finpartition (Finset.univ : Finset (Fin n)))
    (w : ∀ S : P.parts, CompletedPiInjectiveTensor 𝕜 (fun i : S.1 ↦ E i.1)) :
    ContinuousMultilinearMap 𝕜 (fun i : Fin n ↦ StrongDual 𝕜 (E i)) 𝕜 :=
  let instFin : DecidableEq (Fin n) := inferInstance
  MultilinearMap.mkContinuous
    { toFun := fun φ ↦ ∏ S : P.parts, toDualMultilinearL (w S) (fun i ↦ φ i.1)
      map_update_add' := fun {inst} φ j f₁ f₂ ↦ by
        obtain rfl : inst = instFin := Subsingleton.elim _ _
        rw [partitionDualProduct_update_coord, partitionDualProduct_update_coord,
          partitionDualProduct_update_coord, (toDualMultilinearL _).map_update_add, add_mul]
      map_update_smul' := fun {inst} φ j c f ↦ by
        obtain rfl : inst = instFin := Subsingleton.elim _ _
        rw [partitionDualProduct_update_coord, partitionDualProduct_update_coord,
          (toDualMultilinearL _).map_update_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul,
          mul_assoc] }
    (∏ S : P.parts, ‖w S‖) (norm_prod_toDualMultilinearL_le P w)

/-- Product of dual evaluations across the parts of `P : Finpartition Finset.univ`, producing a
continuous multilinear functional on `∀ i : Fin n, StrongDual 𝕜 (E i)` with norm at most
`∏ S : P.parts, ‖w S‖`. -/
private def partitionDualProduct (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ContinuousMultilinearMap 𝕜
      (fun S : P.parts ↦ CompletedPiInjectiveTensor 𝕜 (fun i : S.1 ↦ E i.1))
      (ContinuousMultilinearMap 𝕜 (fun i : Fin n ↦ StrongDual 𝕜 (E i)) 𝕜) :=
  let instParts : DecidableEq P.parts := Classical.decEq P.parts
  MultilinearMap.mkContinuous
    { toFun := partitionDualProductBlock P
      map_update_add' := fun {inst} w S₀ u₁ u₂ ↦ by
        obtain rfl : inst = instParts := Subsingleton.elim _ _
        ext φ
        simp only [partitionDualProductBlock, MultilinearMap.coe_mkContinuous,
          MultilinearMap.coe_mk, add_apply]
        rw [partitionDualProduct_update_part (instP := instParts) P,
          partitionDualProduct_update_part (instP := instParts) P,
          partitionDualProduct_update_part (instP := instParts) P, map_add, add_apply, add_mul]
      map_update_smul' := fun {inst} w S₀ c u ↦ by
        obtain rfl : inst = instParts := Subsingleton.elim _ _
        ext φ
        simp only [partitionDualProductBlock, MultilinearMap.coe_mkContinuous,
          MultilinearMap.coe_mk, RingHom.id_apply, smul_apply, smul_eq_mul]
        rw [partitionDualProduct_update_part (instP := instParts) P,
          partitionDualProduct_update_part (instP := instParts) P,
          map_smul, smul_apply, smul_eq_mul, mul_assoc] }
    1 fun w ↦ by
      rw [one_mul]
      exact ContinuousMultilinearMap.opNorm_le_bound
        (Finset.prod_nonneg fun S _ ↦ norm_nonneg (w S)) (norm_prod_toDualMultilinearL_le P w)

private theorem partitionDualProduct_apply (P : Finpartition (Finset.univ : Finset (Fin n)))
    (w : ∀ S : P.parts, CompletedPiInjectiveTensor 𝕜 (fun i : S.1 ↦ E i.1))
    (φ : ∀ i : Fin n, StrongDual 𝕜 (E i)) :
    partitionDualProduct P w φ = ∏ S : P.parts, toDualMultilinearL (w S) (fun i ↦ φ i.1) :=
  rfl

private theorem partitionDualProduct_mem_range (P : Finpartition (Finset.univ : Finset (Fin n)))
    (w : ∀ S : P.parts, CompletedPiInjectiveTensor 𝕜 (fun i : S.1 ↦ E i.1)) :
    partitionDualProduct P w ∈
      LinearMap.range (toDualMultilinearL (𝕜 := 𝕜) (E := E)).toLinearMap := by
  classical
  let emb := toDualMultilinearL (𝕜 := 𝕜) (E := E)
  have hclosed : IsClosed (Set.range emb) :=
    emb.isometry.isUniformInducing.isComplete_range.isClosed
  suffices ∀ (s : Finset P.parts)
      (v : ∀ S : P.parts, CompletedPiInjectiveTensor 𝕜 (fun i : S.1 ↦ E i.1)),
      (∀ S, S ∉ s → ∃ x : ∀ i : S.1, E i.1, v S = tprodL 𝕜 (fun i : S.1 ↦ E i.1) x) →
      partitionDualProduct P v ∈ LinearMap.range emb.toLinearMap from
    this Finset.univ w fun S hS ↦ absurd (Finset.mem_univ S) hS
  intro s
  induction s using Finset.induction with
  | empty =>
    intro v hv
    choose x hx using fun S ↦ hv S (Finset.notMem_empty S)
    let xFull : ∀ i : Fin n, E i := fun i ↦
      x ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩ ⟨i, P.mem_part (Finset.mem_univ i)⟩
    refine ⟨tprodL 𝕜 E xFull, ?_⟩
    ext φ
    change emb (tprodL 𝕜 E xFull) φ = partitionDualProduct P v φ
    rw [toDualMultilinearL_tprodL, partitionDualProduct_apply]
    let e : (Σ S : P.parts, S.1) ≃ Fin n :=
      P.equivSigmaParts.symm.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
    rw [← e.prod_comp (fun i ↦ φ i (xFull i)), Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun S _ ↦ ?_
    rw [hx S, toDualMultilinearL_tprodL]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have he : e ⟨S, i⟩ = i.1 := rfl
    rw [he]
    have hx_eq : ∀ {S₁ S₂ : P.parts}, S₁ = S₂ →
        ∀ (hi₁ : i.1 ∈ S₁.1) (hi₂ : i.1 ∈ S₂.1), x S₁ ⟨i.1, hi₁⟩ = x S₂ ⟨i.1, hi₂⟩ := by
      rintro S₁ S₂ rfl _ _; rfl
    exact congrArg (φ i.1) (hx_eq (Subtype.ext (P.part_eq_of_mem S.2 i.2)) _ i.2)
  | insert S₀ s _ ih =>
    intro v hv
    have hcont : Continuous (fun z : CompletedPiInjectiveTensor 𝕜 (fun i : S₀.1 ↦ E i.1) ↦
        partitionDualProduct P (Function.update v S₀ z)) :=
      (partitionDualProduct P).cont.comp (continuous_pi fun S ↦ by
        by_cases hSS₀ : S = S₀
        · subst hSS₀; simpa only [Function.update_self] using continuous_id'
        · simpa only [Function.update_of_ne hSS₀] using continuous_const)
    have hmem_z : ∀ z : CompletedPiInjectiveTensor 𝕜 (fun i : S₀.1 ↦ E i.1),
        partitionDualProduct P (Function.update v S₀ z) ∈ LinearMap.range emb.toLinearMap := by
      intro z
      induction z using Completion.induction_on with
      | hp => exact hclosed.preimage hcont
      | ih u₀ =>
        rcases u₀ with ⟨t₀⟩
        induction t₀ using _root_.PiTensorProduct.induction_on with
        | smul_tprod c y₀ =>
          rw [PiInjectiveTensor.mk_smul, Completion.coe_smul,
            (partitionDualProduct P).map_update_smul]
          refine Submodule.smul_mem _ c ?_
          refine ih (Function.update v S₀ (tprodL 𝕜 (fun i : S₀.1 ↦ E i.1) y₀)) fun S hS ↦ ?_
          by_cases hSS₀ : S = S₀
          · subst hSS₀; exact ⟨y₀, Function.update_self S _ v⟩
          · rw [Function.update_of_ne hSS₀]
            exact hv S fun hmem ↦ (Finset.mem_insert.mp hmem).elim hSS₀ hS
        | add t₁ t₂ ht₁ ht₂ =>
          rw [PiInjectiveTensor.mk_add, Completion.coe_add,
            (partitionDualProduct P).map_update_add]
          exact Submodule.add_mem _ ht₁ ht₂
    simpa only [Function.update_eq_self] using hmem_z (v S₀)

/-- Contractive continuous multilinear assembly map across a finite partition
`P : Finpartition (Finset.univ : Finset (Fin n))`, sending a family of completed injective block
tensors `w S : CompletedPiInjectiveTensor 𝕜 (fun i : S.1 ↦ E i.1)` to the assembled tensor in
`CompletedPiInjectiveTensor 𝕜 E`. -/
def partitionAssemble (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ContinuousMultilinearMap 𝕜
      (fun S : P.parts ↦ CompletedPiInjectiveTensor 𝕜 (fun i : S.1 ↦ E i.1))
      (CompletedPiInjectiveTensor 𝕜 E) :=
  let emb := toDualMultilinearL (𝕜 := 𝕜) (E := E)
  let invRange : LinearMap.range emb.toLinearMap →L[𝕜] CompletedPiInjectiveTensor 𝕜 E :=
    emb.equivRange.symm.toLinearIsometry.toContinuousLinearMap
  invRange.compContinuousMultilinearMap
    ((partitionDualProduct P).codRestrict (LinearMap.range emb.toLinearMap)
      (partitionDualProduct_mem_range P))

/-- Evaluating `toDualMultilinearL` on `partitionAssemble P w` factors as the product of the block
dual evaluations `toDualMultilinearL (w S) (fun i ↦ φ i.1)` over `S : P.parts`. -/
@[simp, grind =]
theorem toDualMultilinearL_partitionAssemble (P : Finpartition (Finset.univ : Finset (Fin n)))
    (w : ∀ S : P.parts, CompletedPiInjectiveTensor 𝕜 (fun i : S.1 ↦ E i.1))
    (φ : ∀ i : Fin n, StrongDual 𝕜 (E i)) :
    toDualMultilinearL (partitionAssemble P w) φ =
      ∏ S : P.parts, toDualMultilinearL (w S) (fun i ↦ φ i.1) := by
  dsimp only [partitionAssemble]
  let emb := toDualMultilinearL (𝕜 := 𝕜) (E := E)
  have happ : emb (emb.equivRange.symm ⟨partitionDualProduct P w,
      partitionDualProduct_mem_range P w⟩) = partitionDualProduct P w :=
    congrArg Subtype.val
      (emb.equivRange.apply_symm_apply ⟨partitionDualProduct P w,
        partitionDualProduct_mem_range P w⟩)
  change emb (emb.equivRange.symm ⟨partitionDualProduct P w,
    partitionDualProduct_mem_range P w⟩) φ = _
  rw [happ, partitionDualProduct_apply]

/-- `partitionAssemble P` is contractive (`‖partitionAssemble P‖ ≤ 1`). -/
theorem norm_partitionAssemble_le (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ‖partitionAssemble (𝕜 := 𝕜) (E := E) P‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun w ↦ ?_
  rw [one_mul, ← toDualMultilinearL.norm_map (partitionAssemble P w)]
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.prod_nonneg fun S _ ↦ norm_nonneg (w S)) fun φ ↦ ?_
  rw [toDualMultilinearL_partitionAssemble]
  exact norm_prod_toDualMultilinearL_le P w φ

/-- On block pure tensors `fun S ↦ tprodL 𝕜 _ (fun i ↦ x i.1)`, `partitionAssemble P` produces the
ambient pure tensor `tprodL 𝕜 E x`. -/
theorem partitionAssemble_tprodL (P : Finpartition (Finset.univ : Finset (Fin n)))
    (x : ∀ i : Fin n, E i) :
    partitionAssemble P (fun S ↦ tprodL 𝕜 (fun i : S.1 ↦ E i.1) (fun i ↦ x i.1)) =
      tprodL 𝕜 E x := by
  refine ext_toDualMultilinearL fun φ ↦ ?_
  rw [toDualMultilinearL_partitionAssemble, toDualMultilinearL_tprodL]
  let e : (Σ S : P.parts, S.1) ≃ Fin n :=
    P.equivSigmaParts.symm.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
  rw [← e.prod_comp (fun i ↦ φ i (x i)), Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun S _ ↦ ?_
  rw [toDualMultilinearL_tprodL]
  rfl

/-- Concrete non-vacuity witness on `CompletedPiInjectiveTensor ℝ (fun _ : Fin 2 ↦
EuclideanSpace ℝ (Fin 2))`: the pure tensor `e₀ ⊗ₜ e₁` has norm `1` and is nonzero. -/
theorem tprodL_single_euclideanSpace_fin_two_ne_zero :
    tprodL ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))
      (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) ≠ 0 := by
  intro h
  have hnorm :
      ‖tprodL ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))
        (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ))‖ = 1 := by
    rw [norm_tprodL_apply]; simp [PiLp.norm_single]
  rw [h, norm_zero] at hnorm
  exact zero_ne_one hnorm

end PartitionAssemble

end CompletedPiInjectiveTensor

end PaperLib.PiTensorProduct

/-! ### Binary `CompletedInjectiveTensor` contraction, peel-off, and concrete witnesses -/

open TauCeti

namespace PaperLib.InjectiveTensor

section BilinearMap

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Canonical contractive bilinear map `(x, y) ↦ ⟨x ⊗ₜ y⟩` into `TauCeti.InjectiveTensor 𝕜 E F`. -/
def tmulL : E →L[𝕜] F →L[𝕜] TauCeti.InjectiveTensor 𝕜 E F :=
  (ContinuousLinearMap.compL 𝕜 F (ProjectiveTensor 𝕜 E F) (TauCeti.InjectiveTensor 𝕜 E F)
    (ProjectiveTensor.toInjectiveTensor 𝕜 E F)).comp (ProjectiveTensor.tmulL 𝕜 E F)

variable {𝕜 E F}

/-- Definitional unfolding of `InjectiveTensor.tmulL`. -/
theorem tmulL_def :
    tmulL 𝕜 E F =
      (ContinuousLinearMap.compL 𝕜 F (ProjectiveTensor 𝕜 E F) (TauCeti.InjectiveTensor 𝕜 E F)
        (ProjectiveTensor.toInjectiveTensor 𝕜 E F)).comp (ProjectiveTensor.tmulL 𝕜 E F) := (rfl)

@[simp, grind =]
theorem tmulL_apply (x : E) (y : F) : tmulL 𝕜 E F x y = ⟨x ⊗ₜ y⟩ := by simp [tmulL]

/-- Operator norm bound `‖InjectiveTensor.tmulL 𝕜 E F‖ ≤ 1`. -/
theorem norm_tmulL_le : ‖tmulL 𝕜 E F‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ ?_
  rw [tmulL_apply, TauCeti.InjectiveTensor.norm_def]
  exact TensorProduct.injectiveSeminorm_tmul_le x y

/-- Isometric linear map sending `u : TauCeti.InjectiveTensor 𝕜 E F` to
`TensorProduct.contractStrongDual 𝕜 E F u.toTensorProduct : StrongDual 𝕜 E →L[𝕜] F`. -/
def contractStrongDualLI : TauCeti.InjectiveTensor 𝕜 E F →ₗᵢ[𝕜] (StrongDual 𝕜 E →L[𝕜] F) where
  toLinearMap := (TensorProduct.contractStrongDual 𝕜 E F).comp
    (TauCeti.InjectiveTensor.linearEquiv 𝕜 E F).toLinearMap
  norm_map' u := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, TauCeti.InjectiveTensor.linearEquiv_apply,
      TauCeti.InjectiveTensor.norm_def, TensorProduct.injectiveSeminorm_apply]

@[simp, grind =]
theorem contractStrongDualLI_apply (u : TauCeti.InjectiveTensor 𝕜 E F) :
    contractStrongDualLI u = TensorProduct.contractStrongDual 𝕜 E F u.toTensorProduct := by
  simp [contractStrongDualLI]

end BilinearMap

end PaperLib.InjectiveTensor

namespace PaperLib.CompletedInjectiveTensor

section NontriviallyNormedField

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Canonical contractive bilinear map `(x, y) ↦ ↑⟨x ⊗ₜ y⟩` into
`TauCeti.CompletedInjectiveTensor 𝕜 E F`. -/
def tmulL : E →L[𝕜] F →L[𝕜] TauCeti.CompletedInjectiveTensor 𝕜 E F :=
  (ContinuousLinearMap.compL 𝕜 F (TauCeti.InjectiveTensor 𝕜 E F)
    (TauCeti.CompletedInjectiveTensor 𝕜 E F)
    Completion.toComplL).comp (PaperLib.InjectiveTensor.tmulL 𝕜 E F)

/-- Definitional unfolding of `CompletedInjectiveTensor.tmulL`. -/
theorem tmulL_def :
    tmulL (𝕜 := 𝕜) (E := E) (F := F) =
      (ContinuousLinearMap.compL 𝕜 F (TauCeti.InjectiveTensor 𝕜 E F)
        (TauCeti.CompletedInjectiveTensor 𝕜 E F)
        Completion.toComplL).comp (PaperLib.InjectiveTensor.tmulL 𝕜 E F) := (rfl)

@[grind =]
theorem tmulL_apply (x : E) (y : F) :
    tmulL x y =
      ((⟨x ⊗ₜ y⟩ : TauCeti.InjectiveTensor 𝕜 E F) : TauCeti.CompletedInjectiveTensor 𝕜 E F) := by
  simp [tmulL]

/-- Operator norm bound `‖tmulL (𝕜 := 𝕜) (E := E) (F := F)‖ ≤ 1`. -/
theorem norm_tmulL_le : ‖tmulL (𝕜 := 𝕜) (E := E) (F := F)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ ?_
  rw [tmulL_apply, Completion.norm_coe, TauCeti.InjectiveTensor.norm_def]
  exact TensorProduct.injectiveSeminorm_tmul_le x y

@[simp, grind =]
theorem mapL_tmulL {E' F' : Type*}
    [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']
    (f : E →L[𝕜] E') (g : F →L[𝕜] F') (x : E) (y : F) :
    TauCeti.CompletedInjectiveTensor.mapL f g (tmulL x y) = tmulL (f x) (g y) := by
  simp [tmulL_apply]

end NontriviallyNormedField

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

@[simp, grind =]
theorem norm_tmulL_apply (x : E) (y : F) : ‖tmulL (𝕜 := 𝕜) x y‖ = ‖x‖ * ‖y‖ := by
  rw [tmulL_apply, Completion.norm_coe, TauCeti.InjectiveTensor.norm_mk_tmul]

private def dualEvalAlgebraic (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) :
    TauCeti.InjectiveTensor 𝕜 E F →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    ((g.toLinearMap.comp (ContinuousLinearMap.apply 𝕜 F f).toLinearMap).comp
      PaperLib.InjectiveTensor.contractStrongDualLI.toLinearMap)
    (‖f‖ * ‖g‖) fun u ↦ by
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply,
        LinearIsometry.coe_toLinearMap, PaperLib.InjectiveTensor.contractStrongDualLI_apply]
      calc ‖g (TensorProduct.contractStrongDual 𝕜 E F u.toTensorProduct f)‖
          ≤ ‖g‖ * ‖TensorProduct.contractStrongDual 𝕜 E F u.toTensorProduct f‖ := g.le_opNorm _
        _ ≤ ‖g‖ * (‖u‖ * ‖f‖) := by
            gcongr; rw [TauCeti.InjectiveTensor.norm_def]
            exact TensorProduct.norm_contractStrongDual_apply_le u.toTensorProduct f
        _ = ‖f‖ * ‖g‖ * ‖u‖ := by ring

private theorem dualEvalAlgebraic_apply (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F)
    (u : TauCeti.InjectiveTensor 𝕜 E F) :
    dualEvalAlgebraic f g u = g (TensorProduct.contractStrongDual 𝕜 E F u.toTensorProduct f) := by
  simp [dualEvalAlgebraic]

/-- Elementary dual evaluation functional `w ↦ (f ⊗ g)(w)` on `CompletedInjectiveTensor 𝕜 E F`. -/
def dualEvalL (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) :
    TauCeti.CompletedInjectiveTensor 𝕜 E F →L[𝕜] 𝕜 :=
  (dualEvalAlgebraic f g).fromCompletion

@[simp, grind =]
theorem dualEvalL_coe (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F)
    (u : TauCeti.InjectiveTensor 𝕜 E F) :
    dualEvalL f g u = g (TensorProduct.contractStrongDual 𝕜 E F u.toTensorProduct f) := by
  dsimp only [dualEvalL]
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  exact dualEvalAlgebraic_apply f g u

@[simp, grind =]
theorem dualEvalL_tmulL (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) (x : E) (y : F) :
    dualEvalL f g (tmulL x y) = f x * g y := by
  rw [tmulL_apply, dualEvalL_coe]; simp [smul_eq_mul]

/-- Operator norm bound `‖dualEvalL f g‖ ≤ ‖f‖ * ‖g‖`. -/
theorem norm_dualEvalL_le (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) :
    ‖dualEvalL f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [dualEvalL, ContinuousLinearMap.norm_fromCompletion]
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- An element of `CompletedInjectiveTensor 𝕜 E F` vanishes if all elementary dual evaluations
`dualEvalL f g w` vanish. -/
theorem eq_zero_of_forall_dualEvalL_eq_zero {w : TauCeti.CompletedInjectiveTensor 𝕜 E F}
    (h : ∀ (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F), dualEvalL f g w = 0) : w = 0 := by
  rw [← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg w)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨u, hu⟩ : ∃ u : TauCeti.InjectiveTensor 𝕜 E F,
      ‖w - (u : TauCeti.CompletedInjectiveTensor 𝕜 E F)‖ < ε / 2 := by
    have hmem : w ∈ closure (Set.range ((↑) : TauCeti.InjectiveTensor 𝕜 E F →
        TauCeti.CompletedInjectiveTensor 𝕜 E F)) := Completion.denseRange_coe w
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Metric.mem_closure_iff.mp hmem (ε / 2) hε2
    exact ⟨u, by rwa [dist_eq_norm] at hu⟩
  have hu_norm : ‖u‖ ≤ ε / 2 := by
    rw [TauCeti.InjectiveTensor.norm_def, TensorProduct.injectiveSeminorm_apply]
    refine ContinuousLinearMap.opNorm_le_bound _ hε2.le fun f ↦ ?_
    let y := TensorProduct.contractStrongDual 𝕜 E F u.toTensorProduct f
    obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector'' 𝕜 y
    have heq : g y = dualEvalL f g ((u : TauCeti.CompletedInjectiveTensor 𝕜 E F) - w) := by
      rw [map_sub, h f g, sub_zero, dualEvalL_coe]
    calc ‖y‖
        = ‖(‖y‖ : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg y)]
      _ = ‖dualEvalL f g ((u : TauCeti.CompletedInjectiveTensor 𝕜 E F) - w)‖ := by
          rw [← hg_val, heq]
      _ ≤ ‖dualEvalL f g‖ * ‖(u : TauCeti.CompletedInjectiveTensor 𝕜 E F) - w‖ :=
          (dualEvalL f g).le_opNorm _
      _ ≤ (‖f‖ * ‖g‖) * ‖w - (u : TauCeti.CompletedInjectiveTensor 𝕜 E F)‖ := by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_right (norm_dualEvalL_le f g) (norm_nonneg _)
      _ ≤ (‖f‖ * 1) * (ε / 2) := by gcongr
      _ = (ε / 2) * ‖f‖ := by ring
  let uC : TauCeti.CompletedInjectiveTensor 𝕜 E F := u
  calc ‖w‖ = ‖(w - uC) + uC‖ := by abel_nf
    _ ≤ ‖w - uC‖ + ‖uC‖ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := by rw [Completion.norm_coe]; exact add_le_add hu.le hu_norm
    _ = ε := add_halves ε

end RCLike

section ContractNormed

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Left contraction of `w : CompletedInjectiveTensor 𝕜 E F` against `f : StrongDual 𝕜 E`,
producing an element of the Banach space `F`. -/
def contractLeft [CompleteSpace F] (f : StrongDual 𝕜 E) :
    TauCeti.CompletedInjectiveTensor 𝕜 E F →L[𝕜] F :=
  ((ContinuousLinearMap.apply 𝕜 F f).comp
    PaperLib.InjectiveTensor.contractStrongDualLI.toContinuousLinearMap).fromCompletion

/-- Definitional unfolding of `contractLeft`. -/
theorem contractLeft_def [CompleteSpace F] (f : StrongDual 𝕜 E) :
    contractLeft (F := F) f =
      ((ContinuousLinearMap.apply 𝕜 F f).comp
        PaperLib.InjectiveTensor.contractStrongDualLI.toContinuousLinearMap).fromCompletion := (rfl)

@[simp, grind =]
theorem contractLeft_coe [CompleteSpace F] (f : StrongDual 𝕜 E)
    (u : TauCeti.InjectiveTensor 𝕜 E F) :
    contractLeft f u = TensorProduct.contractStrongDual 𝕜 E F u.toTensorProduct f := by
  rw [contractLeft_def, ContinuousLinearMap.fromCompletion_apply_coe]
  simp

@[simp, grind =]
theorem contractLeft_tmulL [CompleteSpace F] (f : StrongDual 𝕜 E) (x : E) (y : F) :
    contractLeft f (tmulL x y) = f x • y := by
  rw [tmulL_apply, contractLeft_coe]; simp

@[simp, grind =]
theorem apply_contractLeft [CompleteSpace F] (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F)
    (w : TauCeti.CompletedInjectiveTensor 𝕜 E F) :
    g (contractLeft f w) = dualEvalL f g w := by
  have hclm : g.comp (contractLeft f) = dualEvalL f g :=
    TauCeti.CompletedInjectiveTensor.continuousLinearMap_ext fun x y ↦ by
      rw [← tmulL_apply, ContinuousLinearMap.comp_apply, contractLeft_tmulL, dualEvalL_tmulL,
        map_smul, smul_eq_mul]
  exact congr($hclm w)

/-- Norm bound `‖contractLeft f‖ ≤ ‖f‖`. -/
theorem norm_contractLeft_le [CompleteSpace F] (f : StrongDual 𝕜 E) :
    ‖contractLeft (F := F) f‖ ≤ ‖f‖ := by
  rw [contractLeft_def, ContinuousLinearMap.norm_fromCompletion]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun u ↦ ?_
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    LinearIsometry.coe_toContinuousLinearMap, PaperLib.InjectiveTensor.contractStrongDualLI_apply,
    TauCeti.InjectiveTensor.norm_def, mul_comm] using
    TensorProduct.norm_contractStrongDual_apply_le u.toTensorProduct f

/-- Algebraic right contraction of `u : InjectiveTensor 𝕜 E F` against `g : StrongDual 𝕜 F`,
sending `⟨x ⊗ₜ y⟩` to `g y • x`. -/
private def contractRightAlgebraic (g : StrongDual 𝕜 F) : TauCeti.InjectiveTensor 𝕜 E F →L[𝕜] E :=
  let L : E ⊗[𝕜] F →ₗ[𝕜] E :=
    (TensorProduct.rid 𝕜 E).toLinearMap.comp ((g : F →ₗ[𝕜] 𝕜).lTensor E)
  LinearMap.mkContinuous (L.comp (TauCeti.InjectiveTensor.linearEquiv 𝕜 E F).toLinearMap) ‖g‖
    fun u ↦ by
    have hpair : ∀ (v : E ⊗[𝕜] F) (f : StrongDual 𝕜 E),
        f (L v) = g (TensorProduct.contractStrongDual 𝕜 E F v f) := fun v f ↦ by
      induction v with
      | tmul x y => simp [L, mul_comm]
      | add u₁ u₂ hu₁ hu₂ => simp only [map_add, add_apply] at hu₁ hu₂ ⊢; rw [hu₁, hu₂]
    refine NormedSpace.norm_le_dual_bound 𝕜 _ (mul_nonneg (norm_nonneg g) (norm_nonneg u))
      fun f ↦ ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, TauCeti.InjectiveTensor.linearEquiv_apply,
      hpair u.toTensorProduct f]
    calc ‖g (TensorProduct.contractStrongDual 𝕜 E F u.toTensorProduct f)‖
        ≤ ‖g‖ * ‖TensorProduct.contractStrongDual 𝕜 E F u.toTensorProduct f‖ := g.le_opNorm _
      _ ≤ ‖g‖ * (‖u‖ * ‖f‖) := by
          gcongr
          rw [TauCeti.InjectiveTensor.norm_def]
          exact TensorProduct.norm_contractStrongDual_apply_le u.toTensorProduct f
      _ = ‖g‖ * ‖u‖ * ‖f‖ := by ring

/-- Right contraction of `w : CompletedInjectiveTensor 𝕜 E F` against `g : StrongDual 𝕜 F`,
producing an element of the Banach space `E`. -/
def contractRight [CompleteSpace E] (g : StrongDual 𝕜 F) :
    TauCeti.CompletedInjectiveTensor 𝕜 E F →L[𝕜] E :=
  (contractRightAlgebraic (E := E) g).fromCompletion

@[simp, grind =]
theorem contractRight_tmulL [CompleteSpace E] (g : StrongDual 𝕜 F) (x : E) (y : F) :
    contractRight g (tmulL x y) = g y • x := by
  rw [tmulL_apply, contractRight, ContinuousLinearMap.fromCompletion_apply_coe]
  simp [contractRightAlgebraic]

@[simp, grind =]
theorem apply_contractRight [CompleteSpace E] (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F)
    (w : TauCeti.CompletedInjectiveTensor 𝕜 E F) :
    f (contractRight g w) = dualEvalL f g w := by
  have hclm : f.comp (contractRight g) = dualEvalL f g :=
    TauCeti.CompletedInjectiveTensor.continuousLinearMap_ext fun x y ↦ by
      rw [← tmulL_apply, ContinuousLinearMap.comp_apply, contractRight_tmulL, dualEvalL_tmulL,
        map_smul, smul_eq_mul, mul_comm]
  exact congr($hclm w)

/-- Norm bound `‖contractRight g‖ ≤ ‖g‖`. -/
theorem norm_contractRight_le [CompleteSpace E] (g : StrongDual 𝕜 F) :
    ‖contractRight (E := E) g‖ ≤ ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun w ↦ ?_
  refine NormedSpace.norm_le_dual_bound 𝕜 _ (mul_nonneg (norm_nonneg g) (norm_nonneg w)) fun f ↦ ?_
  rw [apply_contractRight]
  calc ‖dualEvalL f g w‖ ≤ ‖dualEvalL f g‖ * ‖w‖ := (dualEvalL f g).le_opNorm w
    _ ≤ (‖f‖ * ‖g‖) * ‖w‖ := mul_le_mul_of_nonneg_right (norm_dualEvalL_le f g) (norm_nonneg w)
    _ = ‖g‖ * ‖w‖ * ‖f‖ := by ring

/-- **Elementary-dual point-separation (`peelOff_eq_zero`) for binary completed injective tensor
products.** If `LE : Set (StrongDual 𝕜 E)` separates points of the Banach space `E` and
`LF : Set (StrongDual 𝕜 F)` separates points of the Banach space `F`, then any
`w : CompletedInjectiveTensor 𝕜 E F` satisfying `dualEvalL f g w = 0` for all `f ∈ LE` and
`g ∈ LF` vanishes (`w = 0`). -/
theorem peelOff_eq_zero [CompleteSpace E] [CompleteSpace F]
    {LE : Set (StrongDual 𝕜 E)} {LF : Set (StrongDual 𝕜 F)}
    (hsepE : ∀ x : E, (∀ f ∈ LE, f x = 0) → x = 0)
    (hsepF : ∀ y : F, (∀ g ∈ LF, g y = 0) → y = 0)
    {w : TauCeti.CompletedInjectiveTensor 𝕜 E F}
    (hw : ∀ f ∈ LE, ∀ g ∈ LF, dualEvalL f g w = 0) : w = 0 := by
  refine eq_zero_of_forall_dualEvalL_eq_zero fun f g ↦ ?_
  have hright : contractRight (E := E) g w = 0 := by
    refine hsepE (contractRight g w) fun f' hf' ↦ ?_
    rw [apply_contractRight]
    have hleft : contractLeft (F := F) f' w = 0 := by
      refine hsepF (contractLeft f' w) fun g' hg' ↦ ?_
      rw [apply_contractLeft]; exact hw f' hf' g' hg'
    rw [← apply_contractLeft, hleft, map_zero]
  rw [← apply_contractRight, hright, map_zero]

end ContractNormed

section EuclideanSpaceWitnesses

/-- Concrete non-vacuity and exact unit-norm witness on `EuclideanSpace ℝ (Fin 2)`: the pure tensor
`e₀ ⊗ₜ e₁` in `CompletedInjectiveTensor ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))`
has norm `1` and is nonzero. -/
theorem norm_tmulL_single_euclideanSpace_fin_two :
    ‖tmulL (𝕜 := ℝ)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ = 1 := by
  rw [norm_tmulL_apply, PiLp.norm_single, PiLp.norm_single, norm_one, mul_one]

/-- The pure tensor `e₀ ⊗ₜ e₁` in
`CompletedInjectiveTensor ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))` is nonzero. -/
theorem tmulL_single_euclideanSpace_fin_two_ne_zero :
    tmulL (𝕜 := ℝ)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≠ 0 := by
  intro h
  have hnorm := norm_tmulL_single_euclideanSpace_fin_two
  rw [h, norm_zero] at hnorm
  exact zero_ne_one hnorm

end EuclideanSpaceWitnesses

end PaperLib.CompletedInjectiveTensor

