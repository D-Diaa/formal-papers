/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.CayleyHamiltonTrace
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Parabolic Reducibility Depth and Universal Reducibility Ideals for GMAs

Following J. Bellaïche and G. Chenevier (2009), *Families of Galois Representations and Selmer
Groups*, *Astérisque* **324**, Société Mathématique de France, Section 1.5 (Proposition 1.5.1) and
Chapters 6–7, together with J. Bellaïche and G. Chenevier (2006), *J. Inst. Math. Jussieu* **5**,
333–349, this module develops the ideal-theoretic structure of parabolic and total reducibility for
algebras equipped with a scalar `(1, ..., 1)` Peirce decomposition.

## Main Definitions and Results

* `cornerTraceLinearMap` and `cornerTraceIdeal`: the `(i, j)` corner trace `A`-linear contraction
  `A_{i, j} ⊗_A A_{j, i} → A` and its image ideal `I_{i, j} ⊆ A`, together with self-ideal
  triviality (`cornerTraceIdeal_self_eq_top`), central-trace symmetry (`cornerTraceIdeal_symm`),
  one-sided factorization inclusions, and the quadratic parabolic depth bound
  `cornerTraceIdeal_le_mul_of_bispan`.
* `partitionReducibilityIdeal`, `totalReducibilityIdeal`, and `SplitsAlongPartitionMod`: block
  partition and total reducibility ideals, monotonicity under partition coarsening, block
  idempotents `blockIdem` and partial traces `blockTrace`, and the Bellaïche–Chenevier Proposition
  1.5.1 universal properties `partitionReducibilityIdeal_le_iff_splitsAlongPartitionMod` and
  `totalReducibilityIdeal_le_iff_diagCoord_mul_mod`, yielding the diagonal `A`-algebra characters
  `diagCharacterAlgHom` whose sum equals `peirceSumTrace` modulo `J`.
* `PeirceAntiInvolution`, `IsCompatiblePeirceAntiInvolution`, and `eisensteinCongruenceIdealThree`:
  conjugate-self-dual anti-involutions transporting Peirce corners, `σ`-equivariance of pairwise
  and total reducibility ideals, and Witt and Hermitian rank-`3` Eisenstein congruence reductions
  producing `cornerTraceIdeal P 0 2 ≤ eisensteinCongruenceIdealThree P ^ 2`.
* `idealMatrixSubalgebra`, `weightedIdealPeirce`, `parabolicDepthPeirceZMod27`,
  `asymmetricParabolicPeirceZMod27`, and `disconnectedPeirceZModNine`: general ideal-array and
  valuation-weight GMAs (`I_{i, j} = L_{i, j} L_{j, i}`), closed ground anti-involution producers
  in ranks `3` and `4`, strict Artinian parabolic depth filtrations over `ZMod 27`, partial
  `(2, 1)`-parabolic splitting without total splitting, and sharpness over `ZMod 9`.
-/

public section

namespace PaperLib.GaloisDeformation.ParabolicReducibilityDepth

open PaperLib.GaloisDeformation.CayleyHamiltonTrace
open scoped PaperLib.GaloisDeformation.CayleyHamiltonTrace

section CornerTraceSymmetry

/-- The `(i, j)` corner trace `A`-linear form on `A_{i, j} ⊗_A A_{j, i}`, contracting corner
multiplication `m_{i, j, i}` through `P.diagCoord i` (Bellaïche–Chenevier 2009, Section 1.5). -/
@[expose] def cornerTraceLinearMap {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    (P : PeirceSplitting A E ι) (i j : ι) :
    TensorProduct A (peirceCornerSubmodule A P.idem i j)
      (peirceCornerSubmodule A P.idem j i) →ₗ[A] A :=
  (P.diagCoord i).comp
    ((peirceCornerSubmodule A P.idem i i).subtype.comp (peirceCornerMulTensor A P.idem i j i))

@[scoped simp]
theorem cornerTraceLinearMap_tmul {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    (P : PeirceSplitting A E ι) (i j : ι)
    (x : peirceCornerSubmodule A P.idem i j) (y : peirceCornerSubmodule A P.idem j i) :
    cornerTraceLinearMap P i j (x ⊗ₜ[A] y) = P.diagCoord i (x.1 * y.1) := by
  unfold cornerTraceLinearMap
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.coe_subtype,
    coe_peirceCornerMulTensor_tmul]

/-- The pairwise `(i, j)` corner reducibility ideal `I_{i, j} ⊆ A`, defined as the `A`-linear
range of `cornerTraceLinearMap P i j` (Bellaïche–Chenevier 2009, Section 1.5). -/
@[expose] def cornerTraceIdeal {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    (P : PeirceSplitting A E ι) (i j : ι) : Ideal A :=
  LinearMap.range (cornerTraceLinearMap P i j)

theorem idem_mul_eq_self_of_mem_corner {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    {e : ι → E} {i j : ι} {x : E} (hx : x ∈ peirceCornerSubmodule A e i j) :
    e i * x * e j = x := by
  rw [mem_peirceCornerSubmodule_iff] at hx
  rw [hx.1, hx.2]

theorem mul_mem_peirceCornerSubmodule {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    {e : ι → E} {i j k : ι} {x y : E}
    (hx : x ∈ peirceCornerSubmodule A e i j) (hy : y ∈ peirceCornerSubmodule A e j k) :
    x * y ∈ peirceCornerSubmodule A e i k := by
  rw [mem_peirceCornerSubmodule_iff] at hx hy ⊢
  exact ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, hy.2]⟩

theorem diagCoord_mul_mem_cornerTraceIdeal {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    (P : PeirceSplitting A E ι) {i j : ι} {x y : E}
    (hx : x ∈ peirceCornerSubmodule A P.idem i j) (hy : y ∈ peirceCornerSubmodule A P.idem j i) :
    P.diagCoord i (x * y) ∈ cornerTraceIdeal P i j :=
  ⟨⟨x, hx⟩ ⊗ₜ[A] ⟨y, hy⟩, cornerTraceLinearMap_tmul P i j ⟨x, hx⟩ ⟨y, hy⟩⟩

theorem cornerTraceIdeal_le_iff {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    (P : PeirceSplitting A E ι) (i j : ι) (J : Ideal A) :
    cornerTraceIdeal P i j ≤ J ↔
      ∀ x ∈ peirceCornerSubmodule A P.idem i j,
        ∀ y ∈ peirceCornerSubmodule A P.idem j i, P.diagCoord i (x * y) ∈ J := by
  refine ⟨fun hJ x hx y hy => hJ (diagCoord_mul_mem_cornerTraceIdeal P hx hy), fun hmem => ?_⟩
  unfold cornerTraceIdeal
  rw [LinearMap.range_le_iff_comap, Submodule.eq_top_iff']
  intro z
  refine TensorProduct.inductionOn (motive := fun w => cornerTraceLinearMap P i j w ∈ J) z
    (fun x y => ?_) (fun z₁ z₂ hz₁ hz₂ => ?_)
  · rw [cornerTraceLinearMap_tmul]
    exact hmem x.1 x.2 y.1 y.2
  · rw [map_add]
    exact J.add_mem hz₁ hz₂

theorem diagCoord_proj_mul_proj_mem_cornerTraceIdeal {A E ι : Type*} [CommRing A] [Ring E]
    [Algebra A E] [Fintype ι] {P : PeirceSplitting A E ι}
    (he : IsCompleteOrthogonalIdempotents P.idem) (i j : ι) (u v : E) :
    P.diagCoord i ((P.idem i * u * P.idem j) * (P.idem j * v * P.idem i)) ∈
      cornerTraceIdeal P i j := by
  have hu : P.idem i * u * P.idem j ∈ peirceCornerSubmodule A P.idem i j := by
    rw [← peirceProjLinearMap_apply A]
    exact peirceProjLinearMap_mem_corner he i j u
  have hv : P.idem j * v * P.idem i ∈ peirceCornerSubmodule A P.idem j i := by
    rw [← peirceProjLinearMap_apply A]
    exact peirceProjLinearMap_mem_corner he j i v
  exact diagCoord_mul_mem_cornerTraceIdeal P hu hv

theorem cornerTraceIdeal_le_iff_proj {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    [Fintype ι] {P : PeirceSplitting A E ι} (he : IsCompleteOrthogonalIdempotents P.idem)
    (i j : ι) (J : Ideal A) :
    cornerTraceIdeal P i j ≤ J ↔
      ∀ u v : E, P.diagCoord i ((P.idem i * u * P.idem j) * (P.idem j * v * P.idem i)) ∈ J := by
  rw [cornerTraceIdeal_le_iff]
  refine ⟨fun hmem u v => ?_, fun hproj x hx y hy => ?_⟩
  · have hu : P.idem i * u * P.idem j ∈ peirceCornerSubmodule A P.idem i j := by
      rw [← peirceProjLinearMap_apply A]
      exact peirceProjLinearMap_mem_corner he i j u
    have hv : P.idem j * v * P.idem i ∈ peirceCornerSubmodule A P.idem j i := by
      rw [← peirceProjLinearMap_apply A]
      exact peirceProjLinearMap_mem_corner he j i v
    exact hmem (P.idem i * u * P.idem j) hu (P.idem j * v * P.idem i) hv
  · have hproj_xy := hproj x y
    rw [idem_mul_eq_self_of_mem_corner hx, idem_mul_eq_self_of_mem_corner hy] at hproj_xy
    exact hproj_xy

theorem cornerTraceIdeal_self_eq_top {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    [Fintype ι] {P : PeirceSplitting A E ι} (hP : IsScalarPeirceDecomposition P) (i : ι) :
    cornerTraceIdeal P i i = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hi : P.idem i ∈ peirceCornerSubmodule A P.idem i i := by
    rw [mem_peirceCornerSubmodule_iff]
    exact ⟨hP.isCompleteOrthogonalIdempotents.mul_self i,
      hP.isCompleteOrthogonalIdempotents.mul_self i⟩
  have hmem := diagCoord_mul_mem_cornerTraceIdeal P hi hi
  rw [hP.isCompleteOrthogonalIdempotents.mul_self i, hP.diagCoord_idem i] at hmem
  exact hmem

theorem diagCoord_mul_eq_peirceSumTrace {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    [Fintype ι] {P : PeirceSplitting A E ι} (hP : IsScalarPeirceDecomposition P)
    {i j : ι} {x y : E} (hx : x ∈ peirceCornerSubmodule A P.idem i j)
    (hy : y ∈ peirceCornerSubmodule A P.idem j i) :
    P.diagCoord i (x * y) = peirceSumTrace P (x * y) := by
  have hz := mul_mem_peirceCornerSubmodule hx hy
  rw [peirceSumTrace_apply]
  symm
  refine Fintype.sum_eq_single i (fun k hk => ?_)
  rw [← idem_mul_eq_self_of_mem_corner hz]
  exact hP.diagCoord_offDiag_eq_zero (x * y) (Or.inl (Ne.symm hk))

theorem diagCoord_mul_comm_of_trace_central {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    [Fintype ι] {P : PeirceSplitting A E ι} (hP : IsScalarPeirceDecomposition P)
    (hcent : ∀ u v : E, peirceSumTrace P (u * v) = peirceSumTrace P (v * u)) {i j : ι} {x y : E}
    (hx : x ∈ peirceCornerSubmodule A P.idem i j) (hy : y ∈ peirceCornerSubmodule A P.idem j i) :
    P.diagCoord i (x * y) = P.diagCoord j (y * x) := by
  rw [diagCoord_mul_eq_peirceSumTrace hP hx hy, hcent x y,
    ← diagCoord_mul_eq_peirceSumTrace hP hy hx]

theorem cornerTraceIdeal_symm {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E] [Fintype ι]
    {P : PeirceSplitting A E ι} (hP : IsScalarPeirceDecomposition P)
    (hcent : ∀ u v : E, peirceSumTrace P (u * v) = peirceSumTrace P (v * u)) (i j : ι) :
    cornerTraceIdeal P i j = cornerTraceIdeal P j i := by
  refine le_antisymm ?_ ?_
  · rw [cornerTraceIdeal_le_iff]
    exact fun x hx y hy =>
      diagCoord_mul_comm_of_trace_central hP hcent hx hy ▸
        diagCoord_mul_mem_cornerTraceIdeal P hy hx
  · rw [cornerTraceIdeal_le_iff]
    exact fun x hx y hy =>
      diagCoord_mul_comm_of_trace_central hP hcent hx hy ▸
        diagCoord_mul_mem_cornerTraceIdeal P hy hx

theorem cornerTraceIdeal_le_of_left_span {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    (P : PeirceSplitting A E ι) {i j k : ι}
    (hspan : (peirceCornerSubmodule A P.idem i k : Submodule A E) ≤
      Submodule.span A {z : E | ∃ u ∈ peirceCornerSubmodule A P.idem i j,
        ∃ w ∈ peirceCornerSubmodule A P.idem j k, u * w = z}) :
    cornerTraceIdeal P i k ≤ cornerTraceIdeal P i j := by
  rw [cornerTraceIdeal_le_iff]
  intro x hx y hy
  let mulRightDiag : E →ₗ[A] A := (P.diagCoord i).comp (LinearMap.mulRight A y)
  have hsub : Submodule.span A {z : E | ∃ u ∈ peirceCornerSubmodule A P.idem i j,
      ∃ w ∈ peirceCornerSubmodule A P.idem j k, u * w = z} ≤
      Submodule.comap mulRightDiag (cornerTraceIdeal P i j) := by
    rw [Submodule.span_le]
    rintro z ⟨u, hu, w, hw, rfl⟩
    change P.diagCoord i ((u * w) * y) ∈ cornerTraceIdeal P i j
    rw [mul_assoc]
    exact diagCoord_mul_mem_cornerTraceIdeal P hu (mul_mem_peirceCornerSubmodule hw hy)
  exact hsub (hspan hx)

theorem cornerTraceIdeal_le_mul_of_bispan {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    [Fintype ι] {P : PeirceSplitting A E ι} (hP : IsScalarPeirceDecomposition P) {i j k : ι}
    (hleft : (peirceCornerSubmodule A P.idem i k : Submodule A E) ≤
      Submodule.span A {z : E | ∃ u ∈ peirceCornerSubmodule A P.idem i j,
        ∃ w ∈ peirceCornerSubmodule A P.idem j k, u * w = z})
    (hright : (peirceCornerSubmodule A P.idem k i : Submodule A E) ≤
      Submodule.span A {z : E | ∃ u ∈ peirceCornerSubmodule A P.idem k j,
        ∃ w ∈ peirceCornerSubmodule A P.idem j i, u * w = z}) :
    cornerTraceIdeal P i k ≤ cornerTraceIdeal P j k * cornerTraceIdeal P i j := by
  rw [cornerTraceIdeal_le_iff]
  intro x hx y hy
  let mulRightDiag : E →ₗ[A] A := (P.diagCoord i).comp (LinearMap.mulRight A y)
  have hsub_left : Submodule.span A {z : E | ∃ u ∈ peirceCornerSubmodule A P.idem i j,
      ∃ w ∈ peirceCornerSubmodule A P.idem j k, u * w = z} ≤
      Submodule.comap mulRightDiag (cornerTraceIdeal P j k * cornerTraceIdeal P i j) := by
    rw [Submodule.span_le]
    rintro z ⟨u₁, hu₁, w₁, hw₁, rfl⟩
    let mulLeftDiag : E →ₗ[A] A := (P.diagCoord i).comp (LinearMap.mulLeft A (u₁ * w₁))
    have hsub_right : Submodule.span A {z' : E | ∃ u ∈ peirceCornerSubmodule A P.idem k j,
        ∃ w ∈ peirceCornerSubmodule A P.idem j i, u * w = z'} ≤
        Submodule.comap mulLeftDiag (cornerTraceIdeal P j k * cornerTraceIdeal P i j) := by
      rw [Submodule.span_le]
      rintro z' ⟨u₂, hu₂, w₂, hw₂, rfl⟩
      change P.diagCoord i ((u₁ * w₁) * (u₂ * w₂)) ∈ cornerTraceIdeal P j k * cornerTraceIdeal P i j
      have hmid_eq : w₁ * u₂ = algebraMap A E (P.diagCoord j (w₁ * u₂)) * P.idem j :=
        (idem_mul_eq_self_of_mem_corner (mul_mem_peirceCornerSubmodule hw₁ hu₂)).symm.trans
          (hP.idem_mul_idem_eq j (w₁ * u₂))
      have hw₂_l : P.idem j * w₂ = w₂ := (mem_peirceCornerSubmodule_iff P.idem j i w₂).mp hw₂ |>.1
      have hprod : (u₁ * w₁) * (u₂ * w₂) = P.diagCoord j (w₁ * u₂) • (u₁ * w₂) := by
        calc
          (u₁ * w₁) * (u₂ * w₂) = u₁ * ((w₁ * u₂) * w₂) := by rw [mul_assoc, mul_assoc]
          _ = u₁ * ((algebraMap A E (P.diagCoord j (w₁ * u₂)) * P.idem j) * w₂) :=
            congrArg (fun t => u₁ * (t * w₂)) hmid_eq
          _ = P.diagCoord j (w₁ * u₂) • (u₁ * w₂) := by
            rw [← Algebra.smul_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hw₂_l]
      rw [hprod, LinearMap.map_smul, smul_eq_mul]
      exact Ideal.mul_mem_mul
        (diagCoord_mul_mem_cornerTraceIdeal P hw₁ hu₂)
        (diagCoord_mul_mem_cornerTraceIdeal P hu₁ hw₂)
    exact hsub_right (hright hy)
  exact hsub_left (hleft hx)

end CornerTraceSymmetry

section PartitionTotalReducibility

/-- The reducibility ideal `I_𝒫 ⊆ A` attached to a block partition `partOf : ι → κ`, defined as
the supremum of `cornerTraceIdeal P i j` over all index pairs `(i, j)` in distinct blocks
(Bellaïche–Chenevier 2009, Proposition 1.5.1). -/
@[expose] def partitionReducibilityIdeal {A E ι κ : Type*} [CommRing A] [Ring E] [Algebra A E]
    (P : PeirceSplitting A E ι) (partOf : ι → κ) : Ideal A :=
  ⨆ (i : ι) (j : {j : ι // partOf i ≠ partOf j}), cornerTraceIdeal P i j.1

/-- The total reducibility ideal `I^{\mathrm{tot}} ⊆ A` of `P`, defined as the supremum of all
off-diagonal corner reducibility ideals `I_{i, j}` for `i ≠ j` (Bellaïche–Chenevier 2009,
Definition 1.5.2 and Proposition 1.5.1). -/
@[expose] def totalReducibilityIdeal {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    (P : PeirceSplitting A E ι) : Ideal A :=
  partitionReducibilityIdeal P id

theorem cornerTraceIdeal_le_partitionReducibilityIdeal {A E ι κ : Type*} [CommRing A] [Ring E]
    [Algebra A E] (P : PeirceSplitting A E ι) (partOf : ι → κ) {i j : ι}
    (hij : partOf i ≠ partOf j) : cornerTraceIdeal P i j ≤ partitionReducibilityIdeal P partOf :=
  le_iSup_of_le i
    (le_iSup (fun j' : {j' : ι // partOf i ≠ partOf j'} => cornerTraceIdeal P i j'.1) ⟨j, hij⟩)

theorem partitionReducibilityIdeal_le_iff_forall {A E ι κ : Type*} [CommRing A] [Ring E]
    [Algebra A E] (P : PeirceSplitting A E ι) (partOf : ι → κ) (J : Ideal A) :
    partitionReducibilityIdeal P partOf ≤ J ↔
      ∀ (i j : ι), partOf i ≠ partOf j → cornerTraceIdeal P i j ≤ J := by
  unfold partitionReducibilityIdeal
  rw [iSup_le_iff]
  refine ⟨fun h i j hij => iSup_le_iff.mp (h i) ⟨j, hij⟩, fun h i => ?_⟩
  rw [iSup_le_iff]
  exact fun ⟨j, hij⟩ => h i j hij

theorem cornerTraceIdeal_le_totalReducibilityIdeal {A E ι : Type*} [CommRing A] [Ring E]
    [Algebra A E] (P : PeirceSplitting A E ι) {i j : ι} (hij : i ≠ j) :
    cornerTraceIdeal P i j ≤ totalReducibilityIdeal P :=
  cornerTraceIdeal_le_partitionReducibilityIdeal P id hij

theorem totalReducibilityIdeal_le_iff_forall {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    (P : PeirceSplitting A E ι) (J : Ideal A) :
    totalReducibilityIdeal P ≤ J ↔ ∀ (i j : ι), i ≠ j → cornerTraceIdeal P i j ≤ J :=
  partitionReducibilityIdeal_le_iff_forall P id J

theorem partitionReducibilityIdeal_const_eq_bot {A E ι κ : Type*} [CommRing A] [Ring E]
    [Algebra A E] (P : PeirceSplitting A E ι) (b₀ : κ) :
    partitionReducibilityIdeal P (fun _ : ι => b₀) = ⊥ := by
  rw [eq_bot_iff, partitionReducibilityIdeal_le_iff_forall]
  exact fun _ _ hij => False.elim (hij rfl)

theorem partitionReducibilityIdeal_mono_of_comp {A E ι κ μ : Type*} [CommRing A] [Ring E]
    [Algebra A E] (P : PeirceSplitting A E ι) (partOf : ι → κ) (g : κ → μ) :
    partitionReducibilityIdeal P (g ∘ partOf) ≤ partitionReducibilityIdeal P partOf := by
  rw [partitionReducibilityIdeal_le_iff_forall]
  exact fun _ _ hij => cornerTraceIdeal_le_partitionReducibilityIdeal P partOf
    (fun h => hij (congrArg g h))

theorem partitionReducibilityIdeal_le_totalReducibilityIdeal {A E ι κ : Type*} [CommRing A]
    [Ring E] [Algebra A E] (P : PeirceSplitting A E ι) (partOf : ι → κ) :
    partitionReducibilityIdeal P partOf ≤ totalReducibilityIdeal P :=
  partitionReducibilityIdeal_mono_of_comp P id partOf

/-- Unbundled predicate asserting that all cross-block Peirce corner products have diagonal trace
coordinates lying in the ideal `J ⊆ A` along the partition `partOf : ι → κ`
(Bellaïche–Chenevier 2009, Proposition 1.5.1). -/
@[expose] def SplitsAlongPartitionMod {A E ι κ : Type*} [CommRing A] [Ring E] [Algebra A E]
    (P : PeirceSplitting A E ι) (partOf : ι → κ) (J : Ideal A) : Prop :=
  ∀ (i j : ι), partOf i ≠ partOf j → ∀ (x y : E),
    P.diagCoord i ((P.idem i * x * P.idem j) * (P.idem j * y * P.idem i)) ∈ J

theorem partitionReducibilityIdeal_le_iff_splitsAlongPartitionMod {A E ι κ : Type*} [CommRing A]
    [Ring E] [Algebra A E] [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) (partOf : ι → κ) (J : Ideal A) :
    partitionReducibilityIdeal P partOf ≤ J ↔ SplitsAlongPartitionMod P partOf J := by
  rw [partitionReducibilityIdeal_le_iff_forall]
  unfold SplitsAlongPartitionMod
  exact ⟨fun h i j hij =>
      (cornerTraceIdeal_le_iff_proj hP.isCompleteOrthogonalIdempotents i j J).mp (h i j hij),
    fun h i j hij =>
      (cornerTraceIdeal_le_iff_proj hP.isCompleteOrthogonalIdempotents i j J).mpr (h i j hij)⟩

/-- Aggregated block idempotent `E_b = ∑_{partOf i = b} e_i` attached to a block index `b : κ`. -/
@[expose]
def blockIdem {A E ι κ : Type*} [CommRing A] [Ring E] [Algebra A E] [Fintype ι] [DecidableEq κ]
    (P : PeirceSplitting A E ι) (partOf : ι → κ) (b : κ) : E :=
  ∑ i ∈ Finset.univ.filter (fun i => partOf i = b), P.idem i

@[scoped simp]
theorem blockIdem_eq_sum {A E ι κ : Type*} [CommRing A] [Ring E] [Algebra A E] [Fintype ι]
    [DecidableEq κ] (P : PeirceSplitting A E ι) (partOf : ι → κ) (b : κ) :
    blockIdem P partOf b = ∑ i ∈ Finset.univ.filter (fun i => partOf i = b), P.idem i :=
  rfl

/-- Partial block trace `A`-linear form `T_b = ∑_{partOf i = b} diagCoord_i : E →ₗ[A] A`
attached to a block index `b : κ` (Bellaïche–Chenevier 2009, Proposition 1.5.1). -/
@[expose]
def blockTrace {A E ι κ : Type*} [CommRing A] [Ring E] [Algebra A E] [Fintype ι] [DecidableEq κ]
    (P : PeirceSplitting A E ι) (partOf : ι → κ) (b : κ) : E →ₗ[A] A :=
  ∑ i ∈ Finset.univ.filter (fun i => partOf i = b), P.diagCoord i

@[scoped simp]
theorem blockTrace_apply {A E ι κ : Type*} [CommRing A] [Ring E] [Algebra A E] [Fintype ι]
    [DecidableEq κ] (P : PeirceSplitting A E ι) (partOf : ι → κ) (b : κ) (x : E) :
    blockTrace P partOf b x = ∑ i ∈ Finset.univ.filter (fun i => partOf i = b), P.diagCoord i x :=
  LinearMap.sum_apply (Finset.univ.filter (fun i => partOf i = b)) P.diagCoord x

theorem idem_mul_blockIdem_of_eq {A E ι κ : Type*} [CommRing A] [Ring E] [Algebra A E] [Fintype ι]
    [DecidableEq κ] {P : PeirceSplitting A E ι} (he : IsCompleteOrthogonalIdempotents P.idem)
    (partOf : ι → κ) {i : ι} {b : κ} (hib : partOf i = b) :
    P.idem i * blockIdem P partOf b = P.idem i := by
  classical
  rw [blockIdem_eq_sum, Finset.mul_sum,
    Finset.sum_eq_single i (fun j _ hji => he.mul_eq_zero_of_ne (Ne.symm hji))
      (fun hnot => False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hib⟩))),
    he.mul_self i]

theorem blockIdem_mul_idem_of_eq {A E ι κ : Type*} [CommRing A] [Ring E] [Algebra A E] [Fintype ι]
    [DecidableEq κ] {P : PeirceSplitting A E ι} (he : IsCompleteOrthogonalIdempotents P.idem)
    (partOf : ι → κ) {i : ι} {b : κ} (hib : partOf i = b) :
    blockIdem P partOf b * P.idem i = P.idem i := by
  classical
  rw [blockIdem_eq_sum, Finset.sum_mul,
    Finset.sum_eq_single i (fun j _ hji => he.mul_eq_zero_of_ne hji)
      (fun hnot => False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hib⟩))),
    he.mul_self i]

theorem isCompleteOrthogonalIdempotents_blockIdem {A E ι κ : Type*} [CommRing A] [Ring E]
    [Algebra A E] [Fintype ι] [Fintype κ] [DecidableEq κ] {P : PeirceSplitting A E ι}
    (he : IsCompleteOrthogonalIdempotents P.idem) (partOf : ι → κ) :
    IsCompleteOrthogonalIdempotents (blockIdem P partOf) := by
  refine ⟨fun b => ?_, fun b₁ b₂ hb => ?_, ?_⟩
  · rw [blockIdem_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i hi =>
      idem_mul_blockIdem_of_eq he partOf (Finset.mem_filter.mp hi).2)
  · rw [blockIdem_eq_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hib₁ : partOf i = b₁ := (Finset.mem_filter.mp hi).2
    rw [blockIdem_eq_sum, Finset.mul_sum]
    exact Finset.sum_eq_zero (fun j hj => he.mul_eq_zero_of_ne
      (fun h_eq => hb (by rw [← hib₁, h_eq, (Finset.mem_filter.mp hj).2])))
  · exact (Finset.sum_fiberwise (Finset.univ : Finset ι) partOf P.idem).trans he.sum_eq_one

theorem sum_blockTrace_eq_peirceSumTrace {A E ι κ : Type*} [CommRing A] [Ring E] [Algebra A E]
    [Fintype ι] [Fintype κ] [DecidableEq κ] (P : PeirceSplitting A E ι) (partOf : ι → κ) :
    (∑ b : κ, blockTrace P partOf b) = peirceSumTrace P := by
  ext x
  rw [LinearMap.sum_apply, peirceSumTrace_apply]
  exact (Finset.sum_congr rfl (fun b _ => blockTrace_apply P partOf b x)).trans
    (Finset.sum_fiberwise (Finset.univ : Finset ι) partOf (fun i => P.diagCoord i x))

theorem blockTrace_blockIdem_mul_mem_of_splits {A E ι κ : Type*} [CommRing A] [Ring E]
    [Algebra A E] [Fintype ι] [DecidableEq κ] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) {partOf : ι → κ} {J : Ideal A}
    (hsplit : SplitsAlongPartitionMod P partOf J) {b₁ b₂ : κ} (hb : b₁ ≠ b₂) (x y : E) :
    blockTrace P partOf b₁
      ((blockIdem P partOf b₁ * x * blockIdem P partOf b₂) *
        (blockIdem P partOf b₂ * y * blockIdem P partOf b₁)) ∈ J := by
  have he := hP.isCompleteOrthogonalIdempotents
  rw [blockTrace_apply]
  refine J.sum_mem (fun i hi => ?_)
  have hib₁ : partOf i = b₁ := (Finset.mem_filter.mp hi).2
  rw [← hP.diagCoord_idem_mul_idem i
    ((blockIdem P partOf b₁ * x * blockIdem P partOf b₂) *
      (blockIdem P partOf b₂ * y * blockIdem P partOf b₁))]
  have hcollapse :
      P.idem i *
          ((blockIdem P partOf b₁ * x * blockIdem P partOf b₂) *
            (blockIdem P partOf b₂ * y * blockIdem P partOf b₁)) * P.idem i =
        ∑ j ∈ Finset.univ.filter (fun j => partOf j = b₂),
          (P.idem i * x * P.idem j) * (P.idem j * y * P.idem i) := by
    have hleft : P.idem i * (blockIdem P partOf b₁ * x * blockIdem P partOf b₂) =
        P.idem i * x * blockIdem P partOf b₂ := by
      rw [← mul_assoc, ← mul_assoc, idem_mul_blockIdem_of_eq he partOf hib₁]
    have hright : (blockIdem P partOf b₂ * y * blockIdem P partOf b₁) * P.idem i =
        blockIdem P partOf b₂ * y * P.idem i := by
      rw [mul_assoc, blockIdem_mul_idem_of_eq he partOf hib₁]
    calc
      P.idem i *
          ((blockIdem P partOf b₁ * x * blockIdem P partOf b₂) *
            (blockIdem P partOf b₂ * y * blockIdem P partOf b₁)) * P.idem i =
          (P.idem i * x * blockIdem P partOf b₂) * (blockIdem P partOf b₂ * y * P.idem i) := by
        rw [← hleft, ← hright]
        simp only [mul_assoc]
      _ = ∑ j ∈ Finset.univ.filter (fun j => partOf j = b₂),
            (P.idem i * x * P.idem j) * (blockIdem P partOf b₂ * y * P.idem i) := by
        rw [blockIdem_eq_sum, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ j ∈ Finset.univ.filter (fun j => partOf j = b₂),
            (P.idem i * x * P.idem j) * (P.idem j * y * P.idem i) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjb₂ : partOf j = b₂ := (Finset.mem_filter.mp hj).2
        have hmid := congrArg (fun t => P.idem i * x * t * y * P.idem i) (he.mul_self j).symm
        calc
          (P.idem i * x * P.idem j) * (blockIdem P partOf b₂ * y * P.idem i) =
              P.idem i * x * (P.idem j * blockIdem P partOf b₂) * y * P.idem i := by
            simp only [mul_assoc]
          _ = (P.idem i * x * P.idem j) * (P.idem j * y * P.idem i) := by
            rw [idem_mul_blockIdem_of_eq he partOf hjb₂, hmid]
            simp only [mul_assoc]
  rw [hcollapse, map_sum]
  exact J.sum_mem (fun j hj =>
    hsplit i j (hib₁.symm ▸ (Finset.mem_filter.mp hj).2.symm ▸ hb) x y)

theorem diagCoord_mul_eq_add_sum_offDiag {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    [Fintype ι] [DecidableEq ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) (i : ι) (x y : E) :
    P.diagCoord i (x * y) =
      P.diagCoord i x * P.diagCoord i y +
        ∑ j ∈ Finset.univ.erase i,
          P.diagCoord i ((P.idem i * x * P.idem j) * (P.idem j * y * P.idem i)) := by
  have he := hP.isCompleteOrthogonalIdempotents
  have hsum : P.idem i * (x * y) * P.idem i =
      ∑ j : ι, (P.idem i * x * P.idem j) * (P.idem j * y * P.idem i) := by
    calc
      P.idem i * (x * y) * P.idem i = P.idem i * (x * (∑ j : ι, P.idem j) * y) * P.idem i := by
        rw [he.sum_eq_one, mul_one]
      _ = ∑ j : ι, P.idem i * (x * P.idem j * y) * P.idem i := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ j : ι, (P.idem i * x * P.idem j) * (P.idem j * y * P.idem i) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [congrArg (fun t => P.idem i * (x * t * y) * P.idem i) (he.mul_self j).symm]
        simp only [mul_assoc]
  have hdiag_term : P.diagCoord i ((P.idem i * x * P.idem i) * (P.idem i * y * P.idem i)) =
      P.diagCoord i x * P.diagCoord i y := by
    have hprod : (P.idem i * x * P.idem i) * (P.idem i * y * P.idem i) =
        (P.diagCoord i x * P.diagCoord i y) • P.idem i := by
      rw [hP.idem_mul_idem_eq i x, hP.idem_mul_idem_eq i y, ← Algebra.smul_def,
        ← Algebra.smul_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        he.mul_self i]
    rw [hprod, LinearMap.map_smul, hP.diagCoord_idem i, smul_eq_mul, mul_one]
  rw [← hP.diagCoord_idem_mul_idem i (x * y), hsum, map_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag_term]

theorem diagCoord_mul_sub_mem_totalReducibilityIdeal {A E ι : Type*} [CommRing A] [Ring E]
    [Algebra A E] [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) (i : ι) (x y : E) :
    P.diagCoord i (x * y) - P.diagCoord i x * P.diagCoord i y ∈ totalReducibilityIdeal P := by
  classical
  rw [diagCoord_mul_eq_add_sum_offDiag hP i x y, add_sub_cancel_left]
  exact (totalReducibilityIdeal P).sum_mem (fun j hj =>
    cornerTraceIdeal_le_totalReducibilityIdeal P (Ne.symm (Finset.ne_of_mem_erase hj))
      (diagCoord_proj_mul_proj_mem_cornerTraceIdeal hP.isCompleteOrthogonalIdempotents i j x y))

theorem totalReducibilityIdeal_le_iff_diagCoord_mul_mod {A E ι : Type*} [CommRing A] [Ring E]
    [Algebra A E] [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) (J : Ideal A) :
    totalReducibilityIdeal P ≤ J ↔
      ∀ (i : ι) (x y : E),
        Ideal.Quotient.mk J (P.diagCoord i (x * y)) =
          Ideal.Quotient.mk J (P.diagCoord i x) * Ideal.Quotient.mk J (P.diagCoord i y) := by
  refine ⟨fun hJ i x y => ?_, fun hmul => ?_⟩
  · rw [← map_mul, Ideal.Quotient.eq]
    exact hJ (diagCoord_mul_sub_mem_totalReducibilityIdeal hP i x y)
  · rw [totalReducibilityIdeal_le_iff_forall]
    intro i j hij
    rw [cornerTraceIdeal_le_iff]
    intro x hx y _
    have hx_zero : P.diagCoord i x = 0 := by
      rw [← idem_mul_eq_self_of_mem_corner hx]
      exact hP.diagCoord_offDiag_eq_zero x (Or.inr hij)
    have hq := hmul i x y
    rw [hx_zero, map_zero, zero_mul] at hq
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq

/-- The `i`-th diagonal `A`-algebra character `χ_i : E →ₐ[A] A ⧸ J` induced whenever
`totalReducibilityIdeal P ≤ J` (Bellaïche–Chenevier 2009, Proposition 1.5.1(ii)). -/
@[expose] def diagCharacterAlgHom {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E] [Fintype ι]
    (P : PeirceSplitting A E ι) (hP : IsScalarPeirceDecomposition P)
    (J : Ideal A) (hJ : totalReducibilityIdeal P ≤ J) (i : ι) : E →ₐ[A] A ⧸ J where
  toFun x := Ideal.Quotient.mk J (P.diagCoord i x)
  map_one' := by
    rw [← hP.diagCoord_idem_mul_idem i 1, mul_one,
      hP.isCompleteOrthogonalIdempotents.mul_self i, hP.diagCoord_idem i, map_one]
  map_mul' x y := (totalReducibilityIdeal_le_iff_diagCoord_mul_mod hP J).mp hJ i x y
  map_zero' := by rw [map_zero, map_zero]
  map_add' x y := by rw [map_add, map_add]
  commutes' a := by
    have halg : algebraMap A E a = a • (1 : E) := by rw [Algebra.smul_def, mul_one]
    rw [halg, LinearMap.map_smul, ← hP.diagCoord_idem_mul_idem i 1, mul_one,
      hP.isCompleteOrthogonalIdempotents.mul_self i, hP.diagCoord_idem i, smul_eq_mul, mul_one]
    rfl

@[scoped simp]
theorem diagCharacterAlgHom_apply {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E] [Fintype ι]
    (P : PeirceSplitting A E ι) (hP : IsScalarPeirceDecomposition P)
    (J : Ideal A) (hJ : totalReducibilityIdeal P ≤ J) (i : ι) (x : E) :
    diagCharacterAlgHom P hP J hJ i x = Ideal.Quotient.mk J (P.diagCoord i x) :=
  rfl

theorem peirceSumTrace_mod_eq_sum_diagCharacterAlgHom {A E ι : Type*} [CommRing A] [Ring E]
    [Algebra A E] [Fintype ι] (P : PeirceSplitting A E ι)
    (hP : IsScalarPeirceDecomposition P) (J : Ideal A) (hJ : totalReducibilityIdeal P ≤ J)
    (x : E) :
    Ideal.Quotient.mk J (peirceSumTrace P x) = ∑ i : ι, diagCharacterAlgHom P hP J hJ i x := by
  rw [peirceSumTrace_apply, map_sum]
  exact Finset.sum_congr rfl (fun i _ => (diagCharacterAlgHom_apply P hP J hJ i x).symm)

theorem totalReducibilityIdeal_le_of_adapted_characters {A E ι : Type*} [CommRing A] [Ring E]
    [Algebra A E] [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) {J : Ideal A} (chi : ι → (E →ₐ[A] A ⧸ J))
    (hidem : ∀ i : ι, chi i (P.idem i) = 1) (horth : ∀ i j : ι, j ≠ i → chi i (P.idem j) = 0) :
    totalReducibilityIdeal P ≤ J := by
  have he := hP.isCompleteOrthogonalIdempotents
  have hchar : ∀ (i : ι) (x : E), chi i x = Ideal.Quotient.mk J (P.diagCoord i x) := by
    intro i x
    have hleft : chi i (P.idem i * x) = chi i x := by
      calc
        chi i (P.idem i * x) = ∑ j : ι, chi i (P.idem j) * chi i x := by
          rw [map_mul]
          symm
          refine Fintype.sum_eq_single i (fun j hji => ?_)
          rw [horth i j hji, zero_mul]
        _ = chi i x := by rw [← Finset.sum_mul, ← map_sum, he.sum_eq_one, map_one, one_mul]
    have hcorner : chi i (P.idem i * x * P.idem i) = chi i x := by
      rw [map_mul, hleft, hidem i, mul_one]
    rw [← hcorner, hP.idem_mul_idem_eq i x, map_mul, AlgHom.commutes, hidem i, mul_one]
    rfl
  rw [totalReducibilityIdeal_le_iff_diagCoord_mul_mod hP J]
  intro i x y
  rw [← hchar i (x * y), ← hchar i x, ← hchar i y, map_mul]

end PartitionTotalReducibility

section AntiInvolutionEisensteinCongruence

/-- Pure-data anti-involution tuple on an `A`-algebra `E` with index set `ι`, recording a base
ring endomorphism, an algebra anti-endomorphism into `Eᵐᵒᵖ`, and a permutation of Peirce indices
(Bellaïche–Chenevier 2009, Chapter 7). -/
structure PeirceAntiInvolution (A E ι : Type*) [CommRing A] [Ring E] where
  /-- Assigned ring endomorphism `σ : A →+* A` on the scalar ring. -/
  ringInv : A →+* A
  /-- Assigned ring anti-endomorphism `τ : E →+* Eᵐᵒᵖ` on the ambient algebra. -/
  antiHom : E →+* Eᵐᵒᵖ
  /-- Assigned permutation `π : Equiv.Perm ι` of the Peirce idempotent indices. -/
  permIdx : Equiv.Perm ι

/-- Unbundled compatibility predicate asserting that `tau : PeirceAntiInvolution A E ι` is an
involutive `σ`-semilinear anti-involution respecting the Peirce idempotents and diagonal coordinate
forms of `P` (Bellaïche–Chenevier 2009, Section 1.8 and Chapter 7). -/
@[expose] def IsCompatiblePeirceAntiInvolution {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    (P : PeirceSplitting A E ι) (tau : PeirceAntiInvolution A E ι) : Prop :=
  Function.Involutive tau.ringInv ∧
    Function.Involutive (fun x : E => (tau.antiHom x).unop) ∧
    (∀ (a : A) (x : E),
      (tau.antiHom (algebraMap A E a * x)).unop =
        algebraMap A E (tau.ringInv a) * (tau.antiHom x).unop) ∧
    (∀ i : ι, (tau.antiHom (P.idem i)).unop = P.idem (tau.permIdx i)) ∧
    (∀ (i : ι) (x : E),
      P.diagCoord (tau.permIdx i) (tau.antiHom x).unop = tau.ringInv (P.diagCoord i x))

theorem antiHom_mem_peirceCornerSubmodule {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    {P : PeirceSplitting A E ι} {tau : PeirceAntiInvolution A E ι}
    (htau : IsCompatiblePeirceAntiInvolution P tau) {i j : ι} {x : E}
    (hx : x ∈ peirceCornerSubmodule A P.idem i j) :
    (tau.antiHom x).unop ∈ peirceCornerSubmodule A P.idem (tau.permIdx j) (tau.permIdx i) := by
  rw [mem_peirceCornerSubmodule_iff] at hx ⊢
  exact ⟨by rw [← htau.2.2.2.1 j, ← MulOpposite.unop_mul, ← map_mul, hx.2],
    by rw [← htau.2.2.2.1 i, ← MulOpposite.unop_mul, ← map_mul, hx.1]⟩

theorem map_ringInv_cornerTraceIdeal_le {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    {P : PeirceSplitting A E ι} {tau : PeirceAntiInvolution A E ι}
    (htau : IsCompatiblePeirceAntiInvolution P tau) (i j : ι) :
    Ideal.map tau.ringInv (cornerTraceIdeal P i j) ≤
      cornerTraceIdeal P (tau.permIdx i) (tau.permIdx j) := by
  rw [Ideal.map_le_iff_le_comap, cornerTraceIdeal_le_iff]
  intro x hx y hy
  change tau.ringInv (P.diagCoord i (x * y)) ∈ cornerTraceIdeal P (tau.permIdx i) (tau.permIdx j)
  rw [← htau.2.2.2.2 i (x * y), map_mul, MulOpposite.unop_mul]
  exact diagCoord_mul_mem_cornerTraceIdeal P
    (antiHom_mem_peirceCornerSubmodule htau hy) (antiHom_mem_peirceCornerSubmodule htau hx)

theorem map_ringInv_cornerTraceIdeal {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    [Fintype ι] {P : PeirceSplitting A E ι} (hP : IsScalarPeirceDecomposition P)
    {tau : PeirceAntiInvolution A E ι} (htau : IsCompatiblePeirceAntiInvolution P tau) (i j : ι) :
    Ideal.map tau.ringInv (cornerTraceIdeal P i j) =
      cornerTraceIdeal P (tau.permIdx i) (tau.permIdx j) := by
  rcases subsingleton_or_nontrivial A with hsub | _
  · ext a
    exact ⟨fun _ => Subsingleton.elim a 0 ▸ (cornerTraceIdeal P _ _).zero_mem,
      fun _ => Subsingleton.elim a 0 ▸ (Ideal.map tau.ringInv _).zero_mem⟩
  · have hinv : Function.Involutive tau.permIdx := by
      intro r
      have hidem_eq : P.idem (tau.permIdx (tau.permIdx r)) = P.idem r := by
        rw [← htau.2.2.2.1 (tau.permIdx r), ← htau.2.2.2.1 r]
        exact htau.2.1 (P.idem r)
      by_contra hne
      let k := tau.permIdx (tau.permIdx r)
      have hkk : P.idem k = P.idem k * P.idem k * P.idem k := by
        rw [hP.isCompleteOrthogonalIdempotents.mul_self k,
          hP.isCompleteOrthogonalIdempotents.mul_self k]
      have hzero : P.diagCoord r (P.idem k) = 0 := by
        rw [hkk]
        exact hP.diagCoord_offDiag_eq_zero (P.idem k) (Or.inl hne)
      rw [hidem_eq, hP.diagCoord_idem r] at hzero
      exact one_ne_zero hzero
    have hcomp : tau.ringInv.comp tau.ringInv = RingHom.id A := RingHom.ext htau.1
    refine le_antisymm (map_ringInv_cornerTraceIdeal_le htau i j) ?_
    have hback := map_ringInv_cornerTraceIdeal_le htau (tau.permIdx i) (tau.permIdx j)
    rw [hinv i, hinv j] at hback
    calc
      cornerTraceIdeal P (tau.permIdx i) (tau.permIdx j) =
          Ideal.map (tau.ringInv.comp tau.ringInv)
            (cornerTraceIdeal P (tau.permIdx i) (tau.permIdx j)) := by rw [hcomp, Ideal.map_id]
      _ = Ideal.map tau.ringInv
            (Ideal.map tau.ringInv (cornerTraceIdeal P (tau.permIdx i) (tau.permIdx j))) :=
        (Ideal.map_map tau.ringInv tau.ringInv).symm
      _ ≤ Ideal.map tau.ringInv (cornerTraceIdeal P i j) := Ideal.map_mono hback

theorem map_ringInv_cornerTraceIdeal_symm {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    [Fintype ι] {P : PeirceSplitting A E ι} (hP : IsScalarPeirceDecomposition P)
    (hcent : ∀ u v : E, peirceSumTrace P (u * v) = peirceSumTrace P (v * u))
    {tau : PeirceAntiInvolution A E ι} (htau : IsCompatiblePeirceAntiInvolution P tau) (i j : ι) :
    Ideal.map tau.ringInv (cornerTraceIdeal P i j) =
      cornerTraceIdeal P (tau.permIdx j) (tau.permIdx i) := by
  rw [map_ringInv_cornerTraceIdeal hP htau i j,
    cornerTraceIdeal_symm hP hcent (tau.permIdx i) (tau.permIdx j)]

theorem map_ringInv_totalReducibilityIdeal {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    {P : PeirceSplitting A E ι} {tau : PeirceAntiInvolution A E ι}
    (htau : IsCompatiblePeirceAntiInvolution P tau) :
    Ideal.map tau.ringInv (totalReducibilityIdeal P) = totalReducibilityIdeal P := by
  have hle : Ideal.map tau.ringInv (totalReducibilityIdeal P) ≤ totalReducibilityIdeal P := by
    rw [Ideal.map_le_iff_le_comap, totalReducibilityIdeal_le_iff_forall]
    intro i j hij
    rw [← Ideal.map_le_iff_le_comap]
    exact (map_ringInv_cornerTraceIdeal_le htau i j).trans
      (cornerTraceIdeal_le_totalReducibilityIdeal P (fun h_eq => hij (tau.permIdx.injective h_eq)))
  have hcomp : tau.ringInv.comp tau.ringInv = RingHom.id A := RingHom.ext htau.1
  refine le_antisymm hle ?_
  calc
    totalReducibilityIdeal P =
        Ideal.map (tau.ringInv.comp tau.ringInv) (totalReducibilityIdeal P) := by
      rw [hcomp, Ideal.map_id]
    _ = Ideal.map tau.ringInv (Ideal.map tau.ringInv (totalReducibilityIdeal P)) :=
      (Ideal.map_map tau.ringInv tau.ringInv).symm
    _ ≤ Ideal.map tau.ringInv (totalReducibilityIdeal P) := Ideal.map_mono hle

/-- The rank-`3` (`Fin 3`) Eisenstein congruence ideal `I_{0, 1} ⊔ I_{1, 2} ⊆ A` coupling the
middle cuspidal index `1 : Fin 3` to the two boundary indices `0, 2 : Fin 3`
(Bellaïche–Chenevier 2006, Section 2, and 2009, Chapters 6–7). -/
@[expose] def eisensteinCongruenceIdealThree {A E : Type*} [CommRing A] [Ring E] [Algebra A E]
    (P : PeirceSplitting A E (Fin 3)) : Ideal A :=
  cornerTraceIdeal P 0 1 ⊔ cornerTraceIdeal P 1 2

theorem fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
  match i with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr rfl)

theorem totalReducibilityIdeal_fin_three_eq_sup {A E : Type*} [CommRing A] [Ring E] [Algebra A E]
    {P : PeirceSplitting A E (Fin 3)} (hP : IsScalarPeirceDecomposition P)
    (hcent : ∀ u v : E, peirceSumTrace P (u * v) = peirceSumTrace P (v * u)) :
    totalReducibilityIdeal P = eisensteinCongruenceIdealThree P ⊔ cornerTraceIdeal P 0 2 := by
  refine le_antisymm ?_ ?_
  · rw [totalReducibilityIdeal_le_iff_forall]
    intro i j hij
    rcases fin_three_cases i with rfl | rfl | rfl
    · rcases fin_three_cases j with rfl | rfl | rfl
      · exact False.elim (hij rfl)
      · exact le_sup_of_le_left le_sup_left
      · exact le_sup_right
    · rcases fin_three_cases j with rfl | rfl | rfl
      · exact cornerTraceIdeal_symm hP hcent 1 0 ▸ le_sup_of_le_left le_sup_left
      · exact False.elim (hij rfl)
      · exact le_sup_of_le_left le_sup_right
    · rcases fin_three_cases j with rfl | rfl | rfl
      · exact cornerTraceIdeal_symm hP hcent 2 0 ▸ le_sup_right
      · exact cornerTraceIdeal_symm hP hcent 2 1 ▸ le_sup_of_le_left le_sup_right
      · exact False.elim (hij rfl)
  · exact sup_le
      (sup_le (cornerTraceIdeal_le_totalReducibilityIdeal P (by simp))
        (cornerTraceIdeal_le_totalReducibilityIdeal P (by simp)))
      (cornerTraceIdeal_le_totalReducibilityIdeal P (by simp))

theorem cornerTraceIdeal_one_two_eq_map_of_witt {A E : Type*} [CommRing A] [Ring E] [Algebra A E]
    {P : PeirceSplitting A E (Fin 3)} (hP : IsScalarPeirceDecomposition P)
    (hcent : ∀ u v : E, peirceSumTrace P (u * v) = peirceSumTrace P (v * u))
    {tau : PeirceAntiInvolution A E (Fin 3)} (htau : IsCompatiblePeirceAntiInvolution P tau)
    (hperm : tau.permIdx = Equiv.swap 0 2) :
    cornerTraceIdeal P 1 2 = Ideal.map tau.ringInv (cornerTraceIdeal P 0 1) := by
  rw [map_ringInv_cornerTraceIdeal_symm hP hcent htau 0 1, hperm]
  have hswap1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hswap0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := Equiv.swap_apply_left 0 2
  rw [hswap1, hswap0]

theorem eisensteinCongruenceIdealThree_eq_sup_map_of_witt {A E : Type*} [CommRing A] [Ring E]
    [Algebra A E] {P : PeirceSplitting A E (Fin 3)} (hP : IsScalarPeirceDecomposition P)
    (hcent : ∀ u v : E, peirceSumTrace P (u * v) = peirceSumTrace P (v * u))
    {tau : PeirceAntiInvolution A E (Fin 3)} (htau : IsCompatiblePeirceAntiInvolution P tau)
    (hperm : tau.permIdx = Equiv.swap 0 2) :
    eisensteinCongruenceIdealThree P =
      cornerTraceIdeal P 0 1 ⊔ Ideal.map tau.ringInv (cornerTraceIdeal P 0 1) := by
  unfold eisensteinCongruenceIdealThree
  rw [cornerTraceIdeal_one_two_eq_map_of_witt hP hcent htau hperm]

theorem peirceCorner_span_symm_of_refl_perm {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    {P : PeirceSplitting A E ι} {tau : PeirceAntiInvolution A E ι}
    (htau : IsCompatiblePeirceAntiInvolution P tau) (hperm : tau.permIdx = Equiv.refl ι) {i j k : ι}
    (hspan : (peirceCornerSubmodule A P.idem i k : Submodule A E) ≤
      Submodule.span A {z : E | ∃ u ∈ peirceCornerSubmodule A P.idem i j,
        ∃ w ∈ peirceCornerSubmodule A P.idem j k, u * w = z}) :
    (peirceCornerSubmodule A P.idem k i : Submodule A E) ≤
      Submodule.span A {z : E | ∃ u ∈ peirceCornerSubmodule A P.idem k j,
        ∃ w ∈ peirceCornerSubmodule A P.idem j i, u * w = z} := by
  intro y hy
  let targetSpan : Submodule A E :=
    Submodule.span A {z : E | ∃ u ∈ peirceCornerSubmodule A P.idem k j,
      ∃ w ∈ peirceCornerSubmodule A P.idem j i, u * w = z}
  let preSub : Submodule A E :=
    { carrier := {z : E | (tau.antiHom z).unop ∈ targetSpan}
      add_mem' := fun {z₁ z₂} hz₁ hz₂ => by
        change (tau.antiHom (z₁ + z₂)).unop ∈ targetSpan
        rw [map_add, MulOpposite.unop_add]
        exact targetSpan.add_mem hz₁ hz₂
      zero_mem' := by
        change (tau.antiHom 0).unop ∈ targetSpan
        rw [map_zero, MulOpposite.unop_zero]
        exact targetSpan.zero_mem
      smul_mem' := fun a z hz => by
        change (tau.antiHom (a • z)).unop ∈ targetSpan
        rw [Algebra.smul_def, htau.2.2.1 a z, ← Algebra.smul_def]
        exact targetSpan.smul_mem (tau.ringInv a) hz }
  have hspan_le : Submodule.span A {z : E | ∃ u ∈ peirceCornerSubmodule A P.idem i j,
      ∃ w ∈ peirceCornerSubmodule A P.idem j k, u * w = z} ≤ preSub := by
    rw [Submodule.span_le]
    rintro z ⟨u, hu, w, hw, rfl⟩
    change (tau.antiHom (u * w)).unop ∈ targetSpan
    rw [map_mul, MulOpposite.unop_mul]
    have hw' := antiHom_mem_peirceCornerSubmodule htau hw
    have hu' := antiHom_mem_peirceCornerSubmodule htau hu
    rw [hperm] at hw' hu'
    exact Submodule.subset_span ⟨(tau.antiHom w).unop, hw', (tau.antiHom u).unop, hu', rfl⟩
  have hx_mem : (tau.antiHom y).unop ∈ peirceCornerSubmodule A P.idem i k := by
    have hmem := antiHom_mem_peirceCornerSubmodule htau hy
    rw [hperm] at hmem
    exact hmem
  have hpre : (tau.antiHom (tau.antiHom y).unop).unop ∈ targetSpan := hspan_le (hspan hx_mem)
  have hinv : (tau.antiHom (tau.antiHom y).unop).unop = y := htau.2.1 y
  exact hinv ▸ hpre

theorem cornerTraceIdeal_zero_two_le_sq_eisenstein_of_hermitian {A E : Type*} [CommRing A]
    [Ring E] [Algebra A E] {P : PeirceSplitting A E (Fin 3)}
    (hP : IsScalarPeirceDecomposition P) {tau : PeirceAntiInvolution A E (Fin 3)}
    (htau : IsCompatiblePeirceAntiInvolution P tau) (hperm : tau.permIdx = Equiv.refl (Fin 3))
    (hspan : (peirceCornerSubmodule A P.idem 0 2 : Submodule A E) ≤
      Submodule.span A {z : E | ∃ u ∈ peirceCornerSubmodule A P.idem 0 1,
        ∃ w ∈ peirceCornerSubmodule A P.idem 1 2, u * w = z}) :
    cornerTraceIdeal P 0 2 ≤ eisensteinCongruenceIdealThree P ^ 2 := by
  rw [sq]
  exact (cornerTraceIdeal_le_mul_of_bispan hP hspan
    (peirceCorner_span_symm_of_refl_perm htau hperm hspan)).trans
      (Ideal.mul_mono le_sup_right le_sup_left)

theorem totalReducibilityIdeal_eq_eisenstein_of_left_span {A E : Type*} [CommRing A] [Ring E]
    [Algebra A E] {P : PeirceSplitting A E (Fin 3)} (hP : IsScalarPeirceDecomposition P)
    (hcent : ∀ u v : E, peirceSumTrace P (u * v) = peirceSumTrace P (v * u))
    (hspan : (peirceCornerSubmodule A P.idem 0 2 : Submodule A E) ≤
      Submodule.span A {z : E | ∃ u ∈ peirceCornerSubmodule A P.idem 0 1,
        ∃ w ∈ peirceCornerSubmodule A P.idem 1 2, u * w = z}) :
    totalReducibilityIdeal P = eisensteinCongruenceIdealThree P := by
  rw [totalReducibilityIdeal_fin_three_eq_sup hP hcent]
  exact sup_eq_left.mpr ((cornerTraceIdeal_le_of_left_span P hspan).trans le_sup_left)

end AntiInvolutionEisensteinCongruence

section ArtinianParabolicDepth

theorem single_diag_mul_single_diag_apply {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    (i j r c : ι) (M : Matrix ι ι A) :
    (Matrix.single i i (1 : A) * M * Matrix.single j j (1 : A)) r c =
      if r = i ∧ c = j then M i j else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single j (fun k hkj => ?_)]
  · rw [Matrix.mul_apply, Fintype.sum_eq_single i (fun k hki => ?_)]
    · rw [Matrix.single_apply, Matrix.single_apply]
      by_cases h : r = i ∧ c = j
      · rcases h with ⟨rfl, rfl⟩
        simp
      · by_cases hjc : j = c
        · subst hjc
          have hir : i ≠ r := fun hr => h ⟨hr.symm, rfl⟩
          have hri : r ≠ i := hir.symm
          simp [hir, hri]
        · have hcj : c ≠ j := Ne.symm hjc
          simp [hjc, hcj]
    · rw [Matrix.single_apply_of_col_ne i r hki.symm 1, zero_mul]
  · rw [Matrix.single_apply_of_row_ne hkj.symm j c 1, mul_zero]

theorem isCompleteOrthogonalIdempotents_matrixPeirce (A ι : Type*) [CommRing A] [Fintype ι]
    [DecidableEq ι] : IsCompleteOrthogonalIdempotents (matrixPeirce A ι).idem := by
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
  · rw [matrixPeirce_idem_apply, Matrix.single_mul_single_same, mul_one]
  · ext r c
    rw [matrixPeirce_idem_apply, matrixPeirce_idem_apply, Matrix.mul_apply,
      Matrix.zero_apply]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    by_cases hik : i = k
    · subst hik
      rw [Matrix.single_apply_of_row_ne hij.symm j c 1, mul_zero]
    · rw [Matrix.single_apply_of_col_ne i r hik 1, zero_mul]
  · ext r c
    rw [Matrix.sum_apply, Matrix.one_apply]
    have hsum : (∑ i : ι, (matrixPeirce A ι).idem i r c) =
        ∑ i : ι, Matrix.single i i (1 : A) r c :=
      Finset.sum_congr rfl (fun i _ => by rw [matrixPeirce_idem_apply])
    rw [hsum]
    by_cases hrc : r = c
    · subst hrc
      rw [Finset.sum_eq_single (f := fun i => Matrix.single i i (1 : A) r r) r
        (fun i _ hir => Matrix.single_apply_of_row_ne hir i r 1)
        (fun hnot => False.elim (hnot (Finset.mem_univ r)))]
      simp
    · simp only [hrc, ↓reduceIte]
      exact Finset.sum_eq_zero (fun i _ => by
        by_cases hir : i = r
        · subst hir
          exact Matrix.single_apply_of_col_ne i i hrc 1
        · exact Matrix.single_apply_of_row_ne hir i c 1)

theorem isScalarPeirceDecomposition_matrixPeirce (A ι : Type*) [CommRing A] [Fintype ι]
    [DecidableEq ι] : IsScalarPeirceDecomposition (matrixPeirce A ι) := by
  refine ⟨isCompleteOrthogonalIdempotents_matrixPeirce A ι, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [matrixPeirce_diagCoord_apply, matrixPeirce_idem_apply, Matrix.single_apply_same]
  · intro i M
    ext r c
    rw [matrixPeirce_idem_apply, matrixPeirce_diagCoord_apply,
      single_diag_mul_single_diag_apply, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
    by_cases h : r = i ∧ c = i
    · rcases h with ⟨rfl, rfl⟩
      simp
    · have h' : ¬(i = r ∧ i = c) := fun ⟨hr, hc⟩ => h ⟨hr.symm, hc.symm⟩
      simp [h, h']
  · intro i M
    rw [matrixPeirce_diagCoord_apply, matrixPeirce_diagCoord_apply,
      matrixPeirce_idem_apply, single_diag_mul_single_diag_apply]
    simp
  · intro i j k M hne
    rw [matrixPeirce_diagCoord_apply, matrixPeirce_idem_apply,
      matrixPeirce_idem_apply, single_diag_mul_single_diag_apply]
    have hnot : ¬(j = i ∧ j = k) :=
      fun ⟨hji, hjk⟩ => hne.elim (fun h => h hji.symm) (fun h => h hjk)
    simp [hnot]

theorem peirceSumTrace_matrixPeirce_comm (A ι : Type*) [CommRing A] [Fintype ι]
    [DecidableEq ι] (M N : Matrix ι ι A) :
    peirceSumTrace (matrixPeirce A ι) (M * N) =
      peirceSumTrace (matrixPeirce A ι) (N * M) := by
  calc
    peirceSumTrace (matrixPeirce A ι) (M * N) = ∑ i : ι, ∑ j : ι, M i j * N j i := by
      rw [peirceSumTrace_apply]
      exact Finset.sum_congr rfl (fun i _ => by
        rw [matrixPeirce_diagCoord_apply, Matrix.mul_apply])
    _ = ∑ j : ι, ∑ i : ι, N j i * M i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun i _ => mul_comm (M i j) (N j i)))
    _ = peirceSumTrace (matrixPeirce A ι) (N * M) := by
      rw [peirceSumTrace_apply]
      exact Finset.sum_congr rfl (fun j _ => by
        rw [matrixPeirce_diagCoord_apply, Matrix.mul_apply])

/-- General permutation-conjugated `σ`-transpose anti-involution on `Matrix ι ι A`, mapping
`M ↦ (r, c) ↦ σ (M (π⁻¹ c) (π⁻¹ r))` with index permutation `π`. -/
@[expose]
def matrixPermTransposeAntiInvolution (A ι : Type*) [CommRing A] [Fintype ι] [DecidableEq ι]
    (sigma : A →+* A) (pi : Equiv.Perm ι) : PeirceAntiInvolution A (Matrix ι ι A) ι where
  ringInv := sigma
  antiHom :=
    { toFun := fun M => MulOpposite.op (Matrix.of fun r c => sigma (M (pi.symm c) (pi.symm r)))
      map_one' := by
        apply MulOpposite.unop_injective
        ext r c
        rw [MulOpposite.unop_op, MulOpposite.unop_one, Matrix.of_apply,
          Matrix.one_apply, Matrix.one_apply]
        by_cases hrc : r = c
        · subst hrc
          simp
        · have hne : pi.symm c ≠ pi.symm r := fun h_eq => hrc (pi.symm.injective h_eq.symm)
          simp [hrc, hne]
      map_mul' := fun M N => by
        apply MulOpposite.unop_injective
        ext r c
        rw [MulOpposite.unop_op, MulOpposite.unop_mul, MulOpposite.unop_op,
          MulOpposite.unop_op, Matrix.of_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
        exact (Equiv.sum_comp pi.symm
          (fun k => sigma (M (pi.symm c) k * N k (pi.symm r)))).symm.trans
          (Finset.sum_congr rfl (fun l _ => by
            rw [map_mul, Matrix.of_apply, Matrix.of_apply, mul_comm]))
      map_zero' := by
        apply MulOpposite.unop_injective
        ext r c
        simp
      map_add' := fun M N => by
        apply MulOpposite.unop_injective
        ext r c
        simp [map_add] }
  permIdx := pi

@[scoped simp]
theorem unop_matrixPermTransposeAntiInvolution_apply (A ι : Type*) [CommRing A] [Fintype ι]
    [DecidableEq ι] (sigma : A →+* A) (pi : Equiv.Perm ι) (M : Matrix ι ι A) (r c : ι) :
    ((matrixPermTransposeAntiInvolution A ι sigma pi).antiHom M).unop r c =
      sigma (M (pi.symm c) (pi.symm r)) :=
  rfl

theorem isCompatiblePeirceAntiInvolution_matrixPermTranspose (A ι : Type*) [CommRing A]
    [Fintype ι] [DecidableEq ι] {sigma : A →+* A} (hsigma : Function.Involutive sigma)
    {pi : Equiv.Perm ι} (hpi : Function.Involutive pi) :
    IsCompatiblePeirceAntiInvolution (matrixPeirce A ι)
      (matrixPermTransposeAntiInvolution A ι sigma pi) := by
  have hsymm : ∀ x : ι, pi.symm x = pi x := fun x =>
    pi.injective (by rw [Equiv.apply_symm_apply, hpi x])
  refine ⟨hsigma, ?_, ?_, ?_, ?_⟩
  · intro M
    ext r c
    dsimp only
    rw [unop_matrixPermTransposeAntiInvolution_apply,
      unop_matrixPermTransposeAntiInvolution_apply, hsymm r, hsymm c, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, hsigma (M r c)]
  · intro a M
    ext r c
    rw [unop_matrixPermTransposeAntiInvolution_apply, ← Algebra.smul_def, ← Algebra.smul_def,
      Matrix.smul_apply, Matrix.smul_apply,
      unop_matrixPermTransposeAntiInvolution_apply, smul_eq_mul, smul_eq_mul, map_mul]
    rfl
  · intro i
    ext r c
    change ((matrixPermTransposeAntiInvolution A ι sigma pi).antiHom
      ((matrixPeirce A ι).idem i)).unop r c = (matrixPeirce A ι).idem (pi i) r c
    rw [unop_matrixPermTransposeAntiInvolution_apply, matrixPeirce_idem_apply,
      matrixPeirce_idem_apply, Matrix.single_apply, Matrix.single_apply]
    by_cases hrc : pi i = r ∧ pi i = c
    · rcases hrc with ⟨rfl, rfl⟩
      simp
    · have hne : ¬(i = pi.symm c ∧ i = pi.symm r) := fun ⟨hc, hr⟩ =>
        hrc ⟨by rw [hr, Equiv.apply_symm_apply], by rw [hc, Equiv.apply_symm_apply]⟩
      simp [hrc, hne]
  · intro i M
    change (matrixPeirce A ι).diagCoord (pi i)
        ((matrixPermTransposeAntiInvolution A ι sigma pi).antiHom M).unop =
      sigma ((matrixPeirce A ι).diagCoord i M)
    rw [matrixPeirce_diagCoord_apply, matrixPeirce_diagCoord_apply,
      unop_matrixPermTransposeAntiInvolution_apply, Equiv.symm_apply_apply]

/-- Rank-`3` (`d = 3`) closed ground Hermitian-type transpose anti-involution producer over
`ZMod 27`. -/
@[expose] def finThreeZMod27TransposeAntiInvolution :
    PeirceAntiInvolution (ZMod 27) (Matrix (Fin 3) (Fin 3) (ZMod 27)) (Fin 3) :=
  matrixPermTransposeAntiInvolution (ZMod 27) (Fin 3) (RingHom.id (ZMod 27)) (Equiv.refl (Fin 3))

/-- Rank-`4` (`d = 4`) closed ground Witt-type anti-involution producer over the Artinian local
ring `DualNumber (ZMod 5)`. -/
@[expose] def finFourDualZModFiveWittAntiInvolution :
    PeirceAntiInvolution (DualNumber (ZMod 5))
      (Matrix (Fin 4) (Fin 4) (DualNumber (ZMod 5))) (Fin 4) :=
  matrixPermTransposeAntiInvolution (DualNumber (ZMod 5)) (Fin 4)
    (RingHom.id (DualNumber (ZMod 5))) (Equiv.swap 0 3 * Equiv.swap 1 2)

theorem isCompatible_finThreeZMod27TransposeAntiInvolution :
    IsCompatiblePeirceAntiInvolution (matrixPeirce (ZMod 27) (Fin 3))
      finThreeZMod27TransposeAntiInvolution :=
  isCompatiblePeirceAntiInvolution_matrixPermTranspose (ZMod 27) (Fin 3)
    (fun _ => rfl) (fun _ => rfl)

theorem isCompatible_finFourDualZModFiveWittAntiInvolution :
    IsCompatiblePeirceAntiInvolution (matrixPeirce (DualNumber (ZMod 5)) (Fin 4))
      finFourDualZModFiveWittAntiInvolution :=
  isCompatiblePeirceAntiInvolution_matrixPermTranspose (DualNumber (ZMod 5)) (Fin 4)
    (fun _ => rfl) (fun i =>
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl)

/-- The `A`-subalgebra `E(L) ⊆ Matrix ι ι A` associated to an array of ideals `L : ι → ι → Ideal A`
satisfying `L i i = ⊤` and `L i j * L j k ≤ L i k` (Bellaïche–Chenevier 2009, Section 1.3.3). -/
@[expose] def idealMatrixSubalgebra {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    (L : ι → ι → Ideal A) (hdiag : ∀ i : ι, L i i = ⊤)
    (hmul : ∀ i j k : ι, L i j * L j k ≤ L i k) : Subalgebra A (Matrix ι ι A) where
  carrier := {M : Matrix ι ι A | ∀ i j : ι, M i j ∈ L i j}
  mul_mem' {M N} hM hN i k := by
    rw [Matrix.mul_apply]
    exact (L i k).sum_mem (fun j _ => hmul i j k (Ideal.mul_mem_mul (hM i j) (hN j k)))
  one_mem' i j := by
    rw [Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp [hdiag i]
    · simp [hij]
  add_mem' {M N} hM hN i j := (L i j).add_mem (hM i j) (hN i j)
  zero_mem' i j := (L i j).zero_mem
  algebraMap_mem' r i j := by
    have halg : algebraMap A (Matrix ι ι A) r = r • (1 : Matrix ι ι A) := by
      rw [Algebra.smul_def, mul_one]
    rw [halg, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp [hdiag i]
    · simp [hij]

theorem mem_idealMatrixSubalgebra_iff {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    (L : ι → ι → Ideal A) (hdiag : ∀ i : ι, L i i = ⊤)
    (hmul : ∀ i j k : ι, L i j * L j k ≤ L i k) (M : Matrix ι ι A) :
    M ∈ idealMatrixSubalgebra L hdiag hmul ↔ ∀ i j : ι, M i j ∈ L i j :=
  Iff.rfl

theorem single_mem_idealMatrixSubalgebra {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    (L : ι → ι → Ideal A) (hdiag : ∀ i : ι, L i i = ⊤)
    (hmul : ∀ i j k : ι, L i j * L j k ≤ L i k) {i j : ι} {a : A} (ha : a ∈ L i j) :
    Matrix.single i j a ∈ idealMatrixSubalgebra L hdiag hmul := by
  rw [mem_idealMatrixSubalgebra_iff]
  intro r c
  rw [Matrix.single_apply]
  by_cases hrc : i = r ∧ j = c
  · rcases hrc with ⟨rfl, rfl⟩
    simp [ha]
  · simp [hrc]

/-- Canonical restricted Peirce idempotent tuple on `idealMatrixSubalgebra L hdiag hmul`. -/
@[expose] def idealMatrixPeirce {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    (L : ι → ι → Ideal A) (hdiag : ∀ i : ι, L i i = ⊤)
    (hmul : ∀ i j k : ι, L i j * L j k ≤ L i k) :
    PeirceSplitting A (idealMatrixSubalgebra L hdiag hmul) ι where
  idem i := ⟨Matrix.single i i 1,
    single_mem_idealMatrixSubalgebra L hdiag hmul (hdiag i ▸ Submodule.mem_top)⟩
  diagCoord i :=
    { toFun := fun M => M.1 i i
      map_add' := fun M N => Matrix.add_apply M.1 N.1 i i
      map_smul' := fun r M => Matrix.smul_apply r M.1 i i }

@[scoped simp]
theorem idealMatrixPeirce_diagCoord_apply {A ι : Type*} [CommRing A] [Fintype ι]
    [DecidableEq ι] (L : ι → ι → Ideal A) (hdiag : ∀ i : ι, L i i = ⊤)
    (hmul : ∀ i j k : ι, L i j * L j k ≤ L i k) (i : ι)
    (M : idealMatrixSubalgebra L hdiag hmul) :
    (idealMatrixPeirce L hdiag hmul).diagCoord i M = M.1 i i :=
  rfl

theorem isScalarPeirceDecomposition_idealMatrixPeirce {A ι : Type*} [CommRing A] [Fintype ι]
    [DecidableEq ι] (L : ι → ι → Ideal A) (hdiag : ∀ i : ι, L i i = ⊤)
    (hmul : ∀ i j k : ι, L i j * L j k ≤ L i k) :
    IsScalarPeirceDecomposition (idealMatrixPeirce L hdiag hmul) := by
  have hmat := isScalarPeirceDecomposition_matrixPeirce A ι
  refine ⟨⟨fun i => Subtype.ext (hmat.isCompleteOrthogonalIdempotents.mul_self i),
      fun i j hij => Subtype.ext (hmat.isCompleteOrthogonalIdempotents.mul_eq_zero_of_ne hij),
      ?_⟩,
    fun i => hmat.diagCoord_idem i,
    fun i M => Subtype.ext (hmat.idem_mul_idem_eq i M.1),
    fun i M => hmat.diagCoord_idem_mul_idem i M.1,
    fun i j k M hne => hmat.diagCoord_offDiag_eq_zero M.1 hne⟩
  apply Subtype.ext
  change (idealMatrixSubalgebra L hdiag hmul).val
      (∑ i : ι, (idealMatrixPeirce L hdiag hmul).idem i) = 1
  rw [map_sum]
  exact hmat.isCompleteOrthogonalIdempotents.sum_eq_one

theorem peirceSumTrace_idealMatrixPeirce_comm {A ι : Type*} [CommRing A] [Fintype ι]
    [DecidableEq ι] (L : ι → ι → Ideal A) (hdiag : ∀ i : ι, L i i = ⊤)
    (hmul : ∀ i j k : ι, L i j * L j k ≤ L i k) (M N : idealMatrixSubalgebra L hdiag hmul) :
    peirceSumTrace (idealMatrixPeirce L hdiag hmul) (M * N) =
      peirceSumTrace (idealMatrixPeirce L hdiag hmul) (N * M) := by
  rw [peirceSumTrace_apply, peirceSumTrace_apply]
  exact (peirceSumTrace_apply (matrixPeirce A ι) (M.1 * N.1)).symm.trans
    ((peirceSumTrace_matrixPeirce_comm A ι M.1 N.1).trans
      (peirceSumTrace_apply (matrixPeirce A ι) (N.1 * M.1)))

theorem cornerTraceIdeal_idealMatrixPeirce {A ι : Type*} [CommRing A] [Fintype ι]
    [DecidableEq ι] (L : ι → ι → Ideal A) (hdiag : ∀ i : ι, L i i = ⊤)
    (hmul : ∀ i j k : ι, L i j * L j k ≤ L i k) (i j : ι) :
    cornerTraceIdeal (idealMatrixPeirce L hdiag hmul) i j = L i j * L j i := by
  have hsingle_corner : ∀ (p q : ι) {c : A} (hc : c ∈ L p q),
      (⟨Matrix.single p q c, single_mem_idealMatrixSubalgebra L hdiag hmul hc⟩ :
        idealMatrixSubalgebra L hdiag hmul) ∈
        peirceCornerSubmodule A (idealMatrixPeirce L hdiag hmul).idem p q := by
    intro p q c hc
    rw [mem_peirceCornerSubmodule_iff]
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · change Matrix.single p p 1 * Matrix.single p q c = Matrix.single p q c
      rw [Matrix.single_mul_single_same, one_mul]
    · change Matrix.single p q c * Matrix.single q q 1 = Matrix.single p q c
      rw [Matrix.single_mul_single_same, mul_one]
  refine le_antisymm ?_ ?_
  · rw [cornerTraceIdeal_le_iff]
    intro x hx y _
    rw [idealMatrixPeirce_diagCoord_apply]
    change (x.1 * y.1) i i ∈ L i j * L j i
    have hx_eq : x.1 = Matrix.single i i 1 * x.1 * Matrix.single j j 1 :=
      (congrArg Subtype.val (idem_mul_eq_self_of_mem_corner hx)).symm
    rw [Matrix.mul_apply, Fintype.sum_eq_single j (fun k hkj => ?_)]
    · exact Ideal.mul_mem_mul (x.2 i j) (y.2 j i)
    · have hzero : x.1 i k = 0 := by
        rw [hx_eq, single_diag_mul_single_diag_apply]
        simp [hkj]
      rw [hzero, zero_mul]
  · rw [Ideal.mul_le]
    intro a ha b hb
    have hmem := diagCoord_mul_mem_cornerTraceIdeal (idealMatrixPeirce L hdiag hmul)
      (hsingle_corner i j ha) (hsingle_corner j i hb)
    have hval : (Matrix.single i j a * Matrix.single j i b) i i = a * b := by
      rw [Matrix.single_mul_single_same, Matrix.single_apply_same]
    exact hval ▸ hmem

/-- Lower-parabolic valuation ideal array `L_{i, j} = (π^{w(i) - w(j)})` for `w(j) ≤ w(i)` and
`⊤` otherwise, modeling adapted lattice orders in Bellaïche–Chenevier (2009), Section 1.5. -/
@[expose]
def weightedIdealArray {A ι : Type*} [CommRing A] (pi : A) (w : ι → ℕ) (i j : ι) : Ideal A :=
  if w j ≤ w i then Ideal.span {pi ^ (w i - w j)} else ⊤

theorem weightedIdealArray_diag {A ι : Type*} [CommRing A] (pi : A) (w : ι → ℕ) (i : ι) :
    weightedIdealArray pi w i i = ⊤ := by simp [weightedIdealArray]

theorem weightedIdealArray_mul_le {A ι : Type*} [CommRing A] (pi : A) (w : ι → ℕ) (i j k : ι) :
    weightedIdealArray pi w i j * weightedIdealArray pi w j k ≤ weightedIdealArray pi w i k := by
  unfold weightedIdealArray
  by_cases hik : w k ≤ w i
  · simp only [hik, ↓reduceIte]
    by_cases hij : w j ≤ w i
    · by_cases hjk : w k ≤ w j
      · simp only [hij, hjk, ↓reduceIte, Ideal.span_singleton_mul_span_singleton, ← pow_add]
        have hadd : w i - w j + (w j - w k) = w i - w k := by omega
        rw [hadd]
      · simp only [hij, hjk, ↓reduceIte, Ideal.mul_top, Ideal.span_singleton_le_span_singleton]
        exact pow_dvd_pow pi (by omega)
    · by_cases hjk : w k ≤ w j
      · simp only [hij, hjk, ↓reduceIte, Ideal.top_mul, Ideal.span_singleton_le_span_singleton]
        exact pow_dvd_pow pi (by omega)
      · exfalso
        omega
  · simp only [hik, ↓reduceIte]
    exact le_top

/-- Restricted Peirce tuple on the valuation-weight GMA `E(weightedIdealArray pi w)`. -/
@[expose] def weightedIdealPeirce {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    (pi : A) (w : ι → ℕ) :
    PeirceSplitting A
      (idealMatrixSubalgebra (weightedIdealArray pi w)
        (weightedIdealArray_diag pi w) (weightedIdealArray_mul_le pi w)) ι :=
  idealMatrixPeirce (weightedIdealArray pi w)
    (weightedIdealArray_diag pi w) (weightedIdealArray_mul_le pi w)

theorem cornerTraceIdeal_weightedIdealPeirce_of_lt {A ι : Type*} [CommRing A] [Fintype ι]
    [DecidableEq ι] (pi : A) (w : ι → ℕ) {i j : ι} (hij : w i < w j) :
    cornerTraceIdeal (weightedIdealPeirce pi w) i j = Ideal.span {pi ^ (w j - w i)} := by
  rw [weightedIdealPeirce, cornerTraceIdeal_idealMatrixPeirce]
  unfold weightedIdealArray
  have hnot : ¬w j ≤ w i := Nat.not_le_of_gt hij
  have hle : w i ≤ w j := Nat.le_of_lt hij
  simp only [hnot, hle, ↓reduceIte, Ideal.top_mul]

theorem not_mem_span_of_mul_ne_zero {R : Type*} [CommRing R] {a b k : R}
    (hk : k * b = 0) (hne : k * a ≠ 0) : a ∉ Ideal.span {b} := by
  rw [Ideal.mem_span_singleton]
  rintro ⟨c, hc⟩
  have hmul := congrArg (fun x : R => k * x) hc
  rw [← mul_assoc, hk, zero_mul] at hmul
  exact hne hmul

/-- Rank-`3` parabolic valuation GMA subalgebra over `ZMod 27` with uniformizer `3` and weights
`![0, 1, 2]`, so `M_{1, 0}, M_{2, 1} ∈ (3)` and `M_{2, 0} ∈ (9)`. -/
abbrev parabolicDepthSubalgebraZMod27 :
    Subalgebra (ZMod 27) (Matrix (Fin 3) (Fin 3) (ZMod 27)) :=
  idealMatrixSubalgebra (weightedIdealArray (3 : ZMod 27) ![0, 1, 2])
    (weightedIdealArray_diag (3 : ZMod 27) ![0, 1, 2])
    (weightedIdealArray_mul_le (3 : ZMod 27) ![0, 1, 2])

/-- Restricted Peirce tuple on `parabolicDepthSubalgebraZMod27`. -/
@[expose] def parabolicDepthPeirceZMod27 :
    PeirceSplitting (ZMod 27) parabolicDepthSubalgebraZMod27 (Fin 3) :=
  weightedIdealPeirce (3 : ZMod 27) ![0, 1, 2]

theorem isScalarPeirceDecomposition_parabolicDepthPeirceZMod27 :
    IsScalarPeirceDecomposition parabolicDepthPeirceZMod27 :=
  isScalarPeirceDecomposition_idealMatrixPeirce _ _ _

theorem peirceSumTrace_parabolicDepthPeirceZMod27_comm (M N : parabolicDepthSubalgebraZMod27) :
    peirceSumTrace parabolicDepthPeirceZMod27 (M * N) =
      peirceSumTrace parabolicDepthPeirceZMod27 (N * M) :=
  peirceSumTrace_idealMatrixPeirce_comm _ _ _ M N

theorem cornerTraceIdeal_parabolicDepthPeirceZMod27_zero_one :
    cornerTraceIdeal parabolicDepthPeirceZMod27 0 1 = Ideal.span {(3 : ZMod 27)} := by
  rw [parabolicDepthPeirceZMod27,
    cornerTraceIdeal_weightedIdealPeirce_of_lt (3 : ZMod 27) ![0, 1, 2] (by simp)]
  exact congrArg (fun x : ZMod 27 => Ideal.span {x}) (by simp)

theorem cornerTraceIdeal_parabolicDepthPeirceZMod27_one_two :
    cornerTraceIdeal parabolicDepthPeirceZMod27 1 2 = Ideal.span {(3 : ZMod 27)} := by
  rw [parabolicDepthPeirceZMod27,
    cornerTraceIdeal_weightedIdealPeirce_of_lt (3 : ZMod 27) ![0, 1, 2] (by simp)]
  exact congrArg (fun x : ZMod 27 => Ideal.span {x}) (by simp)

theorem cornerTraceIdeal_parabolicDepthPeirceZMod27_zero_two :
    cornerTraceIdeal parabolicDepthPeirceZMod27 0 2 = Ideal.span {(9 : ZMod 27)} := by
  rw [parabolicDepthPeirceZMod27,
    cornerTraceIdeal_weightedIdealPeirce_of_lt (3 : ZMod 27) ![0, 1, 2] (by simp)]
  exact congrArg (fun x : ZMod 27 => Ideal.span {x}) (by simp; rfl)

theorem totalReducibilityIdeal_parabolicDepthPeirceZMod27 :
    totalReducibilityIdeal parabolicDepthPeirceZMod27 = Ideal.span {(3 : ZMod 27)} := by
  rw [totalReducibilityIdeal_fin_three_eq_sup
      isScalarPeirceDecomposition_parabolicDepthPeirceZMod27
      peirceSumTrace_parabolicDepthPeirceZMod27_comm,
    eisensteinCongruenceIdealThree, cornerTraceIdeal_parabolicDepthPeirceZMod27_zero_one,
    cornerTraceIdeal_parabolicDepthPeirceZMod27_one_two,
    cornerTraceIdeal_parabolicDepthPeirceZMod27_zero_two, sup_idem]
  exact sup_eq_left.mpr (Ideal.span_singleton_le_span_singleton.mpr ⟨3, rfl⟩)

theorem strict_filtration_parabolicDepthPeirceZMod27 :
    ⊥ < cornerTraceIdeal parabolicDepthPeirceZMod27 0 2 ∧
      cornerTraceIdeal parabolicDepthPeirceZMod27 0 2 <
        totalReducibilityIdeal parabolicDepthPeirceZMod27 ∧
      totalReducibilityIdeal parabolicDepthPeirceZMod27 < ⊤ := by
  rw [cornerTraceIdeal_parabolicDepthPeirceZMod27_zero_two,
    totalReducibilityIdeal_parabolicDepthPeirceZMod27]
  refine ⟨?_, ?_, ?_⟩
  · rw [bot_lt_iff_ne_bot]
    intro hbot
    have h9 : (9 : ZMod 27) ∈ (⊥ : Ideal (ZMod 27)) := hbot ▸ Ideal.subset_span rfl
    rw [Ideal.mem_bot] at h9
    cases h9
  · exact lt_of_le_not_ge (Ideal.span_singleton_le_span_singleton.mpr ⟨3, rfl⟩)
      (fun hle => not_mem_span_of_mul_ne_zero (k := (3 : ZMod 27)) rfl
        (fun h => by cases h)
        (hle (Ideal.subset_span rfl)))
  · rw [lt_top_iff_ne_top]
    intro htop
    have h1 : (1 : ZMod 27) ∈ Ideal.span {(3 : ZMod 27)} := htop.symm ▸ Submodule.mem_top
    exact not_mem_span_of_mul_ne_zero (k := (9 : ZMod 27)) rfl
      (fun h => by cases h) h1

theorem forall_fin_three {p : Fin 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (i : Fin 3) : p i := by
  rcases fin_three_cases i with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

/-- The `(2, 1)`-parabolic block partition `{0, 1} ⊔ {2}` of `Fin 3`. -/
@[expose] def twoOneBlockPart (i : Fin 3) : Bool := i == 2

/-- Restricted Peirce tuple for the asymmetric `(2, 1)`-parabolic valuation subalgebra over
`ZMod 27` with weights `![0, 1, 3]`. -/
@[expose] def asymmetricParabolicPeirceZMod27 :
    PeirceSplitting (ZMod 27)
      (idealMatrixSubalgebra (weightedIdealArray (3 : ZMod 27) ![0, 1, 3])
        (weightedIdealArray_diag (3 : ZMod 27) ![0, 1, 3])
        (weightedIdealArray_mul_le (3 : ZMod 27) ![0, 1, 3])) (Fin 3) :=
  weightedIdealPeirce (3 : ZMod 27) ![0, 1, 3]

theorem splitsAlongPartitionMod_asymmetricParabolic_span_nine :
    SplitsAlongPartitionMod asymmetricParabolicPeirceZMod27 twoOneBlockPart
      (Ideal.span {(9 : ZMod 27)}) ∧
      ¬ totalReducibilityIdeal asymmetricParabolicPeirceZMod27 ≤ Ideal.span {(9 : ZMod 27)} := by
  have hP : IsScalarPeirceDecomposition asymmetricParabolicPeirceZMod27 :=
    isScalarPeirceDecomposition_idealMatrixPeirce _ _ _
  have hsymm := cornerTraceIdeal_symm hP (peirceSumTrace_idealMatrixPeirce_comm _ _ _)
  have h02 : cornerTraceIdeal asymmetricParabolicPeirceZMod27 0 2 ≤ Ideal.span {(9 : ZMod 27)} := by
    rw [asymmetricParabolicPeirceZMod27,
      cornerTraceIdeal_weightedIdealPeirce_of_lt (3 : ZMod 27) ![0, 1, 3] (by simp),
      Ideal.span_singleton_le_span_singleton]
    exact ⟨0, by simp; rfl⟩
  have h12 : cornerTraceIdeal asymmetricParabolicPeirceZMod27 1 2 ≤ Ideal.span {(9 : ZMod 27)} := by
    rw [asymmetricParabolicPeirceZMod27,
      cornerTraceIdeal_weightedIdealPeirce_of_lt (3 : ZMod 27) ![0, 1, 3] (by simp),
      Ideal.span_singleton_le_span_singleton]
    exact ⟨1, by simp; rfl⟩
  refine ⟨?_, ?_⟩
  · rw [← partitionReducibilityIdeal_le_iff_splitsAlongPartitionMod hP,
      partitionReducibilityIdeal_le_iff_forall]
    exact forall_fin_three
      (forall_fin_three (fun h => False.elim (h rfl)) (fun h => False.elim (h rfl)) (fun _ => h02))
      (forall_fin_three (fun h => False.elim (h rfl)) (fun h => False.elim (h rfl)) (fun _ => h12))
      (forall_fin_three (fun _ => hsymm 2 0 ▸ h02) (fun _ => hsymm 2 1 ▸ h12)
        (fun h => False.elim (h rfl)))
  · intro htot
    have h01 := (cornerTraceIdeal_le_totalReducibilityIdeal asymmetricParabolicPeirceZMod27
      (by simp : (0 : Fin 3) ≠ 1)).trans htot
    rw [asymmetricParabolicPeirceZMod27,
      cornerTraceIdeal_weightedIdealPeirce_of_lt (3 : ZMod 27) ![0, 1, 3] (by simp)] at h01
    have hpow : (3 : ZMod 27) ^ (![0, 1, 3] 1 - ![0, 1, 3] 0) = 3 := by simp
    rw [hpow] at h01
    exact not_mem_span_of_mul_ne_zero (k := (3 : ZMod 27)) rfl
      (fun h => by cases h) (h01 (Ideal.subset_span rfl))

/-- Disconnected rank-`3` ideal array over `ZMod 9` with vanishing middle couplings
`L_{0, 1} = L_{1, 0} = L_{1, 2} = L_{2, 1} = ⊥`, `L_{0, 2} = ⊤`, and `L_{2, 0} = (3)`. -/
@[expose] def disconnectedIdealArrayZModNine (i j : Fin 3) : Ideal (ZMod 9) :=
  if i = j ∨ (i = 0 ∧ j = 2) then ⊤
  else if i = 2 ∧ j = 0 then Ideal.span {(3 : ZMod 9)}
  else ⊥

theorem disconnectedIdealArrayZModNine_diag (i : Fin 3) :
    disconnectedIdealArrayZModNine i i = ⊤ := by simp [disconnectedIdealArrayZModNine]

theorem disconnectedIdealArrayZModNine_mul_le :
    ∀ i j k : Fin 3,
      disconnectedIdealArrayZModNine i j * disconnectedIdealArrayZModNine j k ≤
        disconnectedIdealArrayZModNine i k :=
  forall_fin_three
    (forall_fin_three
      (forall_fin_three (by simp [disconnectedIdealArrayZModNine])
        (by simp [disconnectedIdealArrayZModNine]) (by simp [disconnectedIdealArrayZModNine]))
      (forall_fin_three (by simp [disconnectedIdealArrayZModNine])
        (by simp [disconnectedIdealArrayZModNine]) (by simp [disconnectedIdealArrayZModNine]))
      (forall_fin_three (by simp [disconnectedIdealArrayZModNine])
        (by simp [disconnectedIdealArrayZModNine]) (by simp [disconnectedIdealArrayZModNine])))
    (forall_fin_three
      (forall_fin_three (by simp [disconnectedIdealArrayZModNine])
        (by simp [disconnectedIdealArrayZModNine]) (by simp [disconnectedIdealArrayZModNine]))
      (forall_fin_three (by simp [disconnectedIdealArrayZModNine])
        (by simp [disconnectedIdealArrayZModNine]) (by simp [disconnectedIdealArrayZModNine]))
      (forall_fin_three (by simp [disconnectedIdealArrayZModNine])
        (by simp [disconnectedIdealArrayZModNine]) (by simp [disconnectedIdealArrayZModNine])))
    (forall_fin_three
      (forall_fin_three (by simp [disconnectedIdealArrayZModNine])
        (by simp [disconnectedIdealArrayZModNine]) (by simp [disconnectedIdealArrayZModNine]))
      (forall_fin_three (by simp [disconnectedIdealArrayZModNine])
        (by simp [disconnectedIdealArrayZModNine]) (by simp [disconnectedIdealArrayZModNine]))
      (forall_fin_three (by simp [disconnectedIdealArrayZModNine])
        (by simp [disconnectedIdealArrayZModNine]) (by simp [disconnectedIdealArrayZModNine])))

/-- Restricted Peirce tuple on the disconnected rank-`3` GMA over `ZMod 9`, demonstrating
sharpness of the corner generation hypothesis `A_{0, 2} ≤ span_A (A_{0, 1} · A_{1, 2})`. -/
@[expose] def disconnectedPeirceZModNine :
    PeirceSplitting (ZMod 9)
      (idealMatrixSubalgebra disconnectedIdealArrayZModNine
        disconnectedIdealArrayZModNine_diag disconnectedIdealArrayZModNine_mul_le) (Fin 3) :=
  idealMatrixPeirce disconnectedIdealArrayZModNine
    disconnectedIdealArrayZModNine_diag disconnectedIdealArrayZModNine_mul_le

theorem eisensteinCongruenceIdealThree_disconnectedPeirceZModNine_eq_bot :
    eisensteinCongruenceIdealThree disconnectedPeirceZModNine = ⊥ := by
  unfold eisensteinCongruenceIdealThree
  rw [disconnectedPeirceZModNine, cornerTraceIdeal_idealMatrixPeirce,
    cornerTraceIdeal_idealMatrixPeirce]
  simp [disconnectedIdealArrayZModNine]

theorem totalReducibilityIdeal_disconnectedPeirceZModNine_eq_span_three :
    totalReducibilityIdeal disconnectedPeirceZModNine = Ideal.span {(3 : ZMod 9)} := by
  rw [totalReducibilityIdeal_fin_three_eq_sup (P := disconnectedPeirceZModNine)
      (isScalarPeirceDecomposition_idealMatrixPeirce _ _ _)
      (peirceSumTrace_idealMatrixPeirce_comm _ _ _),
    eisensteinCongruenceIdealThree_disconnectedPeirceZModNine_eq_bot, bot_sup_eq,
    disconnectedPeirceZModNine, cornerTraceIdeal_idealMatrixPeirce]
  simp [disconnectedIdealArrayZModNine]

theorem totalReducibilityIdeal_disconnectedPeirceZModNine_ne_bot :
    totalReducibilityIdeal disconnectedPeirceZModNine ≠ ⊥ := by
  rw [totalReducibilityIdeal_disconnectedPeirceZModNine_eq_span_three]
  intro hbot
  have h3 : (3 : ZMod 9) ∈ (⊥ : Ideal (ZMod 9)) := hbot ▸ Ideal.subset_span rfl
  rw [Ideal.mem_bot] at h3
  cases h3

end ArtinianParabolicDepth

end PaperLib.GaloisDeformation.ParabolicReducibilityDepth
