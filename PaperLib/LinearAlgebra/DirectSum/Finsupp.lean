/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Naturality, Braiding, and Associativity of Direct-Sum and Finitely Supported Tensor Products

Let `R` be a commutative semiring. Building on `Mathlib.LinearAlgebra.DirectSum.TensorProduct` and
`Mathlib.LinearAlgebra.DirectSum.Finsupp`, this module establishes bifunctorial naturality,
finite-support coordinate expansion, braiding symmetry coherence, index-pushforward equivariance,
and monoidal pentagon associativity for tensor products of external direct sums and finitely
supported function spaces:

1. **Direct-sum tensor functoriality and finite-support expansion**:
   - `PaperLib.TensorProduct.directSum_tmul`, `PaperLib.TensorProduct.directSum_comp_map`,
     `PaperLib.TensorProduct.directSum_map_apply`: naturality of `TensorProduct.directSum` under
     componentwise `R`-linear maps `DirectSum.lmap f` and `DirectSum.lmap g`.
   - `PaperLib.TensorProduct.directSumLeft_comp_map`,
     `PaperLib.TensorProduct.directSumLeft_comp_rTensor`,
     `PaperLib.TensorProduct.directSumLeft_comp_lTensor`, and their pointwise counterparts:
     naturality of `TensorProduct.directSumLeft`.
   - `PaperLib.TensorProduct.directSumRight_comp_map`,
     `PaperLib.TensorProduct.directSumRight_comp_lTensor`, and their pointwise counterparts
     (complementing `TensorProduct.directSumRight_comp_rTensor`): naturality of
     `TensorProduct.directSumRight`.
   - `PaperLib.TensorProduct.directSumRight_symm_of`,
     `PaperLib.TensorProduct.sum_rTensor_lof_directSumLeft`,
     `PaperLib.TensorProduct.sum_lTensor_lof_directSumRight`: finite-support reconstruction of
     arbitrary tensors in `(⨁ i, M₁ i) ⊗[R] N` and `N ⊗[R] (⨁ j, M₂ j)` from their direct-sum
     components.
2. **Direct-sum tensor braiding coherence**:
   - `PaperLib.TensorProduct.directSumRight_comp_comm`,
     `PaperLib.TensorProduct.directSumRight_comm_apply`: intertwining of
     `TensorProduct.directSumLeft` and `TensorProduct.directSumRight` along `TensorProduct.comm`.
   - `PaperLib.TensorProduct.directSum_comm_apply`: coordinatewise braiding coherence of
     `TensorProduct.directSum` under `TensorProduct.comm`.
3. **Finitely supported tensor naturality, right-scalar expansion, and index pushforwards**:
   - `PaperLib.TensorProduct.finsuppLeft_comp_map`, `PaperLib.TensorProduct.finsuppRight_comp_map`,
     `PaperLib.TensorProduct.finsuppRight_comp_comm` (and pointwise versions): functoriality and
     braiding coherence of `TensorProduct.finsuppLeft` and `TensorProduct.finsuppRight`.
   - `PaperLib.TensorProduct.finsuppScalarRight_comp_rTensor`,
     `PaperLib.TensorProduct.finsuppScalarRight_rTensor`,
     `PaperLib.TensorProduct.finsuppScalarRight_rTensor_apply`,
     `PaperLib.TensorProduct.finsuppScalarRight_comp_comm`,
     `PaperLib.TensorProduct.finsuppScalarRight_comm_apply`,
     `PaperLib.TensorProduct.sum_tmul_single_finsuppScalarRight`: right-scalar functoriality,
     symmetry with `TensorProduct.finsuppScalarLeft`, and finite-support basis expansion.
   - `PaperLib.TensorProduct.finsuppScalarLeft_comp_rTensor_lmapDomain`,
     `PaperLib.TensorProduct.finsuppScalarRight_comp_lTensor_lmapDomain` (and pointwise versions):
     equivariance of scalar tensor equivalences under index pushforwards `Finsupp.lmapDomain`.
4. **Binary finitely supported tensor bifunctoriality and monoidal associativity**:
   - `PaperLib.finsuppTensorFinsupp_comp_map`, `PaperLib.finsuppTensorFinsupp_map_apply`,
     `PaperLib.finsuppTensorFinsupp_comp_map_lmapDomain`,
     `PaperLib.finsuppTensorFinsupp_map_lmapDomain_apply`,
     `PaperLib.finsuppTensorFinsupp_mapDomain_tmul`: module bifunctoriality and index-pushforward
     naturality of `finsuppTensorFinsupp`.
   - `PaperLib.finsuppTensorFinsupp_assoc_apply`, `PaperLib.finsuppTensorFinsupp_assoc_trans`,
     `PaperLib.finsuppTensorFinsupp_assoc_comp`: pentagon-type monoidal associativity coherence of
     `finsuppTensorFinsupp` with `TensorProduct.assoc` and `Equiv.prodAssoc`.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.TensorProduct.directSum_tmul`, `PaperLib.TensorProduct.directSum_comp_map`,
  `PaperLib.TensorProduct.directSum_map_apply`.
* `PaperLib.TensorProduct.directSumLeft_comp_map`,
  `PaperLib.TensorProduct.directSumLeft_map_apply`,
  `PaperLib.TensorProduct.directSumLeft_comp_rTensor`,
  `PaperLib.TensorProduct.directSumLeft_rTensor_apply`,
  `PaperLib.TensorProduct.directSumLeft_comp_lTensor`,
  `PaperLib.TensorProduct.directSumLeft_lTensor_apply`.
* `PaperLib.TensorProduct.directSumRight_comp_map`,
  `PaperLib.TensorProduct.directSumRight_map_apply`,
  `PaperLib.TensorProduct.directSumRight_comp_lTensor`,
  `PaperLib.TensorProduct.directSumRight_lTensor_apply`,
  `PaperLib.TensorProduct.directSumRight_rTensor_apply`,
  `PaperLib.TensorProduct.directSumRight_symm_of`.
* `PaperLib.TensorProduct.sum_rTensor_lof_directSumLeft`,
  `PaperLib.TensorProduct.sum_lTensor_lof_directSumRight`.
* `PaperLib.TensorProduct.directSumRight_comp_comm`,
  `PaperLib.TensorProduct.directSumRight_comm_apply`,
  `PaperLib.TensorProduct.directSum_comm_apply`.
* `PaperLib.TensorProduct.finsuppLeft_comp_map`, `PaperLib.TensorProduct.finsuppLeft_map_apply`,
  `PaperLib.TensorProduct.finsuppRight_comp_map`, `PaperLib.TensorProduct.finsuppRight_map_apply`,
  `PaperLib.TensorProduct.finsuppRight_comp_comm`,
  `PaperLib.TensorProduct.finsuppRight_comm_apply`.
* `PaperLib.TensorProduct.finsuppScalarRight_comp_rTensor`,
  `PaperLib.TensorProduct.finsuppScalarRight_rTensor`,
  `PaperLib.TensorProduct.finsuppScalarRight_rTensor_apply`,
  `PaperLib.TensorProduct.finsuppScalarRight_comp_comm`,
  `PaperLib.TensorProduct.finsuppScalarRight_comm_apply`,
  `PaperLib.TensorProduct.sum_tmul_single_finsuppScalarRight`.
* `PaperLib.TensorProduct.finsuppScalarLeft_comp_rTensor_lmapDomain`,
  `PaperLib.TensorProduct.finsuppScalarLeft_rTensor_lmapDomain_apply`,
  `PaperLib.TensorProduct.finsuppScalarRight_comp_lTensor_lmapDomain`,
  `PaperLib.TensorProduct.finsuppScalarRight_lTensor_lmapDomain_apply`.
* `PaperLib.finsuppTensorFinsupp_comp_map`, `PaperLib.finsuppTensorFinsupp_map_apply`,
  `PaperLib.finsuppTensorFinsupp_comp_map_lmapDomain`,
  `PaperLib.finsuppTensorFinsupp_map_lmapDomain_apply`,
  `PaperLib.finsuppTensorFinsupp_mapDomain_tmul`.
* `PaperLib.finsuppTensorFinsupp_assoc_apply`, `PaperLib.finsuppTensorFinsupp_assoc_trans`,
  `PaperLib.finsuppTensorFinsupp_assoc_comp`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II,
  §3 (Nos. 1–7), ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. XVI, §§1–2,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

direct sum, tensor product, finsupp, naturality, braiding, pentagon associativity
-/

public section

open scoped DirectSum
open TensorProduct

namespace PaperLib

namespace TensorProduct

attribute [local ext] _root_.TensorProduct.ext

section DirectSumNaturality

variable {R : Type*} [CommSemiring R]
  {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
  {M₁ M₁' : ι₁ → Type*} {M₂ M₂' : ι₂ → Type*} {N N' : Type*}
  [∀ i, AddCommMonoid (M₁ i)] [∀ i, Module R (M₁ i)]
  [∀ i, AddCommMonoid (M₁' i)] [∀ i, Module R (M₁' i)]
  [∀ j, AddCommMonoid (M₂ j)] [∀ j, Module R (M₂ j)]
  [∀ j, AddCommMonoid (M₂' j)] [∀ j, Module R (M₂' j)]
  [AddCommMonoid N] [Module R N]
  [AddCommMonoid N'] [Module R N']

/-- Bifunctorial naturality of `TensorProduct.directSum` under componentwise `R`-linear maps
`DirectSum.lmap f` and `DirectSum.lmap g`, as an equality of `R`-linear maps. -/
theorem directSum_comp_map (f : ∀ i, M₁ i →ₗ[R] M₁' i) (g : ∀ j, M₂ j →ₗ[R] M₂' j) :
    (TensorProduct.directSum R R M₁' M₂').toLinearMap ∘ₗ
        TensorProduct.map (DirectSum.lmap f) (DirectSum.lmap g) =
      DirectSum.lmap (fun p : ι₁ × ι₂ ↦ TensorProduct.map (f p.1) (g p.2)) ∘ₗ
        (TensorProduct.directSum R R M₁ M₂).toLinearMap := by
  ext; simp

/-- Pointwise bifunctorial naturality of `TensorProduct.directSum` under `DirectSum.lmap f` and
`DirectSum.lmap g`. -/
theorem directSum_map_apply (f : ∀ i, M₁ i →ₗ[R] M₁' i) (g : ∀ j, M₂ j →ₗ[R] M₂' j)
    (t : (⨁ i, M₁ i) ⊗[R] (⨁ j, M₂ j)) :
    TensorProduct.directSum R R M₁' M₂'
        (TensorProduct.map (DirectSum.lmap f) (DirectSum.lmap g) t) =
      DirectSum.lmap (fun p : ι₁ × ι₂ ↦ TensorProduct.map (f p.1) (g p.2))
        (TensorProduct.directSum R R M₁ M₂ t) :=
  congr($(directSum_comp_map f g) t)

/-- Bifunctorial naturality of `TensorProduct.directSumLeft` under `DirectSum.lmap f` on the left
and `h` on the right, as an equality of `R`-linear maps. -/
theorem directSumLeft_comp_map (f : ∀ i, M₁ i →ₗ[R] M₁' i) (h : N →ₗ[R] N') :
    (TensorProduct.directSumLeft R R M₁' N').toLinearMap ∘ₗ
        TensorProduct.map (DirectSum.lmap f) h =
      DirectSum.lmap (fun i ↦ TensorProduct.map (f i) h) ∘ₗ
        (TensorProduct.directSumLeft R R M₁ N).toLinearMap := by
  ext; simp

/-- Pointwise bifunctorial naturality of `TensorProduct.directSumLeft` under `DirectSum.lmap f` and
`h`. -/
theorem directSumLeft_map_apply (f : ∀ i, M₁ i →ₗ[R] M₁' i) (h : N →ₗ[R] N')
    (t : (⨁ i, M₁ i) ⊗[R] N) :
    TensorProduct.directSumLeft R R M₁' N' (TensorProduct.map (DirectSum.lmap f) h t) =
      DirectSum.lmap (fun i ↦ TensorProduct.map (f i) h)
        (TensorProduct.directSumLeft R R M₁ N t) :=
  congr($(directSumLeft_comp_map f h) t)

/-- Left-factor naturality of `TensorProduct.directSumLeft` along `(DirectSum.lmap f).rTensor N`. -/
theorem directSumLeft_comp_rTensor (f : ∀ i, M₁ i →ₗ[R] M₁' i) :
    (TensorProduct.directSumLeft R R M₁' N).toLinearMap ∘ₗ (DirectSum.lmap f).rTensor N =
      DirectSum.lmap (fun i ↦ (f i).rTensor N) ∘ₗ
        (TensorProduct.directSumLeft R R M₁ N).toLinearMap :=
  directSumLeft_comp_map f LinearMap.id

/-- Pointwise left-factor naturality of `TensorProduct.directSumLeft` along
`(DirectSum.lmap f).rTensor N`. -/
theorem directSumLeft_rTensor_apply (f : ∀ i, M₁ i →ₗ[R] M₁' i) (t : (⨁ i, M₁ i) ⊗[R] N) :
    TensorProduct.directSumLeft R R M₁' N ((DirectSum.lmap f).rTensor N t) =
      DirectSum.lmap (fun i ↦ (f i).rTensor N) (TensorProduct.directSumLeft R R M₁ N t) :=
  congr($(directSumLeft_comp_rTensor (N := N) f) t)

/-- Right-factor naturality of `TensorProduct.directSumLeft` along `h.lTensor (⨁ i, M₁ i)`. -/
theorem directSumLeft_comp_lTensor (h : N →ₗ[R] N') :
    (TensorProduct.directSumLeft R R M₁ N').toLinearMap ∘ₗ h.lTensor (⨁ i, M₁ i) =
      DirectSum.lmap (fun i ↦ h.lTensor (M₁ i)) ∘ₗ
        (TensorProduct.directSumLeft R R M₁ N).toLinearMap := by
  ext; simp

/-- Pointwise right-factor naturality of `TensorProduct.directSumLeft` along
`h.lTensor (⨁ i, M₁ i)`. -/
theorem directSumLeft_lTensor_apply (h : N →ₗ[R] N') (t : (⨁ i, M₁ i) ⊗[R] N) :
    TensorProduct.directSumLeft R R M₁ N' (h.lTensor (⨁ i, M₁ i) t) =
      DirectSum.lmap (fun i ↦ h.lTensor (M₁ i)) (TensorProduct.directSumLeft R R M₁ N t) :=
  congr($(directSumLeft_comp_lTensor (M₁ := M₁) h) t)

/-- Bifunctorial naturality of `TensorProduct.directSumRight` under `h` on the left and
`DirectSum.lmap g` on the right, as an equality of `R`-linear maps. -/
theorem directSumRight_comp_map (h : N →ₗ[R] N') (g : ∀ j, M₂ j →ₗ[R] M₂' j) :
    (TensorProduct.directSumRight R R N' M₂').toLinearMap ∘ₗ
        TensorProduct.map h (DirectSum.lmap g) =
      DirectSum.lmap (fun j ↦ TensorProduct.map h (g j)) ∘ₗ
        (TensorProduct.directSumRight R R N M₂).toLinearMap := by
  ext; simp

/-- Pointwise bifunctorial naturality of `TensorProduct.directSumRight` under `h` and
`DirectSum.lmap g`. -/
theorem directSumRight_map_apply (h : N →ₗ[R] N') (g : ∀ j, M₂ j →ₗ[R] M₂' j)
    (u : N ⊗[R] (⨁ j, M₂ j)) :
    TensorProduct.directSumRight R R N' M₂' (TensorProduct.map h (DirectSum.lmap g) u) =
      DirectSum.lmap (fun j ↦ TensorProduct.map h (g j))
        (TensorProduct.directSumRight R R N M₂ u) :=
  congr($(directSumRight_comp_map h g) u)

/-- Right-factor naturality of `TensorProduct.directSumRight` along `(DirectSum.lmap g).lTensor N`,
complementing `TensorProduct.directSumRight_comp_rTensor`. -/
theorem directSumRight_comp_lTensor (g : ∀ j, M₂ j →ₗ[R] M₂' j) :
    (TensorProduct.directSumRight R R N M₂').toLinearMap ∘ₗ (DirectSum.lmap g).lTensor N =
      DirectSum.lmap (fun j ↦ (g j).lTensor N) ∘ₗ
        (TensorProduct.directSumRight R R N M₂).toLinearMap :=
  directSumRight_comp_map LinearMap.id g

/-- Pointwise right-factor naturality of `TensorProduct.directSumRight` along
`(DirectSum.lmap g).lTensor N`. -/
theorem directSumRight_lTensor_apply (g : ∀ j, M₂ j →ₗ[R] M₂' j) (u : N ⊗[R] (⨁ j, M₂ j)) :
    TensorProduct.directSumRight R R N M₂' ((DirectSum.lmap g).lTensor N u) =
      DirectSum.lmap (fun j ↦ (g j).lTensor N) (TensorProduct.directSumRight R R N M₂ u) :=
  congr($(directSumRight_comp_lTensor (N := N) g) u)

/-- Pointwise left-factor naturality of `TensorProduct.directSumRight` along
`h.rTensor (⨁ j, M₂ j)`. -/
theorem directSumRight_rTensor_apply (h : N →ₗ[R] N') (u : N ⊗[R] (⨁ j, M₂ j)) :
    TensorProduct.directSumRight R R N' M₂ (h.rTensor (⨁ j, M₂ j) u) =
      DirectSum.lmap (fun j ↦ h.rTensor (M₂ j)) (TensorProduct.directSumRight R R N M₂ u) :=
  congr($(TensorProduct.directSumRight_comp_rTensor R (M₁ := M₂) h) u)

end DirectSumNaturality

section DirectSumSupportAndComm

variable {R : Type*} [CommSemiring R] {S : Type*} [Semiring S] [Algebra R S]
  {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
  {M₁ : ι₁ → Type*} {M₂ : ι₂ → Type*} {N : Type*}
  [∀ i, AddCommMonoid (M₁ i)] [∀ i, Module R (M₁ i)]
  [∀ j, AddCommMonoid (M₂ j)] [∀ j, Module R (M₂ j)]
  [AddCommMonoid N] [Module R N]

/-- Coordinate evaluation of `TensorProduct.directSum` on pure tensors `m₁ ⊗ₜ[R] m₂`. -/
@[scoped simp, scoped grind =]
theorem directSum_tmul [∀ i, Module S (M₁ i)] [∀ i, IsScalarTower R S (M₁ i)]
    (m₁ : ⨁ i, M₁ i) (m₂ : ⨁ j, M₂ j) (p : ι₁ × ι₂) :
    TensorProduct.directSum R S M₁ M₂ (m₁ ⊗ₜ[R] m₂) p = m₁ p.1 ⊗ₜ[R] m₂ p.2 := by
  induction m₁ using DirectSum.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [add_tmul, hx₁, hx₂]
  | of i' m₁' =>
    induction m₂ using DirectSum.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp [tmul_add, hy₁, hy₂]
    | of j' m₂' =>
      rcases p with ⟨i, j⟩
      rw [← DirectSum.lof_eq_of S, ← DirectSum.lof_eq_of R, TensorProduct.directSum_lof_tmul_lof]
      simp only [DirectSum.lof_eq_of]
      by_cases hi : i' = i
      · subst hi
        by_cases hj : j' = j
        · subst hj; simp
        · have hne : (i', j) ≠ (i', j') := fun h ↦ hj (congrArg Prod.snd h).symm
          rw [DirectSum.of_eq_of_ne _ _ _ hne, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj), tmul_zero]
      · have hne : (i, j) ≠ (i', j') := fun h ↦ hi (congrArg Prod.fst h).symm
        rw [DirectSum.of_eq_of_ne _ _ _ hne, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi), zero_tmul]

/-- Inverse of `TensorProduct.directSumRight` on a summand inclusion `DirectSum.of`, complementing
`TensorProduct.directSumLeft_symm_of`. -/
theorem directSumRight_symm_of [Module S N] [IsScalarTower R S N] {j : ι₂} (x : N ⊗[R] M₂ j) :
    (TensorProduct.directSumRight R S N M₂).symm ((DirectSum.of (fun j ↦ N ⊗[R] M₂ j) j) x) =
      (DirectSum.lof R ι₂ M₂ j).lTensor N x := by
  induction x using TensorProduct.inductionOn with
  | tmul n m =>
    rw [← DirectSum.lof_eq_of S, TensorProduct.directSumRight_symm_lof_tmul,
      LinearMap.lTensor_tmul]
  | add x y hx hy => simp [hx, hy]

/-- Every tensor `t : (⨁ i, M₁ i) ⊗[R] N` is reconstructed from its coordinate components
`TensorProduct.directSumLeft R S M₁ N t i` summed over its finite support. -/
theorem sum_rTensor_lof_directSumLeft [∀ i, Module S (M₁ i)] [∀ i, IsScalarTower R S (M₁ i)]
    [∀ (i : ι₁) (x : M₁ i ⊗[R] N), Decidable (x ≠ 0)] (t : (⨁ i, M₁ i) ⊗[R] N) :
    ∑ i ∈ (TensorProduct.directSumLeft R S M₁ N t).support,
      (DirectSum.lof R ι₁ M₁ i).rTensor N (TensorProduct.directSumLeft R S M₁ N t i) = t := by
  have hsymm := congrArg (TensorProduct.directSumLeft R S M₁ N).symm
    (DirectSum.sum_support_of (TensorProduct.directSumLeft R S M₁ N t))
  simpa only [map_sum, TensorProduct.directSumLeft_symm_of, LinearEquiv.symm_apply_apply]
    using hsymm

/-- Every tensor `u : N ⊗[R] (⨁ j, M₂ j)` is reconstructed from its coordinate components
`TensorProduct.directSumRight R S N M₂ u j` summed over its finite support. -/
theorem sum_lTensor_lof_directSumRight [Module S N] [IsScalarTower R S N]
    [∀ (j : ι₂) (x : N ⊗[R] M₂ j), Decidable (x ≠ 0)] (u : N ⊗[R] (⨁ j, M₂ j)) :
    ∑ j ∈ (TensorProduct.directSumRight R S N M₂ u).support,
      (DirectSum.lof R ι₂ M₂ j).lTensor N (TensorProduct.directSumRight R S N M₂ u j) = u := by
  have hsymm := congrArg (TensorProduct.directSumRight R S N M₂).symm
    (DirectSum.sum_support_of (TensorProduct.directSumRight R S N M₂ u))
  simpa only [map_sum, directSumRight_symm_of, LinearEquiv.symm_apply_apply] using hsymm

/-- Braiding symmetry coherence relating `TensorProduct.directSumLeft` and
`TensorProduct.directSumRight` across `TensorProduct.comm`, as an equality of `R`-linear maps. -/
theorem directSumRight_comp_comm :
    (TensorProduct.directSumRight R R N M₁).toLinearMap ∘ₗ
        (TensorProduct.comm R (⨁ i, M₁ i) N).toLinearMap =
      DirectSum.lmap (fun i ↦ (TensorProduct.comm R (M₁ i) N).toLinearMap) ∘ₗ
        (TensorProduct.directSumLeft R R M₁ N).toLinearMap := by
  ext; simp

/-- Pointwise braiding symmetry coherence relating `TensorProduct.directSumLeft` and
`TensorProduct.directSumRight` across `TensorProduct.comm`. -/
theorem directSumRight_comm_apply (t : (⨁ i, M₁ i) ⊗[R] N) :
    TensorProduct.directSumRight R R N M₁ (TensorProduct.comm R (⨁ i, M₁ i) N t) =
      DirectSum.lmap (fun i ↦ (TensorProduct.comm R (M₁ i) N).toLinearMap)
        (TensorProduct.directSumLeft R R M₁ N t) :=
  congr($(directSumRight_comp_comm (M₁ := M₁) (N := N)) t)

/-- Binary braiding symmetry coherence of `TensorProduct.directSum` with `TensorProduct.comm` at
every coordinate `(j, i) : ι₂ × ι₁`. -/
theorem directSum_comm_apply (t : (⨁ i, M₁ i) ⊗[R] (⨁ j, M₂ j)) (j : ι₂) (i : ι₁) :
    TensorProduct.directSum R R M₂ M₁ (TensorProduct.comm R (⨁ i, M₁ i) (⨁ j, M₂ j) t) (j, i) =
      TensorProduct.comm R (M₁ i) (M₂ j) (TensorProduct.directSum R R M₁ M₂ t (i, j)) := by
  induction t using TensorProduct.inductionOn with
  | tmul m₁ m₂ => simp
  | add x y hx hy => simp [hx, hy]

end DirectSumSupportAndComm

section FinsuppNaturality

variable {R : Type*} [CommSemiring R] {S : Type*} [Semiring S] [Algebra R S]
  {α β : Type*} [DecidableEq α]
  {M M' N N' : Type*}
  [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M']
  [AddCommMonoid N] [Module R N]
  [AddCommMonoid N'] [Module R N']

/-- Bifunctorial naturality of `TensorProduct.finsuppLeft` under `Finsupp.mapRange.linearMap f` and
`g`, as an equality of `R`-linear maps. -/
theorem finsuppLeft_comp_map (f : M →ₗ[R] M') (g : N →ₗ[R] N') :
    (TensorProduct.finsuppLeft R R M' N' α).toLinearMap ∘ₗ
        TensorProduct.map (Finsupp.mapRange.linearMap f) g =
      Finsupp.mapRange.linearMap (TensorProduct.map f g) ∘ₗ
        (TensorProduct.finsuppLeft R R M N α).toLinearMap := by
  apply TensorProduct.ext'
  intro p n
  ext a
  simp

/-- Pointwise bifunctorial naturality of `TensorProduct.finsuppLeft` under
`Finsupp.mapRange.linearMap f` and `g`. -/
theorem finsuppLeft_map_apply (f : M →ₗ[R] M') (g : N →ₗ[R] N') (t : (α →₀ M) ⊗[R] N) :
    TensorProduct.finsuppLeft R R M' N' α
        (TensorProduct.map (Finsupp.mapRange.linearMap f) g t) =
      Finsupp.mapRange.linearMap (TensorProduct.map f g)
        (TensorProduct.finsuppLeft R R M N α t) :=
  congr($(finsuppLeft_comp_map (α := α) f g) t)

/-- Bifunctorial naturality of `TensorProduct.finsuppRight` under `f` and
`Finsupp.mapRange.linearMap g`, as an equality of `R`-linear maps. -/
theorem finsuppRight_comp_map (f : M →ₗ[R] M') (g : N →ₗ[R] N') :
    (TensorProduct.finsuppRight R R M' N' α).toLinearMap ∘ₗ
        TensorProduct.map f (Finsupp.mapRange.linearMap g) =
      Finsupp.mapRange.linearMap (TensorProduct.map f g) ∘ₗ
        (TensorProduct.finsuppRight R R M N α).toLinearMap := by
  apply TensorProduct.ext'
  intro m q
  ext a
  simp

/-- Pointwise bifunctorial naturality of `TensorProduct.finsuppRight` under `f` and
`Finsupp.mapRange.linearMap g`. -/
theorem finsuppRight_map_apply (f : M →ₗ[R] M') (g : N →ₗ[R] N') (u : M ⊗[R] (α →₀ N)) :
    TensorProduct.finsuppRight R R M' N' α
        (TensorProduct.map f (Finsupp.mapRange.linearMap g) u) =
      Finsupp.mapRange.linearMap (TensorProduct.map f g)
        (TensorProduct.finsuppRight R R M N α u) :=
  congr($(finsuppRight_comp_map (α := α) f g) u)

/-- Braiding symmetry coherence relating `TensorProduct.finsuppLeft` and
`TensorProduct.finsuppRight` across `TensorProduct.comm`, as an equality of `R`-linear maps. -/
theorem finsuppRight_comp_comm :
    (TensorProduct.finsuppRight R R N M α).toLinearMap ∘ₗ
        (TensorProduct.comm R (α →₀ M) N).toLinearMap =
      Finsupp.mapRange.linearMap (TensorProduct.comm R M N).toLinearMap ∘ₗ
        (TensorProduct.finsuppLeft R R M N α).toLinearMap := by
  apply TensorProduct.ext'
  intro p n
  ext a
  simp

/-- Pointwise braiding symmetry coherence relating `TensorProduct.finsuppLeft` and
`TensorProduct.finsuppRight` across `TensorProduct.comm`. -/
theorem finsuppRight_comm_apply (t : (α →₀ M) ⊗[R] N) :
    TensorProduct.finsuppRight R R N M α (TensorProduct.comm R (α →₀ M) N t) =
      Finsupp.mapRange.linearMap (TensorProduct.comm R M N).toLinearMap
        (TensorProduct.finsuppLeft R R M N α t) :=
  congr($(finsuppRight_comp_comm (α := α) (M := M) (N := N)) t)

/-- Coordinatewise naturality of `TensorProduct.finsuppScalarRight` in `M`, complementing
`TensorProduct.finsuppScalarLeft_lTensor_apply`. -/
@[scoped simp, scoped grind =]
theorem finsuppScalarRight_rTensor_apply (f : M →ₗ[R] M') (u : M ⊗[R] (α →₀ R)) (a : α) :
    TensorProduct.finsuppScalarRight R R M' α (f.rTensor (α →₀ R) u) a =
      f (TensorProduct.finsuppScalarRight R R M α u a) := by
  induction u <;> simp_all

/-- Pointwise naturality of `TensorProduct.finsuppScalarRight` along `f.rTensor (α →₀ R)`. -/
theorem finsuppScalarRight_rTensor (f : M →ₗ[R] M') (u : M ⊗[R] (α →₀ R)) :
    TensorProduct.finsuppScalarRight R R M' α (f.rTensor (α →₀ R) u) =
      Finsupp.mapRange.linearMap f (TensorProduct.finsuppScalarRight R R M α u) := by
  ext a
  simp

/-- Naturality of `TensorProduct.finsuppScalarRight` along `f.rTensor (α →₀ R)` as an equality of
`R`-linear maps. -/
theorem finsuppScalarRight_comp_rTensor (f : M →ₗ[R] M') :
    (TensorProduct.finsuppScalarRight R R M' α).toLinearMap ∘ₗ f.rTensor (α →₀ R) =
      Finsupp.mapRange.linearMap f ∘ₗ (TensorProduct.finsuppScalarRight R R M α).toLinearMap := by
  ext m a
  simp

/-- Braiding symmetry identifying `TensorProduct.finsuppScalarRight` composed with
`TensorProduct.comm` with `TensorProduct.finsuppScalarLeft`. -/
theorem finsuppScalarRight_comp_comm :
    (TensorProduct.finsuppScalarRight R R M α).toLinearMap ∘ₗ
        (TensorProduct.comm R (α →₀ R) M).toLinearMap =
      (TensorProduct.finsuppScalarLeft R M α).toLinearMap := by
  apply TensorProduct.ext'
  intro r m
  ext a
  simp

/-- Pointwise braiding symmetry identifying `TensorProduct.finsuppScalarRight` on
`TensorProduct.comm R (α →₀ R) M t` with `TensorProduct.finsuppScalarLeft`. -/
@[scoped simp, scoped grind =]
theorem finsuppScalarRight_comm_apply (t : (α →₀ R) ⊗[R] M) :
    TensorProduct.finsuppScalarRight R R M α (TensorProduct.comm R (α →₀ R) M t) =
      TensorProduct.finsuppScalarLeft R M α t :=
  congr($(finsuppScalarRight_comp_comm (α := α) (M := M)) t)

/-- Finite-support basis reconstruction of an element `u : M ⊗[R] (α →₀ R)` from its
`TensorProduct.finsuppScalarRight` coefficients against standard basis vectors
`Finsupp.single a 1`, complementing `TensorProduct.sum_single_tmul_finsuppScalarLeft`. -/
theorem sum_tmul_single_finsuppScalarRight [Module S M] [IsScalarTower R S M]
    (u : M ⊗[R] (α →₀ R)) :
    ∑ a ∈ (TensorProduct.finsuppScalarRight R S M α u).support,
      TensorProduct.finsuppScalarRight R S M α u a ⊗ₜ[R] Finsupp.single a (1 : R) = u := by
  simpa [Finsupp.sum, TensorProduct.finsuppScalarRight_symm_apply_single] using
    congr((TensorProduct.finsuppScalarRight R S M α).symm
      $(Finsupp.sum_single (TensorProduct.finsuppScalarRight R S M α u)))

/-- Index-pushforward naturality of `TensorProduct.finsuppScalarLeft` under
`Finsupp.lmapDomain R R h`, as an equality of `R`-linear maps. -/
theorem finsuppScalarLeft_comp_rTensor_lmapDomain [DecidableEq β] (h : α → β) :
    (TensorProduct.finsuppScalarLeft R N β).toLinearMap ∘ₗ
        (Finsupp.lmapDomain R R h).rTensor N =
      Finsupp.lmapDomain N R h ∘ₗ (TensorProduct.finsuppScalarLeft R N α).toLinearMap := by
  apply TensorProduct.ext'
  intro r n
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r₁ r₂ hr₁ hr₂ =>
    simp only [LinearMap.coe_comp, Function.comp_apply, add_tmul, map_add] at hr₁ hr₂ ⊢
    rw [hr₁, hr₂]
  | single a c =>
    simp [TensorProduct.finsuppScalarLeft_apply_tmul, Finsupp.mapDomain_single]

/-- Pointwise index-pushforward naturality of `TensorProduct.finsuppScalarLeft` under
`Finsupp.lmapDomain R R h`. -/
theorem finsuppScalarLeft_rTensor_lmapDomain_apply [DecidableEq β] (h : α → β)
    (t : (α →₀ R) ⊗[R] N) :
    TensorProduct.finsuppScalarLeft R N β ((Finsupp.lmapDomain R R h).rTensor N t) =
      Finsupp.lmapDomain N R h (TensorProduct.finsuppScalarLeft R N α t) :=
  congr($(finsuppScalarLeft_comp_rTensor_lmapDomain (N := N) h) t)

/-- Index-pushforward naturality of `TensorProduct.finsuppScalarRight` under
`Finsupp.lmapDomain R R h`, as an equality of `R`-linear maps. -/
theorem finsuppScalarRight_comp_lTensor_lmapDomain [DecidableEq β] (h : α → β) :
    (TensorProduct.finsuppScalarRight R R M β).toLinearMap ∘ₗ
        (Finsupp.lmapDomain R R h).lTensor M =
      Finsupp.lmapDomain M R h ∘ₗ (TensorProduct.finsuppScalarRight R R M α).toLinearMap := by
  apply TensorProduct.ext'
  intro m r
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r₁ r₂ hr₁ hr₂ =>
    simp only [LinearMap.coe_comp, Function.comp_apply, tmul_add, map_add] at hr₁ hr₂ ⊢
    rw [hr₁, hr₂]
  | single a c =>
    simp [TensorProduct.finsuppScalarRight_apply_tmul, Finsupp.mapDomain_single]

/-- Pointwise index-pushforward naturality of `TensorProduct.finsuppScalarRight` under
`Finsupp.lmapDomain R R h`. -/
theorem finsuppScalarRight_lTensor_lmapDomain_apply [DecidableEq β] (h : α → β)
    (u : M ⊗[R] (α →₀ R)) :
    TensorProduct.finsuppScalarRight R R M β ((Finsupp.lmapDomain R R h).lTensor M u) =
      Finsupp.lmapDomain M R h (TensorProduct.finsuppScalarRight R R M α u) :=
  congr($(finsuppScalarRight_comp_lTensor_lmapDomain (M := M) h) u)

end FinsuppNaturality

end TensorProduct

section FinsuppTensorFinsupp

attribute [local ext] TensorProduct.ext

variable {R : Type*} [CommSemiring R]
  {α α' β β' γ : Type*}
  {M M' N N' P : Type*}
  [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M']
  [AddCommMonoid N] [Module R N]
  [AddCommMonoid N'] [Module R N']
  [AddCommMonoid P] [Module R P]

/-- Module bifunctoriality of `finsuppTensorFinsupp` under `Finsupp.mapRange.linearMap f` and
`Finsupp.mapRange.linearMap g`, as an equality of `R`-linear maps. -/
theorem finsuppTensorFinsupp_comp_map (f : M →ₗ[R] M') (g : N →ₗ[R] N') :
    (finsuppTensorFinsupp R R M' N' α β).toLinearMap ∘ₗ
        TensorProduct.map (Finsupp.mapRange.linearMap f) (Finsupp.mapRange.linearMap g) =
      Finsupp.mapRange.linearMap (TensorProduct.map f g) ∘ₗ
        (finsuppTensorFinsupp R R M N α β).toLinearMap := by
  apply TensorProduct.ext'
  intro p q
  ext ⟨a, b⟩
  simp

/-- Pointwise module bifunctoriality of `finsuppTensorFinsupp` under `Finsupp.mapRange.linearMap f`
and `Finsupp.mapRange.linearMap g`. -/
theorem finsuppTensorFinsupp_map_apply (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    (t : (α →₀ M) ⊗[R] (β →₀ N)) :
    finsuppTensorFinsupp R R M' N' α β
        (TensorProduct.map (Finsupp.mapRange.linearMap f) (Finsupp.mapRange.linearMap g) t) =
      Finsupp.mapRange.linearMap (TensorProduct.map f g)
        (finsuppTensorFinsupp R R M N α β t) :=
  congr($(finsuppTensorFinsupp_comp_map (α := α) (β := β) f g) t)

/-- Index-pushforward naturality of `finsuppTensorFinsupp` under `Finsupp.lmapDomain M R h₁` and
`Finsupp.lmapDomain N R h₂`, as an equality of `R`-linear maps. -/
theorem finsuppTensorFinsupp_comp_map_lmapDomain (h₁ : α → α') (h₂ : β → β') :
    (finsuppTensorFinsupp R R M N α' β').toLinearMap ∘ₗ
        TensorProduct.map (Finsupp.lmapDomain M R h₁) (Finsupp.lmapDomain N R h₂) =
      Finsupp.lmapDomain (M ⊗[R] N) R (Prod.map h₁ h₂) ∘ₗ
        (finsuppTensorFinsupp R R M N α β).toLinearMap := by
  ext a m b n
  simp [Finsupp.mapDomain_single]

/-- Pointwise index-pushforward naturality of `finsuppTensorFinsupp` on an arbitrary tensor
`t : (α →₀ M) ⊗[R] (β →₀ N)`. -/
theorem finsuppTensorFinsupp_map_lmapDomain_apply (h₁ : α → α') (h₂ : β → β')
    (t : (α →₀ M) ⊗[R] (β →₀ N)) :
    finsuppTensorFinsupp R R M N α' β'
        (TensorProduct.map (Finsupp.lmapDomain M R h₁) (Finsupp.lmapDomain N R h₂) t) =
      Finsupp.mapDomain (Prod.map h₁ h₂) (finsuppTensorFinsupp R R M N α β t) :=
  congr($(finsuppTensorFinsupp_comp_map_lmapDomain (M := M) (N := N) h₁ h₂) t)

/-- Index-pushforward naturality of `finsuppTensorFinsupp` on pure tensors
`Finsupp.mapDomain h₁ p ⊗ₜ[R] Finsupp.mapDomain h₂ q` for arbitrary `R`-modules `M` and `N`. -/
theorem finsuppTensorFinsupp_mapDomain_tmul (h₁ : α → α') (h₂ : β → β')
    (p : α →₀ M) (q : β →₀ N) :
    finsuppTensorFinsupp R R M N α' β' (Finsupp.mapDomain h₁ p ⊗ₜ[R] Finsupp.mapDomain h₂ q) =
      Finsupp.mapDomain (Prod.map h₁ h₂) (finsuppTensorFinsupp R R M N α β (p ⊗ₜ[R] q)) :=
  finsuppTensorFinsupp_map_lmapDomain_apply h₁ h₂ (p ⊗ₜ[R] q)

/-- Pentagon-type monoidal associativity coherence of `finsuppTensorFinsupp` at every coordinate
triple `(a, b, c) ∈ α × β × γ` and every tensor `w : ((α →₀ M) ⊗[R] (β →₀ N)) ⊗[R] (γ →₀ P)`. -/
theorem finsuppTensorFinsupp_assoc_apply
    (w : ((α →₀ M) ⊗[R] (β →₀ N)) ⊗[R] (γ →₀ P)) (a : α) (b : β) (c : γ) :
    finsuppTensorFinsupp R R M (N ⊗[R] P) α (β × γ)
        ((finsuppTensorFinsupp R R N P β γ).toLinearMap.lTensor (α →₀ M)
          (TensorProduct.assoc R (α →₀ M) (β →₀ N) (γ →₀ P) w)) (a, (b, c)) =
      TensorProduct.assoc R M N P
        (finsuppTensorFinsupp R R (M ⊗[R] N) P (α × β) γ
          ((finsuppTensorFinsupp R R M N α β).toLinearMap.rTensor (γ →₀ P) w) ((a, b), c)) := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul u r =>
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => simp [add_tmul, hx, hy]
    | tmul p q => simp

/-- Bundled `R`-linear equivalence form of the monoidal associativity pentagon for
`finsuppTensorFinsupp`, `TensorProduct.assoc`, and `Finsupp.lcongr (Equiv.prodAssoc α β γ)`. -/
theorem finsuppTensorFinsupp_assoc_trans :
    TensorProduct.assoc R (α →₀ M) (β →₀ N) (γ →₀ P) ≪≫ₗ
        TensorProduct.congr (LinearEquiv.refl R (α →₀ M)) (finsuppTensorFinsupp R R N P β γ) ≪≫ₗ
        finsuppTensorFinsupp R R M (N ⊗[R] P) α (β × γ) =
      TensorProduct.congr (finsuppTensorFinsupp R R M N α β) (LinearEquiv.refl R (γ →₀ P)) ≪≫ₗ
        finsuppTensorFinsupp R R (M ⊗[R] N) P (α × β) γ ≪≫ₗ
        Finsupp.lcongr (Equiv.prodAssoc α β γ) (TensorProduct.assoc R M N P) := by
  apply LinearEquiv.toLinearMap_injective
  ext; simp

/-- Bundled `R`-linear map composition form of the monoidal associativity pentagon for
`finsuppTensorFinsupp`. -/
theorem finsuppTensorFinsupp_assoc_comp :
    (finsuppTensorFinsupp R R M (N ⊗[R] P) α (β × γ)).toLinearMap ∘ₗ
        (finsuppTensorFinsupp R R N P β γ).toLinearMap.lTensor (α →₀ M) ∘ₗ
        (TensorProduct.assoc R (α →₀ M) (β →₀ N) (γ →₀ P)).toLinearMap =
      (Finsupp.lcongr (Equiv.prodAssoc α β γ) (TensorProduct.assoc R M N P)).toLinearMap ∘ₗ
        (finsuppTensorFinsupp R R (M ⊗[R] N) P (α × β) γ).toLinearMap ∘ₗ
        (finsuppTensorFinsupp R R M N α β).toLinearMap.rTensor (γ →₀ P) := by
  ext; simp

private theorem finsuppTensorFinsupp_assoc_tmul_apply
    (p : α →₀ M) (q : β →₀ N) (r : γ →₀ P) (a : α) (b : β) (c : γ) :
    finsuppTensorFinsupp R R M (N ⊗[R] P) α (β × γ)
        ((finsuppTensorFinsupp R R N P β γ).toLinearMap.lTensor (α →₀ M)
          (TensorProduct.assoc R (α →₀ M) (β →₀ N) (γ →₀ P)
            (TensorProduct.tmul R (p ⊗ₜ[R] q) r)))
        (a, (b, c)) =
      p a ⊗ₜ[R] (q b ⊗ₜ[R] r c) := by
  simp

private theorem tmul_three_ne_zero (a b c : R) (habc : a * (b * c) ≠ 0) :
    (a ⊗ₜ[R] (b ⊗ₜ[R] c) : R ⊗[R] (R ⊗[R] R)) ≠ 0 := by
  intro h0
  have h1 := congrArg ((TensorProduct.lid R R).toLinearMap ∘ₗ
    (TensorProduct.lid R (R ⊗[R] R)).toLinearMap) h0
  exact habc (by simpa using h1)

-- Concrete non-vacuity witness on nontrivial torsion-free `ℤ`-modules `Fin 2 →₀ ℤ` and
-- `Fin 3 →₀ ℤ`: both sides of the associativity pentagon evaluate at `(1, (2, 0))` on a multi-term
-- tensor `w` to the nonzero tensor `(-3 : ℤ) ⊗ₜ[ℤ] (7 ⊗ₜ[ℤ] 11) ≠ 0`.
example :
    ∃ (w : ((Fin 2 →₀ ℤ) ⊗[ℤ] (Fin 3 →₀ ℤ)) ⊗[ℤ] (Fin 2 →₀ ℤ)),
      finsuppTensorFinsupp ℤ ℤ ℤ (ℤ ⊗[ℤ] ℤ) (Fin 2) (Fin 3 × Fin 2)
          ((finsuppTensorFinsupp ℤ ℤ ℤ ℤ (Fin 3) (Fin 2)).toLinearMap.lTensor (Fin 2 →₀ ℤ)
            (TensorProduct.assoc ℤ (Fin 2 →₀ ℤ) (Fin 3 →₀ ℤ) (Fin 2 →₀ ℤ) w))
          ((1 : Fin 2), ((2 : Fin 3), (0 : Fin 2))) =
        TensorProduct.assoc ℤ ℤ ℤ ℤ
          (finsuppTensorFinsupp ℤ ℤ (ℤ ⊗[ℤ] ℤ) ℤ (Fin 2 × Fin 3) (Fin 2)
            ((finsuppTensorFinsupp ℤ ℤ ℤ ℤ (Fin 2) (Fin 3)).toLinearMap.rTensor (Fin 2 →₀ ℤ) w)
            (((1 : Fin 2), (2 : Fin 3)), (0 : Fin 2))) ∧
      finsuppTensorFinsupp ℤ ℤ ℤ (ℤ ⊗[ℤ] ℤ) (Fin 2) (Fin 3 × Fin 2)
          ((finsuppTensorFinsupp ℤ ℤ ℤ ℤ (Fin 3) (Fin 2)).toLinearMap.lTensor (Fin 2 →₀ ℤ)
            (TensorProduct.assoc ℤ (Fin 2 →₀ ℤ) (Fin 3 →₀ ℤ) (Fin 2 →₀ ℤ) w))
          ((1 : Fin 2), ((2 : Fin 3), (0 : Fin 2))) ≠ 0 := by
  let p : Fin 2 →₀ ℤ := Finsupp.single 0 2 + Finsupp.single 1 (-3)
  let q : Fin 3 →₀ ℤ := Finsupp.single 1 5 + Finsupp.single 2 7
  let r : Fin 2 →₀ ℤ := Finsupp.single 0 11 + Finsupp.single 1 (-13)
  refine ⟨TensorProduct.tmul ℤ (p ⊗ₜ[ℤ] q) r, finsuppTensorFinsupp_assoc_apply _ 1 2 0, ?_⟩
  have heval := finsuppTensorFinsupp_assoc_tmul_apply (R := ℤ) p q r 1 2 0
  have hp : p 1 = -3 := by simp [p]
  have hq : q 2 = 7 := by simp [q]
  have hr : r 0 = 11 := by simp [r]
  rw [hp, hq, hr] at heval
  exact fun h0 ↦ tmul_three_ne_zero (-3 : ℤ) 7 11 (by decide) (heval.symm.trans h0)

end FinsuppTensorFinsupp

end PaperLib
