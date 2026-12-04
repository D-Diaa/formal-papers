/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Octonion.LeftModule

/-!
# Tensor-Product Classification and Schur Vanishing for Left Octonionic Modules

Huo--Li--Ren tensor-product classification of left alternative modules over
`TauCeti.CayleyDickson ℍ[R]` when `Invertible (2 : R)`:
$$M \cong \bigl(\mathbb{O}_c(R) \otimes_R \mathscr{A}(M)\bigr) \oplus
  \bigl(\overline{\mathbb{O}_c(R)} \otimes_R \mathscr{A}^-(M)\bigr),$$
exact computation of the associative and conjugate-associative nuclei of the regular module
`CayleyDickson ℍ[R]`, Schur vanishing of intertwiners between associative and
conjugate-associative octonionic modules, and split real non-vacuity and characteristic-`2`
sharpness witnesses. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `OctonionModule.assocTensorMap`, `OctonionModule.conjAssocTensorMap`:
  `CayleyDickson ℍ[R]`-equivariant `R`-linear action maps from
  `CayleyDickson ℍ[R] ⊗[R] assocSubmodule R (CayleyDickson ℍ[R]) M` and
  `ConjModule R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R]) ⊗[R] conjAssocSubmodule` to `M`.
* `OctonionModule.assocTensorEquiv`, `OctonionModule.conjAssocTensorEquiv`,
  `OctonionModule.leftModuleTensorEquiv`: bundled `R`-linear equivalences intertwining the left
  `CayleyDickson ℍ[R]`-action onto `assocSpan`, `conjAssocSpan`, and `M`.

## Main results

* `OctonionModule.assocTensorMap_smul`, `OctonionModule.range_assocTensorMap`,
  `OctonionModule.conjAssocTensorMap_smul`, `OctonionModule.range_conjAssocTensorMap`,
  `OctonionModule.assocTensorMap_injective`, `OctonionModule.conjAssocTensorMap_injective`:
  equivariance, exact ranges, and injectivity of the associative and conjugate-associative tensor
  action maps.
* `OctonionModule.leftModuleTensorEquiv_smul`, `OctonionModule.leftModuleTensorEquiv_symm_smul`:
  left `CayleyDickson ℍ[R]`-equivariance of the Huo--Li--Ren decomposition isomorphism and its
  inverse.
* `OctonionModule.assocSubmodule_self`, `OctonionModule.conjAssocSubmodule_self`: exact nuclei
  `assocSubmodule R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R]) = Submodule.span R {1}` and
  `conjAssocSubmodule R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R]) = ⊥`.
* `OctonionModule.eq_zero_of_map_smul_of_assoc_of_conjAssoc`,
  `OctonionModule.eq_zero_of_map_mul_eq_star_mul`,
  `OctonionModule.eq_zero_of_map_mul_eq_mul_left`: Schur vanishing of intertwiners between
  associative and conjugate-associative octonionic modules.
* `OctonionModule.exists_nontrivial_split_leftModule_real`,
  `OctonionModule.exists_nonzero_star_intertwiner_zmod2`: split real non-vacuity witness and
  characteristic-`2` sharpness witness.

## References

* Q. Huo, Y. Li, and G. Ren, *Classification of left octonionic modules* (2021), Advances in
  Applied Clifford Algebras **31**(1), Paper No. 11.
* R. D. Schafer, *An Introduction to Nonassociative Algebras* (1995; corrected reprint of 1966
  ed.), Dover Publications, Chapter III, ISBN 0-486-68813-5, MR1375235.
* J. C. Baez, *The Octonions* (2002), Bull. Amer. Math. Soc. **39**(2), 145--205,
  doi:10.1090/S0273-0979-01-00934-X, MR1886087.

## Tags

octonion module, left alternative module, tensor product, Schur lemma
-/

public section

open scoped Quaternion TensorProduct OctonionModule

namespace OctonionModule

open NonAssocModule TauCeti TauCeti.CayleyDickson

/-! ### 1. Action maps from tensor-product realizations -/

section TensorActionMaps

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
  [SMul (CayleyDickson ℍ[R]) M] [IsNonAssocModule (CayleyDickson ℍ[R]) M]
  [IsScalarTower R (CayleyDickson ℍ[R]) M] [SMulCommClass R (CayleyDickson ℍ[R]) M]

/-- Canonical `R`-linear multiplication map
`CayleyDickson ℍ[R] ⊗[R] assocSubmodule R (CayleyDickson ℍ[R]) M →ₗ[R] M` sending `p ⊗ₜ x` to
`p • x`. -/
@[expose] noncomputable def assocTensorMap :
    CayleyDickson ℍ[R] ⊗[R] assocSubmodule R (CayleyDickson ℍ[R]) M →ₗ[R] M :=
  TensorProduct.lift
    { toFun := fun p ↦
        { toFun := fun x ↦ p • (x : M)
          map_add' := fun x y ↦ IsNonAssocModule.smul_add p x.1 y.1
          map_smul' := fun r x ↦ (smul_comm r p x.1).symm }
      map_add' := fun p q ↦ by ext x; exact IsNonAssocModule.add_smul p q x.1
      map_smul' := fun r p ↦ by ext x; exact smul_assoc r p x.1 }

/-- Evaluation of `assocTensorMap` on an elementary tensor `p ⊗ₜ x`. -/
@[simp] theorem assocTensorMap_tmul (p : CayleyDickson ℍ[R])
    (x : assocSubmodule R (CayleyDickson ℍ[R]) M) :
    assocTensorMap R M (p ⊗ₜ[R] x) = p • (x : M) := rfl

/-- Equivariance of `assocTensorMap` under left scalar multiplication by `CayleyDickson ℍ[R]`. -/
theorem assocTensorMap_smul (p : CayleyDickson ℍ[R])
    (z : CayleyDickson ℍ[R] ⊗[R] assocSubmodule R (CayleyDickson ℍ[R]) M) :
    assocTensorMap R M (p • z) = p • assocTensorMap R M z := by
  induction z using TensorProduct.inductionOn with
  | tmul q x =>
    rw [tensor_smul_tmul, assocTensorMap_tmul, assocTensorMap_tmul]
    exact (NonAssocModule.mem_assocSubmodule_iff.mp x.2) p q
  | add _ _ hx hy =>
    rw [map_add, IsNonAssocModule.smul_add, map_add, hx, hy, IsNonAssocModule.smul_add]

/-- The range of `assocTensorMap` equals `assocSpan`. -/
theorem range_assocTensorMap :
    LinearMap.range (assocTensorMap R M) = assocSpan R (CayleyDickson ℍ[R]) M := by
  refine le_antisymm ?_ ?_
  · rintro y ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul p x => exact smul_mem_assocSpan_of_mem p x.2
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
  · rw [assocSpan_def, Submodule.span_le]
    rintro _ ⟨a, m, hm, rfl⟩
    exact ⟨a ⊗ₜ[R] ⟨m, hm⟩, rfl⟩

/-- Canonical `R`-linear multiplication map
`O⁻ ⊗[R] conjAssocSubmodule R (CayleyDickson ℍ[R]) M →ₗ[R] M` sending `⟨p⟩ ⊗ₜ y` to `star p • y`. -/
@[expose] noncomputable def conjAssocTensorMap :
    ConjModule R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R]) ⊗[R]
        conjAssocSubmodule R (CayleyDickson ℍ[R]) M →ₗ[R] M :=
  (ConjModule.valEquiv R (CayleyDickson ℍ[R]) M).toLinearMap ∘ₗ
    assocTensorMap R (ConjModule R (CayleyDickson ℍ[R]) M) ∘ₗ
      (TensorProduct.congr
        (ConjModule.valEquiv R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R]))
        (ConjModule.assocSubmoduleEquiv R (CayleyDickson ℍ[R]) M).symm).toLinearMap

/-- Evaluation of `conjAssocTensorMap` on an elementary tensor `⟨p⟩ ⊗ₜ y`. -/
@[simp] theorem conjAssocTensorMap_tmul (p : CayleyDickson ℍ[R])
    (y : conjAssocSubmodule R (CayleyDickson ℍ[R]) M) :
    conjAssocTensorMap R M (⟨p⟩ ⊗ₜ[R] y) = star p • (y : M) := rfl

/-- Equivariance of `conjAssocTensorMap` under left scalar multiplication by
`CayleyDickson ℍ[R]`. -/
theorem conjAssocTensorMap_smul (q : CayleyDickson ℍ[R])
    (z : ConjModule R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R]) ⊗[R]
      conjAssocSubmodule R (CayleyDickson ℍ[R]) M) :
    conjAssocTensorMap R M (q • z) = q • conjAssocTensorMap R M z := by
  induction z using TensorProduct.inductionOn with
  | tmul p y =>
    rcases p with ⟨p⟩
    rw [tensor_smul_tmul, conjAssocTensorMap_tmul, ConjModule.val_smul]
    change star (star q * p) • (y : M) = q • (star p • (y : M))
    rw [star_mul, star_star]
    exact (NonAssocModule.mem_conjAssocSubmodule_iff.mp y.2) (star p) q
  | add _ _ hx hy =>
    rw [map_add, IsNonAssocModule.smul_add, map_add, hx, hy, IsNonAssocModule.smul_add]

/-- The range of `conjAssocTensorMap` equals `conjAssocSpan`. -/
theorem range_conjAssocTensorMap :
    LinearMap.range (conjAssocTensorMap R M) = conjAssocSpan R (CayleyDickson ℍ[R]) M := by
  refine le_antisymm ?_ ?_
  · rintro y ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul p y =>
      rcases p with ⟨p⟩
      rw [conjAssocTensorMap_tmul]
      exact smul_mem_conjAssocSpan_of_mem (star p) y.2
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
  · rw [conjAssocSpan_def, Submodule.span_le]
    rintro _ ⟨a, m, hm, rfl⟩
    refine ⟨⟨star a⟩ ⊗ₜ[R] ⟨m, hm⟩, ?_⟩
    rw [conjAssocTensorMap_tmul, star_star]

end TensorActionMaps

/-! ### 2. Tensor-product classification of left alternative modules -/

section Equiv

private theorem exists_fanoBasis_sum_tmul {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (z : CayleyDickson ℍ[R] ⊗[R] N) :
    ∃ c : Fin 8 → N, z = ∑ i : Fin 8, fanoBasis R i ⊗ₜ[R] c i := by
  induction z using TensorProduct.inductionOn with
  | tmul p x =>
    refine ⟨fun i ↦ (fanoBasis R).repr p i • x, ?_⟩
    calc
      p ⊗ₜ[R] x = (∑ i : Fin 8, (fanoBasis R).repr p i • fanoBasis R i) ⊗ₜ[R] x := by
            rw [(fanoBasis R).sum_repr]
      _ = ∑ i : Fin 8, fanoBasis R i ⊗ₜ[R] ((fanoBasis R).repr p i • x) := by
            rw [TensorProduct.sum_tmul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [TensorProduct.smul_tmul]
  | add _ _ hx hy =>
    rcases hx with ⟨c₁, rfl⟩
    rcases hy with ⟨c₂, rfl⟩
    refine ⟨c₁ + c₂, ?_⟩
    simp only [Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
  [SMul (CayleyDickson ℍ[R]) M] [IsLeftAltModule (CayleyDickson ℍ[R]) M]
  [IsScalarTower R (CayleyDickson ℍ[R]) M] [SMulCommClass R (CayleyDickson ℍ[R]) M]
  [Invertible (2 : R)]

private theorem assocProj_star_fanoBasis_smul_fanoBasis (i j : Fin 8) {m : M}
    (hm : m ∈ assocSubmodule R (CayleyDickson ℍ[R]) M) :
    assocProj R M (star (fanoBasis R j) • (fanoBasis R i • m)) = if i = j then m else 0 := by
  rw [← (NonAssocModule.mem_assocSubmodule_iff.mp hm)]
  split_ifs with hij
  · subst hij
    have hs : star (fanoBasis R i) * fanoBasis R i = 1 := by
      rw [CayleyDickson.star_mul_self, normSq_fanoBasis, one_smul]
    rw [hs, IsNonAssocModule.one_smul, assocProj_eq_self_of_mem_assocSubmodule R M hm]
  · set x := star (fanoBasis R j) * fanoBasis R i
    have hx0 : (fanoBasis R).repr x 0 = 0 := by
      have hsym : x.fst.re = (fanoBasis R i * star (fanoBasis R j)).fst.re := by
        simp only [x, CayleyDickson.mul_fst, CayleyDickson.star_fst, CayleyDickson.star_snd,
          mul_neg, sub_neg_eq_add, QuaternionAlgebra.re_add, Quaternion.re_mul,
          Quaternion.re_star, QuaternionAlgebra.imI_star, neg_mul, QuaternionAlgebra.imJ_star,
          QuaternionAlgebra.imK_star, star_neg]
        ring
      change ((tupleLinearEquiv R).symm x) 0 = 0
      rw [tupleLinearEquiv_symm_apply]
      change x.fst.re = 0
      rw [hsym, re_fanoBasis_mul_star_of_ne R hij]
    have hx : x = ∑ k ∈ Finset.univ.erase 0, (fanoBasis R).repr x k • fanoBasis R k := by
      have hs := ((fanoBasis R).sum_repr x).symm
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun k ↦ (fanoBasis R).repr x k • fanoBasis R k) (Finset.mem_univ (0 : Fin 8))
      rw [hx0, zero_smul, zero_add] at hsplit
      exact hs.trans hsplit.symm
    rw [hx, IsNonAssocModule.sum_smul, map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [smul_assoc, map_smul,
      assocProj_smul_fanoBasis_of_ne_zero R M (Finset.ne_of_mem_erase hk) hm, smul_zero]

/-- Injectivity of `assocTensorMap` for left alternative `CayleyDickson ℍ[R]`-modules with
`Invertible (2 : R)`. -/
theorem assocTensorMap_injective : Function.Injective (assocTensorMap R M) := by
  rw [injective_iff_map_eq_zero]
  -- Step 1: Expand `z` in the standard Fano basis `{e₀, ..., e₇}` of `CayleyDickson ℍ[R]`.
  intro z hz
  rcases exists_fanoBasis_sum_tmul z with ⟨c, rfl⟩
  rw [map_sum] at hz
  -- Step 2: Apply `m ↦ assocProj R M (star (fanoBasis R j) • m)` to isolate `c j = 0`.
  have hc (j : Fin 8) : c j = 0 := by
    have h0 := congrArg (fun u ↦ assocProj R M (star (fanoBasis R j) • u)) hz
    simp only [IsNonAssocModule.smul_sum, map_sum, assocTensorMap_tmul, map_zero,
      IsNonAssocModule.smul_zero] at h0
    have hterm (i : Fin 8) :
        assocProj R M (star (fanoBasis R j) • (fanoBasis R i • (c i : M))) =
          if i = j then (c i : M) else 0 :=
      assocProj_star_fanoBasis_smul_fanoBasis R M i j (c i).2
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
    exact Subtype.ext h0
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hc i, TensorProduct.tmul_zero]

/-- Canonical `R`-linear equivalence `O ⊗[R] assocSubmodule ≃ₗ[R] assocSpan` intertwining
left `CayleyDickson ℍ[R]`-scalar multiplication. -/
@[expose] noncomputable def assocTensorEquiv :
    CayleyDickson ℍ[R] ⊗[R] assocSubmodule R (CayleyDickson ℍ[R]) M ≃ₗ[R]
      assocSpan R (CayleyDickson ℍ[R]) M :=
  (LinearEquiv.ofInjective (assocTensorMap R M) (assocTensorMap_injective R M)).trans
    (LinearEquiv.ofEq _ _ (range_assocTensorMap R M))

/-- Definitional unfolding of `assocTensorEquiv`. -/
theorem assocTensorEquiv_def :
    assocTensorEquiv R M =
      (LinearEquiv.ofInjective (assocTensorMap R M) (assocTensorMap_injective R M)).trans
        (LinearEquiv.ofEq _ _ (range_assocTensorMap R M)) := rfl

/-- Coercion of `assocTensorEquiv R M z` to `M` equals `assocTensorMap R M z`. -/
@[simp] theorem assocTensorEquiv_apply
    (z : CayleyDickson ℍ[R] ⊗[R] assocSubmodule R (CayleyDickson ℍ[R]) M) :
    (assocTensorEquiv R M z : M) = assocTensorMap R M z := rfl

/-- Injectivity of `conjAssocTensorMap` for left alternative `CayleyDickson ℍ[R]`-modules with
`Invertible (2 : R)`. -/
theorem conjAssocTensorMap_injective : Function.Injective (conjAssocTensorMap R M) := by
  refine (ConjModule.valEquiv R (CayleyDickson ℍ[R]) M).injective.comp ?_
  refine (assocTensorMap_injective R (ConjModule R (CayleyDickson ℍ[R]) M)).comp ?_
  exact (TensorProduct.congr
    (ConjModule.valEquiv R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R]))
    (ConjModule.assocSubmoduleEquiv R (CayleyDickson ℍ[R]) M).symm).injective

/-- Canonical `R`-linear equivalence `O⁻ ⊗[R] conjAssocSubmodule ≃ₗ[R] conjAssocSpan`
intertwining left `CayleyDickson ℍ[R]`-scalar multiplication. -/
@[expose] noncomputable def conjAssocTensorEquiv :
    ConjModule R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R]) ⊗[R]
        conjAssocSubmodule R (CayleyDickson ℍ[R]) M ≃ₗ[R]
      conjAssocSpan R (CayleyDickson ℍ[R]) M :=
  (LinearEquiv.ofInjective (conjAssocTensorMap R M) (conjAssocTensorMap_injective R M)).trans
    (LinearEquiv.ofEq _ _ (range_conjAssocTensorMap R M))

/-- Definitional unfolding of `conjAssocTensorEquiv`. -/
theorem conjAssocTensorEquiv_def :
    conjAssocTensorEquiv R M =
      (LinearEquiv.ofInjective (conjAssocTensorMap R M) (conjAssocTensorMap_injective R M)).trans
        (LinearEquiv.ofEq _ _ (range_conjAssocTensorMap R M)) := rfl

/-- Coercion of `conjAssocTensorEquiv R M z` to `M` equals `conjAssocTensorMap R M z`. -/
@[simp] theorem conjAssocTensorEquiv_apply
    (z : ConjModule R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R]) ⊗[R]
      conjAssocSubmodule R (CayleyDickson ℍ[R]) M) :
    (conjAssocTensorEquiv R M z : M) = conjAssocTensorMap R M z := rfl

/-- **Huo--Li--Ren tensor-product classification theorem**: every left alternative
`CayleyDickson ℍ[R]`-module `M` (when `Invertible (2 : R)`) is isomorphic as a left
`CayleyDickson ℍ[R]`-module to `(O ⊗[R] assocSubmodule) × (O⁻ ⊗[R] conjAssocSubmodule)`. -/
@[expose] noncomputable def leftModuleTensorEquiv :
    ((CayleyDickson ℍ[R] ⊗[R] assocSubmodule R (CayleyDickson ℍ[R]) M) ×
      (ConjModule R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R]) ⊗[R]
        conjAssocSubmodule R (CayleyDickson ℍ[R]) M)) ≃ₗ[R] M :=
  ((assocTensorEquiv R M).prodCongr (conjAssocTensorEquiv R M)).trans
    (Submodule.prodEquivOfIsCompl _ _ (isCompl_assocSpan_conjAssocSpan R M))

/-- Definitional unfolding of `leftModuleTensorEquiv`. -/
theorem leftModuleTensorEquiv_def :
    leftModuleTensorEquiv R M =
      ((assocTensorEquiv R M).prodCongr (conjAssocTensorEquiv R M)).trans
        (Submodule.prodEquivOfIsCompl _ _ (isCompl_assocSpan_conjAssocSpan R M)) := rfl

/-- Evaluation of `leftModuleTensorEquiv` on a product pair `(z₁, z₂)`. -/
@[simp] theorem leftModuleTensorEquiv_apply
    (z : (CayleyDickson ℍ[R] ⊗[R] assocSubmodule R (CayleyDickson ℍ[R]) M) ×
      (ConjModule R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R]) ⊗[R]
        conjAssocSubmodule R (CayleyDickson ℍ[R]) M)) :
    leftModuleTensorEquiv R M z = assocTensorMap R M z.1 + conjAssocTensorMap R M z.2 := rfl

/-- Equivariance of `leftModuleTensorEquiv` under left scalar multiplication by
`CayleyDickson ℍ[R]`. -/
theorem leftModuleTensorEquiv_smul (p : CayleyDickson ℍ[R])
    (z : (CayleyDickson ℍ[R] ⊗[R] assocSubmodule R (CayleyDickson ℍ[R]) M) ×
      (ConjModule R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R]) ⊗[R]
        conjAssocSubmodule R (CayleyDickson ℍ[R]) M)) :
    leftModuleTensorEquiv R M (p • z) = p • leftModuleTensorEquiv R M z := by
  rw [leftModuleTensorEquiv_apply, leftModuleTensorEquiv_apply, Prod.smul_fst, Prod.smul_snd,
    assocTensorMap_smul, conjAssocTensorMap_smul, IsNonAssocModule.smul_add]

/-- Equivariance of `(leftModuleTensorEquiv R M).symm` under left scalar multiplication by
`CayleyDickson ℍ[R]`. -/
theorem leftModuleTensorEquiv_symm_smul (p : CayleyDickson ℍ[R]) (m : M) :
    (leftModuleTensorEquiv R M).symm (p • m) = p • (leftModuleTensorEquiv R M).symm m := by
  apply (leftModuleTensorEquiv R M).injective
  rw [leftModuleTensorEquiv_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end Equiv

/-! ### 3. Regular nuclei, vanishing of intertwiners, and witnesses -/

section NucleiAndVanishing

variable (R : Type*) [CommRing R]

private theorem one_mem_assocSubmodule_self :
    (1 : CayleyDickson ℍ[R]) ∈ assocSubmodule R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R]) :=
  fun p q ↦ by simp

private theorem assocSpan_self_eq_top :
    assocSpan R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R]) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  simpa [smul_eq_mul, mul_one] using smul_mem_assocSpan_of_mem x (one_mem_assocSubmodule_self R)

variable [Invertible (2 : R)]

/-- The associative nucleus of the regular left module `CayleyDickson ℍ[R]` is `R • 1`. -/
theorem assocSubmodule_self :
    assocSubmodule R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R]) = Submodule.span R {1} := by
  refine le_antisymm ?_ (by rw [Submodule.span_le]; rintro _ rfl p q; simp)
  intro x hx
  have hproj := assocProj_eq_self_of_mem_assocSubmodule R (CayleyDickson ℍ[R]) hx
  have h1 := one_mem_assocSubmodule_self R
  have hx_exp : x = ∑ i : Fin 8,
      (fanoBasis R).repr x i • (fanoBasis R i • (1 : CayleyDickson ℍ[R])) := by
    simp [smul_eq_mul, mul_one]
  conv_lhs at hproj => rw [hx_exp, map_sum]
  have hterm (i : Fin 8) :
      assocProj R (CayleyDickson ℍ[R])
        ((fanoBasis R).repr x i • (fanoBasis R i • (1 : CayleyDickson ℍ[R]))) =
        if i = 0 then (fanoBasis R).repr x 0 • 1 else 0 := by
    rw [map_smul]
    split_ifs with hi
    · subst hi
      rw [fanoBasis_zero, smul_eq_mul, one_mul,
        assocProj_eq_self_of_mem_assocSubmodule R (CayleyDickson ℍ[R]) h1]
    · rw [assocProj_smul_fanoBasis_of_ne_zero R (CayleyDickson ℍ[R]) hi h1, smul_zero]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hproj
  rw [← hproj]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- The conjugate-associative nucleus of the regular left module `CayleyDickson ℍ[R]` is `⊥`. -/
theorem conjAssocSubmodule_self :
    conjAssocSubmodule R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R]) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hx1 : x ∈ assocSpan R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R]) := by
    rw [assocSpan_self_eq_top R]; trivial
  have hx2 : x ∈ conjAssocSpan R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R]) :=
    conjAssocSubmodule_le_conjAssocSpan hx
  exact (isCompl_assocSpan_conjAssocSpan R (CayleyDickson ℍ[R])).disjoint.eq_bot ▸
    Submodule.mem_inf.mpr ⟨hx1, hx2⟩

/-- Any `CayleyDickson ℍ[R]`-equivariant `R`-linear map from a purely associative module `M₁`
(`assocSpan = ⊤`) to a purely conjugate-associative module `M₂` (`conjAssocSpan = ⊤`) is zero
when `Invertible (2 : R)`. -/
theorem eq_zero_of_map_smul_of_assoc_of_conjAssoc {M₁ M₂ : Type*} [AddCommGroup M₁]
    [AddCommGroup M₂] [Module R M₁] [Module R M₂] [SMul (CayleyDickson ℍ[R]) M₁]
    [SMul (CayleyDickson ℍ[R]) M₂] [IsLeftAltModule (CayleyDickson ℍ[R]) M₁]
    [IsLeftAltModule (CayleyDickson ℍ[R]) M₂] [IsScalarTower R (CayleyDickson ℍ[R]) M₁]
    [IsScalarTower R (CayleyDickson ℍ[R]) M₂] [SMulCommClass R (CayleyDickson ℍ[R]) M₁]
    [SMulCommClass R (CayleyDickson ℍ[R]) M₂]
    (hM₁ : assocSpan R (CayleyDickson ℍ[R]) M₁ = ⊤)
    (hM₂ : conjAssocSpan R (CayleyDickson ℍ[R]) M₂ = ⊤)
    (f : M₁ →ₗ[R] M₂) (hf : ∀ (p : CayleyDickson ℍ[R]) (m : M₁), f (p • m) = p • f m) :
    f = 0 := by
  ext m
  have hm : m ∈ assocSpan R (CayleyDickson ℍ[R]) M₁ := by rw [hM₁]; trivial
  have hfm : f m ∈ conjAssocSpan R (CayleyDickson ℍ[R]) M₂ := by rw [hM₂]; trivial
  have hcomm : f (pseudoscalarOp R M₁ m) = pseudoscalarOp R M₂ (f m) := by
    simp only [pseudoscalarOp_apply, hf]
  have hneg : -(f m) = f m := by
    simpa [pseudoscalarOp_eq_neg_of_mem_assocSpan R M₁ hm, map_neg,
      pseudoscalarOp_eq_self_of_mem_conjAssocSpan R M₂ hfm] using hcomm
  have htwo : (2 : R) • f m = 0 := by
    rw [two_smul]
    nth_rw 1 [← neg_neg (f m), hneg, neg_add_cancel]
  simpa [smul_smul] using congrArg (⅟(2 : R) • ·) htwo

/-- Schur vanishing for conjugate intertwiners on `CayleyDickson ℍ[R]`: any `R`-linear
endomorphism satisfying `f (p * x) = star p * f x` vanishes when `Invertible (2 : R)`. -/
theorem eq_zero_of_map_mul_eq_star_mul (f : Module.End R (CayleyDickson ℍ[R]))
    (hf : ∀ p x : CayleyDickson ℍ[R], f (p * x) = star p * f x) : f = 0 := by
  let M₂ := ConjModule R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R])
  let g : CayleyDickson ℍ[R] →ₗ[R] M₂ :=
    (ConjModule.valEquiv R (CayleyDickson ℍ[R]) (CayleyDickson ℍ[R])).symm.toLinearMap ∘ₗ f
  have hg : ∀ (p x : CayleyDickson ℍ[R]), g (p • x) = p • g x := fun p x ↦
    ConjModule.ext (hf p x)
  have hM₂ : conjAssocSpan R (CayleyDickson ℍ[R]) M₂ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h1 : (⟨1⟩ : M₂) ∈ conjAssocSubmodule R (CayleyDickson ℍ[R]) M₂ :=
      ConjModule.mem_conjAssocSubmodule_iff.mpr fun p q ↦ by simp
    have hsmul : star x.val • (⟨1⟩ : M₂) = x := ConjModule.ext (by simp [smul_eq_mul])
    rw [← hsmul]
    exact smul_mem_conjAssocSpan_of_mem (star x.val) h1
  have hg0 := eq_zero_of_map_smul_of_assoc_of_conjAssoc R (assocSpan_self_eq_top R) hM₂ g hg
  exact LinearMap.ext fun x ↦ congrArg ConjModule.val (DFunLike.congr_fun hg0 x)

/-- Schur vanishing for right-to-left intertwiners on `CayleyDickson ℍ[R]`: any `R`-linear
endomorphism satisfying `f (x * q) = q * f x` vanishes when `Invertible (2 : R)`. -/
theorem eq_zero_of_map_mul_eq_mul_left (f : Module.End R (CayleyDickson ℍ[R]))
    (hf : ∀ x q : CayleyDickson ℍ[R], f (x * q) = q * f x) : f = 0 := by
  let f' : Module.End R (CayleyDickson ℍ[R]) :=
    { toFun := fun x ↦ f (star x)
      map_add' := fun x y ↦ by rw [star_add, map_add]
      map_smul' := fun r x ↦ by rw [CayleyDickson.star_smul, map_smul]; rfl }
  have hf' : ∀ p x : CayleyDickson ℍ[R], f' (p * x) = star p * f' x := fun p x ↦ by
    change f (star (p * x)) = star p * f (star x)
    rw [star_mul, hf (star x) (star p)]
  have h0 := eq_zero_of_map_mul_eq_star_mul R f' hf'
  exact LinearMap.ext fun x ↦ by simpa [f'] using DFunLike.congr_fun h0 (star x)

end NucleiAndVanishing

section Witnesses

/-- Non-vacuity witness:
`DivisionOctonionReal × ConjModule ℝ DivisionOctonionReal DivisionOctonionReal`
is a genuine left alternative module over `DivisionOctonionReal` with nontrivial proper
associative and conjugate-associative parts. -/
theorem exists_nontrivial_split_leftModule_real :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℝ M) (_ : SMul DivisionOctonionReal M)
      (_ : IsLeftAltModule DivisionOctonionReal M) (_ : IsScalarTower ℝ DivisionOctonionReal M)
      (_ : SMulCommClass ℝ DivisionOctonionReal M),
      assocSubmodule ℝ DivisionOctonionReal M ≠ ⊥ ∧
      conjAssocSubmodule ℝ DivisionOctonionReal M ≠ ⊥ ∧
      assocSpan ℝ DivisionOctonionReal M ≠ ⊤ ∧
      conjAssocSpan ℝ DivisionOctonionReal M ≠ ⊤ := by
  let C := ConjModule ℝ DivisionOctonionReal DivisionOctonionReal
  let M₀ := DivisionOctonionReal × C
  have h10 : ((1 : DivisionOctonionReal), (0 : C)) ∈
      assocSubmodule ℝ DivisionOctonionReal M₀ := fun p q ↦ by
    change ((p * q) * 1, (p * q) • (0 : C)) = (p * (q * 1), p • (q • (0 : C)))
    simp [IsNonAssocModule.smul_zero]
  have h01 : ((0 : DivisionOctonionReal), (⟨1⟩ : C)) ∈
      conjAssocSubmodule ℝ DivisionOctonionReal M₀ := fun p q ↦ by
    change ((p * q) * 0, (p * q) • (⟨1⟩ : C)) = (q * (p * 0), q • (p • (⟨1⟩ : C)))
    simp [ConjModule.ext_iff, smul_eq_mul, star_mul]
  refine ⟨M₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_, ?_, ?_, ?_⟩
  · intro hbot; rw [hbot] at h10
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg (fun x : M₀ ↦ x.1.fst.re) h10)
  · intro hbot; rw [hbot] at h01
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg (fun x : M₀ ↦ x.2.val.fst.re) h01)
  · intro htop
    have hmem : ((0 : DivisionOctonionReal), (⟨1⟩ : C)) ∈
        assocSpan ℝ DivisionOctonionReal M₀ := by rw [htop]; trivial
    have hneg := pseudoscalarOp_eq_neg_of_mem_assocSpan ℝ M₀ hmem
    have hpos := pseudoscalarOp_eq_self_of_mem_conjAssocSpan ℝ M₀
      (conjAssocSubmodule_le_conjAssocSpan h01)
    rw [hpos] at hneg
    have hre : (1 : ℝ) = -1 := congrArg (fun x : M₀ ↦ x.2.val.fst.re) hneg
    linarith
  · intro htop
    have hmem : ((1 : DivisionOctonionReal), (0 : C)) ∈
        conjAssocSpan ℝ DivisionOctonionReal M₀ := by rw [htop]; trivial
    have hpos := pseudoscalarOp_eq_self_of_mem_conjAssocSpan ℝ M₀ hmem
    have hneg := pseudoscalarOp_eq_neg_of_mem_assocSpan ℝ M₀
      (assocSubmodule_le_assocSpan h10)
    rw [hneg] at hpos
    have hre : -(1 : ℝ) = 1 := congrArg (fun x : M₀ ↦ x.1.fst.re) hpos
    linarith

/-- Characteristic-`2` sharpness witness: when `(2 : R) = 0` (`R = ZMod 2`),
`CayleyDickson ℍ[R]` has trivial `star` and `LinearMap.id` satisfies `f (p * x) = star p * f x`
while `f ≠ 0`, showing invertibility / non-`2`-torsion of `2` is genuinely necessary. -/
theorem exists_nonzero_star_intertwiner_zmod2 :
    ∃ f : Module.End (ZMod 2) (CayleyDickson ℍ[ZMod 2]),
      (∀ p x : CayleyDickson ℍ[ZMod 2], f (p * x) = star p * f x) ∧ f ≠ 0 := by
  refine ⟨LinearMap.id, fun p x ↦ ?_, fun h ↦ ?_⟩
  · have hstar : star p = p := by
      have hneg : ∀ v : ZMod 2, -v = v := by decide
      ext <;> simp [hneg]
    simp [hstar]
  · exact (one_ne_zero : (1 : ZMod 2) ≠ 0)
      (congrArg (fun z : CayleyDickson ℍ[ZMod 2] ↦ z.fst.re) (DFunLike.congr_fun h 1))

end Witnesses

end OctonionModule
