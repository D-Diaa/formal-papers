/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.CyclicCohomology.CyclicHomology
public import PaperLib.RingTheory.Homological.HochschildCohomology.Bimodule

/-!
# Hochschild Cap Product

For an associative algebra `A` over a commutative ring `R`, this module constructs the chain-level
Hochschild cap product
`Hochschild.hochschildCapProd R A j d : C_{j+d}(A) →ₗ[R] C^j(A, A) →ₗ[R] C_d(A)` given on pure
tensors by `(a₀ ⊗ a₁ ⊗ ⋯ ⊗ a_{j+d}) ⌢ φ = (a₀ φ(a₁, …, aⱼ)) ⊗ a_{j+1} ⊗ ⋯ ⊗ a_{j+d}`,
establishes its exact boundary identity with `TauCeti.hochschildBoundary` and
`TauCeti.hochschildBimoduleCoboundary`, proves right-module associativity with
`Hochschild.hochschildCupProd` and unitality with `1 ∈ C⁰(A, A)`, and descends the pairing to
Hochschild homology
`Hochschild.hochschildHomology.capProd R A j d : HH_{j+d}(A) →ₗ[R] H^j(A, A) →ₗ[R] HH_d(A)`.

In degree `d = 0`, the pairing `HH_j(A) × H^j(A, A) → HH_0(A) ≃ A / [A, A]` evaluates directly in
`TauCeti.cyclicQuotient`, yielding trace-based nonvanishing criteria for Hochschild homology and a
concrete nontriviality witness on `Polynomial ℚ`.

## Main definitions

* `Hochschild.hochschildChains.cast`, `Hochschild.hochschildHomology.cast`: degree-reindexing
  linear equivalences on Hochschild chains and homology.
* `Hochschild.hochschildCapProd`: the chain-level Hochschild cap product
  `C_{j+d}(A) →ₗ[R] C^j(A, A) →ₗ[R] C_d(A)`.
* `Hochschild.hochschildHomology.capProd`, `Hochschild.hochschildHomology.capProdOfLe`: the
  descended cap product `HH_{j+d}(A) →ₗ[R] H^j(A, A) →ₗ[R] HH_d(A)` and its `j ≤ i` indexing
  wrapper `HH_i(A) →ₗ[R] H^j(A, A) →ₗ[R] HH_{i - j}(A)`.

## Main results

* `Hochschild.hochschildCapProd_one`, `Hochschild.hochschildCapProd_cupProd`: chain-level right
  unitality and associativity `x ⌢ (φ ⌣ ψ) = (x ⌢ φ) ⌢ ψ`.
* `Hochschild.hochschildCapProd_hochschildBoundary`: the chain-level boundary identity
  `b_{j+d}(y) ⌢ φ = y ⌢ δφ + (-1)^j • b_d(y ⌢ φ)`.
* `Hochschild.hochschildCapProd_mem_cycles`, `Hochschild.hochschildCapProd_mem_boundaries_left`,
  `Hochschild.hochschildCapProd_mem_boundaries_right`: preservation of Hochschild cycles and
  boundaries.
* `Hochschild.hochschildHomology.capProd_mk_mk`, `Hochschild.hochschildHomology.capProd_cupProd`,
  `Hochschild.hochschildHomology.capProd_cupProd_zero`, `Hochschild.hochschildHomology.capProd_one`,
  `Hochschild.hochschildHomology.capProdOfLe_add`: graded right `H*(A, A)`-module laws on
  `HH_*(A)`.
* `Hochschild.hochschildHomologyZeroEquivCyclicQuotient_mk`,
  `Hochschild.hochschildHomologyZeroEquivCyclicQuotient_capProd_mk_mk`,
  `Hochschild.hochschildHomologyZeroEquivCyclicQuotient_capProd_tprod`: degree-`0` evaluation in
  `A / [A, A]`.
* `Hochschild.hochschildHomology.ne_zero_of_capProd_ne_zero`,
  `Hochschild.hochschildHomology.nontrivial_of_capProd_ne_zero`,
  `Hochschild.hochschildBimoduleCohomology.ne_zero_of_capProd_ne_zero`,
  `Hochschild.hochschildHomology.capProd_zero_ne_zero_of_trace`,
  `Hochschild.hochschildHomology.ne_zero_of_capProd_zero_trace`,
  `Hochschild.hochschildHomology.nontrivial_of_capProd_zero_trace`,
  `Hochschild.hochschildHomology.nontrivial_polynomial_rat_one`: nonvanishing criteria and concrete
  `HH₁(ℚ[X])` nontriviality witness.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton University Press, 1956, §XI.6.
* J.-L. Loday, *Cyclic Homology*, 2nd ed., Grundlehren der mathematischen Wissenschaften 301,
  Springer, 1998, `doi:10.1007/978-3-662-11389-9`, §1.5.
* S. J. Witherspoon, *Hochschild Cohomology for Algebras*, Graduate Studies in Mathematics 204,
  American Mathematical Society, 2019, `doi:10.1090/gsm/204`.

## Tags

Hochschild homology, Hochschild cohomology, cap product, cup product, graded module
-/

public section

noncomputable section

open PiTensorProduct MulOpposite TauCeti

namespace Hochschild

/-! ### Degree casts on Hochschild chains and homology -/

section ChainCast

variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]

/-- Reindexing linear equivalence `C_m(A) ≃ₗ[R] C_n(A)` induced by `finCongr` on chains. -/
def hochschildChains.cast {m n : ℕ} (h : m = n) :
    hochschildChains R A m ≃ₗ[R] hochschildChains R A n :=
  PiTensorProduct.reindex R (fun _ ↦ A) (finCongr (congrArg (· + 1) h))

/-- Explicit definition of `Hochschild.hochschildChains.cast`. -/
theorem hochschildChains.cast_def {m n : ℕ} (h : m = n) :
    hochschildChains.cast R A h =
      PiTensorProduct.reindex R (fun _ ↦ A) (finCongr (congrArg (· + 1) h)) := (rfl)

variable {R A}

/-- Evaluation of `Hochschild.hochschildChains.cast` on a pure tensor. -/
@[simp, grind =]
theorem hochschildChains.cast_tprod {m n : ℕ} (h : m = n) (a : Fin (m + 1) → A) :
    hochschildChains.cast R A h (tprod R a) =
      tprod R (a ∘ (finCongr (congrArg (· + 1) h)).symm) :=
  PiTensorProduct.reindex_tprod (finCongr (congrArg (· + 1) h)) a

/-- Casting Hochschild chains along `rfl` is the identity. -/
@[simp]
theorem hochschildChains.cast_rfl {n : ℕ} (x : hochschildChains R A n) :
    hochschildChains.cast R A rfl x = x := by
  rw [hochschildChains.cast_def, finCongr_refl, PiTensorProduct.reindex_refl,
    LinearEquiv.refl_apply]

/-- The inverse of `hochschildChains.cast h` is `hochschildChains.cast h.symm`. -/
@[simp]
theorem hochschildChains.cast_symm {m n : ℕ} (h : m = n) :
    (hochschildChains.cast R A h).symm = hochschildChains.cast R A h.symm := by
  rw [hochschildChains.cast_def, PiTensorProduct.reindex_symm, finCongr_symm,
    hochschildChains.cast_def]

/-- Successive casts on Hochschild chains compose into a single cast. -/
@[simp]
theorem hochschildChains.cast_cast {l m n : ℕ} (h₁ : l = m) (h₂ : m = n)
    (x : hochschildChains R A l) :
    hochschildChains.cast R A h₂ (hochschildChains.cast R A h₁ x) =
      hochschildChains.cast R A (h₁.trans h₂) x := by
  subst h₁ h₂
  simp only [hochschildChains.cast_rfl]

/-- Composition of `hochschildChains.cast` linear equivalences. -/
@[simp]
theorem hochschildChains.cast_trans {l m n : ℕ} (h₁ : l = m) (h₂ : m = n) :
    (hochschildChains.cast R A h₁).trans (hochschildChains.cast R A h₂) =
      hochschildChains.cast R A (h₁.trans h₂) :=
  LinearEquiv.ext (hochschildChains.cast_cast h₁ h₂)

end ChainCast

section HomologyCast

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The Hochschild boundary commutes with degree casts on chains. -/
theorem hochschildBoundary_cast {m n : ℕ} (h : m = n) (y : hochschildChains R A (m + 1)) :
    hochschildBoundary R A n (hochschildChains.cast R A (congrArg (· + 1) h) y) =
      hochschildChains.cast R A h (hochschildBoundary R A m y) := by
  subst h
  rw [hochschildChains.cast_rfl, hochschildChains.cast_rfl]

/-- Degree casts preserve Hochschild cycles. -/
theorem cast_mem_hochschildCycles {m n : ℕ} (h : m = n) {x : hochschildChains R A m}
    (hx : x ∈ hochschildCycles R A m) :
    hochschildChains.cast R A h x ∈ hochschildCycles R A n := by
  subst h
  rwa [hochschildChains.cast_rfl]

/-- Degree casts preserve Hochschild boundaries. -/
theorem cast_mem_hochschildBoundaries {m n : ℕ} (h : m = n) {z : hochschildCycles R A m}
    (hz : z ∈ hochschildBoundaries R A m) :
    ⟨hochschildChains.cast R A h z.1, cast_mem_hochschildCycles h z.2⟩ ∈
      hochschildBoundaries R A n := by
  subst h
  rcases (mem_hochschildBoundaries_iff R A z).1 hz with ⟨y, hy⟩
  refine (mem_hochschildBoundaries_iff R A _).2 ⟨y, ?_⟩
  simpa only [hochschildChains.cast_rfl] using hy

namespace hochschildHomology
open TauCeti.hochschildHomology

/-- Two linear maps out of `HH_n(A)` agree once they agree on all cycle classes. -/
theorem linearMap_ext {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    {f g : hochschildHomology R A n →ₗ[R] M}
    (h : f ∘ₗ mkLinearMap R A n = g ∘ₗ mkLinearMap R A n) : f = g :=
  LinearMap.ext fun x ↦ by
    obtain ⟨z, rfl⟩ := mk_surjective n x
    simpa only [LinearMap.comp_apply, mkLinearMap_apply] using LinearMap.congr_fun h z

variable (R A) in
private def castLinearMap {m n : ℕ} (h : m = n) :
    hochschildHomology R A m →ₗ[R] hochschildHomology R A n :=
  desc
    { toFun := fun z ↦ mk ⟨hochschildChains.cast R A h z.1, cast_mem_hochschildCycles h z.2⟩
      map_add' := fun _ _ ↦ (congrArg mk (Subtype.ext (map_add _ _ _))).trans (mk_add _ _)
      map_smul' := fun r _ ↦ (congrArg mk (Subtype.ext (map_smul _ _ _))).trans (mk_smul r _) }
    fun y ↦ (mk_eq_zero_iff _).2
      ⟨hochschildChains.cast R A (congrArg (· + 1) h) y, hochschildBoundary_cast h y⟩

private lemma castLinearMap_mk {m n : ℕ} (h : m = n) (z : hochschildCycles R A m) :
    castLinearMap R A h (mk z) =
      mk ⟨hochschildChains.cast R A h z.1, cast_mem_hochschildCycles h z.2⟩ :=
  desc_mk _ _ z

variable (R A) in
/-- Reindexing linear equivalence `HH_m(A) ≃ₗ[R] HH_n(A)` induced by `hochschildChains.cast`. -/
def cast {m n : ℕ} (h : m = n) :
    hochschildHomology R A m ≃ₗ[R] hochschildHomology R A n :=
  LinearEquiv.ofLinearMap (castLinearMap R A h) (castLinearMap R A h.symm)
    (linearMap_ext (LinearMap.ext fun z ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, mkLinearMap_apply,
        LinearMap.id_apply, castLinearMap_mk, castLinearMap_mk]
      exact congrArg mk (Subtype.ext (by
        simp only [hochschildChains.cast_cast, hochschildChains.cast_rfl]))))
    (linearMap_ext (LinearMap.ext fun z ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, mkLinearMap_apply,
        LinearMap.id_apply, castLinearMap_mk, castLinearMap_mk]
      exact congrArg mk (Subtype.ext (by
        simp only [hochschildChains.cast_cast, hochschildChains.cast_rfl]))))

/-- Action of `hochschildHomology.cast` on a cycle class. -/
@[simp, grind =]
theorem cast_mk {m n : ℕ} (h : m = n) (z : hochschildCycles R A m) :
    cast R A h (mk z) = mk ⟨hochschildChains.cast R A h z.1, cast_mem_hochschildCycles h z.2⟩ :=
  castLinearMap_mk h z

/-- Casting Hochschild homology along `rfl` is the identity. -/
@[simp]
theorem cast_rfl {n : ℕ} (x : hochschildHomology R A n) : cast R A rfl x = x := by
  obtain ⟨z, rfl⟩ := mk_surjective n x
  rw [cast_mk]
  exact congrArg mk (Subtype.ext (hochschildChains.cast_rfl z.1))

/-- The inverse of `hochschildHomology.cast h` is `hochschildHomology.cast h.symm`. -/
@[simp]
theorem cast_symm {m n : ℕ} (h : m = n) : (cast R A h).symm = cast R A h.symm := (rfl)

/-- Successive casts on Hochschild homology compose into a single cast. -/
@[simp]
theorem cast_cast {l m n : ℕ} (h₁ : l = m) (h₂ : m = n) (x : hochschildHomology R A l) :
    cast R A h₂ (cast R A h₁ x) = cast R A (h₁.trans h₂) x := by
  obtain ⟨z, rfl⟩ := mk_surjective l x
  simp only [cast_mk]
  exact congrArg mk (Subtype.ext (hochschildChains.cast_cast h₁ h₂ z.1))

/-- Composition of `hochschildHomology.cast` linear equivalences. -/
@[simp]
theorem cast_trans {l m n : ℕ} (h₁ : l = m) (h₂ : m = n) :
    (cast R A h₁).trans (cast R A h₂) = cast R A (h₁.trans h₂) :=
  LinearEquiv.ext (cast_cast h₁ h₂)

end hochschildHomology
end HomologyCast

/-! ### Chain-level cap product -/

section ChainCapProduct

private lemma update_cons_zero {A : Type*} {d : ℕ} (x y : A) (tail : Fin d → A) :
    Function.update (Fin.cons x tail : Fin (d + 1) → A) 0 y =
      (Fin.cons y tail : Fin (d + 1) → A) := by
  funext i
  cases i using Fin.cases with
  | zero => simp only [Function.update_self, Fin.cons_zero]
  | succ j => simp only [Function.update_of_ne (Fin.succ_ne_zero j), Fin.cons_succ]

private lemma update_cons_succ {A : Type*} {d : ℕ} (x : A) (tail : Fin d → A) (l₀ : Fin d)
    (y : A) :
    Function.update (Fin.cons x tail : Fin (d + 1) → A) l₀.succ y =
      (Fin.cons x (Function.update tail l₀ y) : Fin (d + 1) → A) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [Function.update_of_ne (Fin.succ_ne_zero l₀).symm]; rfl
  | succ l => simp only [Function.update_apply, Fin.cons_succ, Fin.succ_inj]

private lemma update_zero_castAdd_succ {A : Type*} {j d : ℕ} [DecidableEq (Fin (j + d + 1))]
    (a : Fin (j + d + 1) → A) (z : A) :
    (fun k : Fin j ↦ Function.update a 0 z (Fin.castAdd d k).succ) =
      fun k : Fin j ↦ a (Fin.castAdd d k).succ :=
  funext fun _ ↦ Function.update_of_ne (Fin.succ_ne_zero _) _ _

private lemma update_zero_natAdd_succ {A : Type*} {j d : ℕ} [DecidableEq (Fin (j + d + 1))]
    (a : Fin (j + d + 1) → A) (z : A) :
    (fun l : Fin d ↦ Function.update a 0 z (Fin.natAdd j l).succ) =
      fun l : Fin d ↦ a (Fin.natAdd j l).succ :=
  funext fun _ ↦ Function.update_of_ne (Fin.succ_ne_zero _) _ _

private lemma update_succ_castAdd_of_lt {A : Type*} {j d : ℕ} [DecidableEq (Fin (j + d + 1))]
    (a : Fin (j + d + 1) → A) {q : Fin (j + d)} (hq : q.1 < j) (z : A) :
    (fun k : Fin j ↦ Function.update a q.succ z (Fin.castAdd d k).succ) =
      Function.update (fun k : Fin j ↦ a (Fin.castAdd d k).succ) ⟨q.1, hq⟩ z := by
  funext k
  simp only [Function.update_apply]
  split_ifs <;> simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castAdd] at * <;> omega

private lemma update_succ_natAdd_of_lt {A : Type*} {j d : ℕ} [DecidableEq (Fin (j + d + 1))]
    (a : Fin (j + d + 1) → A) {q : Fin (j + d)} (hq : q.1 < j) (z : A) :
    (fun l : Fin d ↦ Function.update a q.succ z (Fin.natAdd j l).succ) =
      fun l : Fin d ↦ a (Fin.natAdd j l).succ :=
  funext fun l ↦ Function.update_of_ne (fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_natAdd] at hv
    omega) _ _

private lemma update_succ_castAdd_of_not_lt {A : Type*} {j d : ℕ} [DecidableEq (Fin (j + d + 1))]
    (a : Fin (j + d + 1) → A) {q : Fin (j + d)} (hq : ¬ q.1 < j) (z : A) :
    (fun k : Fin j ↦ Function.update a q.succ z (Fin.castAdd d k).succ) =
      fun k : Fin j ↦ a (Fin.castAdd d k).succ :=
  funext fun k ↦ Function.update_of_ne (fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castAdd] at hv
    omega) _ _

private lemma update_succ_natAdd_of_not_lt {A : Type*} {j d : ℕ} [DecidableEq (Fin (j + d + 1))]
    (a : Fin (j + d + 1) → A) {q : Fin (j + d)} (hq : ¬ q.1 < j) (z : A) :
    (fun l : Fin d ↦ Function.update a q.succ z (Fin.natAdd j l).succ) =
      Function.update (fun l : Fin d ↦ a (Fin.natAdd j l).succ) ⟨q.1 - j, by omega⟩ z := by
  funext l
  simp only [Function.update_apply]
  split_ifs <;> simp only [Fin.ext_iff, Fin.val_succ, Fin.val_natAdd] at * <;> omega

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

private def consZeroTprod {d : ℕ} (tail : Fin d → A) : A →ₗ[R] hochschildChains R A d where
  toFun x := tprod R (Fin.cons x tail)
  map_add' x y := by
    have h := (tprod R).map_update_add (Fin.cons (0 : A) tail : Fin (d + 1) → A) 0 x y
    simpa only [update_cons_zero] using h
  map_smul' r x := by
    have h := (tprod R).map_update_smul (Fin.cons (0 : A) tail : Fin (d + 1) → A) 0 r x
    simpa only [update_cons_zero, RingHom.id_apply] using h

private def hochschildCapProdMultilinear (j d : ℕ)
    (φ : (Fin j → A) →ₘₗ[R] A) :
    (Fin (j + d + 1) → A) →ₘₗ[R] hochschildChains R A d where
  toFun a :=
    tprod R (Fin.cons (a 0 * φ (fun k ↦ a (Fin.castAdd d k).succ))
      (fun l ↦ a (Fin.natAdd j l).succ))
  map_update_add' := by
    intro inst a p x y
    cases Subsingleton.elim inst (instDecidableEqFin (j + d + 1))
    cases p using Fin.cases with
    | zero =>
      simp only [Function.update_self, update_zero_castAdd_succ, update_zero_natAdd_succ, add_mul]
      exact (consZeroTprod R A _).map_add _ _
    | succ q =>
      simp only [Function.update_of_ne (Fin.succ_ne_zero q).symm]
      by_cases hq : q.1 < j
      · simp only [update_succ_castAdd_of_lt a hq, update_succ_natAdd_of_lt a hq,
          φ.map_update_add, mul_add]
        exact (consZeroTprod R A _).map_add _ _
      · simp only [update_succ_castAdd_of_not_lt a hq, update_succ_natAdd_of_not_lt a hq]
        have h := (tprod R).map_update_add
          (Fin.cons (a 0 * φ (fun k ↦ a (Fin.castAdd d k).succ))
            (fun l ↦ a (Fin.natAdd j l).succ) : Fin (d + 1) → A)
          (⟨q.1 - j, by omega⟩ : Fin d).succ x y
        simpa only [update_cons_succ] using h
  map_update_smul' := by
    intro inst a p r x
    cases Subsingleton.elim inst (instDecidableEqFin (j + d + 1))
    cases p using Fin.cases with
    | zero =>
      simp only [Function.update_self, update_zero_castAdd_succ, update_zero_natAdd_succ,
        smul_mul_assoc]
      exact (consZeroTprod R A _).map_smul r _
    | succ q =>
      simp only [Function.update_of_ne (Fin.succ_ne_zero q).symm]
      by_cases hq : q.1 < j
      · simp only [update_succ_castAdd_of_lt a hq, update_succ_natAdd_of_lt a hq,
          φ.map_update_smul, mul_smul_comm]
        exact (consZeroTprod R A _).map_smul r _
      · simp only [update_succ_castAdd_of_not_lt a hq, update_succ_natAdd_of_not_lt a hq]
        have h := (tprod R).map_update_smul
          (Fin.cons (a 0 * φ (fun k ↦ a (Fin.castAdd d k).succ))
            (fun l ↦ a (Fin.natAdd j l).succ) : Fin (d + 1) → A)
          (⟨q.1 - j, by omega⟩ : Fin d).succ r x
        simpa only [update_cons_succ] using h

private def hochschildCapProdFlip (j d : ℕ) :
    ((Fin j → A) →ₘₗ[R] A) →ₗ[R]
      hochschildChains R A (j + d) →ₗ[R] hochschildChains R A d where
  toFun φ := PiTensorProduct.lift (hochschildCapProdMultilinear R A j d φ)
  map_add' _ _ := by
    apply PiTensorProduct.ext; ext a
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, PiTensorProduct.lift.tprod,
      hochschildCapProdMultilinear, MultilinearMap.coe_mk, add_apply, mul_add]
    exact (consZeroTprod R A _).map_add _ _
  map_smul' r _ := by
    apply PiTensorProduct.ext; ext a
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, RingHom.id_apply,
      PiTensorProduct.lift.tprod, hochschildCapProdMultilinear, MultilinearMap.coe_mk,
      smul_apply, mul_smul_comm]
    exact (consZeroTprod R A _).map_smul r _

/-- The chain-level Hochschild cap product `C_{j+d}(A) →ₗ[R] C^j(A, A) →ₗ[R] C_d(A)`, given on
pure tensors by `(a₀ ⊗ a₁ ⊗ ⋯ ⊗ a_{j+d}) ⌢ φ = (a₀ φ(a₁, …, aⱼ)) ⊗ a_{j+1} ⊗ ⋯ ⊗ a_{j+d}`. -/
def hochschildCapProd (j d : ℕ) :
    hochschildChains R A (j + d) →ₗ[R] ((Fin j → A) →ₘₗ[R] A) →ₗ[R] hochschildChains R A d :=
  (hochschildCapProdFlip R A j d).flip

variable {R A}

/-- Explicit pure-tensor formula characterizing `Hochschild.hochschildCapProd`. -/
theorem hochschildCapProd_def {j d : ℕ} (a : Fin (j + d + 1) → A)
    (φ : (Fin j → A) →ₘₗ[R] A) :
    hochschildCapProd R A j d (tprod R a) φ =
      tprod R (Fin.cons (a 0 * φ (fun k ↦ a (Fin.castAdd d k).succ))
        (fun l ↦ a (Fin.natAdd j l).succ)) :=
  PiTensorProduct.lift.tprod a

/-- Evaluation of `Hochschild.hochschildCapProd` on a pure tensor. -/
@[simp, grind =]
theorem hochschildCapProd_tprod {j d : ℕ} (a : Fin (j + d + 1) → A)
    (φ : (Fin j → A) →ₘₗ[R] A) :
    hochschildCapProd R A j d (tprod R a) φ =
      tprod R (Fin.cons (a 0 * φ (fun k ↦ a (Fin.castAdd d k).succ))
        (fun l ↦ a (Fin.natAdd j l).succ)) :=
  hochschildCapProd_def a φ

/-- Degree-`0` evaluation of `Hochschild.hochschildCapProd` on a pure tensor. -/
theorem hochschildCapProd_zero_tprod {j : ℕ} (a : Fin (j + 1) → A)
    (φ : (Fin j → A) →ₘₗ[R] A) :
    hochschildCapProd R A j 0 (tprod R a) φ =
      tprod R ![a 0 * φ (fun k ↦ a k.succ)] := by
  rw [hochschildCapProd_tprod]
  congr 1
  funext i
  fin_cases i
  rfl

/-- Evaluation of the degree-`0` cap product under `PiTensorProduct.subsingletonEquiv`. -/
theorem subsingletonEquiv_hochschildCapProd_zero_tprod {j : ℕ} (a : Fin (j + 1) → A)
    (φ : (Fin j → A) →ₘₗ[R] A) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) (hochschildCapProd R A j 0 (tprod R a) φ) =
      a 0 * φ (fun k ↦ a k.succ) := by
  rw [hochschildCapProd_zero_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod]
  rfl

/-- Chain-level unitality: capping with the constant degree-`0` cochain `1` is the degree cast
`hochschildChains.cast R A (Nat.zero_add d)`. -/
theorem hochschildCapProd_one {d : ℕ} (x : hochschildChains R A (0 + d)) :
    hochschildCapProd R A 0 d x
        (MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) (1 : A)) =
      hochschildChains.cast R A (Nat.zero_add d) x := by
  refine PiTensorProduct.induction_on x (fun r a ↦ ?_) (fun x y hx hy ↦ by
    rw [map_add, LinearMap.add_apply, map_add, hx, hy])
  rw [map_smul, LinearMap.smul_apply, map_smul, hochschildCapProd_tprod,
    hochschildChains.cast_tprod]
  congr 2
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, MultilinearMap.constOfIsEmpty_apply, Function.const_apply, mul_one,
      Function.comp_apply]
    exact congrArg a (Fin.ext rfl)
  | succ l =>
    simp only [Fin.cons_succ, Function.comp_apply]
    refine congrArg a (Fin.ext ?_)
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_natAdd, zero_add]

/-- Chain-level right-module associativity of the cap product with the cup product:
`x ⌢ (φ ⌣ ψ) = (x ⌢ φ) ⌢ ψ`. -/
theorem hochschildCapProd_cupProd {i j d : ℕ} (x : hochschildChains R A (i + j + d))
    (φ : (Fin i → A) →ₘₗ[R] A) (ψ : (Fin j → A) →ₘₗ[R] A) :
    hochschildCapProd R A (i + j) d x (hochschildCupProd i j φ ψ) =
      hochschildCapProd R A j d
        (hochschildCapProd R A i (j + d)
          (hochschildChains.cast R A (Nat.add_assoc i j d) x) φ) ψ := by
  refine PiTensorProduct.induction_on x (fun r a ↦ ?_) (fun x y hx hy ↦ by
    simp only [map_add, LinearMap.add_apply, hx, hy])
  simp only [map_smul, LinearMap.smul_apply, hochschildChains.cast_tprod, hochschildCapProd_tprod,
    hochschildCupProd_apply]
  congr 2
  funext t
  cases t using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply, mul_assoc]
    refine congrArg₂ (· * ·) (congrArg a (Fin.ext rfl))
      (congrArg₂ (· * ·) (congrArg φ (funext fun _ ↦ congrArg a (Fin.ext rfl)))
        (congrArg ψ (funext fun l ↦ congrArg a (Fin.ext ?_))))
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_natAdd,
      Fin.val_castAdd]
  | succ m =>
    simp only [Fin.cons_succ, Function.comp_apply]
    refine congrArg a (Fin.ext ?_)
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_natAdd]
    omega

end ChainCapProduct

/-! ### Boundary identity and descent to homology -/

section BoundaryIdentity

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma capProd_hochschildFace_zero {j d : ℕ} (a : Fin (j + d + 2) → A)
    (φ : (Fin j → A) →ₘₗ[R] A) :
    (Fin.cons ((hochschildFace (0 : Fin (j + d + 1)).castSucc a) 0 *
        φ (fun k ↦ hochschildFace (0 : Fin (j + d + 1)).castSucc a (Fin.castAdd d k).succ))
      (fun l ↦ hochschildFace (0 : Fin (j + d + 1)).castSucc a (Fin.natAdd j l).succ) :
        Fin (d + 1) → A) =
      Fin.cons (a 0 * a 1 * φ (Fin.tail (fun r : Fin (j + 1) ↦ a ⟨r.1 + 1, by omega⟩)))
        (fun l : Fin d ↦ a ⟨j + l.1 + 2, by omega⟩) := by
  funext t
  cases t using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, hochschildFace_castSucc]
    refine congrArg₂ (· * ·) ?_ (congrArg φ (funext fun k ↦ ?_))
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]
      exact congrArg₂ (· * ·) (congrArg a (Fin.ext rfl)) (congrArg a (Fin.ext rfl))
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ ?_]
      · exact congrArg a (Fin.ext rfl)
      · simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_succ, Fin.val_castAdd]; omega
  | succ l =>
    simp only [Fin.cons_succ, hochschildFace_castSucc]
    rw [Fin.contractNth_apply_of_gt _ _ _ _ ?_]
    · exact congrArg a (Fin.ext (by simp only [Fin.val_succ, Fin.val_natAdd]))
    · simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_succ, Fin.val_natAdd]; omega

private lemma capProd_hochschildFace_left {j d : ℕ} (a : Fin (j + d + 2) → A)
    (φ : (Fin j → A) →ₘₗ[R] A) (r : Fin j) :
    (Fin.cons ((hochschildFace (Fin.castAdd d r).succ.castSucc a) 0 *
        φ (fun k ↦ hochschildFace (Fin.castAdd d r).succ.castSucc a (Fin.castAdd d k).succ))
      (fun l ↦ hochschildFace (Fin.castAdd d r).succ.castSucc a (Fin.natAdd j l).succ) :
        Fin (d + 1) → A) =
      Fin.cons (a 0 * φ (Fin.contractNth r.castSucc (· * ·)
        (fun s : Fin (j + 1) ↦ a ⟨s.1 + 1, by omega⟩)))
        (fun l : Fin d ↦ a ⟨j + l.1 + 2, by omega⟩) := by
  funext t
  cases t using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, hochschildFace_castSucc]
    refine congrArg₂ (· * ·) ?_ (congrArg φ (funext fun k ↦ ?_))
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ ?_]
      · exact congrArg a (Fin.ext rfl)
      · simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_succ, Fin.val_castAdd]; omega
    · dsimp only [Fin.contractNth]
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_castAdd] at * <;> try omega
      · exact congrArg a (Fin.ext rfl)
      · exact congrArg₂ (· * ·) (congrArg a (Fin.ext rfl)) (congrArg a (Fin.ext rfl))
      · exact congrArg a (Fin.ext rfl)
  | succ l =>
    simp only [Fin.cons_succ, hochschildFace_castSucc]
    rw [Fin.contractNth_apply_of_gt _ _ _ _ ?_]
    · exact congrArg a (Fin.ext (by simp only [Fin.val_succ, Fin.val_natAdd]))
    · simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_castAdd, Fin.val_natAdd]; omega

private lemma capProd_hochschildFace_right {j d : ℕ} (a : Fin (j + d + 2) → A)
    (φ : (Fin j → A) →ₘₗ[R] A) (m : Fin d) :
    Fin.cons ((hochschildFace (Fin.natAdd j m).succ.castSucc a) 0 *
        φ (fun k ↦ hochschildFace (Fin.natAdd j m).succ.castSucc a (Fin.castAdd d k).succ))
      (fun l ↦ hochschildFace (Fin.natAdd j m).succ.castSucc a (Fin.natAdd j l).succ) =
      hochschildFace m.castSucc.succ
        (Fin.cons (a 0 * φ (fun k : Fin j ↦ a (Fin.castAdd (d + 1) k).succ))
          (fun l : Fin (d + 1) ↦ a (Fin.natAdd j l).succ)) := by
  rw [Fin.succ_castSucc, hochschildFace_castSucc]
  funext t
  cases t using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, hochschildFace_castSucc]
    rw [Fin.contractNth_apply_of_lt _ _ _ _ ?_, Fin.contractNth_apply_of_lt _ _ _ _ ?_]
    · simp only [Fin.castSucc_zero, Fin.cons_zero]
      refine congrArg₂ (· * ·) (congrArg a (Fin.ext rfl)) (congrArg φ (funext fun k ↦ ?_))
      rw [Fin.contractNth_apply_of_lt _ _ _ _ ?_]
      · exact congrArg a (Fin.ext rfl)
      · simp only [Fin.val_succ, Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd]; omega
    · simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_succ]; omega
    · simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_succ, Fin.val_natAdd]; omega
  | succ l =>
    simp only [Fin.cons_succ, hochschildFace_castSucc]
    dsimp only [Fin.contractNth]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_natAdd] at * <;> try omega
    · simp only [Fin.castSucc_succ, Fin.cons_succ]
      exact congrArg a (Fin.ext (by simp only [Fin.val_succ, Fin.val_natAdd, Fin.val_castSucc]))
    · simp only [Fin.castSucc_succ, Fin.cons_succ]
      exact congrArg₂ (· * ·)
        (congrArg a (Fin.ext (by simp only [Fin.val_succ, Fin.val_natAdd, Fin.val_castSucc])))
        (congrArg a (Fin.ext (by simp only [Fin.val_succ, Fin.val_natAdd]; omega)))
    · simp only [Fin.cons_succ]
      exact congrArg a (Fin.ext (by simp only [Fin.val_succ, Fin.val_natAdd]; omega))

private lemma capProd_hochschildFace_last {j d : ℕ} (a : Fin (j + d + 2) → A)
    (φ : (Fin j → A) →ₘₗ[R] A) :
    Fin.cons ((hochschildFace (Fin.last (j + d + 1)) a) 0 *
        φ (fun k ↦ hochschildFace (Fin.last (j + d + 1)) a (Fin.castAdd d k).succ))
      (fun l ↦ hochschildFace (Fin.last (j + d + 1)) a (Fin.natAdd j l).succ) =
      hochschildFace (Fin.last (d + 1))
        (Fin.cons (a 0 * φ (fun k : Fin j ↦ a (Fin.castAdd (d + 1) k).succ))
          (fun l : Fin (d + 1) ↦ a (Fin.natAdd j l).succ)) := by
  funext t
  cases t using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, hochschildFace_last, Fin.cons_succ, mul_assoc]
    refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) rfl (congrArg φ (funext fun _ ↦ ?_)))
    · rw [← Fin.succ_last (n := d), Fin.cons_succ]
      exact congrArg a (Fin.ext (by simp only [Fin.val_last, Fin.val_succ, Fin.val_natAdd]))
    · exact congrArg a (Fin.ext rfl)
  | succ l =>
    simp only [Fin.cons_succ, hochschildFace_last]
    exact congrArg a (Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_natAdd]))

private lemma hochschildFace_zero_capProd_tuple {j d : ℕ} (a : Fin (j + d + 2) → A)
    (φ : (Fin j → A) →ₘₗ[R] A) :
    hochschildFace (0 : Fin (d + 2))
        (Fin.cons (a 0 * φ (fun k : Fin j ↦ a (Fin.castAdd (d + 1) k).succ))
          (fun l : Fin (d + 1) ↦ a (Fin.natAdd j l).succ)) =
      Fin.cons
        (a 0 * φ (Fin.init (fun r : Fin (j + 1) ↦ a ⟨r.1 + 1, by omega⟩)) * a ⟨j + 1, by omega⟩)
        (fun l : Fin d ↦ a ⟨j + l.1 + 2, by omega⟩) := by
  change hochschildFace (0 : Fin (d + 1)).castSucc _ = _
  rw [hochschildFace_castSucc]
  funext t
  cases t using Fin.cases with
  | zero =>
    rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.cons_zero]
    refine congrArg₂ (· * ·)
      (congrArg (a 0 * ·) (congrArg φ (funext fun _ ↦ congrArg a (Fin.ext rfl)))) ?_
    change (Fin.cons _ (fun l : Fin (d + 1) ↦ a (Fin.natAdd j l).succ) : Fin (d + 2) → A)
      (0 : Fin (d + 1)).succ = _
    rw [Fin.cons_succ]
    exact congrArg a (Fin.ext (by simp only [Fin.val_succ, Fin.val_natAdd, Fin.val_zero, add_zero]))
  | succ l =>
    rw [Fin.contractNth_apply_of_gt _ _ _ _ ?_]
    · simp only [Fin.cons_succ]
      exact congrArg a (Fin.ext (by simp only [Fin.val_succ, Fin.val_natAdd]; omega))
    · simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_succ]; omega

/-- Chain-level boundary identity for the Hochschild cap product:
`b_{j+d}(y) ⌢ φ = y ⌢ δφ + (-1)^j • b_d(y ⌢ φ)`. -/
theorem hochschildCapProd_hochschildBoundary {j d : ℕ}
    (y : hochschildChains R A (j + d + 1)) (φ : (Fin j → A) →ₘₗ[R] A) :
    hochschildCapProd R A j d (hochschildBoundary R A (j + d) y) φ =
      hochschildCapProd R A (j + 1) d
          (hochschildChains.cast R A (by omega : j + d + 1 = (j + 1) + d) y)
          (hochschildBimoduleCoboundary R A A j φ) +
        (-1 : ℤ) ^ j • hochschildBoundary R A d (hochschildCapProd R A j (d + 1) y φ) := by
  refine PiTensorProduct.induction_on y (fun r a ↦ ?_) (fun y₁ y₂ h₁ h₂ ↦ by
    simp only [map_add, LinearMap.add_apply, h₁, h₂, zsmul_add]
    abel)
  simp only [map_smul, LinearMap.smul_apply]
  rw [smul_comm ((-1 : ℤ) ^ j) r, ← smul_add]
  refine congrArg (r • ·) ?_
  let aFront : Fin (j + 1) → A := fun s ↦ a ⟨s.1 + 1, by omega⟩
  let aTail : Fin d → A := fun l ↦ a ⟨j + l.1 + 2, by omega⟩
  let w : Fin (d + 2) → A :=
    Fin.cons (a 0 * φ (fun k : Fin j ↦ a (Fin.castAdd (d + 1) k).succ))
      (fun l : Fin (d + 1) ↦ a (Fin.natAdd j l).succ)
  -- Step 1: Decompose `b_{j+d}(tprod R a) ⌢ φ` across `0`, `Fin j`, `Fin d`, and `last`.
  have hL : hochschildCapProd R A j d (hochschildBoundary R A (j + d) (tprod R a)) φ =
      tprod R (Fin.cons (a 0 * a 1 * φ (Fin.tail aFront)) aTail) +
        (∑ r : Fin j, (-1 : ℤ) ^ ((r : ℕ) + 1) •
            tprod R (Fin.cons (a 0 * φ (Fin.contractNth r.castSucc (· * ·) aFront)) aTail) +
          ∑ m : Fin d, (-1 : ℤ) ^ (j + (m : ℕ) + 1) •
            tprod R (hochschildFace m.castSucc.succ w)) +
        (-1 : ℤ) ^ (j + d + 1) • tprod R (hochschildFace (Fin.last (d + 1)) w) := by
    rw [hochschildBoundary_tprod]
    change hochschildCapProdFlip R A j d φ
      (∑ i : Fin (j + d + 2), (-1 : ℤ) ^ (i : ℕ) • tprod R (hochschildFace i a)) = _
    rw [map_sum]
    simp only [map_zsmul]
    change ∑ i : Fin (j + d + 2),
      (-1 : ℤ) ^ (i : ℕ) • hochschildCapProd R A j d (tprod R (hochschildFace i a)) φ = _
    simp only [hochschildCapProd_tprod]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_add]
    simp only [Fin.val_castSucc, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, Fin.val_castAdd,
      Fin.val_natAdd, Fin.val_last]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)) ?_
    · exact congrArg (tprod R) (capProd_hochschildFace_zero a φ)
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact congrArg _ (congrArg (tprod R) (capProd_hochschildFace_left a φ r))
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      exact congrArg _ (congrArg (tprod R) (capProd_hochschildFace_right a φ m))
    · exact congrArg _ (congrArg (tprod R) (capProd_hochschildFace_last a φ))
  -- Step 2: Expand `cast (tprod R a) ⌢ δφ` into leading, middle, and boundary-interface terms.
  have hR1 : hochschildCapProd R A (j + 1) d
        (hochschildChains.cast R A (by omega : j + d + 1 = (j + 1) + d) (tprod R a))
        (hochschildBimoduleCoboundary R A A j φ) =
      tprod R (Fin.cons (a 0 * a 1 * φ (Fin.tail aFront)) aTail) +
        ∑ r : Fin j, (-1 : ℤ) ^ ((r : ℕ) + 1) •
          tprod R (Fin.cons (a 0 * φ (Fin.contractNth r.castSucc (· * ·) aFront)) aTail) +
        (-1 : ℤ) ^ (j + 1) •
          tprod R (Fin.cons (a 0 * φ (Fin.init aFront) * a ⟨j + 1, by omega⟩) aTail) := by
    rw [hochschildChains.cast_tprod, hochschildCapProd_tprod]
    have hfront :
        (fun s : Fin (j + 1) ↦
          (a ∘ (finCongr (congrArg (· + 1) (by omega : j + d + 1 = (j + 1) + d))).symm)
            (Fin.castAdd d s).succ) = aFront :=
      funext fun _ ↦ congrArg a (Fin.ext rfl)
    have htail :
        (fun l : Fin d ↦
          (a ∘ (finCongr (congrArg (· + 1) (by omega : j + d + 1 = (j + 1) + d))).symm)
            (Fin.natAdd (j + 1) l).succ) = aTail :=
      funext fun l ↦ congrArg a (Fin.ext (by
        simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_natAdd]
        omega))
    have h0 :
        (a ∘ (finCongr (congrArg (· + 1) (by omega : j + d + 1 = (j + 1) + d))).symm) 0 = a 0 :=
      congrArg a (Fin.ext rfl)
    rw [hfront, htail, h0, hochschildBimoduleCoboundary_apply_eq_add_sum_add]
    simp only [smul_eq_mul, op_smul_eq_mul, mul_add, Finset.mul_sum, mul_smul_comm]
    change consZeroTprod R A aTail _ = _
    simp only [map_add, map_sum, map_zsmul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun _ _ ↦ rfl)) ?_
    · change tprod R (Fin.cons (a 0 * (aFront 0 * φ (Fin.tail aFront))) aTail : Fin (d + 1) → A) = _
      rw [← mul_assoc]
      exact congrArg (fun x ↦ tprod R (Fin.cons (a 0 * x * φ (Fin.tail aFront)) aTail :
          Fin (d + 1) → A)) (congrArg a (Fin.ext rfl))
    · change (-1 : ℤ) ^ (j + 1) •
        tprod R (Fin.cons (a 0 * (φ (Fin.init aFront) * aFront (Fin.last j))) aTail :
          Fin (d + 1) → A) = _
      rw [← mul_assoc]
      exact congrArg
        (fun x ↦ (-1 : ℤ) ^ (j + 1) • tprod R (Fin.cons (a 0 * φ (Fin.init aFront) * x) aTail :
          Fin (d + 1) → A))
        (congrArg a (Fin.ext (by simp only [Fin.val_last])))
  -- Step 3: Expand `(-1)^j • b_d(tprod R a ⌢ φ)` into the opposite interface term and tail faces.
  have hR2 : (-1 : ℤ) ^ j •
        hochschildBoundary R A d (hochschildCapProd R A j (d + 1) (tprod R a) φ) =
      (-1 : ℤ) ^ j •
          tprod R (Fin.cons (a 0 * φ (Fin.init aFront) * a ⟨j + 1, by omega⟩) aTail) +
        ∑ m : Fin d, (-1 : ℤ) ^ (j + (m : ℕ) + 1) •
          tprod R (hochschildFace m.castSucc.succ w) +
        (-1 : ℤ) ^ (j + d + 1) • tprod R (hochschildFace (Fin.last (d + 1)) w) := by
    rw [hochschildCapProd_tprod, hochschildBoundary_tprod]
    change (-1 : ℤ) ^ j • ∑ s : Fin (d + 2), (-1 : ℤ) ^ (s : ℕ) • tprod R (hochschildFace s w) = _
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
    rw [zsmul_add, zsmul_add, ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · exact congrArg _ (congrArg (tprod R) (hochschildFace_zero_capProd_tuple a φ))
    · rw [← zsmulAddGroupHom_apply, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [zsmulAddGroupHom_apply, smul_smul, ← pow_add,
        show j + ((m : ℕ) + 1) = j + (m : ℕ) + 1 by omega]
    · rw [smul_smul, ← pow_add, Fin.succ_last, show j + (d + 1) = j + d + 1 by omega]
  -- Step 4: Cancel the opposite `(-1)^(j+1)` and `(-1)^j` interface terms.
  have hcancel :
      (-1 : ℤ) ^ (j + 1) •
          tprod R (Fin.cons (a 0 * φ (Fin.init aFront) * a ⟨j + 1, by omega⟩) aTail :
            Fin (d + 1) → A) +
        (-1 : ℤ) ^ j •
          tprod R (Fin.cons (a 0 * φ (Fin.init aFront) * a ⟨j + 1, by omega⟩) aTail :
            Fin (d + 1) → A) = 0 := by
    rw [pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  rw [hL, hR1, hR2, ← add_zero (_ + (_ + _) + _), ← hcancel]
  abel

/-- The cap product of a Hochschild `(j + d)`-cycle with a Hochschild `j`-cocycle is a Hochschild
`d`-cycle. -/
theorem hochschildCapProd_mem_cycles {j d : ℕ} {x : hochschildChains R A (j + d)}
    {φ : (Fin j → A) →ₘₗ[R] A}
    (hx : x ∈ hochschildCycles R A (j + d))
    (hφ : φ ∈ hochschildBimoduleCocycles R A A j) :
    hochschildCapProd R A j d x φ ∈ hochschildCycles R A d := by
  cases d with
  | zero => rw [hochschildCycles_zero]; trivial
  | succ m =>
    change x ∈ hochschildCycles R A ((j + m) + 1) at hx
    rw [hochschildCycles_succ, LinearMap.mem_ker] at hx ⊢
    rw [mem_hochschildBimoduleCocycles_iff] at hφ
    have hbd := hochschildCapProd_hochschildBoundary (j := j) (d := m) x φ
    rw [hx, hφ, map_zero, LinearMap.zero_apply, map_zero, zero_add] at hbd
    have hmul := congrArg (((-1 : ℤ) ^ j) • ·) hbd.symm
    rw [smul_smul, ← pow_add, ← two_mul, (even_two_mul j).neg_one_pow, one_smul, zsmul_zero] at hmul
    exact hmul

/-- The cap product of a Hochschild `(j + d)`-boundary with a Hochschild `j`-cocycle is a
Hochschild `d`-boundary. -/
theorem hochschildCapProd_mem_boundaries_left {j d : ℕ}
    {z : hochschildCycles R A (j + d)} {φ : (Fin j → A) →ₘₗ[R] A}
    (hz : z ∈ hochschildBoundaries R A (j + d))
    (hφ : φ ∈ hochschildBimoduleCocycles R A A j) :
    ⟨hochschildCapProd R A j d z.1 φ, hochschildCapProd_mem_cycles z.2 hφ⟩ ∈
      hochschildBoundaries R A d := by
  rcases (mem_hochschildBoundaries_iff R A z).1 hz with ⟨y, hy⟩
  rw [mem_hochschildBimoduleCocycles_iff] at hφ
  refine (mem_hochschildBoundaries_iff R A _).2
    ⟨(-1 : ℤ) ^ j • hochschildCapProd R A j (d + 1) y φ, ?_⟩
  have hbd := hochschildCapProd_hochschildBoundary (j := j) (d := d) y φ
  rw [hy, hφ, map_zero, zero_add] at hbd
  rw [map_zsmul]
  exact hbd.symm

/-- The cap product of a Hochschild `(j + d)`-cycle with a Hochschild `j`-coboundary is a
Hochschild `d`-boundary. -/
theorem hochschildCapProd_mem_boundaries_right {j d : ℕ}
    {z : hochschildCycles R A (j + d)} {φ : (Fin j → A) →ₘₗ[R] A}
    (hφ : φ ∈ hochschildBimoduleCoboundaries R A A j) :
    ⟨hochschildCapProd R A j d z.1 φ,
      hochschildCapProd_mem_cycles z.2 (hochschildBimoduleCoboundaries_le_cocycles R A A j hφ)⟩ ∈
        hochschildBoundaries R A d := by
  cases j with
  | zero =>
    rw [hochschildBimoduleCoboundaries_zero, Submodule.mem_bot] at hφ
    subst hφ
    exact (mem_hochschildBoundaries_iff R A _).2 ⟨0, by simp only [map_zero]⟩
  | succ m =>
    rcases (mem_hochschildBimoduleCoboundaries_succ_iff).1 hφ with ⟨ψ, rfl⟩
    let y : hochschildChains R A (m + d + 1) :=
      hochschildChains.cast R A (by omega : (m + 1) + d = m + d + 1) z.1
    have hy : hochschildBoundary R A (m + d) y = 0 := by
      have hcyc := cast_mem_hochschildCycles (by omega : (m + 1) + d = m + d + 1) z.2
      rwa [hochschildCycles_succ, LinearMap.mem_ker] at hcyc
    have hbd := hochschildCapProd_hochschildBoundary (j := m) (d := d) y ψ
    have hcast : hochschildChains.cast R A (by omega : m + d + 1 = (m + 1) + d) y = z.1 := by
      simp only [y, hochschildChains.cast_cast, hochschildChains.cast_rfl]
    rw [hy, map_zero, LinearMap.zero_apply, hcast] at hbd
    refine (mem_hochschildBoundaries_iff R A _).2
      ⟨-((-1 : ℤ) ^ m • hochschildCapProd R A m (d + 1) y ψ), ?_⟩
    rw [map_neg, map_zsmul]
    exact (eq_neg_of_add_eq_zero_left hbd.symm).symm

end BoundaryIdentity

/-! ### Homology-level cap product and module laws -/

section HomologyCapProduct

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

namespace hochschildHomology
open TauCeti.hochschildHomology

private def capProdCycles (j d : ℕ) :
    hochschildCycles R A (j + d) →ₗ[R]
      hochschildBimoduleCocycles R A A j →ₗ[R] hochschildHomology R A d :=
  LinearMap.mk₂ R
    (fun z φ ↦ mk ⟨hochschildCapProd R A j d z.1 φ.1, hochschildCapProd_mem_cycles z.2 φ.2⟩)
    (fun _ _ _ ↦ (congrArg mk (Subtype.ext (by
      simp only [Submodule.coe_add, map_add, LinearMap.add_apply]))).trans (mk_add _ _))
    (fun r _ _ ↦ (congrArg mk (Subtype.ext (by
      simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply]))).trans (mk_smul r _))
    (fun _ _ _ ↦ (congrArg mk (Subtype.ext (map_add _ _ _))).trans (mk_add _ _))
    (fun r _ _ ↦ (congrArg mk (Subtype.ext (map_smul _ _ _))).trans (mk_smul r _))

variable (R A) in
/-- The Hochschild cap product `HH_{j+d}(A) →ₗ[R] H^j(A, A) →ₗ[R] HH_d(A)` on homology and
cohomology. -/
def capProd (j d : ℕ) :
    hochschildHomology R A (j + d) →ₗ[R]
      hochschildBimoduleCohomology R A A j →ₗ[R] hochschildHomology R A d :=
  desc
    { toFun := fun z ↦
        hochschildBimoduleCohomology.desc (capProdCycles j d z) fun φ hφ ↦ by
          change mk ⟨hochschildCapProd R A j d z.1 φ.1, _⟩ = 0; rw [mk_eq_zero_iff]
          exact (mem_hochschildBoundaries_iff R A _).1 (hochschildCapProd_mem_boundaries_right hφ)
      map_add' := fun z₁ z₂ ↦ hochschildBimoduleCohomology.linearMap_ext (LinearMap.ext fun φ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, hochschildBimoduleCohomology.desc_mk,
          map_add])
      map_smul' := fun r z ↦ hochschildBimoduleCohomology.linearMap_ext (LinearMap.ext fun φ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply,
          hochschildBimoduleCohomology.desc_mk, map_smul]) }
    fun y ↦ hochschildBimoduleCohomology.linearMap_ext (LinearMap.ext fun φ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk,
        hochschildBimoduleCohomology.desc_mk]
      change mk ⟨hochschildCapProd R A j d (hochschildBoundary R A (j + d) y) φ.1, _⟩ = 0
      rw [mk_eq_zero_iff]
      have hz : (⟨hochschildBoundary R A (j + d) y,
          hochschildBoundary_mem_hochschildCycles R A (j + d) y⟩ :
          hochschildCycles R A (j + d)) ∈ hochschildBoundaries R A (j + d) :=
        (mem_hochschildBoundaries_iff R A _).2 ⟨y, rfl⟩
      exact (mem_hochschildBoundaries_iff R A _).1 (hochschildCapProd_mem_boundaries_left hz φ.2))

/-- Explicit formula for `hochschildHomology.capProd` on cycle and cocycle classes. -/
theorem capProd_def {j d : ℕ} (z : hochschildCycles R A (j + d))
    (φ : hochschildBimoduleCocycles R A A j) :
    capProd R A j d (mk z) (hochschildBimoduleCohomology.mk (R := R) (A := A) (M := A) φ) =
      mk ⟨hochschildCapProd R A j d z.1 φ.1, hochschildCapProd_mem_cycles z.2 φ.2⟩ := by
  simp only [capProd, capProdCycles, desc_mk, LinearMap.coe_mk, AddHom.coe_mk,
    hochschildBimoduleCohomology.desc_mk, LinearMap.mk₂_apply]

/-- The cap product of a cycle class and a cocycle class is the class of their chain-level cap
product. -/
@[simp, grind =]
theorem capProd_mk_mk {j d : ℕ} (z : hochschildCycles R A (j + d))
    (φ : hochschildBimoduleCocycles R A A j) :
    capProd R A j d (mk z) (hochschildBimoduleCohomology.mk (R := R) (A := A) (M := A) φ) =
      mk ⟨hochschildCapProd R A j d z.1 φ.1, hochschildCapProd_mem_cycles z.2 φ.2⟩ :=
  capProd_def z φ

/-- Right-module associativity of the cap product with the cup product on Hochschild homology:
`x ⌢ (y ⌣ z) = (x ⌢ y) ⌢ z`. -/
theorem capProd_cupProd {i j d : ℕ} (x : hochschildHomology R A (i + j + d))
    (y : hochschildBimoduleCohomology R A A i) (z : hochschildBimoduleCohomology R A A j) :
    capProd R A (i + j) d x (hochschildBimoduleCohomology.cupProd (R := R) (A := A) i j y z) =
      capProd R A j d (capProd R A i (j + d) (cast R A (Nat.add_assoc i j d) x) y) z := by
  obtain ⟨c, rfl⟩ := mk_surjective (i + j + d) x
  obtain ⟨φ, rfl⟩ := hochschildBimoduleCohomology.mk_surjective y
  obtain ⟨ψ, rfl⟩ := hochschildBimoduleCohomology.mk_surjective z
  simp only [hochschildBimoduleCohomology.cupProd_mk_mk, cast_mk, capProd_mk_mk]
  exact congrArg mk (Subtype.ext (hochschildCapProd_cupProd c.1 φ.1 ψ.1))

/-- Cast-free degree-`0` specialization of right-module associativity `x ⌢ (y ⌣ z) = (x ⌢ y) ⌢ z`.
-/
theorem capProd_cupProd_zero {i j : ℕ} (x : hochschildHomology R A (i + j))
    (y : hochschildBimoduleCohomology R A A i) (z : hochschildBimoduleCohomology R A A j) :
    capProd R A (i + j) 0 x (hochschildBimoduleCohomology.cupProd (R := R) (A := A) i j y z) =
      capProd R A j 0 (capProd R A i j x y) z := by
  have h := capProd_cupProd (d := 0) x y z
  rwa [cast_rfl] at h

/-- Unitality of the cap product action on homology: capping with the unit `0`-cocycle class
`[1] ∈ H⁰(A, A)` acts as `hochschildHomology.cast R A (Nat.zero_add d)`. -/
theorem capProd_one {d : ℕ} (x : hochschildHomology R A (0 + d)) :
    capProd R A 0 d x
        (hochschildBimoduleCohomology.mk (R := R) (A := A) (M := A)
          ⟨MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) (1 : A), by
            rw [mem_hochschildBimoduleCocycles_iff,
              hochschildBimoduleCoboundary_constOfIsEmpty_eq_zero_iff]
            intro a
            rw [smul_eq_mul, op_smul_eq_mul, mul_one, one_mul]⟩) =
      cast R A (Nat.zero_add d) x := by
  obtain ⟨c, rfl⟩ := mk_surjective (0 + d) x
  rw [capProd_mk_mk, cast_mk]
  exact congrArg mk (Subtype.ext (hochschildCapProd_one c.1))

variable (R A) in
/-- Convenience `j ≤ i` wrapper for the Hochschild cap product
`HH_i(A) →ₗ[R] H^j(A, A) →ₗ[R] HH_{i - j}(A)`. -/
def capProdOfLe {i j : ℕ} (h : j ≤ i) :
    hochschildHomology R A i →ₗ[R]
      hochschildBimoduleCohomology R A A j →ₗ[R] hochschildHomology R A (i - j) :=
  (capProd R A j (i - j)).comp (cast R A (Nat.add_sub_of_le h).symm).toLinearMap

/-- Explicit definition of `hochschildHomology.capProdOfLe`. -/
theorem capProdOfLe_def {i j : ℕ} (h : j ≤ i) :
    capProdOfLe R A h =
      (capProd R A j (i - j)).comp (cast R A (Nat.add_sub_of_le h).symm).toLinearMap := (rfl)

/-- Evaluation of `hochschildHomology.capProdOfLe`. -/
@[simp]
theorem capProdOfLe_apply {i j : ℕ} (h : j ≤ i) (x : hochschildHomology R A i)
    (y : hochschildBimoduleCohomology R A A j) :
    capProdOfLe R A h x y = capProd R A j (i - j) (cast R A (Nat.add_sub_of_le h).symm x) y := (rfl)

/-- On `i = j + d`, `hochschildHomology.capProdOfLe` agrees with `hochschildHomology.capProd` up
to `Nat.add_sub_cancel_left`. -/
theorem capProdOfLe_add {j d : ℕ} (x : hochschildHomology R A (j + d))
    (y : hochschildBimoduleCohomology R A A j) :
    cast R A (Nat.add_sub_cancel_left j d) (capProdOfLe R A (Nat.le_add_right j d) x y) =
      capProd R A j d x y := by
  obtain ⟨z, rfl⟩ := mk_surjective (j + d) x
  obtain ⟨φ, rfl⟩ := hochschildBimoduleCohomology.mk_surjective y
  simp only [capProdOfLe_apply, cast_mk, capProd_mk_mk]
  refine congrArg mk (Subtype.ext ?_)
  dsimp only
  refine PiTensorProduct.induction_on z.1 (fun r a ↦ ?_) (fun x₁ x₂ h₁ h₂ ↦ by
    simp only [map_add, LinearMap.add_apply, h₁, h₂])
  simp only [map_smul, LinearMap.smul_apply, hochschildChains.cast_tprod, hochschildCapProd_tprod]
  congr 2
  funext t
  cases t using Fin.cases with
  | zero =>
    simp only [Function.comp_apply, Fin.cons_zero]
    exact congrArg₂ (· * ·) (congrArg a (Fin.ext rfl))
      (congrArg φ.1 (funext fun _ ↦ congrArg a (Fin.ext rfl)))
  | succ l =>
    simp only [Function.comp_apply, Fin.cons_succ]
    refine congrArg a (Fin.ext ?_)
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_succ]

end hochschildHomology
end HomologyCapProduct

/-! ### Degree-0 evaluation and nonvanishing criteria -/

section DegreeZeroAndNonvanishing

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Evaluation of `hochschildHomologyZeroEquivCyclicQuotient` on any degree-`0` chain. -/
theorem hochschildHomologyZeroEquivCyclicQuotient_mk (x : hochschildChains R A 0) :
    hochschildHomologyZeroEquivCyclicQuotient R A
        (hochschildHomology.mk ⟨x, by rw [hochschildCycles_zero]; trivial⟩) =
      Submodule.Quotient.mk (PiTensorProduct.subsingletonEquiv (0 : Fin 1) x) := by
  refine PiTensorProduct.induction_on x (fun r a ↦ ?_) (fun x₁ x₂ h₁ h₂ ↦ ?_)
  · have ha : a = ![a 0] := funext fun i ↦ by fin_cases i; rfl
    have hmk :
        hochschildHomology.mk ⟨r • tprod R a, by rw [hochschildCycles_zero]; trivial⟩ =
          r • hochschildHomology.mk ⟨tprod R ![a 0], by rw [hochschildCycles_zero]; trivial⟩ := by
      rw [← hochschildHomology.mk_smul]
      exact congrArg hochschildHomology.mk (Subtype.ext (by rw [← ha]; rfl))
    rw [hmk, map_smul, hochschildHomologyZeroEquivCyclicQuotient_mk_tprod, map_smul,
      PiTensorProduct.subsingletonEquiv_apply_tprod, Submodule.Quotient.mk_smul]
  · have hmk :
        hochschildHomology.mk ⟨x₁ + x₂, by rw [hochschildCycles_zero]; trivial⟩ =
          hochschildHomology.mk ⟨x₁, by rw [hochschildCycles_zero]; trivial⟩ +
            hochschildHomology.mk ⟨x₂, by rw [hochschildCycles_zero]; trivial⟩ := by
      rw [← hochschildHomology.mk_add]; rfl
    rw [hmk, map_add, h₁, h₂, map_add, Submodule.Quotient.mk_add]

/-- Degree-`0` cap product evaluated in `A / [A, A]` via
`hochschildHomologyZeroEquivCyclicQuotient`. -/
theorem hochschildHomologyZeroEquivCyclicQuotient_capProd_mk_mk {j : ℕ}
    (z : hochschildCycles R A j) (φ : hochschildBimoduleCocycles R A A j) :
    hochschildHomologyZeroEquivCyclicQuotient R A
        (hochschildHomology.capProd R A j 0 (hochschildHomology.mk z)
          (hochschildBimoduleCohomology.mk (R := R) (A := A) (M := A) φ)) =
      Submodule.Quotient.mk
        (PiTensorProduct.subsingletonEquiv (0 : Fin 1) (hochschildCapProd R A j 0 z.1 φ.1)) := by
  rw [hochschildHomology.capProd_mk_mk, hochschildHomologyZeroEquivCyclicQuotient_mk]

/-- Degree-`0` cap product of a pure-tensor cycle evaluated in `A / [A, A]`. -/
theorem hochschildHomologyZeroEquivCyclicQuotient_capProd_tprod {j : ℕ}
    (a : Fin (j + 1) → A) (ha : tprod R a ∈ hochschildCycles R A j)
    (φ : hochschildBimoduleCocycles R A A j) :
    hochschildHomologyZeroEquivCyclicQuotient R A
        (hochschildHomology.capProd R A j 0 (hochschildHomology.mk ⟨tprod R a, ha⟩)
          (hochschildBimoduleCohomology.mk (R := R) (A := A) (M := A) φ)) =
      Submodule.Quotient.mk (a 0 * φ.1 (fun k ↦ a k.succ)) := by
  rw [hochschildHomologyZeroEquivCyclicQuotient_capProd_mk_mk,
    subsingletonEquiv_hochschildCapProd_zero_tprod]

namespace hochschildHomology
open TauCeti.hochschildHomology

/-- If `x ⌢ y ≠ 0`, then `x ≠ 0` in `HH_{j+d}(A)`. -/
theorem ne_zero_of_capProd_ne_zero {j d : ℕ} {x : hochschildHomology R A (j + d)}
    {y : hochschildBimoduleCohomology R A A j} (hxy : capProd R A j d x y ≠ 0) :
    x ≠ 0 :=
  fun hx ↦ hxy (by rw [hx, map_zero, LinearMap.zero_apply])

/-- If `x ⌢ y ≠ 0`, then `HH_{j+d}(A)` is nontrivial. -/
theorem nontrivial_of_capProd_ne_zero {j d : ℕ} {x : hochschildHomology R A (j + d)}
    {y : hochschildBimoduleCohomology R A A j} (hxy : capProd R A j d x y ≠ 0) :
    Nontrivial (hochschildHomology R A (j + d)) :=
  ⟨⟨x, 0, ne_zero_of_capProd_ne_zero hxy⟩⟩

/-- Trace criterion for nonvanishing of a degree-`0` cap product: if a linear map `τ : A →ₗ[R] M`
satisfies `τ (a * b) = τ (b * a)` and does not vanish on the degree-`0` cap product of `z` and `φ`,
then `[z] ⌢ [φ] ≠ 0` in `HH_0(A)`. -/
theorem capProd_zero_ne_zero_of_trace {j : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (τ : A →ₗ[R] M) (hτ : ∀ a b : A, τ (a * b) = τ (b * a))
    (z : hochschildCycles R A j) (φ : hochschildBimoduleCocycles R A A j)
    (hne : τ (PiTensorProduct.subsingletonEquiv (0 : Fin 1)
      (hochschildCapProd R A j 0 z.1 φ.1)) ≠ 0) :
    capProd R A j 0 (mk z) (hochschildBimoduleCohomology.mk (R := R) (A := A) (M := A) φ) ≠ 0 := by
  intro hzero
  have hq := congrArg (hochschildHomologyZeroEquivCyclicQuotient R A) hzero
  rw [hochschildHomologyZeroEquivCyclicQuotient_capProd_mk_mk, map_zero,
    Submodule.Quotient.mk_eq_zero] at hq
  exact hne (LinearMap.mem_ker.1 ((commutatorSubmodule_le_ker_iff τ).2 hτ hq))

/-- Trace criterion for nonvanishing of a Hochschild homology class via the cap product. -/
theorem ne_zero_of_capProd_zero_trace {j : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (τ : A →ₗ[R] M) (hτ : ∀ a b : A, τ (a * b) = τ (b * a))
    (z : hochschildCycles R A j) (φ : hochschildBimoduleCocycles R A A j)
    (hne : τ (PiTensorProduct.subsingletonEquiv (0 : Fin 1)
      (hochschildCapProd R A j 0 z.1 φ.1)) ≠ 0) :
    mk z ≠ 0 :=
  ne_zero_of_capProd_ne_zero (capProd_zero_ne_zero_of_trace τ hτ z φ hne)

/-- Trace criterion for nontriviality of `HH_j(A)` via the cap product. -/
theorem nontrivial_of_capProd_zero_trace {j : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (τ : A →ₗ[R] M) (hτ : ∀ a b : A, τ (a * b) = τ (b * a))
    (z : hochschildCycles R A j) (φ : hochschildBimoduleCocycles R A A j)
    (hne : τ (PiTensorProduct.subsingletonEquiv (0 : Fin 1)
      (hochschildCapProd R A j 0 z.1 φ.1)) ≠ 0) :
    Nontrivial (hochschildHomology R A j) :=
  nontrivial_of_capProd_ne_zero (capProd_zero_ne_zero_of_trace τ hτ z φ hne)

end hochschildHomology

namespace hochschildBimoduleCohomology

/-- If `x ⌢ y ≠ 0`, then `y ≠ 0` in `H^j(A, A)`. -/
theorem ne_zero_of_capProd_ne_zero {j d : ℕ} {x : hochschildHomology R A (j + d)}
    {y : hochschildBimoduleCohomology R A A j}
    (hxy : hochschildHomology.capProd R A j d x y ≠ 0) :
    y ≠ 0 :=
  fun hy ↦ hxy (by rw [hy, map_zero])

end hochschildBimoduleCohomology
end DegreeZeroAndNonvanishing

/-! ### Concrete nontriviality witness -/

section Nontrivial
namespace hochschildHomology
open TauCeti.hochschildHomology

/-- Concrete witness via the cap product: `HH_1(ℚ[X])` is nontrivial, witnessed by capping the
`1`-cycle `1 ⊗ X` with the derivation `d/dX` to obtain `[1] ≠ 0` in `HH_0(ℚ[X])`. -/
theorem nontrivial_polynomial_rat_one :
    Nontrivial (hochschildHomology ℚ (Polynomial ℚ) 1) := by
  let z : hochschildCycles ℚ (Polynomial ℚ) 1 :=
    ⟨tprod ℚ ![(1 : Polynomial ℚ), Polynomial.X], by rw [hochschildCycles_one_eq_top]; trivial⟩
  let D : BimoduleDerivation ℚ (Polynomial ℚ) (Polynomial ℚ) :=
    { toLinearMap := Polynomial.derivative, map_one_eq_zero' := Polynomial.derivative_one
      leibniz' := fun p q ↦ by
        simp only [Polynomial.derivative_mul, smul_eq_mul, op_smul_eq_mul]; ring }
  refine nontrivial_of_capProd_zero_trace (LinearMap.id (R := ℚ) (M := Polynomial ℚ))
    (fun a b ↦ mul_comm a b) z D.toHochschildCocycle ?_
  simp only [LinearMap.id_apply, z, subsingletonEquiv_hochschildCapProd_zero_tprod,
    BimoduleDerivation.coe_toHochschildCocycle_apply, Matrix.cons_val_zero, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, one_mul]
  change Polynomial.derivative (Polynomial.X : Polynomial ℚ) ≠ 0
  rw [Polynomial.derivative_X]; exact one_ne_zero

end hochschildHomology
end Nontrivial
end Hochschild
