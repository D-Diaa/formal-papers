/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Bialgebra.Infinitesimal
public import PaperLib.LinearAlgebra.TensorCoalgebra.Subcoalgebra

/-!
# Cofree Conilpotent Universal Property of Reduced and Coaugmented Tensor Coalgebras

This module proves the cofree conilpotent universal properties of `TauCeti.ReducedTensorWords K M`
and `TauCeti.TensorWords K M` over a commutative ring `K`, conilpotence of `TensorWords K M`,
coaugmentation-preserving coalgebra morphisms, separation witnesses on `Fin 2 →₀ ℤ`, and
arity-one invertibility for coaugmentation-preserving tensor coalgebra morphisms. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.InfinitesimalBialgebra.iteratedTensorEquivTensorPower`: canonical flattening
  `K`-linear isomorphism `IteratedTensor K M n ≃ₗ[K] TensorPower K (n + 1) M`.
* `PaperLib.ReducedTensorWords.cofreeLift`, `PaperLib.ReducedTensorWords.cofreeLiftEquiv`:
  universal cofree conilpotent lift from a connected non-counital coalgebra `(D, δ)` into
  `ReducedTensorWords K M` and the induced bijection with `D →ₗ[K] M`.
* `PaperLib.CoalgHom.PreservesCoaug`: predicate for coalgebra homomorphisms preserving the
  coaugmentation.
* `PaperLib.Coalgebra.IsConilpotentCoaugmented`, `PaperLib.Coalgebra.coaugProjKer`,
  `PaperLib.Coalgebra.mapCoaugUnitZeroLinearEquiv`, `PaperLib.Coalgebra.kerCounitComul`:
  conilpotence of a coaugmented coalgebra, projection onto `ker ε`, the canonical equivalence with
  linear maps vanishing on `coaugUnit`, and the restricted non-counital coproduct on `ker ε`.
* `PaperLib.TensorWords.cofreeCoalgHom`, `PaperLib.TensorWords.cofreeCoalgHomEquiv`,
  `PaperLib.TensorWords.cofreeCoalgHomKerEquiv`,
  `PaperLib.TensorWords.coalgEquivOfLetterBijective`: universal coaugmented cofree lift from a
  conilpotent coaugmented coalgebra into `TensorWords K M`, the induced universal bijections, and
  arity-one coalgebra equivalence lifting.

## Main results

* `PaperLib.InfinitesimalBialgebra.mulEquiv_symm_cast_iteratedComul`: bidegree splitting of
  flattened iterated coproducts for a coassociative non-counital coproduct.
* `PaperLib.ReducedTensorWords.existsUnique_cofreeLift`: universal existence and uniqueness of
  non-counital coalgebra lifts from a connected coassociative coalgebra into
  `ReducedTensorWords K M`.
* `PaperLib.Coalgebra.isCoassociativeComul_kerCounitComul`,
  `PaperLib.Coalgebra.mem_primFiltration_kerCounitComul_iff`,
  `PaperLib.Coalgebra.IsConilpotentCoaugmented.isConnectedCoalgebra_kerCounitComul`:
  the augmentation kernel `(ker ε, kerCounitComul K C)` is a connected coassociative non-counital
  coalgebra whenever `C` is conilpotent.
* `PaperLib.TensorWords.isConilpotentCoaugmented`,
  `PaperLib.TensorWords.existsUnique_cofreeCoalgHom_of_map_coaugUnit_eq_zero`: conilpotence and
  cofree universal property of `TensorWords K M`.
* `PaperLib.TensorWords.bijective_iff_bijective_letter_comp_ofLetter`: a coaugmentation-preserving
  morphism `TensorWords K M →ₗc[K] TensorWords K N` is bijective iff its arity-one linear part
  `M →ₗ[K] N` is bijective.
* `PaperLib.Finsupp.preservesCoaug_id_fin_two_int`,
  `PaperLib.Finsupp.not_preservesCoaug_mapDomainCoalgHom_swap_fin_two_int`,
  `PaperLib.TensorWords.isConilpotentCoaugmented_int`,
  `PaperLib.Finsupp.not_isConilpotentCoaugmented_fin_two_int`: positive and negative separation
  theorems over `ℤ`.

## References

* D. Quillen, *Rational Homotopy Theory*, Ann. of Math. (2) **90** (1969), 205–295, Appendix B,
  `doi:10.2307/1970725`.
* J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften,
  vol. 346, Springer, 2012, Section 1.2, `doi:10.1007/978-3-642-30362-3`.
* M. Aguiar and S. Mahajan, *Monoidal Functors, Species and Hopf Algebras*, CRM Monograph Series,
  vol. 29, American Mathematical Society, 2010, Chapter 6, `doi:10.1090/crmm/029`.
* C. Reutenauer, *Free Lie Algebras*, Oxford University Press, 1993,
  `doi:10.1093/oso/9780198536796.001.0001`.
-/

public section

open scoped BigOperators DirectSum TensorProduct

namespace PaperLib

/-! ### 1. Flattening iterated tensors and reduced cofree conilpotent lifting -/

namespace InfinitesimalBialgebra

open _root_.InfinitesimalBialgebra

section FlattenIteratedTensor

variable (K M : Type*) [CommRing K] [AddCommGroup M] [Module K M]

/-- Canonical flattening `K`-linear isomorphism `IteratedTensor K M n ≃ₗ[K] TensorPower K (n + 1) M`
from left-associated `(n + 1)`-fold tensor powers. -/
noncomputable def iteratedTensorEquivTensorPower :
    ∀ n : ℕ, IteratedTensor K M n ≃ₗ[K] TensorPower K (n + 1) M
  | 0 => (TauCeti.TensorPower.oneEquiv K M).symm
  | n + 1 => TensorProduct.congr (iteratedTensorEquivTensorPower n)
      (TauCeti.TensorPower.oneEquiv K M).symm ≪≫ₗ TensorPower.mulEquiv

/-- Base case `n = 0` of `iteratedTensorEquivTensorPower`: it equals
`(TauCeti.TensorPower.oneEquiv K M).symm`. -/
@[simp] theorem iteratedTensorEquivTensorPower_zero :
    iteratedTensorEquivTensorPower K M 0 = (TauCeti.TensorPower.oneEquiv K M).symm := by rfl

/-- Recursive unfolding of `iteratedTensorEquivTensorPower` at `n + 1`. -/
theorem iteratedTensorEquivTensorPower_succ (n : ℕ) :
    iteratedTensorEquivTensorPower K M (n + 1) =
      TensorProduct.congr (iteratedTensorEquivTensorPower K M n)
        (TauCeti.TensorPower.oneEquiv K M).symm ≪≫ₗ TensorPower.mulEquiv := by rfl

/-- Pointwise evaluation of `iteratedTensorEquivTensorPower K M 0` sends `m : M` to the
single-factor pure tensor `PiTensorProduct.tprod K (fun _ : Fin 1 ↦ m)`. -/
@[grind =] theorem iteratedTensorEquivTensorPower_zero_apply (m : M) :
    iteratedTensorEquivTensorPower K M 0 m = PiTensorProduct.tprod K (fun _ : Fin 1 ↦ m) :=
  TauCeti.TensorPower.oneEquiv_symm_apply K M m

/-- The inverse of `iteratedTensorEquivTensorPower K M 0` acts as
`TauCeti.TensorPower.oneEquiv K M`. -/
@[grind =] theorem iteratedTensorEquivTensorPower_zero_symm_apply (z : TensorPower K 1 M) :
    (iteratedTensorEquivTensorPower K M 0).symm z = TauCeti.TensorPower.oneEquiv K M z := by rfl

/-- Action of `iteratedTensorEquivTensorPower K M (n + 1)` on a pure tensor `y ⊗ₜ m`. -/
theorem iteratedTensorEquivTensorPower_succ_tmul (n : ℕ) (y : IteratedTensor K M n) (m : M) :
    iteratedTensorEquivTensorPower K M (n + 1) (y ⊗ₜ[K] m) = TensorPower.mulEquiv
      (iteratedTensorEquivTensorPower K M n y ⊗ₜ[K] (TauCeti.TensorPower.oneEquiv K M).symm m) :=
  by rfl

/-- Naturality of `iteratedTensorEquivTensorPower` intertwining `iteratedTensorMap f n` with
`PiTensorProduct.map (fun _ : Fin (n + 1) ↦ f)`. -/
theorem iteratedTensorEquivTensorPower_comp_iteratedTensorMap {N : Type*}
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (n : ℕ) :
    (iteratedTensorEquivTensorPower K N n).toLinearMap ∘ₗ iteratedTensorMap f n =
      PiTensorProduct.map (fun _ : Fin (n + 1) ↦ f) ∘ₗ
        (iteratedTensorEquivTensorPower K M n).toLinearMap := by
  induction n with
  | zero => exact TauCeti.TensorPower.oneEquiv_symm_comp f
  | succ n ih =>
    apply TensorProduct.ext'
    intro y m
    have hmul := LinearMap.congr_fun (TauCeti.TensorPower.mulEquiv_comp_map_const (n + 1) 1 f)
      (iteratedTensorEquivTensorPower K M n y ⊗ₜ[K] (TauCeti.TensorPower.oneEquiv K M).symm m)
    have h1 := LinearMap.congr_fun (TauCeti.TensorPower.oneEquiv_symm_comp f) m
    have hih := LinearMap.congr_fun ih y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul] at hmul h1 hih ⊢
    rw [iteratedTensorMap_succ, TensorProduct.map_tmul, iteratedTensorEquivTensorPower_succ_tmul,
      iteratedTensorEquivTensorPower_succ_tmul, hih, h1, hmul]

/-- Pointwise naturality of `iteratedTensorEquivTensorPower` on `iteratedTensorMap f n x`. -/
theorem iteratedTensorEquivTensorPower_iteratedTensorMap_apply {N : Type*}
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (n : ℕ) (x : IteratedTensor K M n) :
    iteratedTensorEquivTensorPower K N n (iteratedTensorMap f n x) =
      PiTensorProduct.map (fun _ : Fin (n + 1) ↦ f) (iteratedTensorEquivTensorPower K M n x) :=
  LinearMap.congr_fun (iteratedTensorEquivTensorPower_comp_iteratedTensorMap K M f n) x

end FlattenIteratedTensor

section IteratedComulSplit

variable {K D : Type*} [CommRing K] [AddCommGroup D] [Module K D]

/-- For a coassociative non-counital coproduct `δ`, splitting the flattened `(p + q + 1)`-fold
iterated coproduct into bidegree `(p + 1, q + 1)` factors as `(δ^(p) ⊗ δ^(q)) ∘ δ`. -/
theorem mulEquiv_symm_cast_iteratedComul {δ : D →ₗ[K] D ⊗[K] D}
    (hδ : IsCoassociativeComul δ) (p q : ℕ) (x : D) :
    (TensorPower.mulEquiv (R := K) (M := D) (n := p + 1) (m := q + 1)).symm
        (TensorPower.cast K D (by omega : p + q + 1 + 1 = (p + 1) + (q + 1))
          (iteratedTensorEquivTensorPower K D (p + q + 1) (iteratedComul δ (p + q + 1) x))) =
      TensorProduct.map ((iteratedTensorEquivTensorPower K D p).toLinearMap ∘ₗ iteratedComul δ p)
        ((iteratedTensorEquivTensorPower K D q).toLinearMap ∘ₗ iteratedComul δ q) (δ x) := by
  -- Step 1: Record the recursive splitting of flattened iterated coproducts `F (k + 1)`.
  let F (k : ℕ) : D →ₗ[K] TensorPower K (k + 1) D :=
    (iteratedTensorEquivTensorPower K D k).toLinearMap ∘ₗ iteratedComul δ k
  have hF (k : ℕ) (y : D) : F (k + 1) y = TensorPower.mulEquiv
      (TensorProduct.map (F k) (TauCeti.TensorPower.oneEquiv K D).symm.toLinearMap (δ y)) := by
    simp only [F, iteratedComul_succ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine TensorProduct.inductionOn (δ y) (fun a b ↦ ?_) fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂]
    rw [LinearMap.rTensor_tmul, iteratedTensorEquivTensorPower_succ_tmul]
    rfl
  have hcast_mul : ∀ (a b : ℕ) (hab : a = b) (z : TensorPower K a D ⊗[K] TensorPower K 1 D),
      TensorPower.cast K D (congrArg (· + 1) hab) (TensorPower.mulEquiv z) =
        TensorPower.mulEquiv (TensorProduct.map (TensorPower.cast K D hab).toLinearMap
          LinearMap.id z) := by
    rintro a _ rfl z
    simp [TensorProduct.map_id]
  -- Step 2: Induct on `q`, applying coassociativity of `δ` in the successor step.
  change (TensorPower.mulEquiv (R := K) (M := D) (n := p + 1) (m := q + 1)).symm
      (TensorPower.cast K D _ (F (p + q + 1) x)) = TensorProduct.map (F p) (F q) (δ x)
  induction q generalizing x with
  | zero =>
    rw [hF p x, TensorPower.cast_refl, LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply]
    rfl
  | succ q ih =>
    have hab : p + q + 1 + 1 = (p + 1) + (q + 1) := by omega
    have h1 : TensorPower.cast K D (by omega : p + (q + 1) + 1 + 1 = (p + 1) + (q + 1 + 1))
        (F (p + (q + 1) + 1) x) = TensorPower.cast K D (Nat.add_assoc (p + 1) (q + 1) 1)
          (TensorPower.cast K D (congrArg (· + 1) hab) (F ((p + q + 1) + 1) x)) := by
      have hidx : p + (q + 1) = p + q + 1 := by omega
      cases hidx
      exact (LinearEquiv.congr_fun (TensorPower.cast_trans K D (congrArg (· + 1) hab)
        (Nat.add_assoc (p + 1) (q + 1) 1)) _).symm
    rw [h1, hF (p + q + 1) x, hcast_mul _ _ hab]
    apply (TensorProduct.congr (LinearEquiv.refl K (TensorPower K (p + 1) D))
      (TensorPower.mulEquiv (R := K) (M := D) (n := q + 1) (m := 1)).symm).injective
    change TensorProduct.map LinearMap.id (TensorPower.mulEquiv (R := K) (M := D)
        (n := q + 1) (m := 1)).symm.toLinearMap _ = TensorProduct.map LinearMap.id
      (TensorPower.mulEquiv (R := K) (M := D) (n := q + 1) (m := 1)).symm.toLinearMap _
    have hih : (TensorPower.mulEquiv (R := K) (M := D) (n := p + 1) (m := q + 1)).symm.toLinearMap
        ∘ₗ ((TensorPower.cast K D hab).toLinearMap ∘ₗ F (p + q + 1)) =
        TensorProduct.map (F p) (F q) ∘ₗ δ := LinearMap.ext ih
    have hFq : (TensorPower.mulEquiv (R := K) (M := D) (n := q + 1) (m := 1)).symm.toLinearMap ∘ₗ
        F (q + 1) = TensorProduct.map (F q) (TauCeti.TensorPower.oneEquiv K D).symm.toLinearMap ∘ₗ
          δ := LinearMap.ext fun y ↦ by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hF q y, LinearEquiv.symm_apply_apply,
        LinearMap.comp_apply]
    rw [← TensorPower.mulEquiv_symm_assoc, LinearEquiv.symm_apply_apply, TensorProduct.map_map,
      LinearMap.id_comp, TensorProduct.map_map, LinearMap.comp_assoc, hih, LinearMap.id_comp,
      TensorProduct.map_map, LinearMap.id_comp, hFq]
    have hL : TensorProduct.assoc K _ _ _ (TensorProduct.map (TensorProduct.map (F p) (F q) ∘ₗ δ)
          (TauCeti.TensorPower.oneEquiv K D).symm.toLinearMap (δ x)) = TensorProduct.map (F p)
          (TensorProduct.map (F q) (TauCeti.TensorPower.oneEquiv K D).symm.toLinearMap)
          (TensorProduct.assoc K D D D (δ.rTensor D (δ x))) := by
      refine TensorProduct.inductionOn (δ x) (fun a b ↦ ?_) fun _ _ h₁ h₂ ↦ by
        simp [map_add, h₁, h₂]
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul]
      exact TensorProduct.inductionOn (δ a) (fun _ _ ↦ by simp) fun _ _ h₁ h₂ ↦ by
        simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    rw [hL, hδ.apply x]
    exact TensorProduct.inductionOn (δ x) (fun _ _ ↦ by simp)
      fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂]

end IteratedComulSplit

end InfinitesimalBialgebra

namespace ReducedTensorWords

open TauCeti TauCeti.ReducedTensorWords

section CofreeUniversal

variable {K D M : Type*} [CommRing K] [AddCommGroup D] [Module K D] [AddCommGroup M] [Module K M]

private lemma tensorProduct_ext_component
    {t₁ t₂ : ReducedTensorWords K M ⊗[K] ReducedTensorWords K M}
    (h : ∀ p q : {n : ℕ // 0 < n}, TensorProduct.map (component K M p) (component K M q) t₁ =
        TensorProduct.map (component K M p) (component K M q) t₂) : t₁ = t₂ := by
  apply (TensorProduct.directSum K K (fun p : {n : ℕ // 0 < n} ↦ TensorPower K p.1 M)
    (fun q : {n : ℕ // 0 < n} ↦ TensorPower K q.1 M)).injective
  refine DirectSum.ext_component K fun ⟨p, q⟩ ↦ ?_
  suffices hcomp : DirectSum.component K _ _ (p, q) ∘ₗ
      (TensorProduct.directSum K K (fun i : {n : ℕ // 0 < n} ↦ TensorPower K i.1 M)
        (fun j : {n : ℕ // 0 < n} ↦ TensorPower K j.1 M)).toLinearMap =
      TensorProduct.map (component K M p) (component K M q) from
    (LinearMap.congr_fun hcomp t₁).trans ((h p q).trans (LinearMap.congr_fun hcomp t₂).symm)
  apply TensorProduct.ext
  apply DirectSum.linearMap_ext K
  intro i
  apply LinearMap.ext
  intro x
  apply DirectSum.linearMap_ext K
  intro j
  apply LinearMap.ext
  intro y
  change DirectSum.component K ({n : ℕ // 0 < n} × {n : ℕ // 0 < n}) _ (p, q)
      (TensorProduct.directSum K K (fun i : {n : ℕ // 0 < n} ↦ TensorPower K i.1 M)
        (fun j : {n : ℕ // 0 < n} ↦ TensorPower K j.1 M)
        (DirectSum.lof K _ _ i x ⊗ₜ[K] DirectSum.lof K _ _ j y)) =
    TensorProduct.map (component K M p) (component K M q)
      (DirectSum.lof K _ _ i x ⊗ₜ[K] DirectSum.lof K _ _ j y)
  rw [TensorProduct.directSum_lof_tmul_lof, ← of_def, ← of_def, TensorProduct.map_tmul]
  by_cases hi : i = p
  · subst hi
    by_cases hj : j = q
    · subst hj; simp
    · simp [DirectSum.component.of, component_of_of_ne K M hj,
        show (i, j) ≠ (i, q) from fun heq ↦ hj (Prod.mk.inj heq).2]
  · simp [DirectSum.component.of, component_of_of_ne K M hi,
      show (i, j) ≠ (p, q) from fun heq ↦ hi (Prod.mk.inj heq).1]

private noncomputable def cofreeComponentMap (δ : D →ₗ[K] D ⊗[K] D) (φ : D →ₗ[K] M) (n : ℕ) :
    D →ₗ[K] TensorPower K (n + 1) M :=
  PiTensorProduct.map (fun _ : Fin (n + 1) ↦ φ) ∘ₗ
    (PaperLib.InfinitesimalBialgebra.iteratedTensorEquivTensorPower K D n).toLinearMap ∘ₗ
      _root_.InfinitesimalBialgebra.iteratedComul δ n

private lemma sum_cofreeComponentMap_eq_of_le {δ : D →ₗ[K] D ⊗[K] D} (φ : D →ₗ[K] M)
    {p P : ℕ} {z : D} (hpz : z ∈ _root_.InfinitesimalBialgebra.primFiltration δ p) (hle : p ≤ P) :
    ∑ i ∈ Finset.range p, of K M ⟨i + 1, i.succ_pos⟩ (cofreeComponentMap δ φ i z) =
      ∑ i ∈ Finset.range P, of K M ⟨i + 1, i.succ_pos⟩ (cofreeComponentMap δ φ i z) :=
  Finset.sum_subset (Finset.range_mono hle) fun i _ hnot ↦ by
    have h0 := _root_.InfinitesimalBialgebra.iteratedComul_eq_zero_of_mem_primFiltration δ hpz
      (by rw [Finset.mem_range] at hnot; omega : p ≤ i)
    simp [cofreeComponentMap, h0]

/-- Universal cofree conilpotent lift `cofreeLift hconn φ : D →ₗ[K] ReducedTensorWords K M` from a
connected non-counital coalgebra `(D, δ)`. -/
noncomputable def cofreeLift {δ : D →ₗ[K] D ⊗[K] D}
    (hconn : _root_.InfinitesimalBialgebra.IsConnectedCoalgebra δ) (φ : D →ₗ[K] M) :
    D →ₗ[K] ReducedTensorWords K M where
  toFun x := ∑ i ∈ Finset.range (Classical.choose (hconn x)),
    of K M ⟨i + 1, i.succ_pos⟩ (cofreeComponentMap δ φ i x)
  map_add' x y := by
    rw [sum_cofreeComponentMap_eq_of_le φ (Classical.choose_spec (hconn x))
        (le_trans (le_max_left _ _) (le_max_left _ _)),
      sum_cofreeComponentMap_eq_of_le φ (Classical.choose_spec (hconn y))
        (le_trans (le_max_right _ _) (le_max_left _ _)),
      sum_cofreeComponentMap_eq_of_le φ (Classical.choose_spec (hconn (x + y)))
        (le_max_right _ _), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, map_add]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    rw [sum_cofreeComponentMap_eq_of_le φ (Classical.choose_spec (hconn x)) (le_max_left _ _),
      sum_cofreeComponentMap_eq_of_le φ (Classical.choose_spec (hconn (r • x))) (le_max_right _ _),
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, map_smul]

/-- Finite Taylor sum formula for `cofreeLift hconn φ x` truncated at `p` whenever
`x ∈ _root_.InfinitesimalBialgebra.primFiltration δ p`. -/
theorem cofreeLift_eq_sum_of_mem_primFiltration {δ : D →ₗ[K] D ⊗[K] D}
    (hconn : _root_.InfinitesimalBialgebra.IsConnectedCoalgebra δ) (φ : D →ₗ[K] M) {p : ℕ} {x : D}
    (hx : x ∈ _root_.InfinitesimalBialgebra.primFiltration δ p) :
    cofreeLift hconn φ x = ∑ i ∈ Finset.range p, of K M ⟨i + 1, i.succ_pos⟩
      (PaperLib.InfinitesimalBialgebra.iteratedTensorEquivTensorPower K M i
        (_root_.InfinitesimalBialgebra.iteratedTensorMap φ i
          (_root_.InfinitesimalBialgebra.iteratedComul δ i x))) := by
  have hpx := Classical.choose_spec (hconn x)
  change (∑ i ∈ Finset.range _, of K M ⟨i + 1, i.succ_pos⟩ (cofreeComponentMap δ φ i x)) = _
  rw [sum_cofreeComponentMap_eq_of_le φ hpx (le_max_left _ p),
    ← sum_cofreeComponentMap_eq_of_le φ hx (le_max_right _ p)]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (of K M ⟨i + 1, i.succ_pos⟩) ?_
  rw [PaperLib.InfinitesimalBialgebra.iteratedTensorEquivTensorPower_iteratedTensorMap_apply]
  rfl

/-- Definitional evaluation of `cofreeLift hconn φ x`. -/
theorem cofreeLift_def {δ : D →ₗ[K] D ⊗[K] D}
    (hconn : _root_.InfinitesimalBialgebra.IsConnectedCoalgebra δ) (φ : D →ₗ[K] M) (x : D) :
    cofreeLift hconn φ x = ∑ i ∈ Finset.range (Classical.choose (hconn x)),
      of K M ⟨i + 1, i.succ_pos⟩
        (PaperLib.InfinitesimalBialgebra.iteratedTensorEquivTensorPower K M i
          (_root_.InfinitesimalBialgebra.iteratedTensorMap φ i
            (_root_.InfinitesimalBialgebra.iteratedComul δ i x))) :=
  cofreeLift_eq_sum_of_mem_primFiltration hconn φ (Classical.choose_spec (hconn x))

/-- The length-`(n + 1)` homogeneous component of `cofreeLift hconn φ x` is the flattened
`n`-fold iterated coproduct `iteratedComul δ n x` mapped letterwise by `φ`. -/
@[simp, grind =] theorem component_cofreeLift {δ : D →ₗ[K] D ⊗[K] D}
    (hconn : _root_.InfinitesimalBialgebra.IsConnectedCoalgebra δ) (φ : D →ₗ[K] M) (n : ℕ)
    (x : D) :
    component K M ⟨n + 1, n.succ_pos⟩ (cofreeLift hconn φ x) =
      PaperLib.InfinitesimalBialgebra.iteratedTensorEquivTensorPower K M n
        (_root_.InfinitesimalBialgebra.iteratedTensorMap φ n
          (_root_.InfinitesimalBialgebra.iteratedComul δ n x)) := by
  obtain ⟨p, hp⟩ := (_root_.InfinitesimalBialgebra.isConnectedCoalgebra_iff δ).mp hconn x
  rw [cofreeLift_eq_sum_of_mem_primFiltration hconn φ
    (_root_.InfinitesimalBialgebra.primFiltration_mono δ (le_max_left p (n + 1)) hp),
    map_sum, Finset.sum_eq_single n]
  · exact component_of K M ⟨n + 1, n.succ_pos⟩ _
  · exact fun i _ hne ↦
      component_of_of_ne K M (fun h ↦ hne (Nat.succ.inj (congrArg Subtype.val h))) _
  · exact fun hn ↦ absurd (Finset.mem_range.mpr (by omega)) hn

/-- `letter K M` composed with `cofreeLift hconn φ` recovers `φ`. -/
@[simp, grind =] theorem letter_comp_cofreeLift {δ : D →ₗ[K] D ⊗[K] D}
    (hconn : _root_.InfinitesimalBialgebra.IsConnectedCoalgebra δ) (φ : D →ₗ[K] M) :
    letter K M ∘ₗ cofreeLift hconn φ = φ :=
  LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, letter_apply]
    change TauCeti.TensorPower.oneEquiv K M
      (component K M ⟨0 + 1, Nat.succ_pos 0⟩ (cofreeLift hconn φ x)) = φ x
    rw [component_cofreeLift hconn φ 0 x]
    simp

/-- Pointwise evaluation of `letter K M` on `cofreeLift hconn φ x` recovers `φ x`. -/
@[simp, grind =] theorem letter_cofreeLift_apply {δ : D →ₗ[K] D ⊗[K] D}
    (hconn : _root_.InfinitesimalBialgebra.IsConnectedCoalgebra δ) (φ : D →ₗ[K] M) (x : D) :
    letter K M (cofreeLift hconn φ x) = φ x :=
  LinearMap.congr_fun (letter_comp_cofreeLift hconn φ) x

/-- When `δ` is coassociative, `cofreeLift hconn φ` is a non-counital coalgebra morphism. -/
theorem deconcatenation_comp_cofreeLift {δ : D →ₗ[K] D ⊗[K] D}
    (hδ : _root_.InfinitesimalBialgebra.IsCoassociativeComul δ)
    (hconn : _root_.InfinitesimalBialgebra.IsConnectedCoalgebra δ) (φ : D →ₗ[K] M) :
    deconcatenation K M ∘ₗ cofreeLift hconn φ =
      TensorProduct.map (cofreeLift hconn φ) (cofreeLift hconn φ) ∘ₗ δ := by
  -- Step 1: Reduce to bidegree `(a + 1, b + 1)` components of `ReducedTensorWords K M ⊗ ...`.
  refine LinearMap.ext fun x ↦ tensorProduct_ext_component fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ ?_
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show (⟨1 + a, hp⟩ : {n : ℕ // 0 < n}) = ⟨a + 1, a.succ_pos⟩ from
      Subtype.ext (Nat.add_comm 1 a),
    show (⟨1 + b, hq⟩ : {n : ℕ // 0 < n}) = ⟨b + 1, b.succ_pos⟩ from
      Subtype.ext (Nat.add_comm 1 b)]
  have hLHS := LinearMap.congr_fun
    (map_component_comp_deconcatenation K M ⟨a + 1, a.succ_pos⟩ ⟨b + 1, b.succ_pos⟩)
    (cofreeLift hconn φ x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hLHS ⊢
  rw [hLHS, TensorProduct.map_map]
  -- Step 2: Commute `PiTensorProduct.map φ` past `TensorPower.cast` and `TensorPower.mulEquiv`.
  have hcomp_eq : component K M ⟨(a + 1) + (b + 1), by omega⟩ (cofreeLift hconn φ x) =
      TensorPower.cast K M (by omega : a + b + 1 + 1 = (a + 1) + (b + 1))
        (component K M ⟨a + b + 1 + 1, (a + b + 1).succ_pos⟩ (cofreeLift hconn φ x)) := by
    have hgen : ∀ (m n : ℕ) (hmn : m = n) (hm : 0 < m) (hn : 0 < n) (w : ReducedTensorWords K M),
        component K M ⟨n, hn⟩ w = TensorPower.cast K M hmn (component K M ⟨m, hm⟩ w) := by
      rintro m _ rfl hm hn w
      rw [TensorPower.cast_refl, LinearEquiv.refl_apply]
    exact hgen _ _ (by omega) _ _ _
  have hcast_map (z : TensorPower K (a + b + 1 + 1) D) :
      TensorPower.cast K M (by omega : a + b + 1 + 1 = (a + 1) + (b + 1))
        (PiTensorProduct.map (fun _ ↦ φ) z) = PiTensorProduct.map (fun _ ↦ φ)
        (TensorPower.cast K D (by omega : a + b + 1 + 1 = (a + 1) + (b + 1)) z) := by
    refine PiTensorProduct.induction_on' z (fun r f ↦ ?_) fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂]
    simp [TensorPower.cast_tprod, Function.comp_def]
  have hmul_symm_map (z : TensorPower K ((a + 1) + (b + 1)) D) :
      (TensorPower.mulEquiv (R := K) (M := M) (n := a + 1) (m := b + 1)).symm
        (PiTensorProduct.map (fun _ ↦ φ) z) =
      TensorProduct.map (PiTensorProduct.map fun _ : Fin (a + 1) ↦ φ)
        (PiTensorProduct.map fun _ : Fin (b + 1) ↦ φ)
        ((TensorPower.mulEquiv (R := K) (M := D) (n := a + 1) (m := b + 1)).symm z) := by
    obtain ⟨w, rfl⟩ := (TensorPower.mulEquiv (R := K) (M := D) (n := a + 1)
      (m := b + 1)).surjective z
    exact (TensorPower.mulEquiv (R := K) (M := M) (n := a + 1) (m := b + 1)).injective <| by
      simpa using (LinearMap.congr_fun
        (TauCeti.TensorPower.mulEquiv_comp_map_const (a + 1) (b + 1) φ) w).symm
  -- Step 3: Apply the bidegree splitting of `iteratedComul` and match both tensor factors.
  rw [hcomp_eq, component_cofreeLift,
    PaperLib.InfinitesimalBialgebra.iteratedTensorEquivTensorPower_iteratedTensorMap_apply,
    hcast_map, hmul_symm_map,
    PaperLib.InfinitesimalBialgebra.mulEquiv_symm_cast_iteratedComul hδ a b x,
    TensorProduct.map_map]
  congr 1
  congr 1 <;>
    (refine LinearMap.ext fun y ↦ ?_;
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        component_cofreeLift,
        PaperLib.InfinitesimalBialgebra.iteratedTensorEquivTensorPower_iteratedTensorMap_apply])

/-- Pointwise commutation of `cofreeLift hconn φ` with `deconcatenation K M` and `δ`. -/
theorem deconcatenation_cofreeLift_apply {δ : D →ₗ[K] D ⊗[K] D}
    (hδ : _root_.InfinitesimalBialgebra.IsCoassociativeComul δ)
    (hconn : _root_.InfinitesimalBialgebra.IsConnectedCoalgebra δ) (φ : D →ₗ[K] M) (x : D) :
    deconcatenation K M (cofreeLift hconn φ x) =
      TensorProduct.map (cofreeLift hconn φ) (cofreeLift hconn φ) (δ x) :=
  LinearMap.congr_fun (deconcatenation_comp_cofreeLift hδ hconn φ) x

/-- Two non-counital coalgebra morphisms from a connected coalgebra `(D, δ)` into
`ReducedTensorWords K M` agree iff their single-letter projections agree. -/
theorem eq_of_deconcatenation_comp_eq {δ : D →ₗ[K] D ⊗[K] D}
    (hconn : _root_.InfinitesimalBialgebra.IsConnectedCoalgebra δ)
    {f₁ f₂ : D →ₗ[K] ReducedTensorWords K M}
    (hf₁ : deconcatenation K M ∘ₗ f₁ = TensorProduct.map f₁ f₁ ∘ₗ δ)
    (hf₂ : deconcatenation K M ∘ₗ f₂ = TensorProduct.map f₂ f₂ ∘ₗ δ)
    (hlet : letter K M ∘ₗ f₁ = letter K M ∘ₗ f₂) : f₁ = f₂ := by
  have hstep : ∀ p : ℕ, ∀ x ∈ _root_.InfinitesimalBialgebra.primFiltration δ p, f₁ x = f₂ x := by
    intro p
    induction p with
    | zero =>
      rintro _ rfl
      simp
    | succ p ih =>
      intro x hx
      refine eq_of_deconcatenation_eq_of_letter_eq K M ?_ (LinearMap.congr_fun hlet x)
      obtain ⟨t, ht⟩ := (_root_.InfinitesimalBialgebra.mem_primFiltration_succ_iff δ p x).mp hx
      have hsub : f₁ ∘ₗ (_root_.InfinitesimalBialgebra.primFiltration δ p).subtype =
          f₂ ∘ₗ (_root_.InfinitesimalBialgebra.primFiltration δ p).subtype :=
        LinearMap.ext fun y ↦ ih y.1 y.2
      rw [← LinearMap.comp_apply, hf₁, ← LinearMap.comp_apply, hf₂, LinearMap.comp_apply,
        LinearMap.comp_apply, ← ht, TensorProduct.map_map, TensorProduct.map_map, hsub]
  exact LinearMap.ext fun x ↦
    let ⟨p, hp⟩ := (_root_.InfinitesimalBialgebra.isConnectedCoalgebra_iff δ).mp hconn x
    hstep p x hp

/-- Universal uniqueness characterization of `cofreeLift hconn φ`. -/
theorem eq_cofreeLift_of_deconcatenation_comp {δ : D →ₗ[K] D ⊗[K] D}
    (hδ : _root_.InfinitesimalBialgebra.IsCoassociativeComul δ)
    (hconn : _root_.InfinitesimalBialgebra.IsConnectedCoalgebra δ) (φ : D →ₗ[K] M)
    {f : D →ₗ[K] ReducedTensorWords K M}
    (hf : deconcatenation K M ∘ₗ f = TensorProduct.map f f ∘ₗ δ)
    (hlet : letter K M ∘ₗ f = φ) : f = cofreeLift hconn φ :=
  eq_of_deconcatenation_comp_eq hconn hf (deconcatenation_comp_cofreeLift hδ hconn φ)
    (hlet.trans (letter_comp_cofreeLift hconn φ).symm)

/-- Existence and uniqueness of the non-counital coalgebra homomorphism
`f : D →ₗ[K] ReducedTensorWords K M` lifting `φ : D →ₗ[K] M` from a connected coassociative
coalgebra `(D, δ)`. -/
theorem existsUnique_cofreeLift {δ : D →ₗ[K] D ⊗[K] D}
    (hδ : _root_.InfinitesimalBialgebra.IsCoassociativeComul δ)
    (hconn : _root_.InfinitesimalBialgebra.IsConnectedCoalgebra δ) (φ : D →ₗ[K] M) :
    ∃! f : D →ₗ[K] ReducedTensorWords K M,
      deconcatenation K M ∘ₗ f = TensorProduct.map f f ∘ₗ δ ∧ letter K M ∘ₗ f = φ :=
  ⟨cofreeLift hconn φ, ⟨deconcatenation_comp_cofreeLift hδ hconn φ, letter_comp_cofreeLift hconn φ⟩,
    fun _ ⟨hf, hlet⟩ ↦ eq_cofreeLift_of_deconcatenation_comp hδ hconn φ hf hlet⟩

/-- Universal bijection between non-counital coalgebra morphisms `D →ₗ[K] ReducedTensorWords K M`
from a connected coassociative coalgebra `(D, δ)` and linear maps `D →ₗ[K] M`. -/
noncomputable def cofreeLiftEquiv {δ : D →ₗ[K] D ⊗[K] D}
    (hδ : _root_.InfinitesimalBialgebra.IsCoassociativeComul δ)
    (hconn : _root_.InfinitesimalBialgebra.IsConnectedCoalgebra δ) :
    {f : D →ₗ[K] ReducedTensorWords K M //
      deconcatenation K M ∘ₗ f = TensorProduct.map f f ∘ₗ δ} ≃ (D →ₗ[K] M) where
  toFun f := letter K M ∘ₗ f.1
  invFun φ := ⟨cofreeLift hconn φ, deconcatenation_comp_cofreeLift hδ hconn φ⟩
  left_inv f := Subtype.ext (eq_cofreeLift_of_deconcatenation_comp hδ hconn _ f.2 rfl).symm
  right_inv := letter_comp_cofreeLift hconn

/-- Forward evaluation of `cofreeLiftEquiv hδ hconn` composes a non-counital coalgebra morphism
with `letter K M`. -/
@[simp, grind =] theorem cofreeLiftEquiv_apply {δ : D →ₗ[K] D ⊗[K] D}
    (hδ : _root_.InfinitesimalBialgebra.IsCoassociativeComul δ)
    (hconn : _root_.InfinitesimalBialgebra.IsConnectedCoalgebra δ) (f) :
    cofreeLiftEquiv (M := M) hδ hconn f = letter K M ∘ₗ f.1 := by rfl

/-- Inverse evaluation of `cofreeLiftEquiv hδ hconn` on `φ : D →ₗ[K] M` yields the underlying
linear map `cofreeLift hconn φ`. -/
@[simp, grind =] theorem cofreeLiftEquiv_symm_apply {δ : D →ₗ[K] D ⊗[K] D}
    (hδ : _root_.InfinitesimalBialgebra.IsCoassociativeComul δ)
    (hconn : _root_.InfinitesimalBialgebra.IsConnectedCoalgebra δ) (φ : D →ₗ[K] M) :
    ((cofreeLiftEquiv hδ hconn).symm φ).1 = cofreeLift hconn φ := by rfl

end CofreeUniversal

end ReducedTensorWords

/-! ### 2. Coaugmentation-preserving morphisms and conilpotent coaugmented coalgebras -/

namespace CoalgHom

section PreservesCoaug

variable {R C D E : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [_root_.Coalgebra.Coaugmented R C] [AddCommMonoid D] [Module R D] [Coalgebra R D]
  [_root_.Coalgebra.Coaugmented R D] [AddCommMonoid E] [Module R E] [Coalgebra R E]
  [_root_.Coalgebra.Coaugmented R E]

/-- An `R`-coalgebra homomorphism `f : C →ₗc[R] D` preserves the coaugmentation if
`f ∘ η_C = η_D`. -/
def PreservesCoaug (f : C →ₗc[R] D) : Prop :=
  f.comp (_root_.Coalgebra.Coaugmented.coaug (R := R) (C := C)) =
    _root_.Coalgebra.Coaugmented.coaug (R := R) (C := D)

/-- Definitional characterization of `PaperLib.CoalgHom.PreservesCoaug f` as equality
`f.comp coaug = coaug`. -/
theorem preservesCoaug_def (f : C →ₗc[R] D) :
    PreservesCoaug f = (f.comp (_root_.Coalgebra.Coaugmented.coaug (R := R) (C := C)) =
      _root_.Coalgebra.Coaugmented.coaug (R := R) (C := D)) := by rfl

/-- An `R`-coalgebra homomorphism `f : C →ₗc[R] D` preserves the coaugmentation iff it maps
`Coalgebra.coaugUnit R C` to `Coalgebra.coaugUnit R D`. -/
@[simp, grind =] theorem preservesCoaug_iff {f : C →ₗc[R] D} :
    PreservesCoaug f ↔ f (_root_.Coalgebra.coaugUnit R C) = _root_.Coalgebra.coaugUnit R D := by
  rw [preservesCoaug_def]
  exact ⟨fun h ↦ by
      rw [_root_.Coalgebra.coaugUnit_def, _root_.Coalgebra.coaugUnit_def,
        ← _root_.CoalgHom.comp_apply, h],
    fun h ↦ _root_.CoalgHom.ext_of_ring (by
      rw [_root_.CoalgHom.comp_apply, ← _root_.Coalgebra.coaugUnit_def,
        ← _root_.Coalgebra.coaugUnit_def, h])⟩

/-- A coaugmentation-preserving coalgebra morphism maps `coaugUnit R C` to `coaugUnit R D`. -/
theorem PreservesCoaug.map_coaugUnit {f : C →ₗc[R] D} (hf : PreservesCoaug f) :
    f (_root_.Coalgebra.coaugUnit R C) = _root_.Coalgebra.coaugUnit R D :=
  preservesCoaug_iff.mp hf

/-- A coaugmentation-preserving coalgebra morphism intertwines `coaug` pointwise on `r : R`. -/
theorem PreservesCoaug.map_coaug {f : C →ₗc[R] D} (hf : PreservesCoaug f) (r : R) :
    f (_root_.Coalgebra.Coaugmented.coaug (R := R) (C := C) r) =
      _root_.Coalgebra.Coaugmented.coaug (R := R) (C := D) r :=
  congrArg (fun g : R →ₗc[R] D ↦ g r) ((preservesCoaug_def f).mp hf)

/-- The identity coalgebra homomorphism preserves the coaugmentation. -/
theorem preservesCoaug_id : PreservesCoaug (_root_.CoalgHom.id R C) := by
  rw [preservesCoaug_iff, _root_.CoalgHom.id_apply]

/-- Coaugmentation preservation is closed under composition of coalgebra homomorphisms. -/
theorem PreservesCoaug.comp {g : D →ₗc[R] E} {f : C →ₗc[R] D}
    (hg : PreservesCoaug g) (hf : PreservesCoaug f) : PreservesCoaug (g.comp f) := by
  rw [preservesCoaug_iff, _root_.CoalgHom.comp_apply, hf.map_coaugUnit, hg.map_coaugUnit]

end PreservesCoaug

end CoalgHom

namespace Finsupp

/-- Positive `[Nontrivial]` witness: on `Fin 2 →₀ ℤ` coaugmented at `0 : Fin 2`, the identity
coalgebra homomorphism preserves the coaugmentation. -/
theorem preservesCoaug_id_fin_two_int :
    CoalgHom.PreservesCoaug (_root_.CoalgHom.id ℤ (Fin 2 →₀ ℤ)) :=
  CoalgHom.preservesCoaug_id

/-- Negative `[Nontrivial]` witness: on `Fin 2 →₀ ℤ` coaugmented at `0 : Fin 2`, swapping `0` and
`1` defines a coalgebra homomorphism that does NOT preserve the coaugmentation. -/
theorem not_preservesCoaug_mapDomainCoalgHom_swap_fin_two_int :
    ¬ CoalgHom.PreservesCoaug (_root_.Finsupp.mapDomainCoalgHom ℤ (Equiv.swap (0 : Fin 2) 1)) := by
  rw [CoalgHom.preservesCoaug_iff]
  obtain ⟨e, he, _⟩ := (_root_.Finsupp.isGroupLikeElem_iff_existsUnique_single_one (R := ℤ)).mp
    (_root_.Coalgebra.isGroupLikeElem_coaugUnit ℤ (Fin 2 →₀ ℤ))
  rw [he, _root_.Finsupp.mapDomainCoalgHom_single]
  intro h
  rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨j, rfl⟩
  · simpa using congrArg (fun f : Fin 2 →₀ ℤ ↦ f 0) h
  · rw [Fin.eq_zero j] at h
    simpa using congrArg (fun f : Fin 2 →₀ ℤ ↦ f 1) h

end Finsupp

namespace Coalgebra

open _root_.Coalgebra

section ConilpotentCoaugmented

variable (K C : Type*) [CommRing K] [AddCommGroup C] [Module K C] [Coalgebra K C] [Coaugmented K C]

/-- A coaugmented `K`-coalgebra `C` is conilpotent if every `x ∈ ker ε` belongs to some step of
Quillen's primitive filtration for `reducedComul K C`. -/
def IsConilpotentCoaugmented : Prop :=
  ∀ x ∈ LinearMap.ker (counit (R := K) (A := C)),
    ∃ p : ℕ, x ∈ _root_.InfinitesimalBialgebra.primFiltration (reducedComul K C) p

/-- Definitional unfolding of `PaperLib.Coalgebra.IsConilpotentCoaugmented K C`. -/
theorem isConilpotentCoaugmented_def :
    IsConilpotentCoaugmented K C = (∀ x ∈ LinearMap.ker (counit (R := K) (A := C)),
      ∃ p : ℕ, x ∈ _root_.InfinitesimalBialgebra.primFiltration (reducedComul K C) p) := by rfl

/-- A coaugmented `K`-coalgebra `C` is conilpotent iff every `x ∈ ker ε` belongs to some step of
Quillen's primitive filtration for `reducedComul K C`. -/
theorem isConilpotentCoaugmented_iff :
    IsConilpotentCoaugmented K C ↔ ∀ x ∈ LinearMap.ker (counit (R := K) (A := C)),
      ∃ p : ℕ, x ∈ _root_.InfinitesimalBialgebra.primFiltration (reducedComul K C) p := Iff.rfl

/-- Canonical projection `coaugProjKer K C : C →ₗ[K] ker ε` onto the augmentation kernel. -/
def coaugProjKer : C →ₗ[K] LinearMap.ker (counit (R := K) (A := C)) :=
  (coaugProj K C).codRestrict (LinearMap.ker (counit (R := K) (A := C))) fun c ↦
    LinearMap.mem_ker.mpr (counit_coaugProj_apply K C c)

/-- Definitional formula for `coaugProjKer K C` as the codomain restriction of `coaugProj K C` to
`ker ε`. -/
theorem coaugProjKer_def :
    coaugProjKer K C = (coaugProj K C).codRestrict (LinearMap.ker (counit (R := K) (A := C)))
      fun c ↦ LinearMap.mem_ker.mpr (counit_coaugProj_apply K C c) := by rfl

/-- Coercing `coaugProjKer K C c` back to `C` yields `coaugProj K C c`. -/
@[simp, grind =] theorem coe_coaugProjKer_apply (c : C) :
    (coaugProjKer K C c : C) = coaugProj K C c := by rfl

/-- `coaugProjKer K C` is a left inverse to the inclusion of `ker ε` into `C`. -/
@[simp] theorem coaugProjKer_comp_subtype :
    coaugProjKer K C ∘ₗ (LinearMap.ker (counit (R := K) (A := C))).subtype = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext ((coaugProj_eq_self_iff_mem_ker_counit K C).mpr x.2)

/-- `coaugProjKer K C` fixes every element of `ker ε`. -/
@[simp] theorem coaugProjKer_subtype_apply (x : LinearMap.ker (counit (R := K) (A := C))) :
    coaugProjKer K C x.1 = x := LinearMap.congr_fun (coaugProjKer_comp_subtype K C) x

/-- `coaugProjKer K C` annihilates the coaugmentation unit `coaugUnit K C`. -/
@[simp] theorem coaugProjKer_coaugUnit : coaugProjKer K C (coaugUnit K C) = 0 :=
  Subtype.ext (coaugProj_coaugUnit K C)

private lemma eq_counit_smul_coaugUnit_add_coaugProjKer (c : C) :
    c = counit (R := K) c • coaugUnit K C + (coaugProjKer K C c : C) := by
  simp [coaugProj_apply]

/-- Canonical `K`-linear equivalence between the submodule of linear maps `φ : C →ₗ[K] M`
vanishing on `coaugUnit K C` and linear maps `ker ε →ₗ[K] M`. -/
def mapCoaugUnitZeroLinearEquiv (M : Type*) [AddCommGroup M] [Module K M] :
    LinearMap.ker (LinearMap.applyₗ (R := K) (M := C) (M₂ := M) (coaugUnit K C)) ≃ₗ[K]
      (LinearMap.ker (counit (R := K) (A := C)) →ₗ[K] M) where
  toFun φ := φ.1 ∘ₗ (LinearMap.ker (counit (R := K) (A := C))).subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := ⟨ψ ∘ₗ coaugProjKer K C, LinearMap.mem_ker.mpr <| by
    rw [LinearMap.applyₗ_apply_apply, LinearMap.comp_apply, coaugProjKer_coaugUnit, map_zero]⟩
  left_inv φ := Subtype.ext <| LinearMap.ext fun c ↦ by
    have h0 : φ.1 (coaugUnit K C) = 0 := LinearMap.mem_ker.mp φ.2
    conv_rhs => rw [eq_counit_smul_coaugUnit_add_coaugProjKer K C c, map_add, map_smul, h0,
      smul_zero, zero_add]
    rfl
  right_inv ψ := LinearMap.ext fun x ↦ by
    change ((ψ ∘ₗ coaugProjKer K C) ∘ₗ (LinearMap.ker (counit (R := K) (A := C))).subtype) x = ψ x
    rw [LinearMap.comp_assoc, coaugProjKer_comp_subtype, LinearMap.comp_id]

/-- Forward evaluation of `mapCoaugUnitZeroLinearEquiv K C M` restricts a linear map vanishing on
`coaugUnit K C` to `ker ε`. -/
@[simp, grind =] theorem mapCoaugUnitZeroLinearEquiv_apply {M : Type*} [AddCommGroup M]
    [Module K M]
    (φ : LinearMap.ker (LinearMap.applyₗ (R := K) (M := C) (M₂ := M) (coaugUnit K C))) :
    mapCoaugUnitZeroLinearEquiv K C M φ =
      φ.1 ∘ₗ (LinearMap.ker (counit (R := K) (A := C))).subtype := by rfl

/-- Inverse evaluation of `mapCoaugUnitZeroLinearEquiv K C M` precomposes `ψ : ker ε →ₗ[K] M` with
`coaugProjKer K C`. -/
@[simp, grind =] theorem mapCoaugUnitZeroLinearEquiv_symm_apply {M : Type*}
    [AddCommGroup M] [Module K M] (ψ : LinearMap.ker (counit (R := K) (A := C)) →ₗ[K] M) :
    ((mapCoaugUnitZeroLinearEquiv K C M).symm ψ).1 = ψ ∘ₗ coaugProjKer K C := by rfl

/-- Restricted non-counital coproduct `kerCounitComul K C : ker ε →ₗ[K] ker ε ⊗[K] ker ε`. -/
def kerCounitComul : LinearMap.ker (counit (R := K) (A := C)) →ₗ[K]
      LinearMap.ker (counit (R := K) (A := C)) ⊗[K] LinearMap.ker (counit (R := K) (A := C)) :=
  _root_.TensorProduct.map (coaugProjKer K C) (coaugProjKer K C) ∘ₗ
    reducedComul K C ∘ₗ (LinearMap.ker (counit (R := K) (A := C))).subtype

/-- Definitional composition of `kerCounitComul K C`. -/
theorem kerCounitComul_def :
    kerCounitComul K C = _root_.TensorProduct.map (coaugProjKer K C) (coaugProjKer K C) ∘ₗ
      reducedComul K C ∘ₗ (LinearMap.ker (counit (R := K) (A := C))).subtype := by rfl

/-- Pointwise evaluation of `kerCounitComul K C` on `x : ker ε`. -/
@[simp, grind =] theorem kerCounitComul_apply (x : LinearMap.ker (counit (R := K) (A := C))) :
    kerCounitComul K C x =
      _root_.TensorProduct.map (coaugProjKer K C) (coaugProjKer K C) (reducedComul K C x.1) :=
  by rfl

/-- Mapping the inclusion of `ker ε` on both tensor factors intertwines `kerCounitComul K C` with
`reducedComul K C` on `ker ε`. -/
@[simp] theorem map_subtype_comp_kerCounitComul :
    _root_.TensorProduct.map (LinearMap.ker (counit (R := K) (A := C))).subtype
        (LinearMap.ker (counit (R := K) (A := C))).subtype ∘ₗ kerCounitComul K C =
      reducedComul K C ∘ₗ (LinearMap.ker (counit (R := K) (A := C))).subtype :=
  LinearMap.ext fun x ↦ by
    obtain ⟨t, ht⟩ := reducedComul_mem_range_ker_counit K C x.2
    rw [LinearMap.comp_apply, LinearMap.comp_apply, kerCounitComul_apply, Submodule.coe_subtype,
      ← ht, _root_.TensorProduct.map_map, _root_.TensorProduct.map_map, LinearMap.comp_assoc,
      coaugProjKer_comp_subtype, LinearMap.comp_id]

/-- The restricted coproduct `kerCounitComul K C` on `ker ε` is coassociative. -/
theorem isCoassociativeComul_kerCounitComul :
    _root_.InfinitesimalBialgebra.IsCoassociativeComul (kerCounitComul K C) := by
  let I := LinearMap.ker (counit (R := K) (A := C))
  let ι := I.subtype
  let π := coaugProjKer K C
  have hinj : Function.Injective (_root_.TensorProduct.map ι (_root_.TensorProduct.map ι ι)) :=
    Function.LeftInverse.injective <| LinearMap.congr_fun (g := LinearMap.id)
      (f := _root_.TensorProduct.map π (_root_.TensorProduct.map π π) ∘ₗ
        _root_.TensorProduct.map ι (_root_.TensorProduct.map ι ι)) <| by
        rw [← _root_.TensorProduct.map_comp, ← _root_.TensorProduct.map_comp,
          coaugProjKer_comp_subtype, _root_.TensorProduct.map_id, _root_.TensorProduct.map_id]
  have hsub := map_subtype_comp_kerCounitComul K C
  have hr : _root_.TensorProduct.map (_root_.TensorProduct.map ι ι) ι ∘ₗ
      (kerCounitComul K C).rTensor I = (reducedComul K C).rTensor C ∘ₗ
        _root_.TensorProduct.map ι ι := by
    change _root_.TensorProduct.map _ _ ∘ₗ _root_.TensorProduct.map _ LinearMap.id =
      _root_.TensorProduct.map _ LinearMap.id ∘ₗ _root_.TensorProduct.map _ _
    rw [← _root_.TensorProduct.map_comp, ← _root_.TensorProduct.map_comp, hsub, LinearMap.comp_id,
      LinearMap.id_comp]
  have hl : _root_.TensorProduct.map ι (_root_.TensorProduct.map ι ι) ∘ₗ
      (kerCounitComul K C).lTensor I = (reducedComul K C).lTensor C ∘ₗ
        _root_.TensorProduct.map ι ι := by
    change _root_.TensorProduct.map _ _ ∘ₗ _root_.TensorProduct.map LinearMap.id _ =
      _root_.TensorProduct.map LinearMap.id _ ∘ₗ _root_.TensorProduct.map _ _
    rw [← _root_.TensorProduct.map_comp, ← _root_.TensorProduct.map_comp, hsub, LinearMap.comp_id,
      LinearMap.id_comp]
  refine LinearMap.ext fun x ↦ hinj ?_
  have hx := LinearMap.congr_fun hsub x
  have h1 := LinearMap.congr_fun hr (kerCounitComul K C x)
  have h2 := LinearMap.congr_fun hl (kerCounitComul K C x)
  have h3 := LinearMap.congr_fun (coassoc_reducedComul K C) x.1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype] at hx h1 h2 h3 ⊢
  rw [_root_.TensorProduct.map_map_assoc, h1, hx, h3, ← hx, ← h2]

/-- An element `x : ker ε` lies in step `p` of Quillen's primitive filtration for
`kerCounitComul K C` iff `(x : C)` lies in step `p` of Quillen's primitive filtration for
`reducedComul K C`. -/
theorem mem_primFiltration_kerCounitComul_iff (p : ℕ)
    (x : LinearMap.ker (counit (R := K) (A := C))) :
    x ∈ _root_.InfinitesimalBialgebra.primFiltration (kerCounitComul K C) p ↔
      (x : C) ∈ _root_.InfinitesimalBialgebra.primFiltration (reducedComul K C) p := by
  let I := LinearMap.ker (counit (R := K) (A := C))
  -- Step 1: Every step of the reduced primitive filtration lies inside `ker ε`.
  have hle : ∀ q, _root_.InfinitesimalBialgebra.primFiltration (reducedComul K C) q ≤ I := by
    intro q
    induction q with
    | zero => simp
    | succ q ihq =>
      intro y hy
      obtain ⟨s, hs⟩ := (_root_.InfinitesimalBialgebra.mem_primFiltration_succ_iff _ q y).mp hy
      let ev : (C ⊗[K] C) →ₗ[K] K := counit (R := K) ∘ₗ
        (_root_.TensorProduct.lid K C).toLinearMap ∘ₗ (counit (R := K)).rTensor C
      have hev1 : ev (reducedComul K C y) = -counit (R := K) y := by
        have h1 : ev (comul (R := K) y) = counit (R := K) y := by
          simp [ev, _root_.Coalgebra.rTensor_counit_comul]
        rw [reducedComul_apply, map_sub, map_sub, h1]
        simp [ev]
      have hev0 : ev (reducedComul K C y) = 0 := by
        rw [← hs]
        refine _root_.TensorProduct.inductionOn s (fun a b ↦ ?_)
          fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂]
        simp [ev, show counit (R := K) a.1 = 0 from ihq a.2]
      exact neg_eq_zero.mp (hev1.symm.trans hev0)
  -- Step 2: Compare both filtrations by induction on `p` via `ι` and `coaugProjKer`.
  induction p generalizing x with
  | zero => simp
  | succ p ih =>
    rw [_root_.InfinitesimalBialgebra.mem_primFiltration_succ_iff,
      _root_.InfinitesimalBialgebra.mem_primFiltration_succ_iff]
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
    · let j := (I.subtype ∘ₗ (_root_.InfinitesimalBialgebra.primFiltration
          (kerCounitComul K C) p).subtype).codRestrict
        (_root_.InfinitesimalBialgebra.primFiltration (reducedComul K C) p) fun u ↦ (ih u.1).mp u.2
      have hsub := LinearMap.congr_fun (map_subtype_comp_kerCounitComul K C) x
      simp only [LinearMap.comp_apply, Submodule.coe_subtype] at hsub
      exact ⟨_root_.TensorProduct.map j j t,
        by rw [← hsub, ← ht, _root_.TensorProduct.map_map, _root_.TensorProduct.map_map]; rfl⟩
    · let qMap := (coaugProjKer K C ∘ₗ (_root_.InfinitesimalBialgebra.primFiltration
          (reducedComul K C) p).subtype).codRestrict
        (_root_.InfinitesimalBialgebra.primFiltration (kerCounitComul K C) p) fun u ↦ (ih _).mpr <|
          by simp [coe_coaugProjKer_apply,
            (coaugProj_eq_self_iff_mem_ker_counit K C).mpr (hle p u.2)]
      exact ⟨_root_.TensorProduct.map qMap qMap t,
        by rw [kerCounitComul_apply, ← ht, _root_.TensorProduct.map_map,
          _root_.TensorProduct.map_map]; rfl⟩

variable {K C} in
/-- If `C` is a conilpotent coaugmented `K`-coalgebra, then `(ker ε, kerCounitComul K C)` is a
connected non-counital coalgebra. -/
theorem IsConilpotentCoaugmented.isConnectedCoalgebra_kerCounitComul
    (h : IsConilpotentCoaugmented K C) :
    _root_.InfinitesimalBialgebra.IsConnectedCoalgebra (kerCounitComul K C) :=
  fun x ↦ let ⟨p, hp⟩ := h x.1 x.2; ⟨p, (mem_primFiltration_kerCounitComul_iff K C p x).mpr hp⟩

end ConilpotentCoaugmented

end Coalgebra

/-! ### 3. Positive and negative `[Nontrivial]` witnesses for `IsConilpotentCoaugmented` -/

namespace TensorWords

open TauCeti TauCeti.TensorWords

section ConilpotenceWitness

variable (K M : Type*) [CommRing K] [AddCommGroup M] [Module K M]

private lemma reducedInclusion_filtration_le_primFiltration :
    ∀ n : ℕ, ∀ w ∈ TauCeti.ReducedTensorWords.filtration K M n, reducedInclusion K M w ∈
      _root_.InfinitesimalBialgebra.primFiltration
        (_root_.Coalgebra.reducedComul K (TensorWords K M)) n
  | 0, _, hw => by
    rw [TauCeti.ReducedTensorWords.filtration_zero, Submodule.mem_bot] at hw
    simp [hw]
  | n + 1, w, hw => by
    obtain ⟨t, ht⟩ :=
      TauCeti.ReducedTensorWords.map_deconcatenation_filtration_succ_le K M n ⟨w, hw, rfl⟩
    rw [_root_.InfinitesimalBialgebra.mem_primFiltration_succ_iff, reducedComul_reducedInclusion,
      ← ht]
    let j := (reducedInclusion K M ∘ₗ
        (TauCeti.ReducedTensorWords.filtration K M n).subtype).codRestrict
      (_root_.InfinitesimalBialgebra.primFiltration
        (_root_.Coalgebra.reducedComul K (TensorWords K M)) n)
      fun u ↦ reducedInclusion_filtration_le_primFiltration n u.1 u.2
    exact ⟨TensorProduct.map j j t, by rw [TensorProduct.map_map, TensorProduct.map_map]; rfl⟩

/-- Over any commutative ring `K`, `TensorWords K M` is a conilpotent coaugmented `K`-coalgebra. -/
theorem isConilpotentCoaugmented : Coalgebra.IsConilpotentCoaugmented K (TensorWords K M) :=
  fun _ hx ↦ let ⟨w, hw⟩ := (ker_counit K M).le hx
    let ⟨n, hn⟩ := TauCeti.ReducedTensorWords.exists_mem_filtration K M w
    ⟨n, hw ▸ reducedInclusion_filtration_le_primFiltration K M n w hn⟩

/-- Positive `[Nontrivial]` witness: `TensorWords ℤ ℤ` is a conilpotent coaugmented `ℤ`-coalgebra.
-/
theorem isConilpotentCoaugmented_int :
    Coalgebra.IsConilpotentCoaugmented ℤ (TensorWords ℤ ℤ) :=
  isConilpotentCoaugmented ℤ ℤ

end ConilpotenceWitness

end TensorWords

namespace Finsupp

/-- Negative `[Nontrivial]` witness: `Fin 2 →₀ ℤ` coaugmented at `0` is NOT conilpotent. -/
theorem not_isConilpotentCoaugmented_fin_two_int :
    ¬ Coalgebra.IsConilpotentCoaugmented ℤ (Fin 2 →₀ ℤ) := fun hconil ↦ by
  let C := Fin 2 →₀ ℤ
  obtain ⟨e, he, _⟩ := (_root_.Finsupp.isGroupLikeElem_iff_existsUnique_single_one (R := ℤ)).mp
    (_root_.Coalgebra.isGroupLikeElem_coaugUnit ℤ C)
  let j : Fin 2 := if e = 0 then 1 else 0
  have hej : e ≠ j := by by_cases h0 : e = 0 <;> simp [j, h0]
  let x : C := _root_.Finsupp.single j 1 - _root_.Finsupp.single e 1
  obtain ⟨p, hp⟩ := hconil x (by
    rw [LinearMap.mem_ker, map_sub, _root_.Finsupp.counit_single, _root_.Finsupp.counit_single,
      sub_self])
  let B : (C ⊗[ℤ] C) →ₗ[ℤ] C :=
    (TensorProduct.lid ℤ C).toLinearMap ∘ₗ TensorProduct.map (_root_.Finsupp.lapply j) LinearMap.id
  have hBt (a b : C) : B (a ⊗ₜ[ℤ] b) = a j • b := by
    change TensorProduct.lid ℤ C
      (TensorProduct.map (_root_.Finsupp.lapply j) LinearMap.id (a ⊗ₜ[ℤ] b)) = _
    rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]
    rfl
  have hev_e : (_root_.Finsupp.single e (1 : ℤ)) j = 0 := _root_.Finsupp.single_eq_of_ne hej.symm
  have hev_x : x j = 1 := by
    rw [_root_.Finsupp.sub_apply, _root_.Finsupp.single_eq_same, hev_e, sub_zero]
  have hB_red : B (_root_.Coalgebra.reducedComul ℤ C x) = x := by
    have hcx : CoalgebraStruct.comul (R := ℤ) x =
        _root_.Finsupp.single j 1 ⊗ₜ[ℤ] _root_.Finsupp.single j 1 -
        _root_.Finsupp.single e 1 ⊗ₜ[ℤ] _root_.Finsupp.single e 1 := by
      dsimp only [x]
      rw [map_sub, _root_.Finsupp.comul_single, _root_.Finsupp.comul_single]
      simp [CommSemiring.comul_apply]
    rw [_root_.Coalgebra.reducedComul_apply, he, hcx, map_sub, map_sub, map_sub, hBt, hBt, hBt, hBt,
      _root_.Finsupp.single_eq_same, hev_e, hev_x, one_smul, zero_smul, sub_zero]
    dsimp only [x]
    abel
  have hnot : ∀ q : ℕ,
      x ∉ _root_.InfinitesimalBialgebra.primFiltration (_root_.Coalgebra.reducedComul ℤ C) q := by
    intro q
    induction q with
    | zero =>
      rw [_root_.InfinitesimalBialgebra.primFiltration_zero, Submodule.mem_bot]
      intro hx0
      exact zero_ne_one ((congrArg (· j) hx0).symm.trans hev_x)
    | succ q ih =>
      intro hxq
      obtain ⟨s, hs⟩ :=
        (_root_.InfinitesimalBialgebra.mem_primFiltration_succ_iff _ q x).mp hxq
      refine ih (hB_red ▸ hs ▸ TensorProduct.inductionOn s (fun a b ↦ ?_) fun _ _ h₁ h₂ ↦ by
        rw [map_add, map_add]
        exact Submodule.add_mem _ h₁ h₂)
      rw [TensorProduct.map_tmul, hBt]
      exact Submodule.smul_mem _ (a.1 j) b.2
  exact hnot p hp

end Finsupp

/-! ### 4. Coaugmented cofree universal property and arity-one invertibility -/

namespace TensorWords

open TauCeti TauCeti.TensorWords

section CofreeCoaugmented

variable {K C M N : Type*} [CommRing K] [AddCommGroup C] [Module K C] [_root_.Coalgebra K C]
  [_root_.Coalgebra.Coaugmented K C] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- A coalgebra morphism into `TensorWords K M` preserves the coaugmentation iff it maps
`coaugUnit K C` to `1`. -/
@[grind =] theorem preservesCoaug_tensorWords_iff {F : C →ₗc[K] TensorWords K M} :
    CoalgHom.PreservesCoaug F ↔ F (_root_.Coalgebra.coaugUnit K C) = 1 := by
  rw [CoalgHom.preservesCoaug_iff, coaugUnit_eq_one]

/-- Every functorial coalgebra homomorphism `mapCoalgHom f` preserves the coaugmentation. -/
theorem preservesCoaug_mapCoalgHom (f : M →ₗ[K] N) :
    CoalgHom.PreservesCoaug (mapCoalgHom f) := by
  rw [preservesCoaug_tensorWords_iff, coaugUnit_eq_one, mapCoalgHom_apply,
    TauCeti.TensorWords.map_one]

/-- Every `TauCeti.ReducedTensorWords.coaugmentedCoalgHom hF` preserves the coaugmentation. -/
theorem preservesCoaug_coaugmentedCoalgHom
    {F : ReducedTensorWords K M →ₗ[K] ReducedTensorWords K N}
    (hF : TauCeti.ReducedTensorWords.IsCoalgHom K F) :
    CoalgHom.PreservesCoaug (TauCeti.ReducedTensorWords.coaugmentedCoalgHom hF) := by
  rw [preservesCoaug_tensorWords_iff, coaugUnit_eq_one, ← _root_.CoalgHom.coe_linearMapOfClass,
    TauCeti.ReducedTensorWords.coaugmentedCoalgHom_toLinearMap,
    TauCeti.ReducedTensorWords.coaugmentedMap_one]

private lemma reducedInclusion_reducedProjection_of_counit_eq_zero {x : TensorWords K M}
    (hx : CoalgebraStruct.counit (R := K) x = 0) :
    reducedInclusion K M (reducedProjection K M x) = x := by
  obtain ⟨w, rfl⟩ := (ker_counit K M).le (LinearMap.mem_ker.mpr hx)
  rw [reducedProjection_reducedInclusion]

private lemma reducedInclusion_reducedProjection_apply_reducedInclusion
    (F : TensorWords K M →ₗc[K] TensorWords K N) (w : ReducedTensorWords K M) :
    reducedInclusion K N (reducedProjection K N (F (reducedInclusion K M w))) =
      F (reducedInclusion K M w) :=
  reducedInclusion_reducedProjection_of_counit_eq_zero
    (by rw [CoalgHomClass.counit_comp_apply, counit_eq_counit, counit_reducedInclusion])

private lemma comul_kerCounit_eq
    (x : LinearMap.ker (CoalgebraStruct.counit (R := K) (A := C))) :
    CoalgebraStruct.comul (R := K) x.1 = _root_.Coalgebra.coaugUnit K C ⊗ₜ[K] x.1 +
      x.1 ⊗ₜ[K] _root_.Coalgebra.coaugUnit K C +
      TensorProduct.map (LinearMap.ker (CoalgebraStruct.counit (R := K) (A := C))).subtype
        (LinearMap.ker (CoalgebraStruct.counit (R := K) (A := C))).subtype
        (Coalgebra.kerCounitComul K C x) := by
  have hsub := LinearMap.congr_fun (Coalgebra.map_subtype_comp_kerCounitComul K C) x
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, _root_.Coalgebra.reducedComul_apply]
    at hsub
  rw [sub_sub] at hsub
  rw [eq_add_of_sub_eq hsub.symm]
  abel

/-- Universal coaugmented cofree lift `cofreeCoalgHom hC ψ : C →ₗc[K] TensorWords K M` from a
conilpotent coaugmented `K`-coalgebra `C`. -/
noncomputable def cofreeCoalgHom (hC : Coalgebra.IsConilpotentCoaugmented K C)
    (ψ : LinearMap.ker (CoalgebraStruct.counit (R := K) (A := C)) →ₗ[K] M) :
    C →ₗc[K] TensorWords K M where
  toLinearMap := (coaugmentation K M).toLinearMap ∘ₗ CoalgebraStruct.counit (R := K) (A := C) +
    reducedInclusion K M ∘ₗ PaperLib.ReducedTensorWords.cofreeLift
      hC.isConnectedCoalgebra_kerCounitComul ψ ∘ₗ Coalgebra.coaugProjKer K C
  counit_comp := LinearMap.ext fun c ↦ by simp [counit_eq_counit]
  map_comp_comul := LinearMap.ext fun c ↦ by
    let lft := PaperLib.ReducedTensorWords.cofreeLift hC.isConnectedCoalgebra_kerCounitComul ψ
    let g := (coaugmentation K M).toLinearMap ∘ₗ CoalgebraStruct.counit (R := K) (A := C) +
      reducedInclusion K M ∘ₗ lft ∘ₗ Coalgebra.coaugProjKer K C
    change TensorProduct.map g g (CoalgebraStruct.comul (R := K) c) =
      CoalgebraStruct.comul (R := K) (g c)
    have hsplit := Coalgebra.eq_counit_smul_coaugUnit_add_coaugProjKer K C c
    have hunit : g (_root_.Coalgebra.coaugUnit K C) = 1 := by simp [g, _root_.map_one]
    have hsub : g ∘ₗ (LinearMap.ker (CoalgebraStruct.counit (R := K) (A := C))).subtype =
        reducedInclusion K M ∘ₗ lft := LinearMap.ext fun y ↦ by simp [g]
    conv_lhs => rw [hsplit]
    conv_rhs => rw [hsplit]
    simp only [map_add, map_smul]
    congr 1
    · rw [_root_.Coalgebra.comul_coaugUnit, TensorProduct.map_tmul, hunit,
        comul_eq_deconcatenation, deconcatenation_one]
    · let x := Coalgebra.coaugProjKer K C c
      have hx : g x.1 = reducedInclusion K M (lft x) := LinearMap.congr_fun hsub x
      rw [comul_kerCounit_eq x, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
        hunit, hx, TensorProduct.map_map, hsub, ← TensorProduct.map_map,
        ← PaperLib.ReducedTensorWords.deconcatenation_cofreeLift_apply
          (Coalgebra.isCoassociativeComul_kerCounitComul K C)
          hC.isConnectedCoalgebra_kerCounitComul ψ x,
        comul_eq_deconcatenation, deconcatenation_comp_reducedInclusion_apply]

/-- Definitional underlying linear map of `cofreeCoalgHom hC ψ`. -/
theorem cofreeCoalgHom_def (hC : Coalgebra.IsConilpotentCoaugmented K C)
    (ψ : LinearMap.ker (CoalgebraStruct.counit (R := K) (A := C)) →ₗ[K] M) :
    (cofreeCoalgHom hC ψ : C →ₗ[K] TensorWords K M) = (coaugmentation K M).toLinearMap ∘ₗ
      CoalgebraStruct.counit + reducedInclusion K M ∘ₗ
        PaperLib.ReducedTensorWords.cofreeLift hC.isConnectedCoalgebra_kerCounitComul ψ ∘ₗ
          Coalgebra.coaugProjKer K C := by
  ext c
  rfl

/-- Pointwise evaluation of `cofreeCoalgHom hC ψ` on `c : C`. -/
@[simp, grind =] theorem cofreeCoalgHom_apply (hC : Coalgebra.IsConilpotentCoaugmented K C)
    (ψ : LinearMap.ker (CoalgebraStruct.counit (R := K) (A := C)) →ₗ[K] M) (c : C) :
    cofreeCoalgHom hC ψ c =
      coaugmentation K M (CoalgebraStruct.counit (R := K) c) + reducedInclusion K M
        (PaperLib.ReducedTensorWords.cofreeLift hC.isConnectedCoalgebra_kerCounitComul ψ
          (Coalgebra.coaugProjKer K C c)) :=
  LinearMap.congr_fun (cofreeCoalgHom_def hC ψ) c

/-- The coaugmented cofree lift `cofreeCoalgHom hC ψ` preserves the coaugmentation. -/
theorem preservesCoaug_cofreeCoalgHom (hC : Coalgebra.IsConilpotentCoaugmented K C)
    (ψ : LinearMap.ker (CoalgebraStruct.counit (R := K) (A := C)) →ₗ[K] M) :
    CoalgHom.PreservesCoaug (cofreeCoalgHom hC ψ) := by
  rw [preservesCoaug_tensorWords_iff, cofreeCoalgHom_apply, _root_.Coalgebra.counit_coaugUnit,
    Coalgebra.coaugProjKer_coaugUnit, map_zero, map_zero, add_zero, coaugmentation_apply,
    _root_.map_one]

/-- Composing `letter K M` with `cofreeCoalgHom hC ψ` restricted to `ker ε` recovers `ψ`. -/
@[simp, grind =] theorem letter_comp_cofreeCoalgHom_subtype
    (hC : Coalgebra.IsConilpotentCoaugmented K C)
    (ψ : LinearMap.ker (CoalgebraStruct.counit (R := K) (A := C)) →ₗ[K] M) :
    letter K M ∘ₗ (cofreeCoalgHom hC ψ : C →ₗ[K] TensorWords K M) ∘ₗ
      (LinearMap.ker (CoalgebraStruct.counit (R := K) (A := C))).subtype = ψ :=
  LinearMap.ext fun x ↦ by simp [cofreeCoalgHom_apply]

/-- For `φ : C →ₗ[K] M` vanishing on `coaugUnit K C`, composing `letter K M` with the cofree
lift of `φ` restricted to `ker ε` recovers `φ`. -/
@[simp] theorem letter_comp_cofreeCoalgHom_of_map_coaugUnit_eq_zero
    (hC : Coalgebra.IsConilpotentCoaugmented K C) {φ : C →ₗ[K] M}
    (hφ : φ (_root_.Coalgebra.coaugUnit K C) = 0) :
    letter K M ∘ₗ (cofreeCoalgHom hC
      (φ ∘ₗ (LinearMap.ker (CoalgebraStruct.counit (R := K) (A := C))).subtype) :
        C →ₗ[K] TensorWords K M) = φ :=
  LinearMap.ext fun c ↦ by
    conv_rhs => rw [Coalgebra.eq_counit_smul_coaugUnit_add_coaugProjKer K C c, map_add, map_smul,
      hφ, smul_zero, zero_add]
    have hsub := LinearMap.congr_fun (letter_comp_cofreeCoalgHom_subtype hC
      (φ ∘ₗ (LinearMap.ker (CoalgebraStruct.counit (R := K) (A := C))).subtype))
      (Coalgebra.coaugProjKer K C c)
    simp only [LinearMap.comp_apply, Submodule.coe_subtype] at hsub ⊢
    rw [← hsub]
    simp [cofreeCoalgHom_apply, Algebra.algebraMap_eq_smul_one]

/-- Uniqueness of coaugmentation-preserving coalgebra homomorphisms `C →ₗc[K] TensorWords K M`. -/
theorem coalgHom_eq_of_letter_comp_eq (hC : Coalgebra.IsConilpotentCoaugmented K C)
    {F₁ F₂ : C →ₗc[K] TensorWords K M} (hF₁ : CoalgHom.PreservesCoaug F₁)
    (hF₂ : CoalgHom.PreservesCoaug F₂)
    (hlet : letter K M ∘ₗ (F₁ : C →ₗ[K] TensorWords K M) =
      letter K M ∘ₗ (F₂ : C →ₗ[K] TensorWords K M)) : F₁ = F₂ := by
  let I := LinearMap.ker (CoalgebraStruct.counit (R := K) (A := C))
  -- Step 1: Projecting any coaugmentation-preserving `F` to `ker ε → ReducedTensorWords K M` yields
  -- a non-counital coalgebra morphism.
  have hred_comm {F : C →ₗc[K] TensorWords K M} (hF : CoalgHom.PreservesCoaug F) :
      TauCeti.ReducedTensorWords.deconcatenation K M ∘ₗ
          (reducedProjection K M ∘ₗ F.toLinearMap ∘ₗ I.subtype) =
        TensorProduct.map (reducedProjection K M ∘ₗ F.toLinearMap ∘ₗ I.subtype)
          (reducedProjection K M ∘ₗ F.toLinearMap ∘ₗ I.subtype) ∘ₗ Coalgebra.kerCounitComul K C :=
    LinearMap.ext fun x ↦ by
      have hFx : reducedInclusion K M (reducedProjection K M (F x.1)) = F x.1 :=
        reducedInclusion_reducedProjection_of_counit_eq_zero
          (by rw [CoalgHomClass.counit_comp_apply]; exact x.2)
      have hFe : F (_root_.Coalgebra.coaugUnit K C) = 1 := preservesCoaug_tensorWords_iff.mp hF
      have hproj := congrArg (TensorProduct.map (reducedProjection K M) (reducedProjection K M))
        (by rw [← comul_eq_deconcatenation, _root_.CoalgHom.toLinearMap_eq_ofClass,
          CoalgHomClass.map_comp_comul_apply] : deconcatenation K M (F x.1) =
            TensorProduct.map F.toLinearMap F.toLinearMap (CoalgebraStruct.comul (R := K) x.1))
      rw [← hFx, map_reducedProjection_deconcatenation_reducedInclusion, comul_kerCounit_eq x,
        map_add, map_add, map_add, map_add] at hproj
      simp only [TensorProduct.map_tmul, _root_.CoalgHom.toLinearMap_eq_ofClass,
        _root_.CoalgHom.coe_linearMapOfClass, hFe, reducedProjection_one, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, add_zero, zero_add] at hproj
      simp only [LinearMap.comp_apply, Submodule.coe_subtype,
        _root_.CoalgHom.toLinearMap_eq_ofClass,
        _root_.CoalgHom.coe_linearMapOfClass, hproj, TensorProduct.map_map]
      rfl
  -- Step 2: Apply reduced cofree uniqueness on `ker ε` and reconstruct on `C` via `coaugProjKer`.
  have hsub_eq : reducedProjection K M ∘ₗ F₁.toLinearMap ∘ₗ I.subtype =
      reducedProjection K M ∘ₗ F₂.toLinearMap ∘ₗ I.subtype :=
    PaperLib.ReducedTensorWords.eq_of_deconcatenation_comp_eq
      hC.isConnectedCoalgebra_kerCounitComul (hred_comm hF₁) (hred_comm hF₂) (by
        rw [letter_def, LinearMap.comp_assoc, LinearMap.comp_assoc] at hlet
        simpa only [LinearMap.comp_assoc, _root_.CoalgHom.toLinearMap_eq_ofClass] using
          congrArg (· ∘ₗ I.subtype) hlet)
  refine _root_.CoalgHom.ext fun c ↦ ?_
  rw [Coalgebra.eq_counit_smul_coaugUnit_add_coaugProjKer K C c, map_add, map_add, map_smul,
    map_smul, preservesCoaug_tensorWords_iff.mp hF₁, preservesCoaug_tensorWords_iff.mp hF₂]
  congr 1
  let x := Coalgebra.coaugProjKer K C c
  have h12 := congrArg (reducedInclusion K M) (LinearMap.congr_fun hsub_eq x)
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, _root_.CoalgHom.toLinearMap_eq_ofClass,
    _root_.CoalgHom.coe_linearMapOfClass] at h12
  rwa [reducedInclusion_reducedProjection_of_counit_eq_zero
      (by rw [CoalgHomClass.counit_comp_apply]; exact x.2),
    reducedInclusion_reducedProjection_of_counit_eq_zero
      (by rw [CoalgHomClass.counit_comp_apply]; exact x.2)] at h12

/-- Existence and uniqueness of the coaugmentation-preserving `K`-coalgebra homomorphism
`F : C →ₗc[K] TensorWords K M` lifting any `φ : C →ₗ[K] M` with `φ (coaugUnit K C) = 0`. -/
theorem existsUnique_cofreeCoalgHom_of_map_coaugUnit_eq_zero
    (hC : Coalgebra.IsConilpotentCoaugmented K C) {φ : C →ₗ[K] M}
    (hφ : φ (_root_.Coalgebra.coaugUnit K C) = 0) :
    ∃! F : C →ₗc[K] TensorWords K M,
      CoalgHom.PreservesCoaug F ∧ letter K M ∘ₗ (F : C →ₗ[K] TensorWords K M) = φ :=
  ⟨cofreeCoalgHom hC (φ ∘ₗ (LinearMap.ker (CoalgebraStruct.counit (R := K) (A := C))).subtype),
    ⟨preservesCoaug_cofreeCoalgHom hC _, letter_comp_cofreeCoalgHom_of_map_coaugUnit_eq_zero hC hφ⟩,
    fun _ ⟨hF, hlet⟩ ↦ coalgHom_eq_of_letter_comp_eq hC hF (preservesCoaug_cofreeCoalgHom hC _)
      (hlet.trans (letter_comp_cofreeCoalgHom_of_map_coaugUnit_eq_zero hC hφ).symm)⟩

private lemma letter_comp_coaugUnit_eq_zero {F : C →ₗc[K] TensorWords K M}
    (hF : CoalgHom.PreservesCoaug F) :
    (letter K M ∘ₗ (F : C →ₗ[K] TensorWords K M)) (_root_.Coalgebra.coaugUnit K C) = 0 := by
  rw [LinearMap.comp_apply, _root_.CoalgHom.coe_linearMapOfClass,
    preservesCoaug_tensorWords_iff.mp hF, letter_one]

/-- Universal equivalence between coaugmentation-preserving coalgebra homomorphisms
`C →ₗc[K] TensorWords K M` and linear maps `φ : C →ₗ[K] M` vanishing on `coaugUnit K C`. -/
noncomputable def cofreeCoalgHomEquiv (hC : Coalgebra.IsConilpotentCoaugmented K C) :
    {F : C →ₗc[K] TensorWords K M // CoalgHom.PreservesCoaug F} ≃
      {φ : C →ₗ[K] M // φ (_root_.Coalgebra.coaugUnit K C) = 0} where
  toFun F := ⟨letter K M ∘ₗ (F.1 : C →ₗ[K] TensorWords K M), letter_comp_coaugUnit_eq_zero F.2⟩
  invFun φ := ⟨cofreeCoalgHom hC (φ.1 ∘ₗ (LinearMap.ker CoalgebraStruct.counit).subtype),
    preservesCoaug_cofreeCoalgHom hC _⟩
  left_inv F := Subtype.ext <| coalgHom_eq_of_letter_comp_eq hC (preservesCoaug_cofreeCoalgHom hC _)
    F.2 (letter_comp_cofreeCoalgHom_of_map_coaugUnit_eq_zero hC (letter_comp_coaugUnit_eq_zero F.2))
  right_inv φ := Subtype.ext (letter_comp_cofreeCoalgHom_of_map_coaugUnit_eq_zero hC φ.2)

/-- Forward evaluation of `cofreeCoalgHomEquiv hC` extracts the single-letter projection
`letter K M ∘ₗ F`. -/
@[simp, grind =] theorem cofreeCoalgHomEquiv_apply (hC : Coalgebra.IsConilpotentCoaugmented K C)
    (F) : (cofreeCoalgHomEquiv (M := M) hC F).1 = letter K M ∘ₗ (F.1 : C →ₗ[K] TensorWords K M) :=
  by rfl

/-- Inverse evaluation of `cofreeCoalgHomEquiv hC` lifts `φ` via `cofreeCoalgHom hC` applied to
`φ` restricted to `ker ε`. -/
@[simp, grind =] theorem cofreeCoalgHomEquiv_symm_apply
    (hC : Coalgebra.IsConilpotentCoaugmented K C)
    (φ : {φ : C →ₗ[K] M // φ (_root_.Coalgebra.coaugUnit K C) = 0}) :
    ((cofreeCoalgHomEquiv hC).symm φ).1 =
      cofreeCoalgHom hC (φ.1 ∘ₗ (LinearMap.ker CoalgebraStruct.counit).subtype) := by rfl

/-- Universal equivalence between coaugmentation-preserving coalgebra homomorphisms
`C →ₗc[K] TensorWords K M` and linear maps `ker ε →ₗ[K] M`. -/
noncomputable def cofreeCoalgHomKerEquiv (hC : Coalgebra.IsConilpotentCoaugmented K C) :
    {F : C →ₗc[K] TensorWords K M // CoalgHom.PreservesCoaug F} ≃
      (LinearMap.ker (CoalgebraStruct.counit (R := K) (A := C)) →ₗ[K] M) where
  toFun F := (letter K M ∘ₗ (F.1 : C →ₗ[K] TensorWords K M)) ∘ₗ
    (LinearMap.ker CoalgebraStruct.counit).subtype
  invFun ψ := ⟨cofreeCoalgHom hC ψ, preservesCoaug_cofreeCoalgHom hC ψ⟩
  left_inv F := Subtype.ext <| coalgHom_eq_of_letter_comp_eq hC (preservesCoaug_cofreeCoalgHom hC _)
    F.2 (letter_comp_cofreeCoalgHom_of_map_coaugUnit_eq_zero hC (letter_comp_coaugUnit_eq_zero F.2))
  right_inv := letter_comp_cofreeCoalgHom_subtype hC

/-- Forward evaluation of `cofreeCoalgHomKerEquiv hC` restricts `letter K M ∘ₗ F` to `ker ε`. -/
@[simp, grind =] theorem cofreeCoalgHomKerEquiv_apply (hC : Coalgebra.IsConilpotentCoaugmented K C)
    (F) : cofreeCoalgHomKerEquiv (M := M) hC F = (letter K M ∘ₗ (F.1 : C →ₗ[K] TensorWords K M)) ∘ₗ
      (LinearMap.ker CoalgebraStruct.counit).subtype := by rfl

/-- Inverse evaluation of `cofreeCoalgHomKerEquiv hC` on `ψ : ker ε →ₗ[K] M` yields
`cofreeCoalgHom hC ψ`. -/
@[simp, grind =] theorem cofreeCoalgHomKerEquiv_symm_apply
    (hC : Coalgebra.IsConilpotentCoaugmented K C)
    (ψ : LinearMap.ker (CoalgebraStruct.counit (R := K) (A := C)) →ₗ[K] M) :
    ((cofreeCoalgHomKerEquiv hC).symm ψ).1 = cofreeCoalgHom hC ψ := by rfl

private lemma isCoalgHom_reducedProjection_comp_reducedInclusion
    {F : TensorWords K M →ₗc[K] TensorWords K N} (hF : CoalgHom.PreservesCoaug F) :
    TauCeti.ReducedTensorWords.IsCoalgHom K
      (reducedProjection K N ∘ₗ F.toLinearMap ∘ₗ reducedInclusion K M) := by
  rw [TauCeti.ReducedTensorWords.isCoalgHom_iff]
  refine LinearMap.ext fun w ↦ ?_
  have hF1 : F 1 = 1 := by simpa [coaugUnit_eq_one] using preservesCoaug_tensorWords_iff.mp hF
  have hproj := congrArg (TensorProduct.map (reducedProjection K N) (reducedProjection K N))
    (by rw [← comul_eq_deconcatenation, ← comul_eq_deconcatenation,
        _root_.CoalgHom.toLinearMap_eq_ofClass, CoalgHomClass.map_comp_comul_apply] :
      deconcatenation K N (F (reducedInclusion K M w)) =
        TensorProduct.map F.toLinearMap F.toLinearMap
          (deconcatenation K M (reducedInclusion K M w)))
  rw [← reducedInclusion_reducedProjection_apply_reducedInclusion F w,
    map_reducedProjection_deconcatenation_reducedInclusion,
    deconcatenation_comp_reducedInclusion_apply, map_add, map_add, map_add, map_add] at hproj
  simp only [TensorProduct.map_tmul, _root_.CoalgHom.toLinearMap_eq_ofClass,
    _root_.CoalgHom.coe_linearMapOfClass, hF1, reducedProjection_one,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add] at hproj
  simp only [LinearMap.comp_apply, _root_.CoalgHom.toLinearMap_eq_ofClass,
    _root_.CoalgHom.coe_linearMapOfClass, hproj, TensorProduct.map_map]

private lemma eq_coaugmentedMap_of_preservesCoaug
    {F : TensorWords K M →ₗc[K] TensorWords K N} (hF : CoalgHom.PreservesCoaug F) :
    F.toLinearMap = TauCeti.ReducedTensorWords.coaugmentedMap
        (reducedProjection K N ∘ₗ F.toLinearMap ∘ₗ reducedInclusion K M) := by
  have hF1 : F 1 = 1 := by simpa [coaugUnit_eq_one] using preservesCoaug_tensorWords_iff.mp hF
  refine TauCeti.ReducedTensorWords.coaugmentedMap_unique _ F.toLinearMap (LinearMap.ext fun r ↦ by
      simp [Algebra.algebraMap_eq_smul_one, _root_.CoalgHom.toLinearMap_eq_ofClass, hF1])
    (LinearMap.ext fun w ↦ by simp only [LinearMap.comp_apply,
        _root_.CoalgHom.toLinearMap_eq_ofClass, _root_.CoalgHom.coe_linearMapOfClass,
        reducedInclusion_reducedProjection_apply_reducedInclusion])

/-- Coaugmented invertibility criterion: a coaugmentation-preserving coalgebra morphism
`F : TensorWords K M →ₗc[K] TensorWords K N` is bijective iff its arity-one linear map
`letter K N ∘ₗ F.toLinearMap ∘ₗ ofLetter K M : M →ₗ[K] N` is bijective. -/
theorem bijective_iff_bijective_letter_comp_ofLetter
    {F : TensorWords K M →ₗc[K] TensorWords K N} (hF : CoalgHom.PreservesCoaug F) :
    Function.Bijective F ↔ Function.Bijective (letter K N ∘ₗ F.toLinearMap ∘ₗ ofLetter K M) := by
  let Fpos := reducedProjection K N ∘ₗ F.toLinearMap ∘ₗ reducedInclusion K M
  have hFpos : TauCeti.ReducedTensorWords.IsCoalgHom K Fpos :=
    isCoalgHom_reducedProjection_comp_reducedInclusion hF
  have hlet_eq :
      TauCeti.ReducedTensorWords.letter K N ∘ₗ Fpos ∘ₗ TauCeti.ReducedTensorWords.ofLetter K M =
      letter K N ∘ₗ F.toLinearMap ∘ₗ ofLetter K M := by
    rw [letter_def, ofLetter_def]
    ext m
    rfl
  constructor
  · -- Step 1: Forward direction — restrict the inverse coalgebra equivalence to `Fpos`.
    intro hbij
    let E : TensorWords K M ≃ₗc[K] TensorWords K N := CoalgEquiv.ofBijective (f := F) hbij
    let Gpos := reducedProjection K M ∘ₗ E.symm.toLinearMap ∘ₗ reducedInclusion K N
    have hGF : Gpos ∘ₗ Fpos = LinearMap.id := LinearMap.ext fun w ↦ by
      simp only [Gpos, Fpos, LinearMap.comp_apply, _root_.CoalgHom.toLinearMap_eq_ofClass,
        _root_.CoalgHom.coe_linearMapOfClass,
        reducedInclusion_reducedProjection_apply_reducedInclusion]
      exact (congrArg (reducedProjection K M) (E.symm_apply_apply _)).trans
        (reducedProjection_reducedInclusion K M w)
    have hFG : Fpos ∘ₗ Gpos = LinearMap.id := LinearMap.ext fun w ↦ by
      simp only [Gpos, Fpos, LinearMap.comp_apply, _root_.CoalgHom.toLinearMap_eq_ofClass,
        _root_.CoalgHom.coe_linearMapOfClass,
        reducedInclusion_reducedProjection_apply_reducedInclusion]
      exact (congrArg (reducedProjection K N) (E.apply_symm_apply _)).trans
        (reducedProjection_reducedInclusion K N w)
    rw [← hlet_eq]
    exact hFpos.letter_comp_comp_ofLetter_bijective (e := LinearEquiv.ofLinearMap Fpos Gpos hFG hGF)
  · -- Step 2: Converse — invert `Fpos` via reduced filtration invertibility and re-augment.
    intro hbij1
    rw [← hlet_eq] at hbij1
    let ePos := LinearEquiv.ofBijective Fpos
      (hFpos.bijective_of_letter_comp_comp_ofLetter_bijective hbij1)
    have hL : TauCeti.ReducedTensorWords.coaugmentedMap ePos.symm.toLinearMap ∘ₗ F.toLinearMap =
        LinearMap.id := by
      rw [eq_coaugmentedMap_of_preservesCoaug hF, ← TauCeti.ReducedTensorWords.coaugmentedMap_comp,
        show ePos.symm.toLinearMap ∘ₗ Fpos = LinearMap.id from LinearMap.ext ePos.symm_apply_apply,
        TauCeti.ReducedTensorWords.coaugmentedMap_id]
    have hR : F.toLinearMap ∘ₗ TauCeti.ReducedTensorWords.coaugmentedMap ePos.symm.toLinearMap =
        LinearMap.id := by
      rw [eq_coaugmentedMap_of_preservesCoaug hF, ← TauCeti.ReducedTensorWords.coaugmentedMap_comp,
        show Fpos ∘ₗ ePos.symm.toLinearMap = LinearMap.id from LinearMap.ext ePos.apply_symm_apply,
        TauCeti.ReducedTensorWords.coaugmentedMap_id]
    exact ⟨Function.LeftInverse.injective (LinearMap.congr_fun hL),
      Function.RightInverse.surjective (LinearMap.congr_fun hR)⟩

/-- Bundle a coaugmentation-preserving coalgebra morphism
`F : TensorWords K M →ₗc[K] TensorWords K N` with bijective arity-one linear part as a
`K`-coalgebra equivalence. -/
noncomputable def coalgEquivOfLetterBijective
    {F : TensorWords K M →ₗc[K] TensorWords K N} (hF : CoalgHom.PreservesCoaug F)
    (hbij : Function.Bijective (letter K N ∘ₗ F.toLinearMap ∘ₗ ofLetter K M)) :
    TensorWords K M ≃ₗc[K] TensorWords K N :=
  CoalgEquiv.ofBijective (f := F) ((bijective_iff_bijective_letter_comp_ofLetter hF).mpr hbij)

/-- The underlying coalgebra homomorphism of `coalgEquivOfLetterBijective hF hbij` is `F`. -/
theorem coalgEquivOfLetterBijective_def {F : TensorWords K M →ₗc[K] TensorWords K N}
    (hF : CoalgHom.PreservesCoaug F)
    (hbij : Function.Bijective (letter K N ∘ₗ F.toLinearMap ∘ₗ ofLetter K M)) :
    (coalgEquivOfLetterBijective hF hbij : TensorWords K M →ₗc[K] TensorWords K N) = F := by
  ext
  rfl

/-- Pointwise evaluation of `coalgEquivOfLetterBijective hF hbij` agrees with `F`. -/
@[simp, grind =] theorem coalgEquivOfLetterBijective_apply
    {F : TensorWords K M →ₗc[K] TensorWords K N} (hF : CoalgHom.PreservesCoaug F)
    (hbij : Function.Bijective (letter K N ∘ₗ F.toLinearMap ∘ₗ ofLetter K M))
    (w : TensorWords K M) : coalgEquivOfLetterBijective hF hbij w = F w := by rfl

end CofreeCoaugmented

end TensorWords

end PaperLib

end
