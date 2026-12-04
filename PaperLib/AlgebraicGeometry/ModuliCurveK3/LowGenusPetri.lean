module

public import PaperLib.AlgebraicGeometry.Curves.BrillNoether
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Genus
public import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
public import TauCeti.FieldTheory.FunctionField.Place.ConstantField
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Uniqueness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Genus Gieseker--Petri Generality and Bilinear Petri Characterization

This file establishes two foundational ingredients for Gieseker--Petri generality over an
algebraically closed field `k` of arbitrary characteristic:

1. **Structural and Bilinear Properties of the Petri Map**:
   - Invariance of injectivity of `TauCeti.Divisor.petriMap D K` under the duality swap
     `D ↦ K - D` (`injective_petriMap_symm`), linear equivalence of `D` and `K`, and
     automatic injectivity whenever `ℓ(D) ≤ 1` (`injective_petriMap_of_dim_le_one`).
   - Automatic Gieseker--Petri injectivity on every function field of genus `g ≤ 2`
     (`injective_petriMap_of_genus_le_two`).
   - The **divisor-free bilinear characterization** (`exists_not_injective_petriMap_iff`):
     failure of Gieseker--Petri for some divisor `D` is equivalent to the existence of
     `2 ≤ r ≤ g` and linearly independent families `ξ, η : Fin r → L(K)` with `ξ 0 = η 0`,
     `∑ i, ξ i * η i = 0`, and `∀ i j, ∃ ζ ∈ L(K), ξ i * η j = η 0 * ζ`. This depends only
     on the multiplication pairing `L(K) × L(K) → L(2K)` and eliminates all divisor quantifiers
     in first-order descent.

2. **Explicit Low-Genus Function Fields in All Characteristics**:
   - Genus `0`: `RatFunc k`.
   - Genus `1`: `y² = x³ - x` when `char k ≠ 2` and `y² - y = x³` when `char k = 2`.
   - Genus `2`: `y² = x⁵ - x` when `char k ≠ 2` and `y² - y = x⁵` when `char k = 2`.
   - `giesekerPetri_generality_of_le_two`: Gieseker--Petri generality for every `g ≤ 2`.

## Main declarations

* `AlgebraicGeometry.injective_petriMap_of_dim_le_one`
* `AlgebraicGeometry.injective_petriMap_symm`
* `AlgebraicGeometry.injective_petriMap_of_linearlyEquivalent_left`
* `AlgebraicGeometry.injective_petriMap_of_linearlyEquivalent_right`
* `AlgebraicGeometry.exists_not_injective_petriMap_iff`
* `AlgebraicGeometry.injective_petriMap_of_genus_le_two`
* `AlgebraicGeometry.oddPowerCurvePoly`, `AlgebraicGeometry.artinSchreierOddPoly`
* `AlgebraicGeometry.giesekerPetri_generality_of_le_two`
-/

@[expose] public section

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField TensorProduct

namespace AlgebraicGeometry

universe u

section PetriStructure

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- When `ℓ(D) ≤ 1` on a function field, the Petri map `L(D) ⊗ L(K - D) → L(K)` is injective
because `F` is a field and multiplication by a nonzero element of `F` is injective. -/
theorem injective_petriMap_of_dim_le_one (hF : IsFunctionField k F) {D K : Divisor k F}
    (hD : Divisor.dim D ≤ 1) :
    Function.Injective (Divisor.petriMap D K) := by
  have : FiniteDimensional k ↥(riemannRochSpace D) := finiteDimensional_riemannRochSpace hF D
  have hfin : Module.finrank k ↥(riemannRochSpace D) ≤ 1 := by
    rwa [← Divisor.dim_def]
  by_cases h0 : Module.finrank k ↥(riemannRochSpace D) = 0
  · have hsub : Subsingleton ↥(riemannRochSpace D) :=
      Module.finrank_zero_iff.mp h0
    have hall : ∀ z : ↥(riemannRochSpace D) ⊗[k] ↥(riemannRochSpace (K - D)), z = 0 := by
      intro z
      refine TensorProduct.inductionOn z ?_ ?_
      · intro a b
        rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
      · intro x y hx hy
        rw [hx, hy, add_zero]
    intro x y _
    rw [hall x, hall y]
  · have h1 : Module.finrank k ↥(riemannRochSpace D) = 1 := by omega
    let b := Module.finBasisOfFinrankEq k ↥(riemannRochSpace D) h1
    have hb0 : (b 0 : F) ≠ 0 := fun h ↦ b.ne_zero 0 (Subtype.ext h)
    have hex : ∀ z : ↥(riemannRochSpace D) ⊗[k] ↥(riemannRochSpace (K - D)),
        ∃ w : ↥(riemannRochSpace (K - D)), z = b 0 ⊗ₜ[k] w := by
      intro z
      refine TensorProduct.inductionOn z ?_ ?_
      · intro a w
        have ha : a = (b.repr a 0) • b 0 := by
          simpa using (b.sum_repr a).symm
        refine ⟨(b.repr a 0) • w, ?_⟩
        conv_lhs => rw [ha]
        rw [TensorProduct.smul_tmul]
      · intro x y hx hy
        rcases hx with ⟨w₁, rfl⟩
        rcases hy with ⟨w₂, rfl⟩
        exact ⟨w₁ + w₂, (TensorProduct.tmul_add _ _ _).symm⟩
    rw [injective_iff_map_eq_zero]
    intro z hz
    rcases hex z with ⟨w, rfl⟩
    have hmul : (b 0 : F) * (w : F) = 0 := by
      have hcoe : ((Divisor.petriMap D K (b 0 ⊗ₜ[k] w) : ↥(riemannRochSpace K)) : F) = 0 := by
        rw [hz]; rfl
      simpa [Divisor.petriMap_tmul] using hcoe
    have hw0 : (w : F) = 0 := (mul_eq_zero.mp hmul).resolve_left hb0
    have hw : w = 0 := Subtype.ext hw0
    rw [hw, TensorProduct.tmul_zero]

/-- Symmetry of Petri-map injectivity under `D ↦ K - D`: `petriMap D K` is injective if and
only if `petriMap (K - D) K` is injective. -/
theorem injective_petriMap_symm (D K : Divisor k F) :
    Function.Injective (Divisor.petriMap D K) ↔
      Function.Injective (Divisor.petriMap (K - D) K) := by
  have hsub : K - (K - D) = D := sub_sub_cancel K D
  let eD : ↥(riemannRochSpace (K - (K - D))) ≃ₗ[k] ↥(riemannRochSpace D) :=
    LinearEquiv.ofEq _ _ (by rw [hsub])
  let e : ↥(riemannRochSpace (K - D)) ⊗[k] ↥(riemannRochSpace (K - (K - D))) ≃ₗ[k]
      ↥(riemannRochSpace D) ⊗[k] ↥(riemannRochSpace (K - D)) :=
    (TensorProduct.congr (LinearEquiv.refl k _) eD).trans (TensorProduct.comm k _ _)
  have hcomp : Divisor.petriMap (K - D) K = (Divisor.petriMap D K).comp e.toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    apply Subtype.ext
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e, LinearEquiv.trans_apply,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.comm_tmul,
      Divisor.petriMap_tmul, eD]
    exact mul_comm (a : F) (b : F)
  rw [hcomp]
  exact ⟨fun h ↦ h.comp e.injective, fun h x y hxy ↦ by
    have := h (a₁ := e.symm x) (a₂ := e.symm y) (by simpa using hxy)
    exact e.symm.injective this⟩

/-- Scaling `L(D)` by a nonzero `f ∈ Fˣ` identifies `L(D)` with `L(D - div f)` as
`k`-vector spaces. -/
private noncomputable def riemannRochSpaceMulEquiv (hF : IsFunctionField k F)
    (D : Divisor k F) (f : Fˣ) :
    ↥(riemannRochSpace D) ≃ₗ[k]
      ↥(riemannRochSpace (D - Divisor.principal hF f)) where
  toFun x := ⟨(f : F) * x, by
    rcases eq_or_ne (x : F) 0 with hx0 | hx0
    · simp [hx0]
    · rw [mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero f.ne_zero hx0)]
      intro P
      have hxP := (mem_riemannRochSpace_iff_neg_le_ord hx0).mp x.2 P
      rw [P.ord_mul f.ne_zero hx0, WeilDivisor.coeff_sub, Divisor.coeff_principal]
      linarith⟩
  invFun y := ⟨((f⁻¹ : Fˣ) : F) * y, by
    rcases eq_or_ne (y : F) 0 with hy0 | hy0
    · simp [hy0]
    · rw [mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero f⁻¹.ne_zero hy0)]
      intro P
      have hyP := (mem_riemannRochSpace_iff_neg_le_ord hy0).mp y.2 P
      rw [P.ord_mul f⁻¹.ne_zero hy0, Units.val_inv_eq_inv_val, P.ord_inv]
      rw [WeilDivisor.coeff_sub, Divisor.coeff_principal] at hyP
      linarith⟩
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' c x := Subtype.ext (by
    simp only [Submodule.coe_smul_of_tower, Algebra.smul_def, RingHom.id_apply]
    ring)
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

/-- Injectivity of `petriMap D K` is invariant under replacing `D` by a linearly equivalent
divisor. -/
theorem injective_petriMap_of_linearlyEquivalent_left (hF : IsFunctionField k F)
    {D₁ D₂ : Divisor k F} (K : Divisor k F)
    (hlin : (Place.orderSystem hF).LinearlyEquivalent D₁ D₂) :
    Function.Injective (Divisor.petriMap D₁ K) ↔
      Function.Injective (Divisor.petriMap D₂ K) := by
  obtain ⟨fa, hfa⟩ :=
    (Place.orderSystem hF).linearlyEquivalent_iff_exists_principalDivisor.mp hlin
  let f : Fˣ := Additive.toMul fa
  have hf : Divisor.principal hF f = D₁ - D₂ := by
    rw [← Divisor.principalDivisor_eq hF fa]; exact hfa
  have hD₂ : D₂ = D₁ - Divisor.principal hF f := by
    rw [hf]; abel
  have hKD₂ : K - D₂ = (K - D₁) - Divisor.principal hF f⁻¹ := by
    rw [hD₂, Divisor.principal_inv]
    abel
  let e₁ := (riemannRochSpaceMulEquiv hF D₁ f).trans (LinearEquiv.ofEq _ _ (by rw [← hD₂]))
  let e₂ := (riemannRochSpaceMulEquiv hF (K - D₁) f⁻¹).trans
    (LinearEquiv.ofEq _ _ (by rw [← hKD₂]))
  let e := TensorProduct.congr e₁ e₂
  have hcomp : (Divisor.petriMap D₂ K).comp e.toLinearMap = Divisor.petriMap D₁ K := by
    apply TensorProduct.ext'
    intro a b
    apply Subtype.ext
    change ((f : F) * a) * ((f⁻¹ : Fˣ) * b) = (a : F) * b
    calc ((f : F) * a) * ((f⁻¹ : Fˣ) * b)
        = ((f : F) * (f⁻¹ : Fˣ)) * (a * b) := by ring
      _ = (a : F) * b := by simp
  rw [← hcomp]
  exact ⟨fun h x y hxy ↦ by
    have := h (a₁ := e.symm x) (a₂ := e.symm y) (by simpa using hxy)
    exact e.symm.injective this, fun h ↦ h.comp e.injective⟩

/-- Injectivity of `petriMap D K` is invariant under replacing `K` by a linearly equivalent
divisor. -/
theorem injective_petriMap_of_linearlyEquivalent_right (hF : IsFunctionField k F)
    (D : Divisor k F) {K₁ K₂ : Divisor k F}
    (hlin : (Place.orderSystem hF).LinearlyEquivalent K₁ K₂) :
    Function.Injective (Divisor.petriMap D K₁) ↔
      Function.Injective (Divisor.petriMap D K₂) := by
  obtain ⟨fa, hfa⟩ :=
    (Place.orderSystem hF).linearlyEquivalent_iff_exists_principalDivisor.mp hlin
  let f : Fˣ := Additive.toMul fa
  have hf : Divisor.principal hF f = K₁ - K₂ := by
    rw [← Divisor.principalDivisor_eq hF fa]; exact hfa
  have hK₂ : K₂ = K₁ - Divisor.principal hF f := by
    rw [hf]; abel
  have hKD₂ : K₂ - D = (K₁ - D) - Divisor.principal hF f := by
    rw [hK₂]; abel
  let e₂ := (riemannRochSpaceMulEquiv hF (K₁ - D) f).trans
    (LinearEquiv.ofEq _ _ (by rw [← hKD₂]))
  let eK := (riemannRochSpaceMulEquiv hF K₁ f).trans
    (LinearEquiv.ofEq _ _ (by rw [← hK₂]))
  let e := TensorProduct.congr (LinearEquiv.refl k ↥(riemannRochSpace D)) e₂
  have hcomp : (Divisor.petriMap D K₂).comp e.toLinearMap =
      eK.toLinearMap.comp (Divisor.petriMap D K₁) := by
    apply TensorProduct.ext'
    intro a b
    apply Subtype.ext
    change (a : F) * ((f : F) * b) = (f : F) * ((a : F) * b)
    ring
  have hcomp_apply : ∀ z, (Divisor.petriMap D K₂) (e z) = eK (Divisor.petriMap D K₁ z) :=
    fun z ↦ LinearMap.congr_fun hcomp z
  constructor
  · intro h x y hxy
    have h1 : (Divisor.petriMap D K₂) (e (e.symm x)) =
        (Divisor.petriMap D K₂) (e (e.symm y)) := by
      simpa using hxy
    rw [hcomp_apply, hcomp_apply] at h1
    exact e.symm.injective (h (eK.injective h1))
  · intro h x y hxy
    have h1 : eK (Divisor.petriMap D K₁ x) = eK (Divisor.petriMap D K₁ y) := by
      rw [hxy]
    rw [← hcomp_apply, ← hcomp_apply] at h1
    exact e.injective (h h1)

/-- For a nonzero tensor `z ∈ V ⊗ W` between finite-dimensional `k`-vector spaces, there exist
`r ≥ 1` and linearly independent families `u : Fin r → V`, `v : Fin r → W` with
`z = ∑ i, u i ⊗ₜ v i`. -/
private theorem exists_linearIndependent_tensor_repr {V W : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k V] [FiniteDimensional k W]
    {z : V ⊗[k] W} (hz : z ≠ 0) :
    ∃ (r : ℕ) (_ : 1 ≤ r) (u : Fin r → V) (v : Fin r → W),
      LinearIndependent k u ∧ LinearIndependent k v ∧ z = ∑ i : Fin r, u i ⊗ₜ[k] v i := by
  let bv := Module.finBasis k V
  let coordW : Fin (Module.finrank k V) → (V ⊗[k] W →ₗ[k] W) :=
    fun i ↦ (TensorProduct.lid k W).toLinearMap.comp (LinearMap.rTensor W (bv.coord i))
  have hrepr_all : ∀ t : V ⊗[k] W, t = ∑ i : Fin (Module.finrank k V), bv i ⊗ₜ[k] coordW i t := by
    intro t
    refine TensorProduct.inductionOn t ?_ ?_
    · intro a b
      conv_lhs => rw [← bv.sum_repr a]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [coordW, TensorProduct.smul_tmul]
    · intro x y hx hy
      conv_lhs => rw [hx, hy]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_add, TensorProduct.tmul_add]
  have hrepr : z = ∑ i : Fin (Module.finrank k V), bv i ⊗ₜ[k] coordW i z := hrepr_all z
  let w : Fin (Module.finrank k V) → W := fun i ↦ coordW i z
  let S : Submodule k W := Submodule.span k (Set.range w)
  have : FiniteDimensional k S := inferInstance
  let bw := Module.finBasis k S
  set r := Module.finrank k S
  have hr : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hsub : Subsingleton S := Module.finrank_zero_iff.mp hr0
    apply hz
    rw [hrepr]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hwi : w i = 0 := by
      have : (⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩ : S) = 0 := Subsingleton.elim _ 0
      exact congrArg Subtype.val this
    change bv i ⊗ₜ[k] w i = 0
    rw [hwi, TensorProduct.tmul_zero]
  let u : Fin r → V := fun j ↦ ∑ i, (bw.repr ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩ j) • bv i
  let v : Fin r → W := fun j ↦ (bw j : W)
  have hz_eq : z = ∑ j : Fin r, u j ⊗ₜ[k] v j := by
    rw [hrepr]
    calc ∑ i, bv i ⊗ₜ[k] w i
        = ∑ i, bv i ⊗ₜ[k]
            (∑ j : Fin r, (bw.repr ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩ j) • v j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          have h := congrArg Subtype.val (bw.sum_repr ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩).symm
          simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
      _ = ∑ i, ∑ j : Fin r,
            ((bw.repr ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩ j) • bv i) ⊗ₜ[k] v j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [TensorProduct.smul_tmul]
      _ = ∑ j : Fin r, u j ⊗ₜ[k] v j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← TensorProduct.sum_tmul]
  have hv_li : LinearIndependent k v := bw.linearIndependent.map' S.subtype S.ker_subtype
  have hu_li : LinearIndependent k u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hci : ∀ i, ∑ j' : Fin r,
        c j' * bw.repr ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩ j' = 0 := by
      intro i
      have h0 : ∑ i',
          (∑ j' : Fin r, c j' * bw.repr ⟨w i', Submodule.subset_span ⟨i', rfl⟩⟩ j') •
            bv i' = 0 := by
        calc ∑ i', (∑ j' : Fin r, c j' * bw.repr ⟨w i', Submodule.subset_span ⟨i', rfl⟩⟩ j') •
              bv i'
            = ∑ j' : Fin r, c j' • u j' := by
              simp only [u, Finset.smul_sum, Finset.sum_smul, smul_smul]
              rw [Finset.sum_comm]
          _ = 0 := hc
      exact (Fintype.linearIndependent_iff.mp bv.linearIndependent) _ h0 i
    let φ : S →ₗ[k] k := ∑ j' : Fin r, c j' • bw.coord j'
    have hφ_span : ∀ x : S, φ x = 0 := by
      intro ⟨x, hx⟩
      refine Submodule.span_induction (p := fun y hy ↦ φ ⟨y, hy⟩ = 0) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
          smul_eq_mul]
        exact hci i
      · exact map_zero φ
      · intro a b ha hb hfa hfb
        have : (⟨a + b, add_mem ha hb⟩ : S) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        rw [this, map_add, hfa, hfb, add_zero]
      · intro a b hb hfb
        have : (⟨a • b, Submodule.smul_mem S a hb⟩ : S) = a • ⟨b, hb⟩ := rfl
        rw [this, map_smul, hfb, smul_zero]
    have hφj := hφ_span (bw j)
    simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at hφj
    have hsum : ∑ x : Fin r, c x * (if j = x then (1 : k) else 0) = c j := by
      simp [mul_ite]
    rw [← hsum]
    exact hφj
  exact ⟨r, hr, u, v, hu_li, hv_li, hz_eq⟩

/-- **Divisor-free bilinear characterization of Gieseker--Petri**: for a function field `F / k`
with exact constants and canonical divisor `K` (`K.IsRiemannRochDivisor g`), failure of
injectivity of `petriMap D K` for some divisor `D` is equivalent to the existence of
`2 ≤ r ≤ g` and linearly independent `ξ, η : Fin r → L(K)` with `ξ 0 = η 0`,
`∑ i, ξ i * η i = 0`, and `∀ i j, ∃ ζ ∈ L(K), ξ i * η j = η 0 * ζ`. -/
theorem exists_not_injective_petriMap_iff (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {g : ℕ} {K : Divisor k F}
    (hK : K.IsRiemannRochDivisor g) :
    (∃ D : Divisor k F, ¬ Function.Injective (Divisor.petriMap D K)) ↔
      ∃ (r : ℕ) (_ : 2 ≤ r) (_ : r ≤ g)
        (ξ η : Fin r → ↥(riemannRochSpace K)),
        LinearIndependent k ξ ∧ LinearIndependent k η ∧
        ξ ⟨0, by omega⟩ = η ⟨0, by omega⟩ ∧
        (∑ i : Fin r, (ξ i : F) * (η i : F) = 0) ∧
        (∀ i j : Fin r, ∃ ζ : ↥(riemannRochSpace K),
          (ξ i : F) * (η j : F) = (η ⟨0, by omega⟩ : F) * (ζ : F)) := by
  have : FiniteDimensional k ↥(riemannRochSpace K) := finiteDimensional_riemannRochSpace hF K
  constructor
  · rintro ⟨D, hnot⟩
    have : FiniteDimensional k ↥(riemannRochSpace D) := finiteDimensional_riemannRochSpace hF D
    have : FiniteDimensional k ↥(riemannRochSpace (K - D)) :=
      finiteDimensional_riemannRochSpace hF (K - D)
    rw [injective_iff_map_eq_zero] at hnot
    push Not at hnot
    obtain ⟨z, hz0, hzne⟩ := hnot
    obtain ⟨r, hr1, u, v, hu, hv, rfl⟩ := exists_linearIndependent_tensor_repr hzne
    have hsum0 : ∑ i : Fin r, (u i : F) * (v i : F) = 0 := by
      have hcoe : ((Divisor.petriMap D K (∑ i : Fin r, u i ⊗ₜ[k] v i) :
          ↥(riemannRochSpace K)) : F) = 0 := by
        rw [hz0]; rfl
      simpa [map_sum, Divisor.petriMap_tmul] using hcoe
    have hu0 : (u ⟨0, by omega⟩ : F) ≠ 0 :=
      fun h ↦ hu.ne_zero ⟨0, by omega⟩ (Subtype.ext h)
    have hv0 : (v ⟨0, by omega⟩ : F) ≠ 0 :=
      fun h ↦ hv.ne_zero ⟨0, by omega⟩ (Subtype.ext h)
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have hr_eq : r = 1 := by omega
      subst hr_eq
      simp only [Fin.sum_univ_one] at hsum0
      exact mul_ne_zero hu0 hv0 hsum0
    have hprod_mem : ∀ i j : Fin r, (u i : F) * (v j : F) ∈ riemannRochSpace K := fun i j ↦ by
      have hmem := mul_mem_riemannRochSpace_add (u i).2 (v j).2
      rwa [add_sub_cancel] at hmem
    let ξ : Fin r → ↥(riemannRochSpace K) := fun i ↦ ⟨(u i : F) * (v ⟨0, by omega⟩ : F),
      hprod_mem i ⟨0, by omega⟩⟩
    let η : Fin r → ↥(riemannRochSpace K) := fun j ↦ ⟨(u ⟨0, by omega⟩ : F) * (v j : F),
      hprod_mem ⟨0, by omega⟩ j⟩
    have hξ : LinearIndependent k ξ := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : (∑ i : Fin r, c i • (u i : F)) * (v ⟨0, by omega⟩ : F) = 0 := by
        have hcoe := congrArg Subtype.val hc
        simpa [ξ, Finset.sum_mul, Algebra.smul_def, mul_assoc] using hcoe
      have hcu : ∑ i : Fin r, c i • u i = 0 := by
        apply Subtype.ext
        simpa using (mul_eq_zero.mp hc').resolve_right hv0
      exact Fintype.linearIndependent_iff.mp hu c hcu
    have hη : LinearIndependent k η := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : (u ⟨0, by omega⟩ : F) * (∑ j : Fin r, c j • (v j : F)) = 0 := by
        have hcoe := congrArg Subtype.val hc
        have hsum : (∑ j : Fin r, c j • ((u ⟨0, by omega⟩ : F) * (v j : F))) =
            (u ⟨0, by omega⟩ : F) * (∑ j : Fin r, c j • (v j : F)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Algebra.smul_def]
          ring
        simpa [η, hsum] using hcoe
      have hcv : ∑ j : Fin r, c j • v j = 0 := by
        apply Subtype.ext
        simpa using (mul_eq_zero.mp hc').resolve_left hu0
      exact Fintype.linearIndependent_iff.mp hv c hcv
    have hrg : r ≤ g := by
      have hle := hη.fintype_card_le_finrank
      rw [Fintype.card_fin] at hle
      have hdim : Module.finrank k ↥(riemannRochSpace K) = g := by
        rw [← Divisor.dim_def]
        exact hK.dim_eq hF hex
      omega
    refine ⟨r, hr2, hrg, ξ, η, hξ, hη, rfl, ?_, ?_⟩
    · calc ∑ i : Fin r, (ξ i : F) * (η i : F)
          = ((u ⟨0, by omega⟩ : F) * (v ⟨0, by omega⟩ : F)) *
              (∑ i : Fin r, (u i : F) * (v i : F)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [ξ, η]
            ring
        _ = 0 := by rw [hsum0, mul_zero]
    · intro i j
      refine ⟨⟨(u i : F) * (v j : F), hprod_mem i j⟩, ?_⟩
      simp only [ξ, η]
      ring
  · rintro ⟨r, hr2, -, ξ, η, hξ, hη, h0eq, hsum0, hmul⟩
    have hη0 : (η ⟨0, by omega⟩ : F) ≠ 0 :=
      fun h ↦ hη.ne_zero ⟨0, by omega⟩ (Subtype.ext h)
    let gfun : Fin r → F := fun i ↦ (ξ i : F) / (η ⟨0, by omega⟩ : F)
    have hgne : ∀ i : Fin r, gfun i ≠ 0 := fun i ↦
      div_ne_zero (fun h ↦ hξ.ne_zero i (Subtype.ext h)) hη0
    classical
    let pol : Fin r → Divisor k F := fun i ↦ Divisor.poles hF (Units.mk0 (gfun i) (hgne i))
    let supp : Finset (Place k F) := Finset.univ.biUnion fun i : Fin r ↦ (pol i).support
    let cmax : Place k F → ℤ := fun P ↦
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i : Fin r ↦ (pol i).coeff P
    let E : Divisor k F := ∑ P ∈ supp, cmax P • WeilDivisor.ofPoint P
    have hE_coeff : ∀ P : Place k F, E.coeff P = cmax P := by
      intro P
      have hsum : ∀ s : Finset (Place k F),
          (∑ Q ∈ s, cmax Q • WeilDivisor.ofPoint Q).coeff P =
            if P ∈ s then cmax P else 0 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [WeilDivisor.coeff]
        | cons a s ha ih =>
          rw [Finset.sum_cons, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, ih]
          by_cases hPa : P = a
          · subst hPa
            simp [ha]
          · simp [WeilDivisor.coeff_ofPoint_of_ne hPa, hPa]
      rw [hsum supp]
      split_ifs with hP
      · rfl
      · symm
        refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
        · have hnot : P ∉ (pol i).support := fun h ↦
            hP (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
          have h0 : (pol i).coeff P = 0 := by
            by_contra hne
            exact hnot (WeilDivisor.mem_support_iff.mpr hne)
          omega
        · refine le_trans ?_ (Finset.le_sup' (f := fun i : Fin r ↦ (pol i).coeff P)
            (Finset.mem_univ ⟨0, by omega⟩))
          simp only [pol, Divisor.coeff_poles, Units.val_mk0]
          exact le_max_right _ 0
    have hg_mem : ∀ i : Fin r, gfun i ∈ riemannRochSpace E := fun i ↦ by
      rw [mem_riemannRochSpace_iff_neg_le_ord (hgne i)]
      intro P
      have hle : (pol i).coeff P ≤ E.coeff P := by
        rw [hE_coeff]
        exact Finset.le_sup' (f := fun j : Fin r ↦ (pol j).coeff P) (Finset.mem_univ i)
      have hpol : -P.ord (gfun i) ≤ (pol i).coeff P := by
        simp only [pol, Divisor.coeff_poles, Units.val_mk0]
        exact le_max_left (-P.ord (gfun i)) 0
      linarith
    have hη_mem : ∀ j : Fin r, (η j : F) ∈ riemannRochSpace (K - E) := fun j ↦ by
      have hηj : (η j : F) ≠ 0 := fun h ↦ hη.ne_zero j (Subtype.ext h)
      rw [mem_riemannRochSpace_iff_neg_le_ord hηj]
      intro P
      rw [WeilDivisor.coeff_sub]
      have hbound : ∀ i : Fin r, (pol i).coeff P ≤ P.ord (η j : F) + K.coeff P := by
        intro i
        simp only [pol, Divisor.coeff_poles, Units.val_mk0]
        refine max_le ?_ ?_
        · obtain ⟨ζ, hζ⟩ := hmul i j
          have hprod : gfun i * (η j : F) = (ζ : F) := by
            simp only [gfun]
            rw [div_mul_eq_mul_div, hζ, mul_div_cancel_left₀ _ hη0]
          have hζne : (ζ : F) ≠ 0 := by
            rw [← hprod]
            exact mul_ne_zero (hgne i) hηj
          have hζP := (mem_riemannRochSpace_iff_neg_le_ord hζne).mp ζ.2 P
          rw [← hprod, P.ord_mul (hgne i) hηj] at hζP
          linarith
        · have h := (mem_riemannRochSpace_iff_neg_le_ord hηj).mp (η j).2 P
          linarith
      have hEP : E.coeff P ≤ P.ord (η j : F) + K.coeff P := by
        rw [hE_coeff]
        exact Finset.sup'_le _ _ fun i _ ↦ hbound i
      linarith
    let u : Fin r → ↥(riemannRochSpace E) := fun i ↦ ⟨gfun i, hg_mem i⟩
    let v : Fin r → ↥(riemannRochSpace (K - E)) := fun j ↦ ⟨(η j : F), hη_mem j⟩
    have hu_li : LinearIndependent k u := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : (∑ i : Fin r, c i • (ξ i : F)) * (η ⟨0, by omega⟩ : F)⁻¹ = 0 := by
        have hcoe := congrArg Subtype.val hc
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, u,
          gfun, div_eq_mul_inv, Algebra.smul_def] at hcoe
        rw [Finset.sum_mul]
        simp only [Algebra.smul_def]
        calc ∑ i : Fin r, (algebraMap k F (c i) * (ξ i : F)) * (η ⟨0, by omega⟩ : F)⁻¹
            = ∑ i : Fin r, algebraMap k F (c i) * ((ξ i : F) * (η ⟨0, by omega⟩ : F)⁻¹) := by
              refine Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
          _ = 0 := hcoe
      have hcξ : ∑ i : Fin r, c i • ξ i = 0 := by
        apply Subtype.ext
        simpa using (mul_eq_zero.mp hc').resolve_right (inv_ne_zero hη0)
      exact Fintype.linearIndependent_iff.mp hξ c hcξ
    have hv_ne : v ⟨0, by omega⟩ ≠ 0 := fun h ↦ hη0 (congrArg Subtype.val h)
    refine ⟨E, fun hinj ↦ ?_⟩
    let z : ↥(riemannRochSpace E) ⊗[k] ↥(riemannRochSpace (K - E)) :=
      ∑ i : Fin r, u i ⊗ₜ[k] v i
    have hz0 : Divisor.petriMap E K z = 0 := by
      apply Subtype.ext
      simp only [z, map_sum, Divisor.petriMap_tmul, Submodule.coe_sum, ZeroMemClass.coe_zero, u, v,
        gfun]
      calc ∑ i : Fin r, ((ξ i : F) / (η ⟨0, by omega⟩ : F)) * (η i : F)
          = (∑ i : Fin r, (ξ i : F) * (η i : F)) * (η ⟨0, by omega⟩ : F)⁻¹ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [div_eq_mul_inv]; ring
        _ = 0 := by rw [hsum0, zero_mul]
    have hzeq : z = 0 := hinj (by rw [hz0, map_zero])
    have : FiniteDimensional k ↥(riemannRochSpace E) := finiteDimensional_riemannRochSpace hF E
    have hker : LinearMap.ker (Fintype.linearCombination k u) = ⊥ :=
      LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hu_li)
    obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
      (Fintype.linearCombination k u) hker
    let ψ : ↥(riemannRochSpace E) →ₗ[k] k :=
      (LinearMap.proj ⟨0, by omega⟩).comp φ
    have hψ : ∀ i : Fin r, ψ (u i) = if i = ⟨0, by omega⟩ then 1 else 0 := fun i ↦ by
      have hi : φ (u i) = Pi.single i 1 := by
        have := LinearMap.congr_fun hφ (Pi.single i (1 : k))
        simpa [Fintype.linearCombination_apply] using this
      simp [ψ, hi, Pi.single_apply, eq_comm]
    have hcontr : (TensorProduct.lid k _) ((LinearMap.rTensor _ ψ) z) = 0 := by
      rw [hzeq, map_zero, map_zero]
    simp only [z, map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hψ, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcontr
    exact hv_ne hcontr

/-- On any function field of positive genus with exact constants, every divisor `D` of degree
at most `1` has `ℓ(D) ≤ 1`. -/
theorem dim_le_one_of_degree_le_one_of_genus_pos (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 0 < genus k F)
    {D : Divisor k F} (hdeg : Divisor.degree D ≤ 1) :
    Divisor.dim D ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hne : riemannRochSpace D ≠ ⊥ :=
    (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp (by omega)
  obtain ⟨E, hE, hlin⟩ := (riemannRochSpace_ne_bot_iff hF).mp hne
  have hEdeg : Divisor.degree E = Divisor.degree D :=
    (Divisor.degree_eq_of_linearlyEquivalent hF hlin).symm
  have hEdim : Divisor.dim E = Divisor.dim D :=
    (Divisor.dim_eq_of_linearlyEquivalent hF hlin).symm
  have hdim0 : Divisor.dim (0 : Divisor k F) = 1 :=
    Divisor.dim_zero_of_isIntegrallyClosedIn hF hex
  have hnotle : ¬ (riemannRochSpace E ≤ riemannRochSpace (0 : Divisor k F)) := by
    intro hle
    have : FiniteDimensional k ↥(riemannRochSpace (0 : Divisor k F)) :=
      finiteDimensional_riemannRochSpace hF 0
    have hfin := Submodule.finrank_mono hle
    rw [← Divisor.dim_def, ← Divisor.dim_def] at hfin
    omega
  obtain ⟨x, hxE, hx0⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
  have hxne : x ≠ 0 := fun h ↦ hx0 (h ▸ zero_mem _)
  have hx_trans : Transcendental k x := by
    intro halg
    have hconst : x ∈ riemannRochSpace (0 : Divisor k F) := by
      rw [riemannRochSpace_zero_of_isIntegrallyClosedIn hF hex]
      exact (isIntegrallyClosedIn_iff.mp hex).2 halg.isIntegral
    exact hx0 hconst
  let z : Fˣ := Units.mk0 x hxne
  have hpoles_le : Divisor.poles hF z ≤ E := by
    intro P
    change (Divisor.poles hF z).coeff P ≤ E.coeff P
    rw [Divisor.coeff_poles]
    refine max_le ?_ (hE P)
    have hP := (mem_riemannRochSpace_iff_neg_le_ord hxne).mp hxE P
    change -P.ord x ≤ E.coeff P
    linarith
  have hdeg_poles : Divisor.degree (Divisor.poles hF z) ≤ 1 := by
    have hsub : 0 ≤ Divisor.degree (E - Divisor.poles hF z) := by
      rw [Divisor.degree_eq_sum_support]
      refine Finset.sum_nonneg fun P _ ↦ mul_nonneg ?_ (Nat.cast_nonneg _)
      exact sub_nonneg.mpr (hpoles_le P)
    rw [Divisor.degree_sub] at hsub
    omega
  have hz_trans : Transcendental k (z : F) := hx_trans
  have : FiniteDimensional k⟮(z : F)⟯ F := hF.finiteDimensional_adjoin hz_trans
  have hrank : Module.finrank k⟮(z : F)⟯ F ≤ 1 := by
    have hdeg_eq := Divisor.degree_poles hF z hz_trans
    have hle : (Module.finrank k⟮(z : F)⟯ F : ℤ) ≤ 1 := by omega
    exact_mod_cast hle
  have hrank_pos : 0 < Module.finrank k⟮(z : F)⟯ F := Module.finrank_pos
  have hrank1 : Module.finrank k⟮(z : F)⟯ F = 1 := by omega
  have htop : k⟮(z : F)⟯ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    let b := Module.finBasisOfFinrankEq k⟮(z : F)⟯ F hrank1
    have h1 : (1 : F) = (b.repr 1 0) • b 0 := by simpa using (b.sum_repr 1).symm
    have hy : y = (b.repr y 0) • b 0 := by simpa using (b.sum_repr y).symm
    have hc1 : b.repr 1 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at h1
      exact one_ne_zero h1
    have hy_eq : y = (((b.repr y 0) * (b.repr 1 0)⁻¹ : k⟮(z : F)⟯) : F) := by
      calc y = (b.repr y 0) • b 0 := hy
        _ = ((b.repr y 0) * (b.repr 1 0)⁻¹) • ((b.repr 1 0) • b 0) := by
            rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc1, mul_one]
        _ = ((b.repr y 0) * (b.repr 1 0)⁻¹) • (1 : F) := by rw [← h1]
        _ = (((b.repr y 0) * (b.repr 1 0)⁻¹ : k⟮(z : F)⟯) : F) := by simp [Algebra.smul_def]
    rw [hy_eq]
    exact Subtype.prop _
  have hg0 : genus k F = 0 := genus_eq_zero_of_adjoin_eq_top htop
  omega

/-- **Automatic Gieseker--Petri for genus `g ≤ 2`**: every function field `F / k` of genus
`g ≤ 2` with exact constants satisfies Gieseker--Petri for every canonical divisor `K` and
every divisor `D`. -/
theorem injective_petriMap_of_genus_le_two (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {g : ℕ} (hg : g ≤ 2) {K : Divisor k F}
    (hK : K.IsRiemannRochDivisor g) (D : Divisor k F) :
    Function.Injective (Divisor.petriMap D K) := by
  have hge : genus k F = g := (hK.genus_eq hF hex).symm
  have hKdeg : Divisor.degree K = 2 * (g : ℤ) - 2 := hK.degree_eq hF hex
  by_cases hg0 : g = 0
  · subst hg0
    by_cases hD : Divisor.degree D < 0
    · apply injective_petriMap_of_dim_le_one hF
      have hbot := riemannRochSpace_eq_bot_of_degree_neg hF hD
      rw [Divisor.dim_def, hbot, finrank_bot]
      exact Nat.zero_le 1
    · rw [injective_petriMap_symm]
      apply injective_petriMap_of_dim_le_one hF
      have hKD : Divisor.degree (K - D) < 0 := by
        rw [Divisor.degree_sub, hKdeg]; omega
      have hbot := riemannRochSpace_eq_bot_of_degree_neg hF hKD
      rw [Divisor.dim_def, hbot, finrank_bot]
      exact Nat.zero_le 1
  · have hgpos : 0 < genus k F := by omega
    by_cases hD : Divisor.degree D ≤ 1
    · exact injective_petriMap_of_dim_le_one hF
        (dim_le_one_of_degree_le_one_of_genus_pos hF hex hgpos hD)
    · rw [injective_petriMap_symm]
      have hKD : Divisor.degree (K - D) ≤ 1 := by
        rw [Divisor.degree_sub, hKdeg]; omega
      exact injective_petriMap_of_dim_le_one hF
        (dim_le_one_of_degree_le_one_of_genus_pos hF hex hgpos hKD)

end PetriStructure

section LowGenusModels

variable (k : Type u) [Field k]

/-- The polynomial `Y² - (X^(2m+1) - X)` over `k(X)`, defining a hyperelliptic curve of
genus `m` away from characteristic `2`. -/
noncomputable def oddPowerCurvePoly (m : ℕ) : (RatFunc k)[X] :=
  X ^ 2 - C (algebraMap k[X] (RatFunc k) (X ^ (2 * m + 1) - X))

@[simp]
theorem oddPowerCurvePoly_def (m : ℕ) :
    oddPowerCurvePoly k m = X ^ 2 - C (algebraMap k[X] (RatFunc k) (X ^ (2 * m + 1) - X)) :=
  rfl

/-- `X^(2m+1) - X` has degree `2m + 1` for `m ≥ 1`. -/
theorem natDegree_oddPowerSubX {m : ℕ} (hm : 1 ≤ m) :
    ((X : k[X]) ^ (2 * m + 1) - X).natDegree = 2 * m + 1 := by
  have hlt : (X : k[X]).natDegree < ((X : k[X]) ^ (2 * m + 1)).natDegree := by
    simp; omega
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

/-- Over any field of characteristic `≠ 2`, `X^3 - X` is squarefree (even in char `3`). -/
theorem squarefree_X_cube_sub_X (h2 : (2 : k) ≠ 0) :
    Squarefree ((X : k[X]) ^ 3 - X) := by
  refine Polynomial.Separable.squarefree ?_
  rw [Polynomial.Separable]
  have hderiv : derivative ((X : k[X]) ^ 3 - X) = C (3 : k) * X ^ 2 - 1 := by
    simp [derivative_pow, map_ofNat]
  rw [hderiv]
  have hfac : (X : k[X]) ^ 3 - X = X * (X ^ 2 - 1) := by ring
  rw [hfac]
  refine IsCoprime.mul_left ?_ ?_
  · refine ⟨C (3 : k) * X, -1, ?_⟩
    ring
  · refine ⟨-C ((3 : k) * (2 : k)⁻¹), C (2 : k)⁻¹, ?_⟩
    have h2' : (2 : k) * (2 : k)⁻¹ = 1 := mul_inv_cancel₀ h2
    have h3 : (C (3 : k) : k[X]) = 3 := map_ofNat (Polynomial.C (R := k)) 3
    have h2c : (C (2 : k) : k[X]) = 2 := map_ofNat (Polynomial.C (R := k)) 2
    calc -C ((3 : k) * (2 : k)⁻¹) * (X ^ 2 - 1) +
          (C (2 : k)⁻¹ : k[X]) * (C (3 : k) * X ^ 2 - 1)
        = C ((2 : k) * (2 : k)⁻¹) := by
          rw [map_mul, map_mul, h3, h2c]
          ring
      _ = 1 := by rw [h2', map_one]

/-- Over any field of characteristic `≠ 2`, `X^5 - X` is squarefree (even in char `3` and `5`). -/
theorem squarefree_X_five_sub_X (h2 : (2 : k) ≠ 0) :
    Squarefree ((X : k[X]) ^ 5 - X) := by
  refine Polynomial.Separable.squarefree ?_
  rw [Polynomial.Separable]
  have hderiv : derivative ((X : k[X]) ^ 5 - X) = C (5 : k) * X ^ 4 - 1 := by
    simp [derivative_pow, map_ofNat]
  rw [hderiv]
  have hfac : (X : k[X]) ^ 5 - X = X * (X ^ 4 - 1) := by ring
  rw [hfac]
  refine IsCoprime.mul_left ?_ ?_
  · refine ⟨C (5 : k) * X ^ 3, -1, ?_⟩
    ring
  · have h4 : (4 : k) ≠ 0 := by
      have : (4 : k) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    refine ⟨-C ((5 : k) * (4 : k)⁻¹), C (4 : k)⁻¹, ?_⟩
    have h4' : (4 : k) * (4 : k)⁻¹ = 1 := mul_inv_cancel₀ h4
    have h5 : (C (5 : k) : k[X]) = 5 := map_ofNat (Polynomial.C (R := k)) 5
    have h4c : (C (4 : k) : k[X]) = 4 := map_ofNat (Polynomial.C (R := k)) 4
    calc -C ((5 : k) * (4 : k)⁻¹) * (X ^ 4 - 1) +
          (C (4 : k)⁻¹ : k[X]) * (C (5 : k) * X ^ 4 - 1)
        = C ((4 : k) * (4 : k)⁻¹) := by
          rw [map_mul, map_mul, h5, h4c]
          ring
      _ = 1 := by rw [h4', map_one]

/-- `Y² - (X^(2m+1) - X)` is irreducible over `k(X)` for `m ≥ 1` because `X^(2m+1) - X` has
odd valuation `-(2m + 1)` at `∞`. -/
theorem irreducible_oddPowerCurvePoly {m : ℕ} (hm : 1 ≤ m) :
    Irreducible (oddPowerCurvePoly k m) := by
  rw [oddPowerCurvePoly_def]
  refine irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ ?_
  have hord := congrArg (Place.infty k).ord hb
  simp only [Place.ord_pow, Place.ord_infty, RatFunc.intDegree_polynomial,
    natDegree_oddPowerSubX k hm] at hord
  norm_num at hord
  omega

/-- The Artin--Schreier polynomial `Y² - Y - X^(2m+1)` over `k(X)`, defining a smooth curve
of genus `m` in characteristic `2`. -/
noncomputable def artinSchreierOddPoly (m : ℕ) : (RatFunc k)[X] :=
  X ^ 2 - X - C (algebraMap k[X] (RatFunc k) (X ^ (2 * m + 1)))

@[simp]
theorem artinSchreierOddPoly_def (m : ℕ) :
    artinSchreierOddPoly k m = X ^ 2 - X - C (algebraMap k[X] (RatFunc k) (X ^ (2 * m + 1))) :=
  rfl

/-- A degree-2 polynomial over a field with no root is irreducible. -/
private theorem irreducible_of_natDegree_eq_two_of_no_root {K : Type*} [Field K]
    {p : K[X]} (hdeg : p.natDegree = 2) (hroot : ∀ x : K, ¬ p.IsRoot x) :
    Irreducible p := by
  have hp0 : p ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hdeg; omega
  refine ⟨fun hu ↦ by rw [Polynomial.natDegree_eq_zero_of_isUnit hu] at hdeg; omega, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := fun h ↦ hp0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hp0 (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha : a.natDegree = 0
  · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl))
  · by_cases hb : b.natDegree = 0
    · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl))
    · have ha1 : a.natDegree = 1 := by omega
      obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
        (by rw [Polynomial.degree_eq_natDegree ha0, ha1]; rfl)
      exfalso
      apply hroot r
      rw [Polynomial.IsRoot.def, hab, eval_mul, hr, zero_mul]

/-- `Y² - Y - X^(2m+1)` is irreducible over `k(X)` because no `b ∈ k(X)` satisfies
`b² - b = X^(2m+1)` (comparing orders at `∞`). -/
theorem irreducible_artinSchreierOddPoly (m : ℕ) :
    Irreducible (artinSchreierOddPoly k m) := by
  have hdeg : (artinSchreierOddPoly k m).natDegree = 2 := by
    rw [artinSchreierOddPoly_def]
    have h1 : (X ^ 2 - X : (RatFunc k)[X]).natDegree = 2 := by
      have : (X : (RatFunc k)[X]).natDegree < (X ^ 2 : (RatFunc k)[X]).natDegree := by
        simp
      rw [natDegree_sub_eq_left_of_natDegree_lt this, natDegree_X_pow]
    have h2 : (C (algebraMap k[X] (RatFunc k) (X ^ (2 * m + 1)))).natDegree <
        (X ^ 2 - X : (RatFunc k)[X]).natDegree := by
      rw [h1, natDegree_C]; norm_num
    rw [natDegree_sub_eq_left_of_natDegree_lt h2, h1]
  refine irreducible_of_natDegree_eq_two_of_no_root hdeg ?_
  intro b hb
  simp only [IsRoot.def, artinSchreierOddPoly_def, eval_sub, eval_pow, eval_X, eval_C] at hb
  have hsub : b ^ 2 - b = algebraMap k[X] (RatFunc k) (X ^ (2 * m + 1)) := sub_eq_zero.mp hb
  have hord_rhs : (Place.infty k).ord (algebraMap k[X] (RatFunc k) (X ^ (2 * m + 1))) =
      -((2 * m + 1 : ℕ) : ℤ) := by
    simp [Place.ord_infty]
  have hXpow_ne : algebraMap k[X] (RatFunc k) ((X : k[X]) ^ (2 * m + 1)) ≠ 0 := by
    intro h0
    have hpow : ((X : k[X]) ^ (2 * m + 1)) = 0 :=
      (IsFractionRing.injective k[X] (RatFunc k)) (by rwa [map_zero])
    exact pow_ne_zero _ X_ne_zero hpow
  rcases eq_or_ne b 0 with rfl | hb0
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self] at hsub
    exact hXpow_ne hsub.symm
  · by_cases hpos : 0 ≤ (Place.infty k).ord b
    · have hb_mem : b ∈ (Place.infty k).integers :=
        (Place.mem_integers_iff_ord_nonneg (Place.infty k)).mpr hpos
      have hsub_mem : b ^ 2 - b ∈ (Place.infty k).integers :=
        sub_mem (pow_mem hb_mem 2) hb_mem
      have hnonneg : 0 ≤ (Place.infty k).ord (b ^ 2 - b) :=
        (Place.mem_integers_iff_ord_nonneg (Place.infty k)).mp hsub_mem
      rw [hsub, hord_rhs] at hnonneg
      omega
    · push Not at hpos
      have hlt : (Place.infty k).valuation b < (Place.infty k).valuation (b ^ 2) := by
        rw [(Place.infty k).valuation_eq_exp_neg_ord hb0,
          (Place.infty k).valuation_eq_exp_neg_ord (pow_ne_zero 2 hb0),
          WithZero.exp_lt_exp, (Place.infty k).ord_pow]
        omega
      have hval : (Place.infty k).valuation (b ^ 2 - b) = (Place.infty k).valuation (b ^ 2) := by
        rw [sub_eq_add_neg,
          Valuation.map_add_eq_of_lt_left (Place.infty k).valuation
            (by rwa [Valuation.map_neg])]
      have hne : b ^ 2 - b ≠ 0 := by rw [hsub]; exact hXpow_ne
      rw [(Place.infty k).valuation_eq_exp_neg_ord hne,
        (Place.infty k).valuation_eq_exp_neg_ord (pow_ne_zero 2 hb0),
        WithZero.exp_inj, (Place.infty k).ord_pow] at hval
      rw [hsub, hord_rhs] at hval
      omega

/-- Existence of a genus-`m` function field over `k` in characteristic `2` via
`Y² - Y = X^(2m+1)`. -/
theorem exists_functionField_genus_charTwo [CharP k 2] (m : ℕ) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F),
      IsFunctionField k F ∧ genus k F = m := by
  have : Fact (Irreducible (artinSchreierOddPoly k m)) :=
    ⟨irreducible_artinSchreierOddPoly k m⟩
  let F : Type u := AdjoinRoot (artinSchreierOddPoly k m)
  let _ : Field F := inferInstance
  let _ : Algebra (RatFunc k) F := inferInstance
  let _ : Algebra k F := inferInstance
  let y : F := AdjoinRoot.root (artinSchreierOddPoly k m)
  have hgen : (RatFunc k)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top (artinSchreierOddPoly k m)
  have hy : y ^ 2 - y =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (X ^ (2 * m + 1))) := by
    have h0 : aeval y (artinSchreierOddPoly k m) = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [artinSchreierOddPoly_def, map_sub, map_sub, map_pow, aeval_X, aeval_C] at h0
    exact sub_eq_zero.mp h0
  have : CharP (RatFunc k) 2 := charP_of_injective_algebraMap' k 2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : FiniteDimensional (RatFunc k) F :=
    (AdjoinRoot.powerBasis (irreducible_artinSchreierOddPoly k m).ne_zero).finite
  have hF : IsFunctionField k F := isFunctionField_iff_functionField.mpr inferInstance
  have hg := two_mul_genus_eq_of_exists_reduced_artinSchreier_pole_ratFunc (k := k) (F := F)
    2 hgen hy (Place.infty k) (2 * m + 1)
    ⟨0, by simp [Place.ord_infty]⟩
    (by omega)
    (fun Q hQ ↦ ⟨0, by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self, sub_zero]
      by_contra hnot
      exact hQ (Place.exists_algebraMap_notMem_integers_iff_eq_infty.mp ⟨X ^ (2 * m + 1), hnot⟩)⟩)
  rw [Place.degree_infty] at hg
  refine ⟨F, inferInstance, inferInstance, hF, ?_⟩
  omega

/-- Existence of a genus-`1` function field over any field `k` (all characteristics). -/
theorem exists_functionField_genus_one :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F),
      IsFunctionField k F ∧ genus k F = 1 := by
  by_cases h2 : (2 : k) = 0
  · have : CharP k 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)
    exact exists_functionField_genus_charTwo k 1
  · have : Fact (Irreducible (oddPowerCurvePoly k 1)) :=
      ⟨irreducible_oddPowerCurvePoly k le_rfl⟩
    let F : Type u := AdjoinRoot (oddPowerCurvePoly k 1)
    let _ : Field F := inferInstance
    let _ : Algebra (RatFunc k) F := inferInstance
    let _ : Algebra k F := inferInstance
    let y : F := AdjoinRoot.root (oddPowerCurvePoly k 1)
    have hgen : (RatFunc k)⟮y⟯ = ⊤ :=
      IntermediateField.adjoin_root_eq_top (oddPowerCurvePoly k 1)
    have hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (X ^ 3 - X)) := by
      have h0 : aeval y (oddPowerCurvePoly k 1) = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      rw [oddPowerCurvePoly_def, map_sub, map_pow, aeval_X, aeval_C] at h0
      exact sub_eq_zero.mp h0
    have : FiniteDimensional (RatFunc k) F :=
      (AdjoinRoot.powerBasis (irreducible_oddPowerCurvePoly k le_rfl).ne_zero).finite
    have hF : IsFunctionField k F := isFunctionField_iff_functionField.mpr inferInstance
    have hdeg3 : ((X : k[X]) ^ 3 - X).natDegree = 3 := by
      simpa using natDegree_oddPowerSubX k (m := 1) le_rfl
    have hg := genus_eq_of_sq_eq (k := k) (F := F) h2 (squarefree_X_cube_sub_X k h2)
      (by omega) hgen hy
    rw [hdeg3] at hg
    exact ⟨F, inferInstance, inferInstance, hF, hg⟩

/-- Existence of a genus-`2` function field over any field `k` (all characteristics). -/
theorem exists_functionField_genus_two :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F),
      IsFunctionField k F ∧ genus k F = 2 := by
  by_cases h2 : (2 : k) = 0
  · have : CharP k 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)
    exact exists_functionField_genus_charTwo k 2
  · have : Fact (Irreducible (oddPowerCurvePoly k 2)) :=
      ⟨irreducible_oddPowerCurvePoly k (by omega)⟩
    let F : Type u := AdjoinRoot (oddPowerCurvePoly k 2)
    let _ : Field F := inferInstance
    let _ : Algebra (RatFunc k) F := inferInstance
    let _ : Algebra k F := inferInstance
    let y : F := AdjoinRoot.root (oddPowerCurvePoly k 2)
    have hgen : (RatFunc k)⟮y⟯ = ⊤ :=
      IntermediateField.adjoin_root_eq_top (oddPowerCurvePoly k 2)
    have hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (X ^ 5 - X)) := by
      have h0 : aeval y (oddPowerCurvePoly k 2) = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      rw [oddPowerCurvePoly_def, map_sub, map_pow, aeval_X, aeval_C] at h0
      exact sub_eq_zero.mp h0
    have : FiniteDimensional (RatFunc k) F :=
      (AdjoinRoot.powerBasis (irreducible_oddPowerCurvePoly k (by omega)).ne_zero).finite
    have hF : IsFunctionField k F := isFunctionField_iff_functionField.mpr inferInstance
    have hdeg5 : ((X : k[X]) ^ 5 - X).natDegree = 5 := by
      simpa using natDegree_oddPowerSubX k (m := 2) (by omega)
    have hg := genus_eq_of_sq_eq (k := k) (F := F) h2 (squarefree_X_five_sub_X k h2)
      (by omega) hgen hy
    rw [hdeg5] at hg
    exact ⟨F, inferInstance, inferInstance, hF, hg⟩

/-- **Gieseker--Petri generality in low genus (`g ≤ 2`)**: over any algebraically closed field
`k` of arbitrary characteristic and any `g ≤ 2`, there exists a genus-`g` function field `F / k`
whose Petri map is injective for every canonical divisor `K` and divisor `D`. -/
theorem giesekerPetri_generality_of_le_two [IsAlgClosed k] {g : ℕ} (hg : g ≤ 2) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F),
      IsFunctionField k F ∧ genus k F = g ∧
      ∀ (K : Divisor k F), K.IsRiemannRochDivisor g →
        ∀ (D : Divisor k F), Function.Injective (Divisor.petriMap D K) := by
  have hex : ∀ {F : Type u} [Field F] [Algebra k F], IsIntegrallyClosedIn k F :=
    fun {_ _ _} ↦ isIntegrallyClosedIn_of_isAlgClosed
  rcases Nat.lt_or_eq_of_le hg with hlt | rfl
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h0 | rfl
    · have hg0 : g = 0 := by omega
      subst hg0
      refine ⟨RatFunc k, inferInstance, inferInstance, IsFunctionField.ratFunc k,
        genus_ratFunc k, fun K hK D ↦
          injective_petriMap_of_genus_le_two (IsFunctionField.ratFunc k) hex
            (Nat.zero_le 2) hK D⟩
    · obtain ⟨F, hFld, hAlg, hF, hgen⟩ := exists_functionField_genus_one k
      refine ⟨F, hFld, hAlg, hF, hgen, fun K hK D ↦
        injective_petriMap_of_genus_le_two hF hex (by omega) hK D⟩
  · obtain ⟨F, hFld, hAlg, hF, hgen⟩ := exists_functionField_genus_two k
    refine ⟨F, hFld, hAlg, hF, hgen, fun K hK D ↦
      injective_petriMap_of_genus_le_two hF hex le_rfl hK D⟩

end LowGenusModels

end AlgebraicGeometry
