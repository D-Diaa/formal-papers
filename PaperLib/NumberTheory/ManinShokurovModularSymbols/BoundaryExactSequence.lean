/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ManinShokurovModularSymbols.ManinRelations
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Boundary

/-!
# Boundary Modular Symbols and the Exact Sequence

This module develops the space `BoundarySymbols R Γ w` of boundary modular symbols for a
subgroup `Γ ≤ SL(2, ℤ)`, the boundary map
`boundaryMap R Γ w : ModularSymbols R Γ w →ₗ[R] BoundarySymbols R Γ w`,
and the kernel `CuspidalModularSymbols R Γ w`.

## Main definitions

* `ModularForm.ModularSymbols.BoundarySymbols`: the `Γ`-coinvariants of `R[ℙ¹(ℚ)] ⊗ Sym^w(R²)`.
* `ModularForm.ModularSymbols.boundaryCusp`: the boundary symbol `[α] ⊗ P` in
  `BoundarySymbols R Γ w`.
* `ModularForm.ModularSymbols.boundaryMap`: the `R`-linear boundary map sending `{α, β} ⊗ P` to
  `[α] ⊗ P - [β] ⊗ P`.
* `ModularForm.ModularSymbols.CuspidalModularSymbols`: `LinearMap.ker (boundaryMap R Γ w)`.
* `ModularForm.ModularSymbols.ratToSL2Z`, `ModularForm.ModularSymbols.CuspOrbitSpace`, and
  `ModularForm.ModularSymbols.cuspOrbitSpaceEquiv`: rational cusp orbits and their canonical
  bijection with `(Γ.map sl2zToPSL2R).CuspOrbit` when `[Γ.FiniteIndex]`.
* `ModularForm.ModularSymbols.boundarySymbolsZeroEquiv` and
  `ModularForm.ModularSymbols.boundaryDegree`: the isomorphism
  `BoundarySymbols R Γ 0 ≃ (CuspOrbitSpace Γ →₀ R)` and the boundary degree functional.
* `ModularForm.ModularSymbols.evenBoundaryEval` and
  `ModularForm.ModularSymbols.boundarySymbolsEvenEquiv`: the boundary evaluation isomorphism for
  even weights `w` over characteristic-zero fields when `[Γ.FiniteIndex]`.

## Main results

* `ModularForm.ModularSymbols.range_boundaryMap_zero_eq_ker_boundaryDegree`: exactness of the
  weight-zero boundary sequence `ModularSymbols R Γ 0 → BoundarySymbols R Γ 0 → R → 0` for
  every commutative ring `R` and subgroup `Γ ≤ SL(2, ℤ)`.
* `ModularForm.ModularSymbols.boundaryMap_surjective_of_pos`: surjectivity of `boundaryMap K Γ w`
  for `0 < w` over characteristic-zero fields `K` when `[Γ.FiniteIndex]`.
* `ModularForm.ModularSymbols.subsingleton_boundarySymbols_of_neg_one_mem_of_odd` and
  `ModularForm.ModularSymbols.subsingleton_modularSymbols_of_neg_one_mem_of_odd`: parity
  vanishing when `-1 ∈ Γ`, `Odd w`, and `2` is invertible.
-/

public section

open Matrix MonoidAlgebra MulOpposite MvPolynomial OnePoint Representation TensorProduct
open Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open TauCeti TauCeti.ModularSymbols
open scoped MatrixGroups MonoidAlgebra

namespace ModularForm.ModularSymbols

section BoundarySpace

variable (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) (w : ℕ)

/-- The space of boundary modular symbols of weight `w + 2` for `Γ ≤ SL(2, ℤ)` over `R`,
defined as the `Γ`-coinvariants of `R[ℙ¹(ℚ)] ⊗[R] Sym^w(R²)`. -/
abbrev BoundarySymbols : Type _ :=
  Representation.Coinvariants
    (((divisorRep R).tprod (binaryFormSLRep R w)).comp Γ.subtype)

variable {R w}

/-- The elementary boundary symbol `[α] ⊗ P` in `BoundarySymbols R Γ w`. -/
noncomputable def boundaryCusp (α : OnePoint ℚ) :
    homogeneousSubmodule (Fin 2) R w →ₗ[R] BoundarySymbols R Γ w where
  toFun P := Coinvariants.mk _ (MonoidAlgebra.single α (1 : R) ⊗ₜ[R] P)
  map_add' P Q := by rw [tmul_add, map_add]
  map_smul' r P := by simp [tmul_smul]

/-- Evaluates `boundaryCusp Γ α P` as `[α] ⊗ P` in `BoundarySymbols`. -/
theorem boundaryCusp_apply (α : OnePoint ℚ) (P : homogeneousSubmodule (Fin 2) R w) :
    boundaryCusp Γ α P = Coinvariants.mk _ (MonoidAlgebra.single α (1 : R) ⊗ₜ[R] P) := by
  rw [boundaryCusp]
  rfl

/-- `Γ`-equivariance of boundary symbols: `[γ · α] ⊗ P = [α] ⊗ (P ∣ γ)` for `γ ∈ Γ`. -/
theorem boundaryCusp_mapGL_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (α : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    boundaryCusp Γ (mapGL ℚ γ • α) P =
      boundaryCusp Γ α (binaryFormRep R w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) P) := by
  have hact : (((divisorRep R).tprod (binaryFormSLRep R w)).comp Γ.subtype) ⟨γ, hγ⟩
      (MonoidAlgebra.single α (1 : R) ⊗ₜ[R]
        binaryFormRep R w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) P) =
      MonoidAlgebra.single (mapGL ℚ γ • α) (1 : R) ⊗ₜ[R] P := by
    simp [MonoidHom.comp_apply, tprod_apply, divisorRep_single, binaryFormSLRep_binaryFormRep]
  rw [boundaryCusp_apply, boundaryCusp_apply, ← hact, Coinvariants.mk_self_apply]

/-- Alternative form of `Γ`-equivariance on boundary symbols: `[γ · α] ⊗ (γ · P) = [α] ⊗ P`. -/
theorem boundaryCusp_mapGL_smul_binaryFormSLRep {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (α : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    boundaryCusp Γ (mapGL ℚ γ • α) (binaryFormSLRep R w γ P) = boundaryCusp Γ α P := by
  rw [boundaryCusp_mapGL_smul Γ hγ α (binaryFormSLRep R w γ P), binaryFormRep_binaryFormSLRep]

/-- The elementary boundary symbols `[α] ⊗ P` span `BoundarySymbols R Γ w` over `R`. -/
theorem span_boundaryCusp_eq_top :
    Submodule.span R (Set.range fun x : OnePoint ℚ × homogeneousSubmodule (Fin 2) R w ↦
      boundaryCusp Γ x.1 x.2) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using Coinvariants.induction_on with
  | h v =>
    induction v using TensorProduct.inductionOn with
    | tmul D P =>
      induction D using MonoidAlgebra.induction_linear with
      | zero => simp
      | add D₁ D₂ h₁ h₂ => rw [add_tmul, map_add]; exact Submodule.add_mem _ h₁ h₂
      | single α r =>
        have hsing : MonoidAlgebra.single α r = r • MonoidAlgebra.single α (1 : R) := by
          simp [MonoidAlgebra.smul_single]
        rw [hsing, ← TensorProduct.smul_tmul', _root_.map_smul]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨(α, P), rfl⟩)
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

end BoundarySpace

section BoundaryMap

private noncomputable def symbolToDivisorIntertwining (R : Type*) [CommRing R]
    (Γ : Subgroup SL(2, ℤ)) (w : ℕ) :
    Representation.IntertwiningMap ((symbolRep R w).comp Γ.subtype)
      (((divisorRep R).tprod (binaryFormSLRep R w)).comp Γ.subtype) where
  toLinearMap := (degreeZero R).subtype.rTensor (homogeneousSubmodule (Fin 2) R w)
  isIntertwining' γ := by
    refine TensorProduct.ext' fun D P ↦ ?_
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, symbolRep_tmul,
      LinearMap.rTensor_tmul, Submodule.coe_subtype, tprod_apply, coe_degreeZeroRep_apply]
    rfl

/-- The `R`-linear boundary map `ModularSymbols R Γ w →ₗ[R] BoundarySymbols R Γ w` induced by
the inclusion `Div⁰(ℙ¹(ℚ)) ↪ R[ℙ¹(ℚ)]`. -/
noncomputable def boundaryMap (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) (w : ℕ) :
    ModularSymbols R Γ w →ₗ[R] BoundarySymbols R Γ w :=
  Coinvariants.map _ _ (symbolToDivisorIntertwining R Γ w)

/-- Evaluates `boundaryMap` on `{α, β} ⊗ P` as `[α] ⊗ P - [β] ⊗ P`. -/
theorem boundaryMap_symbol (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) (w : ℕ)
    (α β : OnePoint ℚ) (P : homogeneousSubmodule (Fin 2) R w) :
    boundaryMap R Γ w (symbol Γ α β P) = boundaryCusp Γ α P - boundaryCusp Γ β P := by
  rw [symbol_apply, boundaryMap, Coinvariants.map_mk]
  change Coinvariants.mk _
      ((MonoidAlgebra.single α (1 : R) - MonoidAlgebra.single β 1) ⊗ₜ[R] P) = _
  rw [sub_tmul, map_sub, boundaryCusp_apply, boundaryCusp_apply]

/-- Evaluates `boundaryMap` on the Manin symbol `[g] ⊗ P`. -/
theorem boundaryMap_maninSymbol (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) (w : ℕ)
    (g : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) R w) :
    boundaryMap R Γ w (maninSymbol Γ g P) =
      boundaryCusp Γ (mapGL ℚ g • ∞) P - boundaryCusp Γ (mapGL ℚ g • (0 : ℚ)) P := by
  rw [maninSymbol_apply, boundaryMap_symbol]

/-- The submodule of cuspidal modular symbols `S_w(Γ; R) := ker (boundaryMap R Γ w)`. -/
noncomputable abbrev CuspidalModularSymbols (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (w : ℕ) : Submodule R (ModularSymbols R Γ w) :=
  LinearMap.ker (boundaryMap R Γ w)

/-- Membership characterization for `CuspidalModularSymbols` as `boundaryMap R Γ w x = 0`. -/
theorem mem_cuspidalModularSymbols_iff {R : Type*} [CommRing R] {Γ : Subgroup SL(2, ℤ)} {w : ℕ}
    {x : ModularSymbols R Γ w} :
    x ∈ CuspidalModularSymbols R Γ w ↔ boundaryMap R Γ w x = 0 :=
  LinearMap.mem_ker

end BoundaryMap

section CuspOrbits

/-- Explicit lift of a rational cusp `α : OnePoint ℚ` to an element `g ∈ SL(2, ℤ)` satisfying
`mapGL ℚ g • ∞ = α`. -/
def ratToSL2Z (α : OnePoint ℚ) : SL(2, ℤ) :=
  α.elim (1 : SL(2, ℤ)) fun q ↦
    ⟨!![q.num, -Int.gcdB q.num (q.den : ℤ); (q.den : ℤ), Int.gcdA q.num (q.den : ℤ)], by
      have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
      have hgcd : (Int.gcd q.num (q.den : ℤ) : ℤ) = 1 := by
        rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, hcop.gcd_eq_one, Nat.cast_one]
      have hbez := Int.gcd_eq_gcd_ab q.num (q.den : ℤ)
      rw [hgcd] at hbez
      rw [Matrix.det_fin_two_of]
      linarith⟩

/-- At the cusp `∞`, `ratToSL2Z ∞` is the identity matrix `1 : SL(2, ℤ)`. -/
@[simp]
theorem ratToSL2Z_infty : ratToSL2Z ∞ = 1 := by
  rw [ratToSL2Z]
  rfl

private theorem ratToSL2Z_coe (q : ℚ) :
    (ratToSL2Z (q : OnePoint ℚ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![q.num, -Int.gcdB q.num (q.den : ℤ); (q.den : ℤ), Int.gcdA q.num (q.den : ℤ)] :=
  rfl

/-- Applying `ratToSL2Z α` to `∞` recovers the rational cusp `α`. -/
@[simp]
theorem mapGL_ratToSL2Z_smul_infty (α : OnePoint ℚ) :
    mapGL ℚ (ratToSL2Z α) • ∞ = α := by
  induction α with
  | infty => simp [ratToSL2Z_infty]
  | coe q =>
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h10 : ((mapGL ℚ (ratToSL2Z (q : OnePoint ℚ)) : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ) 1 0 = (q.den : ℚ) := by
      simp [ratToSL2Z_coe]
    have h00 : ((mapGL ℚ (ratToSL2Z (q : OnePoint ℚ)) : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ) 0 0 = (q.num : ℚ) := by
      simp [ratToSL2Z_coe]
    rw [OnePoint.smul_infty_eq_ite, h10, h00]
    simp [hden, Rat.num_div_den q]

private theorem mapGL_smul_infty_eq_infty_iff (g : SL(2, ℤ)) :
    mapGL ℚ g • (∞ : OnePoint ℚ) = ∞ ↔ g 1 0 = 0 := by
  have h10 : ((mapGL ℚ g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = (g 1 0 : ℚ) := by
    simp
  rw [OnePoint.smul_infty_eq_ite, h10]
  by_cases h : g 1 0 = 0
  · simp [h]
  · simp [h]

/-- The quotient `Γ \ ℙ¹(ℚ)` of rational cusps under `Γ ≤ SL(2, ℤ)`. -/
abbrev CuspOrbitSpace (Γ : Subgroup SL(2, ℤ)) : Type :=
  MulAction.orbitRel.Quotient (Γ.map (mapGL ℚ)) (OnePoint ℚ)

/-- The `Γ`-orbit of a rational cusp `α ∈ ℙ¹(ℚ)` in `CuspOrbitSpace Γ`. -/
def cuspOrbitMk (Γ : Subgroup SL(2, ℤ)) (α : OnePoint ℚ) : CuspOrbitSpace Γ :=
  Quotient.mk'' α

/-- Action of `γ ∈ Γ` preserves the cusp orbit `cuspOrbitMk Γ α`. -/
@[simp]
theorem cuspOrbitMk_smul {Γ : Subgroup SL(2, ℤ)} {γ : SL(2, ℤ)} (hγ : γ ∈ Γ)
    (α : OnePoint ℚ) :
    cuspOrbitMk Γ (mapGL ℚ γ • α) = cuspOrbitMk Γ α :=
  Quotient.sound' ⟨⟨mapGL ℚ γ, Subgroup.mem_map_of_mem (mapGL ℚ) hγ⟩, rfl⟩

/-- Equality criterion for cusp orbits in `CuspOrbitSpace Γ`. -/
theorem cuspOrbitMk_eq_iff (Γ : Subgroup SL(2, ℤ)) (α β : OnePoint ℚ) :
    cuspOrbitMk Γ α = cuspOrbitMk Γ β ↔ ∃ γ ∈ Γ, mapGL ℚ γ • α = β := by
  rw [cuspOrbitMk, cuspOrbitMk, Quotient.eq'']
  change (∃ g : Γ.map (mapGL ℚ), (g : GL (Fin 2) ℚ) • β = α) ↔ ∃ γ ∈ Γ, mapGL ℚ γ • α = β
  constructor
  · rintro ⟨⟨_, ⟨γ, hγ, rfl⟩⟩, rfl⟩
    exact ⟨γ⁻¹, Γ.inv_mem hγ, by simp [smul_smul]⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨⟨mapGL ℚ γ⁻¹, Subgroup.mem_map_of_mem (mapGL ℚ) (Γ.inv_mem hγ)⟩,
      by simp [smul_smul]⟩

/-- The quotient map `OnePoint ℚ → CuspOrbitSpace Γ` is surjective. -/
theorem cuspOrbitMk_surjective (Γ : Subgroup SL(2, ℤ)) :
    Function.Surjective (cuspOrbitMk Γ) :=
  Quotient.mk''_surjective

private noncomputable def sl2zRepOfCuspOrbit (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (c : (Γ.map sl2zToPSL2R).CuspOrbit) : SL(2, ℤ) :=
  Classical.choose (Γ.cuspOrbitOfSL2Z_surjective c)

private theorem cuspOrbitOfSL2Z_sl2zRepOfCuspOrbit (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (c : (Γ.map sl2zToPSL2R).CuspOrbit) :
    Γ.cuspOrbitOfSL2Z (sl2zRepOfCuspOrbit Γ c) = c :=
  Classical.choose_spec (Γ.cuspOrbitOfSL2Z_surjective c)

/-- When `[Γ.FiniteIndex]`, `CuspOrbitSpace Γ` is canonically equivalent to
`(Γ.map sl2zToPSL2R).CuspOrbit`. -/
noncomputable def cuspOrbitSpaceEquiv (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    CuspOrbitSpace Γ ≃ (Γ.map sl2zToPSL2R).CuspOrbit where
  toFun x := Quotient.liftOn' x (fun α ↦ Γ.cuspOrbitOfSL2Z (ratToSL2Z α)) fun α β hab ↦ by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hab
    obtain ⟨⟨_, ⟨γ, hγ, rfl⟩⟩, hγα⟩ := hab
    rw [Subgroup.cuspOrbitOfSL2Z_eq_iff]
    refine ⟨γ, hγ, ?_⟩
    rw [← mapGL_smul_infty_eq_infty_iff, map_mul, map_mul, map_inv, mul_smul, mul_smul,
      inv_smul_eq_iff, mapGL_ratToSL2Z_smul_infty, mapGL_ratToSL2Z_smul_infty]
    exact hγα
  invFun c := cuspOrbitMk Γ (mapGL ℚ (sl2zRepOfCuspOrbit Γ c) • ∞)
  left_inv x := by
    induction x using Quotient.inductionOn' with
    | h α =>
      dsimp only
      let c := Γ.cuspOrbitOfSL2Z (ratToSL2Z α)
      have hspec : Γ.cuspOrbitOfSL2Z (sl2zRepOfCuspOrbit Γ c) =
          Γ.cuspOrbitOfSL2Z (ratToSL2Z α) :=
        cuspOrbitOfSL2Z_sl2zRepOfCuspOrbit Γ c
      rw [Subgroup.cuspOrbitOfSL2Z_eq_iff] at hspec
      obtain ⟨γ, hγ, h10⟩ := hspec
      change cuspOrbitMk Γ (mapGL ℚ (sl2zRepOfCuspOrbit Γ c) • ∞) = cuspOrbitMk Γ α
      rw [cuspOrbitMk_eq_iff]
      refine ⟨γ⁻¹, Γ.inv_mem hγ, ?_⟩
      have hfix : mapGL ℚ ((sl2zRepOfCuspOrbit Γ c)⁻¹ * γ * ratToSL2Z α) • (∞ : OnePoint ℚ) =
          ∞ := (mapGL_smul_infty_eq_infty_iff _).mpr h10
      rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_eq_iff,
        mapGL_ratToSL2Z_smul_infty] at hfix
      rw [← hfix, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  right_inv c := by
    dsimp only
    change Γ.cuspOrbitOfSL2Z (ratToSL2Z (mapGL ℚ (sl2zRepOfCuspOrbit Γ c) • ∞)) = c
    conv_rhs => rw [← cuspOrbitOfSL2Z_sl2zRepOfCuspOrbit Γ c]
    rw [Subgroup.cuspOrbitOfSL2Z_eq_iff]
    refine ⟨1, Γ.one_mem, ?_⟩
    rw [mul_one, ← mapGL_smul_infty_eq_infty_iff, map_mul, map_inv, mul_smul, inv_smul_eq_iff,
      mapGL_ratToSL2Z_smul_infty]

/-- Compatibility of `cuspOrbitSpaceEquiv` with the canonical projection `cuspOrbitOfSL2Z`. -/
@[simp]
theorem cuspOrbitSpaceEquiv_cuspOrbitMk_mapGL_smul_infty (Γ : Subgroup SL(2, ℤ))
    [Γ.FiniteIndex] (g : SL(2, ℤ)) :
    cuspOrbitSpaceEquiv Γ (cuspOrbitMk Γ (mapGL ℚ g • ∞)) = Γ.cuspOrbitOfSL2Z g := by
  change Γ.cuspOrbitOfSL2Z (ratToSL2Z (mapGL ℚ g • ∞)) = Γ.cuspOrbitOfSL2Z g
  rw [Subgroup.cuspOrbitOfSL2Z_eq_iff]
  refine ⟨1, Γ.one_mem, ?_⟩
  rw [mul_one, ← mapGL_smul_infty_eq_infty_iff, map_mul, map_inv, mul_smul, inv_smul_eq_iff,
    mapGL_ratToSL2Z_smul_infty]

/-- Cardinality of `CuspOrbitSpace Γ` equals `Nat.card ((Γ.map sl2zToPSL2R).CuspOrbit)`. -/
theorem natCard_cuspOrbitSpace (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    Nat.card (CuspOrbitSpace Γ) = Nat.card ((Γ.map sl2zToPSL2R).CuspOrbit) :=
  Nat.card_congr (cuspOrbitSpaceEquiv Γ)

/-- Finiteness of `CuspOrbitSpace Γ` for finite-index subgroups `Γ ≤ SL(2, ℤ)`. -/
scoped instance instFiniteCuspOrbitSpace (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    Finite (CuspOrbitSpace Γ) :=
  Equiv.finite_iff (cuspOrbitSpaceEquiv Γ) |>.mpr inferInstance

/-- Finite generation of `BoundarySymbols R Γ w` over any commutative ring `R` when
`[Γ.FiniteIndex]`. -/
scoped instance instModuleFiniteBoundarySymbols (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ))
    [Γ.FiniteIndex] (w : ℕ) : Module.Finite R (BoundarySymbols R Γ w) := by
  classical
  let _ : Fintype ((Γ.map sl2zToPSL2R).CuspOrbit × Fin (w + 1)) := Fintype.ofFinite _
  let s : Finset (BoundarySymbols R Γ w) :=
    Finset.univ.image fun p : (Γ.map sl2zToPSL2R).CuspOrbit × Fin (w + 1) ↦
      let g := sl2zRepOfCuspOrbit Γ p.1
      boundaryCusp Γ (mapGL ℚ g • ∞) (binaryFormSLRep R w g (binaryFormMonomialBasis R w p.2))
  refine ⟨⟨s, ?_⟩⟩
  rw [eq_top_iff, ← span_boundaryCusp_eq_top (R := R) (Γ := Γ) (w := w)]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨α, P⟩, rfl⟩
  dsimp only
  let c : (Γ.map sl2zToPSL2R).CuspOrbit := cuspOrbitSpaceEquiv Γ (cuspOrbitMk Γ α)
  let g := sl2zRepOfCuspOrbit Γ c
  have hg : cuspOrbitMk Γ (mapGL ℚ g • ∞) = cuspOrbitMk Γ α := by
    apply (cuspOrbitSpaceEquiv Γ).injective
    rw [cuspOrbitSpaceEquiv_cuspOrbitMk_mapGL_smul_infty]
    exact cuspOrbitOfSL2Z_sl2zRepOfCuspOrbit Γ c
  obtain ⟨γ, hγ, hγα⟩ := (cuspOrbitMk_eq_iff Γ (mapGL ℚ g • ∞) α).mp hg
  have hrew : boundaryCusp Γ α P =
      boundaryCusp Γ (mapGL ℚ g • ∞)
        (binaryFormRep R w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) P) := by
    rw [← hγα, boundaryCusp_mapGL_smul Γ hγ]
  rw [hrew]
  let Q := binaryFormRep R w (op (g : Matrix (Fin 2) (Fin 2) ℤ))
    (binaryFormRep R w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) P)
  have hP : binaryFormRep R w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) P =
      binaryFormSLRep R w g Q := by
    dsimp [Q]
    rw [binaryFormSLRep_binaryFormRep]
  rw [hP]
  have hQ : Q = ∑ j : Fin (w + 1),
      ((binaryFormMonomialBasis R w).repr Q j) • binaryFormMonomialBasis R w j :=
    ((binaryFormMonomialBasis R w).sum_repr Q).symm
  rw [hQ, map_sum, map_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [_root_.map_smul, _root_.map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(c, j), Finset.mem_univ _, rfl⟩)

/-- Finite generation of `CuspidalModularSymbols R Γ w` over Noetherian rings `R` when
`[Γ.FiniteIndex]`. -/
instance instModuleFiniteCuspidalModularSymbols (R : Type*) [CommRing R] [IsNoetherianRing R]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (w : ℕ) :
    Module.Finite R (CuspidalModularSymbols R Γ w) :=
  inferInstance

end CuspOrbits

section WeightZeroExactSequence

variable (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ))

private noncomputable def divisorToCuspFinsupp :
    R[OnePoint ℚ] →ₗ[R] (CuspOrbitSpace Γ →₀ R) :=
  Finsupp.linearCombination R (fun α ↦ Finsupp.single (cuspOrbitMk Γ α) (1 : R)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp]
private theorem divisorToCuspFinsupp_single (α : OnePoint ℚ) (r : R) :
    divisorToCuspFinsupp R Γ (MonoidAlgebra.single α r) =
      Finsupp.single (cuspOrbitMk Γ α) r := by
  simp [divisorToCuspFinsupp, Finsupp.linearCombination_single]

private noncomputable def boundaryZeroPre :
    R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R 0 →ₗ[R] (CuspOrbitSpace Γ →₀ R) :=
  TensorProduct.lift
    { toFun := fun D ↦ (homogeneousSubmoduleZeroEquiv R).toLinearMap.smulRight
        (divisorToCuspFinsupp R Γ D)
      map_add' := fun D₁ D₂ ↦ by
        ext P
        simp [smul_add]
      map_smul' := fun r D ↦ by
        ext P
        simp [smul_smul, mul_comm] }

@[simp]
private theorem boundaryZeroPre_single_tmul (α : OnePoint ℚ) (r : R)
    (P : homogeneousSubmodule (Fin 2) R 0) :
    boundaryZeroPre R Γ (MonoidAlgebra.single α r ⊗ₜ[R] P) =
      Finsupp.single (cuspOrbitMk Γ α) (homogeneousSubmoduleZeroEquiv R P * r) := by
  simp [boundaryZeroPre, Finsupp.smul_single]

private theorem boundaryZeroPre_comp_rep (γ : Γ) :
    boundaryZeroPre R Γ ∘ₗ (((divisorRep R).tprod (binaryFormSLRep R 0)).comp Γ.subtype) γ =
      boundaryZeroPre R Γ := by
  refine TensorProduct.ext' fun D P ↦ ?_
  induction D using MonoidAlgebra.induction_linear with
  | zero => simp
  | add D₁ D₂ h₁ h₂ => simp only [map_add, LinearMap.comp_apply, add_tmul] at h₁ h₂ ⊢; rw [h₁, h₂]
  | single α r =>
    simp [MonoidHom.comp_apply, tprod_apply, divisorRep_single, binaryFormSLRep_zero_eq_one,
      cuspOrbitMk_smul γ.2 α]

private noncomputable def boundaryZeroInv :
    (CuspOrbitSpace Γ →₀ R) →ₗ[R] BoundarySymbols R Γ 0 :=
  Finsupp.linearCombination R fun c : CuspOrbitSpace Γ ↦
    boundaryCusp Γ c.out ((homogeneousSubmoduleZeroEquiv R).symm (1 : R))

/-- In weight `w = 0`, `BoundarySymbols R Γ 0` is canonically isomorphic to finitely supported
`R`-valued functions on `CuspOrbitSpace Γ`. -/
noncomputable def boundarySymbolsZeroEquiv :
    BoundarySymbols R Γ 0 ≃ₗ[R] (CuspOrbitSpace Γ →₀ R) :=
  LinearEquiv.ofLinearMap
    (Coinvariants.lift _ (boundaryZeroPre R Γ) (boundaryZeroPre_comp_rep R Γ))
    (boundaryZeroInv R Γ)
    (by
      ext c r
      simp only [LinearMap.comp_apply, LinearMap.id_apply, boundaryZeroInv, Finsupp.lsingle_apply,
        Finsupp.linearCombination_single, _root_.map_smul, boundaryCusp_apply]
      rw [Coinvariants.lift_mk, boundaryZeroPre_single_tmul,
        LinearEquiv.apply_symm_apply, one_mul,
        show cuspOrbitMk Γ c.out = c from Quotient.out_eq' c,
        Finsupp.smul_single, smul_eq_mul, mul_one])
    (by
      refine Coinvariants.hom_ext <| TensorProduct.ext' fun D P ↦ ?_
      induction D using MonoidAlgebra.induction_linear with
      | zero => simp
      | add D₁ D₂ h₁ h₂ =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at h₁ h₂ ⊢
        rw [add_tmul, map_add, map_add, map_add, h₁, h₂]
      | single α r =>
        simp only [LinearMap.comp_apply, Coinvariants.lift_mk, LinearMap.id_apply]
        rw [boundaryZeroPre_single_tmul]
        simp only [boundaryZeroInv, Finsupp.linearCombination_single]
        set c := cuspOrbitMk Γ α
        have hEq : cuspOrbitMk Γ c.out = cuspOrbitMk Γ α := Quotient.out_eq' c
        obtain ⟨γ, hγ, hγα⟩ := (cuspOrbitMk_eq_iff Γ c.out α).mp hEq
        have hcusp : boundaryCusp Γ c.out ((homogeneousSubmoduleZeroEquiv R).symm 1) =
            boundaryCusp Γ α ((homogeneousSubmoduleZeroEquiv R).symm 1) := by
          rw [← hγα, boundaryCusp_mapGL_smul Γ hγ, binaryFormRep_zero_eq_one, one_apply_eq_self]
        rw [hcusp, ← _root_.map_smul]
        have hP : (homogeneousSubmoduleZeroEquiv R P * r) •
            (homogeneousSubmoduleZeroEquiv R).symm (1 : R) = r • P := by
          apply (homogeneousSubmoduleZeroEquiv R).injective
          simp [mul_comm]
        rw [boundaryCusp_apply, hP, ← TensorProduct.smul_tmul, MonoidAlgebra.smul_single,
          smul_eq_mul, mul_one])

variable {R Γ}

/-- Evaluates `boundarySymbolsZeroEquiv` on a weight-zero boundary cusp `[α] ⊗ P`. -/
@[simp]
theorem boundarySymbolsZeroEquiv_boundaryCusp (α : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) R 0) :
    boundarySymbolsZeroEquiv R Γ (boundaryCusp Γ α P) =
      Finsupp.single (cuspOrbitMk Γ α) (homogeneousSubmoduleZeroEquiv R P) := by
  rw [boundaryCusp_apply, boundarySymbolsZeroEquiv]
  change Coinvariants.lift _ (boundaryZeroPre R Γ) (boundaryZeroPre_comp_rep R Γ)
      (Coinvariants.mk _ (MonoidAlgebra.single α (1 : R) ⊗ₜ[R] P)) = _
  rw [Coinvariants.lift_mk, boundaryZeroPre_single_tmul, mul_one]

/-- Evaluates the inverse weight-zero equivalence `(boundarySymbolsZeroEquiv R Γ).symm` on a
single cusp-orbit indicator. -/
@[simp]
theorem boundarySymbolsZeroEquiv_symm_single (α : OnePoint ℚ) (r : R) :
    (boundarySymbolsZeroEquiv R Γ).symm (Finsupp.single (cuspOrbitMk Γ α) r) =
      boundaryCusp Γ α ((homogeneousSubmoduleZeroEquiv R).symm r) := by
  apply (boundarySymbolsZeroEquiv R Γ).injective
  simp

variable (R Γ)

/-- The boundary degree functional `BoundarySymbols R Γ 0 →ₗ[R] R` summing the coefficients
across cusp orbits. -/
noncomputable def boundaryDegree : BoundarySymbols R Γ 0 →ₗ[R] R :=
  Finsupp.linearCombination R (fun _ ↦ (1 : R)) ∘ₗ (boundarySymbolsZeroEquiv R Γ).toLinearMap

variable {R Γ}

/-- Evaluates `boundaryDegree` on a weight-zero boundary cusp `[α] ⊗ P`. -/
@[simp]
theorem boundaryDegree_boundaryCusp (α : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) R 0) :
    boundaryDegree R Γ (boundaryCusp Γ α P) = homogeneousSubmoduleZeroEquiv R P := by
  rw [boundaryDegree, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    boundarySymbolsZeroEquiv_boundaryCusp, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

/-- Surjectivity of the weight-zero boundary degree functional. -/
theorem boundaryDegree_surjective : Function.Surjective (boundaryDegree R Γ) := by
  intro r
  exact ⟨boundaryCusp Γ ∞ ((homogeneousSubmoduleZeroEquiv R).symm r), by simp⟩

/-- The composition `boundaryDegree ∘ boundaryMap` vanishes identically. -/
theorem boundaryDegree_comp_boundaryMap :
    boundaryDegree R Γ ∘ₗ boundaryMap R Γ 0 = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  have hx : x ∈ Submodule.span R (Set.range fun p : OnePoint ℚ × OnePoint ℚ ×
      homogeneousSubmodule (Fin 2) R 0 ↦ symbol Γ p.1 p.2.1 p.2.2) := by
    rw [span_symbol_eq_top]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨α, β, P⟩, rfl⟩
    rw [LinearMap.comp_apply, boundaryMap_symbol, map_sub, boundaryDegree_boundaryCusp,
      boundaryDegree_boundaryCusp, sub_self, LinearMap.zero_apply]
  · simp
  · intro u v _ _ hu hv
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hu hv ⊢
    rw [map_add, map_add, hu, hv, add_zero]
  · intro r u _ hu
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hu ⊢
    rw [_root_.map_smul, _root_.map_smul, hu, smul_zero]

/-- **Exactness of the weight-zero boundary sequence**: for every commutative ring `R` and every
subgroup `Γ ≤ SL(2, ℤ)`,
`LinearMap.range (boundaryMap R Γ 0) = LinearMap.ker (boundaryDegree R Γ)`. -/
theorem range_boundaryMap_zero_eq_ker_boundaryDegree :
    LinearMap.range (boundaryMap R Γ 0) = LinearMap.ker (boundaryDegree R Γ) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, boundaryDegree_comp_boundaryMap,
      LinearMap.zero_apply]
  · intro y hy
    rw [LinearMap.mem_ker] at hy
    set f : CuspOrbitSpace Γ →₀ R := boundarySymbolsZeroEquiv R Γ y
    have hsum : f.sum (fun _ r ↦ r) = 0 := by
      simpa [boundaryDegree, f, Finsupp.linearCombination_apply] using hy
    let c₀ := cuspOrbitMk Γ ∞
    have hf : f = ∑ c ∈ f.support,
        (f c • Finsupp.single c (1 : R) - f c • Finsupp.single c₀ (1 : R)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
      have h1 : ∑ c ∈ f.support, f c • Finsupp.single c (1 : R) = f := by
        conv_rhs => rw [← Finsupp.sum_single f]
        simp [Finsupp.sum, Finsupp.smul_single]
      have h2 : ∑ c ∈ f.support, f c = 0 := by
        simpa [Finsupp.sum] using hsum
      rw [h1, h2, zero_smul, sub_zero]
    have hpre : ∀ c : CuspOrbitSpace Γ, ∃ x : ModularSymbols R Γ 0,
        boundarySymbolsZeroEquiv R Γ (boundaryMap R Γ 0 x) =
          f c • Finsupp.single c (1 : R) - f c • Finsupp.single c₀ (1 : R) := by
      intro c
      obtain ⟨α, hα⟩ := cuspOrbitMk_surjective Γ c
      refine ⟨symbol Γ α ∞ ((homogeneousSubmoduleZeroEquiv R).symm (f c)), ?_⟩
      rw [boundaryMap_symbol, map_sub, boundarySymbolsZeroEquiv_boundaryCusp,
        boundarySymbolsZeroEquiv_boundaryCusp, LinearEquiv.apply_symm_apply, hα]
      simp [c₀, Finsupp.smul_single]
    choose x hx using hpre
    refine ⟨∑ c ∈ f.support, x c, ?_⟩
    apply (boundarySymbolsZeroEquiv R Γ).injective
    rw [map_sum, map_sum]
    simpa [f] using (Finset.sum_congr rfl fun c _ ↦ hx c).trans hf.symm

/-- When `Γ` has a single cusp orbit, every weight-zero modular symbol is cuspidal. -/
theorem cuspidal_eq_modularSymbols_of_card_cuspOrbit_eq_one [Γ.FiniteIndex]
    (hcard : Nat.card ((Γ.map sl2zToPSL2R).CuspOrbit) = 1) :
    CuspidalModularSymbols R Γ 0 = ⊤ := by
  have hsub : Subsingleton (CuspOrbitSpace Γ) :=
    (Nat.card_eq_one_iff_unique.mp ((natCard_cuspOrbitSpace Γ).trans hcard)).1
  rw [eq_top_iff]
  intro x _
  rw [mem_cuspidalModularSymbols_iff]
  apply (boundarySymbolsZeroEquiv R Γ).injective
  rw [map_zero]
  ext c
  have hdeg : boundaryDegree R Γ (boundaryMap R Γ 0 x) = 0 := by
    rw [← LinearMap.comp_apply, boundaryDegree_comp_boundaryMap, LinearMap.zero_apply]
  have hsum : (boundarySymbolsZeroEquiv R Γ (boundaryMap R Γ 0 x)).sum (fun _ r ↦ r) = 0 := by
    simpa [boundaryDegree, Finsupp.linearCombination_apply] using hdeg
  let _ : Unique (CuspOrbitSpace Γ) := ⟨⟨cuspOrbitMk Γ ∞⟩, fun a ↦ hsub.elim a _⟩
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finset.univ_unique,
    Finset.sum_singleton] at hsum
  have hc : c = default := hsub.elim c default
  rw [hc]
  exact hsum

section FinrankZero

variable (K : Type*) [Field K] (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

/-- Dimension of weight-zero boundary symbols equals the number of cusp orbits of `Γ`. -/
theorem finrank_boundarySymbols_zero :
    Module.finrank K (BoundarySymbols K Γ 0) =
      Nat.card ((Γ.map sl2zToPSL2R).CuspOrbit) := by
  let _ : Fintype (CuspOrbitSpace Γ) := Fintype.ofFinite _
  rw [(boundarySymbolsZeroEquiv K Γ).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, natCard_cuspOrbitSpace]

/-- Dimension of the weight-zero boundary image equals `|cusps(Γ)| - 1`. -/
theorem finrank_range_boundaryMap_zero :
    Module.finrank K (LinearMap.range (boundaryMap K Γ 0)) =
      Nat.card ((Γ.map sl2zToPSL2R).CuspOrbit) - 1 := by
  rw [range_boundaryMap_zero_eq_ker_boundaryDegree]
  have hrk := LinearMap.finrank_range_add_finrank_ker (boundaryDegree K Γ)
  have hsurj : LinearMap.range (boundaryDegree K Γ) = ⊤ :=
    LinearMap.range_eq_top.mpr boundaryDegree_surjective
  rw [hsurj, finrank_top, Module.finrank_self, finrank_boundarySymbols_zero] at hrk
  omega

/-- Dimension relation `dim 𝕊₂(Γ; K) + (|cusps(Γ)| - 1) = dim 𝕄₂(Γ; K)` in weight `2`. -/
theorem finrank_cuspidal_add_cusps_sub_one :
    Module.finrank K (CuspidalModularSymbols K Γ 0) +
        (Nat.card ((Γ.map sl2zToPSL2R).CuspOrbit) - 1) =
      Module.finrank K (ModularSymbols K Γ 0) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (boundaryMap K Γ 0)
  rw [finrank_range_boundaryMap_zero K Γ] at hrk
  linarith

end FinrankZero

end WeightZeroExactSequence

section HigherWeight

private theorem binaryFormRep_T_zpow_monomialBasis {K : Type*} [Field K] {w : ℕ} (m : ℤ)
    (j : Fin (w + 1)) :
    binaryFormRep K w (op ((T ^ m : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
        (binaryFormMonomialBasis K w j) -
        binaryFormMonomialBasis K w j =
      ∑ k : Fin (j : ℕ),
        (((j : ℕ).choose (k : ℕ) : K) * (m : K) ^ ((j : ℕ) - (k : ℕ))) •
          binaryFormMonomialBasis K w ⟨(k : ℕ), Nat.lt_trans k.isLt j.isLt⟩ := by
  apply Subtype.ext
  rw [Submodule.coe_sub, coe_binaryFormRep_apply, coe_binaryFormMonomialBasis,
    Submodule.coe_sum, coe_T_zpow]
  have hX0 : linearSubst (!![(1 : ℤ), m; 0, 1].map (Int.cast : ℤ → K)) (X 0) =
      X 0 + C (m : K) * X 1 := by
    rw [linearSubst_X, Fin.sum_univ_two]
    simp
  have hX1 : linearSubst (!![(1 : ℤ), m; 0, 1].map (Int.cast : ℤ → K)) (X 1) = X 1 := by
    rw [linearSubst_X, Fin.sum_univ_two]
    simp
  rw [map_mul, map_pow, map_pow, hX0, hX1, add_pow]
  have hsum : (∑ x ∈ Finset.range ((j : ℕ) + 1),
        (X 0 : MvPolynomial (Fin 2) K) ^ x * (C (m : K) * X 1) ^ ((j : ℕ) - x) *
          (((j : ℕ).choose x : ℕ) : MvPolynomial (Fin 2) K)) *
        X 1 ^ (w - (j : ℕ)) =
      ∑ k ∈ Finset.range ((j : ℕ) + 1),
        (((j : ℕ).choose k : K) * (m : K) ^ ((j : ℕ) - k)) •
          ((X 0 : MvPolynomial (Fin 2) K) ^ k * X 1 ^ (w - k)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≤ (j : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hjw : (j : ℕ) ≤ w := Nat.lt_succ_iff.mp j.isLt
    rw [mul_pow, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_pow, ← C_pow,
      ← C_eq_natCast]
    have hpow : (X 1 : MvPolynomial (Fin 2) K) ^ ((j : ℕ) - k) * X 1 ^ (w - (j : ℕ)) =
        X 1 ^ (w - k) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      (X 0 : MvPolynomial (Fin 2) K) ^ k * (C ((m : K) ^ ((j : ℕ) - k)) * X 1 ^ ((j : ℕ) - k)) *
          C (((j : ℕ).choose k : K)) * X 1 ^ (w - (j : ℕ))
        = C (((j : ℕ).choose k : K)) * C ((m : K) ^ ((j : ℕ) - k)) *
            ((X 0 : MvPolynomial (Fin 2) K) ^ k *
              (X 1 ^ ((j : ℕ) - k) * X 1 ^ (w - (j : ℕ)))) := by ring
      _ = C (((j : ℕ).choose k : K)) * C ((m : K) ^ ((j : ℕ) - k)) *
            (X 0 ^ k * X 1 ^ (w - k)) := by rw [hpow]
  rw [hsum, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
    mul_one, one_smul, add_sub_cancel_right, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Submodule.coe_smul, coe_binaryFormMonomialBasis]

private theorem monomialBasis_mem_range_T_zpow_sub_one {K : Type*} [Field K] [CharZero K]
    {w : ℕ} {m : ℤ} (hm : m ≠ 0) :
    ∀ k : ℕ, (hk : k < w) →
      binaryFormMonomialBasis K w ⟨k, Nat.lt_succ_of_lt hk⟩ ∈
        LinearMap.range (binaryFormRep K w (op ((T ^ m : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ)) - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkw
    let j : Fin (w + 1) := ⟨k + 1, Nat.succ_lt_succ hkw⟩
    have hj : (binaryFormRep K w (op ((T ^ m : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ)) - 1) (binaryFormMonomialBasis K w j) =
        ∑ l : Fin (k + 1),
          (((k + 1).choose (l : ℕ) : K) * (m : K) ^ (k + 1 - (l : ℕ))) •
            binaryFormMonomialBasis K w ⟨(l : ℕ), by omega⟩ := by
      simpa [j, LinearMap.sub_apply] using binaryFormRep_T_zpow_monomialBasis (K := K) m j
    rw [Fin.sum_univ_castSucc] at hj
    have hcoeff : ((k + 1).choose k : K) * (m : K) ^ (k + 1 - k) ≠ 0 := by
      have h1 : ((k + 1).choose k : K) = (k + 1 : K) := by
        norm_cast
        exact Nat.choose_succ_self_right k
      rw [Nat.add_sub_cancel_left, pow_one, h1]
      exact mul_ne_zero (Nat.cast_add_one_ne_zero k) (Int.cast_ne_zero.mpr hm)
    have hlower : ∑ l : Fin k,
        (((k + 1).choose (l : ℕ) : K) * (m : K) ^ (k + 1 - (l : ℕ))) •
          binaryFormMonomialBasis K w ⟨(l : ℕ), by omega⟩ ∈
        LinearMap.range (binaryFormRep K w (op ((T ^ m : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ)) - 1) := by
      refine Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ ?_
      exact ih l.1 l.isLt (Nat.lt_trans l.isLt hkw)
    have htop : (((k + 1).choose k : K) * (m : K) ^ (k + 1 - k)) •
        binaryFormMonomialBasis K w ⟨k, Nat.lt_succ_of_lt hkw⟩ ∈
        LinearMap.range (binaryFormRep K w (op ((T ^ m : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ)) - 1) := by
      have heq : (((k + 1).choose k : K) * (m : K) ^ (k + 1 - k)) •
          binaryFormMonomialBasis K w ⟨k, Nat.lt_succ_of_lt hkw⟩ =
          (binaryFormRep K w (op ((T ^ m : SL(2, ℤ)) :
            Matrix (Fin 2) (Fin 2) ℤ)) - 1) (binaryFormMonomialBasis K w j) -
            ∑ l : Fin k,
              (((k + 1).choose (l : ℕ) : K) * (m : K) ^ (k + 1 - (l : ℕ))) •
                binaryFormMonomialBasis K w ⟨(l : ℕ), by omega⟩ := by
        simp only [Fin.val_castSucc, Fin.val_last] at hj
        rw [hj, add_sub_cancel_left]
      rw [heq]
      exact Submodule.sub_mem _ ⟨binaryFormMonomialBasis K w j, rfl⟩ hlower
    rw [← inv_smul_smul₀ hcoeff (binaryFormMonomialBasis K w ⟨k, Nat.lt_succ_of_lt hkw⟩)]
    exact Submodule.smul_mem _ _ htop

private theorem exists_pos_conj_T_pow_mem {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (g : SL(2, ℤ)) : ∃ m : ℕ, 0 < m ∧ g * T ^ (m : ℤ) * g⁻¹ ∈ Γ := by
  have : Finite (SL(2, ℤ) ⧸ Γ) := inferInstance
  let f : ℕ → SL(2, ℤ) ⧸ Γ := fun n ↦ ((g * T * g⁻¹) ^ n : SL(2, ℤ) ⧸ Γ)
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hfab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  have hmem : ((g * T * g⁻¹) ^ a)⁻¹ * (g * T * g⁻¹) ^ b ∈ Γ :=
    QuotientGroup.eq.mp hfab
  have hpow : ((g * T * g⁻¹) ^ a)⁻¹ * (g * T * g⁻¹) ^ b = (g * T * g⁻¹) ^ (b - a) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, ← _root_.zpow_add]
    congr 1
    omega
  rw [hpow, conj_pow, ← zpow_natCast] at hmem
  exact ⟨b - a, Nat.sub_pos_of_lt hlt, hmem⟩

/-- Every monomial basis element of degree strictly less than `w` in the second variable at a
cusp vanishes in `BoundarySymbols K Γ w` when `CharZero K` and `[Γ.FiniteIndex]`. -/
theorem boundaryCusp_monomial_eq_zero_of_lt {K : Type*} [Field K] [CharZero K]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {w : ℕ} (g : SL(2, ℤ)) {j : Fin (w + 1)}
    (hj : (j : ℕ) < w) :
    boundaryCusp Γ (mapGL ℚ g • ∞)
        (binaryFormSLRep K w g (binaryFormMonomialBasis K w j)) = 0 := by
  obtain ⟨m, hmpos, hm⟩ := exists_pos_conj_T_pow_mem (Γ := Γ) g
  have hrange := monomialBasis_mem_range_T_zpow_sub_one (K := K) (w := w)
    (Int.natCast_ne_zero.mpr hmpos.ne') j.1 hj
  obtain ⟨Q, hQ⟩ := hrange
  have hQ' : binaryFormRep K w (op ((T ^ (m : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) Q - Q =
      binaryFormMonomialBasis K w j := by
    simpa [LinearMap.sub_apply] using hQ
  have hfix : mapGL ℚ (g * T ^ (m : ℤ) * g⁻¹) • (mapGL ℚ g • (∞ : OnePoint ℚ)) =
      mapGL ℚ g • ∞ := by
    rw [smul_smul, ← map_mul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one,
      map_mul, ← smul_smul, mapGL_T_zpow_smul_infty]
  have hinv : ∀ P : homogeneousSubmodule (Fin 2) K w,
      boundaryCusp Γ (mapGL ℚ g • ∞)
          (binaryFormSLRep K w g (binaryFormRep K w
            (op ((T ^ (m : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) P)) =
        boundaryCusp Γ (mapGL ℚ g • ∞) (binaryFormSLRep K w g P) := by
    intro P
    have hact : binaryFormRep K w (op ((g * T ^ (m : ℤ) * g⁻¹ : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ)) (binaryFormSLRep K w g P) =
        binaryFormSLRep K w g (binaryFormRep K w
          (op ((T ^ (m : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) P) := by
      rw [binaryFormSLRep_apply, binaryFormSLRep_apply, ← binaryFormRep_op_mul_apply,
        ← binaryFormRep_op_mul_apply]
      have hrel : ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
            ((g * T ^ (m : ℤ) * g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
          ((T ^ (m : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
            ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul]
        congr 1
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [hrel]
    rw [← hact, ← boundaryCusp_mapGL_smul Γ hm (mapGL ℚ g • ∞) (binaryFormSLRep K w g P), hfix]
  have hjFin : (⟨j.1, Nat.lt_succ_of_lt hj⟩ : Fin (w + 1)) = j := Fin.ext rfl
  rw [← hjFin, ← hQ', map_sub, map_sub, hinv Q, sub_self]

/-- **Surjectivity of the boundary map in weight `w + 2 ≥ 3`**: for `0 < w`, any field `K` of
characteristic zero, and any finite-index subgroup `Γ ≤ SL(2, ℤ)`, `boundaryMap K Γ w` is
surjective. -/
theorem boundaryMap_surjective_of_pos {K : Type*} [Field K] [CharZero K]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {w : ℕ} (hw : 0 < w) :
    Function.Surjective (boundaryMap K Γ w) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_boundaryCusp_eq_top (R := K) (Γ := Γ) (w := w)]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨α, P⟩, rfl⟩
  dsimp only
  obtain ⟨g, rfl⟩ := OnePoint.exists_mem_SL2 ℤ α
  let Q := binaryFormRep K w (op (g : Matrix (Fin 2) (Fin 2) ℤ)) P
  have hP : P = binaryFormSLRep K w g Q := (binaryFormSLRep_binaryFormRep g P).symm
  have hQ : Q = ∑ j : Fin (w + 1),
      ((binaryFormMonomialBasis K w).repr Q j) • binaryFormMonomialBasis K w j :=
    ((binaryFormMonomialBasis K w).sum_repr Q).symm
  rw [hP, hQ, map_sum, map_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [_root_.map_smul, _root_.map_smul]
  refine Submodule.smul_mem _ _ ?_
  by_cases hlt : (j : ℕ) < w
  · rw [boundaryCusp_monomial_eq_zero_of_lt Γ g hlt]
    exact Submodule.zero_mem _
  · have hjw_nat : (j : ℕ) = w := by have := j.isLt; omega
    have hjw : j = Fin.last w := Fin.ext (by simpa using hjw_nat)
    rw [hjw]
    let Bw := binaryFormMonomialBasis K w (Fin.last w)
    have hS : binaryFormRep K w (op (S : Matrix (Fin 2) (Fin 2) ℤ)) Bw =
        (-1 : K) ^ w • binaryFormMonomialBasis K w ⟨0, Nat.succ_pos w⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_smul, coe_binaryFormRep_apply, coe_binaryFormMonomialBasis,
        coe_binaryFormMonomialBasis, Fin.val_last, Nat.sub_self, pow_zero, mul_one, Nat.sub_zero,
        pow_zero, one_mul]
      have hSX0 : linearSubst ((S : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → K)) (X 0) =
          -X 1 := by
        rw [linearSubst_X, Fin.sum_univ_two]
        simp [ModularGroup.coe_S]
      rw [map_pow, hSX0, neg_pow]
      simp [Algebra.smul_def]
    have hGS : binaryFormSLRep K w g Bw =
        binaryFormSLRep K w (g * S)
          (binaryFormRep K w (op (S : Matrix (Fin 2) (Fin 2) ℤ)) Bw) := by
      have hmul : binaryFormSLRep K w (g * S) =
          binaryFormSLRep K w g ∘ₗ binaryFormSLRep K w S := map_mul _ g S
      rw [hmul, LinearMap.comp_apply, binaryFormSLRep_binaryFormRep]
    have hkill : boundaryCusp Γ (mapGL ℚ (g * S) • ∞) (binaryFormSLRep K w g Bw) = 0 := by
      rw [hGS, hS, _root_.map_smul, _root_.map_smul,
        boundaryCusp_monomial_eq_zero_of_lt Γ (g * S) hw, smul_zero]
    refine ⟨symbol Γ (mapGL ℚ g • ∞) (mapGL ℚ (g * S) • ∞) (binaryFormSLRep K w g Bw), ?_⟩
    rw [boundaryMap_symbol, hkill, sub_zero]

/-- Surjectivity of `boundaryMap K Γ w` in positive weight expressed via `LinearMap.range`. -/
theorem range_boundaryMap_eq_top_of_pos {K : Type*} [Field K] [CharZero K]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {w : ℕ} (hw : 0 < w) :
    LinearMap.range (boundaryMap K Γ w) = ⊤ :=
  LinearMap.range_eq_top.mpr (boundaryMap_surjective_of_pos Γ hw)

section EvenWeight

private noncomputable def evalDivisorCuspPre (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (w : ℕ) :
    R[OnePoint ℚ] →ₗ[R] homogeneousSubmodule (Fin 2) R w →ₗ[R] (CuspOrbitSpace Γ →₀ R) :=
  Finsupp.linearCombination R (fun α : OnePoint ℚ ↦
    (Finsupp.lsingle (cuspOrbitMk Γ α)).comp (evalCusp R w α)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp]
private theorem evalDivisorCuspPre_single (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (w : ℕ) (α : OnePoint ℚ) (r : R) (P : homogeneousSubmodule (Fin 2) R w) :
    evalDivisorCuspPre R Γ w (MonoidAlgebra.single α r) P =
      Finsupp.single (cuspOrbitMk Γ α) (r * evalCusp R w α P) := by
  simp [evalDivisorCuspPre, Finsupp.linearCombination_single, Finsupp.smul_single]

/-- For even `w`, evaluating at the cusps induces an `R`-linear map
`BoundarySymbols R Γ w →ₗ[R] (CuspOrbitSpace Γ →₀ R)`. -/
noncomputable def evenBoundaryEval (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ))
    {w : ℕ} (hw : Even w) :
    BoundarySymbols R Γ w →ₗ[R] (CuspOrbitSpace Γ →₀ R) :=
  Coinvariants.lift _ (TensorProduct.lift (evalDivisorCuspPre R Γ w)) fun γ ↦ by
    refine TensorProduct.ext' fun D P ↦ ?_
    induction D using MonoidAlgebra.induction_linear with
    | zero => simp
    | add D₁ D₂ h₁ h₂ =>
      simp only [LinearMap.comp_apply, add_tmul, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | single α r =>
      simp only [LinearMap.comp_apply, MonoidHom.comp_apply, tprod_apply, TensorProduct.map_tmul,
        divisorRep_single, TensorProduct.lift.tmul, evalDivisorCuspPre_single,
        Subgroup.coe_subtype, cuspOrbitMk_smul γ.2, evalCusp_mapGL_smul hw]

/-- Evaluates `evenBoundaryEval` on a boundary cusp generator `[α] ⊗ P`. -/
@[simp]
theorem evenBoundaryEval_boundaryCusp {R : Type*} [CommRing R] {Γ : Subgroup SL(2, ℤ)}
    {w : ℕ} (hw : Even w) (α : OnePoint ℚ) (P : homogeneousSubmodule (Fin 2) R w) :
    evenBoundaryEval R Γ hw (boundaryCusp Γ α P) =
      Finsupp.single (cuspOrbitMk Γ α) (evalCusp R w α P) := by
  rw [boundaryCusp_apply, evenBoundaryEval, Coinvariants.lift_mk, TensorProduct.lift.tmul,
    evalDivisorCuspPre_single, one_mul]

/-- Summing `evenBoundaryEval` after `boundaryMap` recovers the total `boundaryEval` functional. -/
theorem evenBoundaryEval_comp_boundaryMap {R : Type*} [CommRing R] {Γ : Subgroup SL(2, ℤ)}
    {w : ℕ} (hw : Even w) (x : ModularSymbols R Γ w) :
    Finsupp.linearCombination R (fun (_ : CuspOrbitSpace Γ) ↦ (1 : R))
        (evenBoundaryEval R Γ hw (boundaryMap R Γ w x)) =
      boundaryEval Γ hw x := by
  have hx : x ∈ Submodule.span R (Set.range fun p : OnePoint ℚ × OnePoint ℚ ×
      homogeneousSubmodule (Fin 2) R w ↦ symbol Γ p.1 p.2.1 p.2.2) := by
    rw [span_symbol_eq_top]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨α, β, P⟩, rfl⟩
    rw [boundaryMap_symbol, map_sub, evenBoundaryEval_boundaryCusp, evenBoundaryEval_boundaryCusp,
      map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      boundaryEval_symbol]
    simp
  · simp
  · intro u v _ _ hu hv; rw [map_add, map_add, map_add, map_add, hu, hv]
  · intro r u _ hu; rw [_root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul, hu]

private theorem sub_evalCusp_infty_mem_span_lt {K : Type*} [Field K] {w : ℕ}
    (Q : homogeneousSubmodule (Fin 2) K w) :
    Q - evalCusp K w ∞ Q • ⟨X 0 ^ w, isHomogeneous_X_pow 0 w⟩ ∈
      Submodule.span K { x | ∃ j : Fin (w + 1), (j : ℕ) < w ∧
        x = binaryFormMonomialBasis K w j } := by
  have hQ : Q = ∑ j : Fin (w + 1),
      ((binaryFormMonomialBasis K w).repr Q j) • binaryFormMonomialBasis K w j :=
    ((binaryFormMonomialBasis K w).sum_repr Q).symm
  have hev : ∀ j : Fin (w + 1), evalCusp K w ∞ (binaryFormMonomialBasis K w j) =
      if (j : ℕ) = w then 1 else 0 := by
    intro j
    rw [evalCusp_infty, coe_binaryFormMonomialBasis, map_mul, map_pow, map_pow, eval_X, eval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow,
      one_mul]
    split_ifs with h
    · simp [h]
    · exact zero_pow (by omega)
  have hval : evalCusp K w ∞ Q = (binaryFormMonomialBasis K w).repr Q (Fin.last w) := by
    conv_lhs => rw [hQ]
    rw [map_sum, Fin.sum_univ_castSucc]
    have h0 : ∑ i : Fin w, evalCusp K w ∞ (((binaryFormMonomialBasis K w).repr Q i.castSucc) •
        binaryFormMonomialBasis K w i.castSucc) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [_root_.map_smul, hev, ite_eq_right_iff.mpr (by intro h; simp at h; omega), smul_zero]
    rw [h0, zero_add, _root_.map_smul, hev]
    simp
  have hBw : binaryFormMonomialBasis K w (Fin.last w) = ⟨X 0 ^ w, isHomogeneous_X_pow 0 w⟩ := by
    apply Subtype.ext
    rw [coe_binaryFormMonomialBasis, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
  have hsub : Q - evalCusp K w ∞ Q • ⟨X 0 ^ w, isHomogeneous_X_pow 0 w⟩ =
      ∑ i : Fin w, ((binaryFormMonomialBasis K w).repr Q i.castSucc) •
        binaryFormMonomialBasis K w i.castSucc := by
    conv_lhs => rw [hval, ← hBw]
    conv_lhs => arg 1; rw [hQ, Fin.sum_univ_castSucc]
    rw [add_sub_cancel_right]
  rw [hsub]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨i.castSucc, i.isLt, rfl⟩

private theorem boundaryCusp_X_pow_eq_of_cuspOrbit_eq {K : Type*} [Field K] [CharZero K]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {w : ℕ} (hw : Even w) {g₁ g₂ : SL(2, ℤ)}
    (h : Γ.cuspOrbitOfSL2Z g₁ = Γ.cuspOrbitOfSL2Z g₂) :
    boundaryCusp Γ (mapGL ℚ g₁ • ∞) (binaryFormSLRep K w g₁ ⟨X 0 ^ w, isHomogeneous_X_pow 0 w⟩) =
      boundaryCusp Γ (mapGL ℚ g₂ • ∞)
        (binaryFormSLRep K w g₂ ⟨X 0 ^ w, isHomogeneous_X_pow 0 w⟩) := by
  obtain ⟨γ, hγ, h10⟩ := (Subgroup.cuspOrbitOfSL2Z_eq_iff (H := Γ) g₁ g₂).mp h
  let u : SL(2, ℤ) := g₁⁻¹ * γ * g₂
  have hu10 : u⁻¹ 1 0 = 0 := by
    have hadj : ((u⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = -u 1 0 := by
      simp
    rw [hadj, h10, neg_zero]
  have hu00 : u⁻¹ 0 0 = 1 ∨ u⁻¹ 0 0 = -1 := by
    have hdet := u⁻¹.det_coe
    rw [Matrix.det_fin_two, hu10, mul_zero, sub_zero] at hdet
    exact Int.eq_one_or_neg_one_of_mul_eq_one hdet
  have hsmul : mapGL ℚ γ⁻¹ • (mapGL ℚ g₁ • (∞ : OnePoint ℚ)) = mapGL ℚ g₂ • ∞ := by
    have hrel : γ⁻¹ * g₁ = g₂ * u⁻¹ := by
      simp [u, mul_assoc]
    rw [smul_smul, ← map_mul, hrel, map_mul, ← smul_smul,
      (mapGL_smul_infty_eq_infty_iff u⁻¹).mpr hu10]
  have hact : binaryFormRep K w (op ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
        (binaryFormSLRep K w g₂ ⟨X 0 ^ w, isHomogeneous_X_pow 0 w⟩) =
      binaryFormSLRep K w g₁ (binaryFormRep K w (op ((u⁻¹ : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ)) ⟨X 0 ^ w, isHomogeneous_X_pow 0 w⟩) := by
    rw [binaryFormSLRep_apply, binaryFormSLRep_apply, ← binaryFormRep_op_mul_apply,
      ← binaryFormRep_op_mul_apply]
    have hrel : ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        ((u⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          ((g₁⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul]
      congr 1
      dsimp only [u]
      rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_assoc, mul_inv_cancel,
        mul_one]
    rw [hrel]
  rw [← hsmul, boundaryCusp_mapGL_smul Γ (Γ.inv_mem hγ), hact]
  set Q := binaryFormRep K w (op ((u⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
    ⟨X 0 ^ w, isHomogeneous_X_pow 0 w⟩
  have heval : evalCusp K w ∞ Q = 1 := by
    rw [evalCusp_infty]
    change eval ![1, 0] (binaryFormRep K w (op ((u⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
      ⟨X 0 ^ w, isHomogeneous_X_pow 0 w⟩ : MvPolynomial (Fin 2) K) = 1
    rw [coe_binaryFormRep_apply, eval_linearSubst]
    have hcol : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
        (M.map (Int.cast : ℤ → K) *ᵥ ![1, 0]) 0 = (M 0 0 : K) := by
      intro M
      simp [Matrix.mulVec, dotProduct]
    change eval _ (X 0 ^ w) = 1
    rw [map_pow, eval_X, hcol ((u⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)]
    rcases hu00 with h1 | h1
    · rw [h1]; simp
    · rw [h1]; simp [hw.neg_one_pow]
  have hmem := sub_evalCusp_infty_mem_span_lt Q
  rw [heval, one_smul] at hmem
  let L : homogeneousSubmodule (Fin 2) K w →ₗ[K] BoundarySymbols K Γ w :=
    boundaryCusp Γ (mapGL ℚ g₁ • ∞) ∘ₗ (binaryFormSLRep K w g₁ : _ →ₗ[K] _)
  have hzero : L (Q - ⟨X 0 ^ w, isHomogeneous_X_pow 0 w⟩) = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨j, hj, rfl⟩
      exact boundaryCusp_monomial_eq_zero_of_lt Γ g₁ hj
    · exact map_zero L
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro c x _ hx; rw [_root_.map_smul, hx, smul_zero]
  exact (sub_eq_zero.mp (by simpa [L, map_sub] using hzero)).symm

/-- For even `w`, over a characteristic-zero field `K` and finite-index `Γ ≤ SL(2, ℤ)`,
`evenBoundaryEval` is a linear isomorphism `BoundarySymbols K Γ w ≃ₗ[K] (CuspOrbitSpace Γ →₀ K)`.
-/
noncomputable def boundarySymbolsEvenEquiv {K : Type*} [Field K] [CharZero K]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {w : ℕ} (hw : Even w) :
    BoundarySymbols K Γ w ≃ₗ[K] (CuspOrbitSpace Γ →₀ K) :=
  LinearEquiv.ofLinearMap
    (evenBoundaryEval K Γ hw)
    (Finsupp.linearCombination K fun c : CuspOrbitSpace Γ ↦
      let g := ratToSL2Z c.out
      boundaryCusp Γ (mapGL ℚ g • ∞) (binaryFormSLRep K w g ⟨X 0 ^ w, isHomogeneous_X_pow 0 w⟩))
    (by
      refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
        Finsupp.linearCombination_single, one_smul, evenBoundaryEval_boundaryCusp]
      have hq : cuspOrbitMk Γ c.out = c := Quotient.out_eq' c
      rw [evalCusp_mapGL_smul hw, mapGL_ratToSL2Z_smul_infty, hq, evalCusp_infty]
      have hx0 : eval (![1, 0] : Fin 2 → K) (X 0 ^ w) = 1 := by simp
      change Finsupp.single c (eval (![1, 0] : Fin 2 → K) (X 0 ^ w)) = Finsupp.single c 1
      rw [hx0])
    (by
      have hspan : Submodule.span K (Set.range fun x : OnePoint ℚ ×
          homogeneousSubmodule (Fin 2) K w ↦ boundaryCusp Γ x.1 x.2) = ⊤ :=
        span_boundaryCusp_eq_top Γ
      refine LinearMap.ext fun y ↦ ?_
      have hy : y ∈ Submodule.span K (Set.range fun x : OnePoint ℚ ×
          homogeneousSubmodule (Fin 2) K w ↦ boundaryCusp Γ x.1 x.2) := by
        rw [hspan]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨⟨α, P⟩, rfl⟩
        dsimp only
        obtain ⟨g, rfl⟩ := OnePoint.exists_mem_SL2 ℤ α
        let Q := binaryFormRep K w (op (g : Matrix (Fin 2) (Fin 2) ℤ)) P
        have hP : P = binaryFormSLRep K w g Q := (binaryFormSLRep_binaryFormRep g P).symm
        let L : homogeneousSubmodule (Fin 2) K w →ₗ[K] BoundarySymbols K Γ w :=
          boundaryCusp Γ (mapGL ℚ g • ∞) ∘ₗ (binaryFormSLRep K w g : _ →ₗ[K] _)
        have hkill : L (Q - evalCusp K w ∞ Q • ⟨X 0 ^ w, isHomogeneous_X_pow 0 w⟩) = 0 := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ (sub_evalCusp_infty_mem_span_lt Q)
          · rintro _ ⟨j, hj, rfl⟩
            exact boundaryCusp_monomial_eq_zero_of_lt Γ g hj
          · exact map_zero L
          · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
          · intro r u _ hu; rw [_root_.map_smul, hu, smul_zero]
        have hbc : boundaryCusp Γ (mapGL ℚ g • ∞) P =
            evalCusp K w ∞ Q • boundaryCusp Γ (mapGL ℚ g • ∞)
              (binaryFormSLRep K w g ⟨X 0 ^ w, isHomogeneous_X_pow 0 w⟩) := by
          rw [hP]
          have h0 : L (Q - evalCusp K w ∞ Q • ⟨X 0 ^ w, isHomogeneous_X_pow 0 w⟩) = 0 := hkill
          rw [map_sub, _root_.map_smul, sub_eq_zero] at h0
          exact h0
        simp only [LinearMap.comp_apply, LinearMap.id_apply, evenBoundaryEval_boundaryCusp,
          Finsupp.linearCombination_single]
        rw [hbc, hP, evalCusp_mapGL_smul hw]
        congr 1
        refine boundaryCusp_X_pow_eq_of_cuspOrbit_eq Γ hw ?_
        rw [← cuspOrbitSpaceEquiv_cuspOrbitMk_mapGL_smul_infty Γ,
          ← cuspOrbitSpaceEquiv_cuspOrbitMk_mapGL_smul_infty Γ g,
          mapGL_ratToSL2Z_smul_infty]
        rw [show cuspOrbitMk Γ (cuspOrbitMk Γ (mapGL ℚ g • ∞)).out =
            cuspOrbitMk Γ (mapGL ℚ g • ∞) from Quotient.out_eq' _]
      · simp
      · intro u v _ _ hu hv
        rw [LinearMap.comp_apply, LinearMap.id_apply] at hu hv ⊢
        rw [map_add, map_add, hu, hv]
      · intro r u _ hu
        rw [LinearMap.comp_apply, LinearMap.id_apply] at hu ⊢
        rw [_root_.map_smul, _root_.map_smul, hu])

/-- Evaluation of `boundarySymbolsEvenEquiv` on a cusp generator `[α] ⊗ P`. -/
@[simp]
theorem boundarySymbolsEvenEquiv_boundaryCusp {K : Type*} [Field K] [CharZero K]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {w : ℕ} (hw : Even w) (α : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) K w) :
    boundarySymbolsEvenEquiv Γ hw (boundaryCusp Γ α P) =
      Finsupp.single (cuspOrbitMk Γ α) (evalCusp K w α P) := by
  exact evenBoundaryEval_boundaryCusp hw α P

/-- Dimension of even-weight boundary symbols equals the number of cusp orbits. -/
theorem finrank_boundarySymbols_even {K : Type*} [Field K] [CharZero K]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {w : ℕ} (hw : Even w) :
    Module.finrank K (BoundarySymbols K Γ w) =
      Nat.card ((Γ.map sl2zToPSL2R).CuspOrbit) := by
  let _ : Fintype (CuspOrbitSpace Γ) := Fintype.ofFinite _
  rw [(boundarySymbolsEvenEquiv Γ hw).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, natCard_cuspOrbitSpace]

end EvenWeight

end HigherWeight

section ParityVanishing

private theorem binaryFormRep_op_neg_one {R : Type*} [CommRing R] {w : ℕ}
    (P : homogeneousSubmodule (Fin 2) R w) :
    binaryFormRep R w (op ((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) P =
      (-1 : R) ^ w • P := by
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, binaryFormRep_op_neg]
  have h1 : binaryFormRep R w (op (1 : Matrix (Fin 2) (Fin 2) ℤ)) P = P := by
    apply Subtype.ext
    rw [coe_binaryFormRep_apply, Matrix.map_one (Int.cast : ℤ → R) Int.cast_zero Int.cast_one,
      linearSubst_one, AlgHom.id_apply]
  rw [LinearMap.smul_apply, h1]

/-- Vanishing of odd-weight boundary symbols when `-1 ∈ Γ` and `2` is invertible. -/
theorem subsingleton_boundarySymbols_of_neg_one_mem_of_odd {R : Type*} [CommRing R]
    [Invertible (2 : R)] {Γ : Subgroup SL(2, ℤ)} (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
    {w : ℕ} (hw : Odd w) : Subsingleton (BoundarySymbols R Γ w) := by
  rw [subsingleton_iff_forall_eq 0]
  have hspan := span_boundaryCusp_eq_top (R := R) (Γ := Γ) (w := w)
  intro y
  have hy : y ∈ Submodule.span R (Set.range fun x : OnePoint ℚ ×
      homogeneousSubmodule (Fin 2) R w ↦ boundaryCusp Γ x.1 x.2) := by
    rw [hspan]; trivial
  refine Submodule.span_induction ?_ rfl ?_ ?_ hy
  · rintro _ ⟨⟨α, P⟩, rfl⟩
    dsimp only
    have hsm : mapGL ℚ (-1 : SL(2, ℤ)) • α = α := by simp
    have hact := boundaryCusp_mapGL_smul Γ hneg α P
    rw [hsm, binaryFormRep_op_neg_one, hw.neg_one_pow, _root_.neg_smul, one_smul, map_neg] at hact
    have h2 : (2 : R) • boundaryCusp Γ α P = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hact
    rw [← invOf_smul_smul (2 : R) (boundaryCusp Γ α P), h2, smul_zero]
  · intro u v _ _ hu hv; rw [hu, hv, add_zero]
  · intro r u _ hu; rw [hu, smul_zero]

/-- Vanishing of odd-weight modular symbols when `-1 ∈ Γ` and `2` is invertible. -/
theorem subsingleton_modularSymbols_of_neg_one_mem_of_odd {R : Type*} [CommRing R]
    [Invertible (2 : R)] {Γ : Subgroup SL(2, ℤ)} (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
    {w : ℕ} (hw : Odd w) : Subsingleton (ModularSymbols R Γ w) := by
  rw [subsingleton_iff_forall_eq 0]
  have hspan := span_symbol_eq_top (R := R) (Γ := Γ) (w := w)
  intro y
  have hy : y ∈ Submodule.span R (Set.range fun x : OnePoint ℚ × OnePoint ℚ ×
      homogeneousSubmodule (Fin 2) R w ↦ symbol Γ x.1 x.2.1 x.2.2) := by
    rw [hspan]; trivial
  refine Submodule.span_induction ?_ rfl ?_ ?_ hy
  · rintro _ ⟨⟨α, β, P⟩, rfl⟩
    dsimp only
    have hsm1 : mapGL ℚ (-1 : SL(2, ℤ)) • α = α := by simp
    have hsm2 : mapGL ℚ (-1 : SL(2, ℤ)) • β = β := by simp
    have hact := symbol_mapGL_smul (R := R) (Γ := Γ) hneg α β P
    rw [hsm1, hsm2, binaryFormRep_op_neg_one, hw.neg_one_pow, _root_.neg_smul, one_smul,
      map_neg] at hact
    have h2 : (2 : R) • symbol Γ α β P = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hact
    rw [← invOf_smul_smul (2 : R) (symbol Γ α β P), h2, smul_zero]
  · intro u v _ _ hu hv; rw [hu, hv, add_zero]
  · intro r u _ hu; rw [hu, smul_zero]

end ParityVanishing

section Witnesses

/-- At level `N = 1`, all weight-`2` modular symbols are cuspidal. -/
theorem witness_cuspidal_gamma0_one_eq_top :
    CuspidalModularSymbols ℚ (Gamma0 1) 0 = ⊤ := by
  refine cuspidal_eq_modularSymbols_of_card_cuspOrbit_eq_one ?_
  rw [card_cuspOrbit_Gamma0]
  decide

/-- Witness: `dim_ℚ 𝔹₂(Γ₀(11); ℚ) = 2`. -/
theorem witness_finrank_boundarySymbols_gamma0_eleven :
    Module.finrank ℚ (BoundarySymbols ℚ (Gamma0 11) 0) = 2 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [finrank_boundarySymbols_zero, card_cuspOrbit_Gamma0_of_prime]

/-- Witness: the image of the weight-`2` boundary map at level `11` has dimension `1`. -/
theorem witness_finrank_range_boundaryMap_gamma0_eleven :
    Module.finrank ℚ (LinearMap.range (boundaryMap ℚ (Gamma0 11) 0)) = 1 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [finrank_range_boundaryMap_zero, card_cuspOrbit_Gamma0_of_prime]

/-- Nontriviality witness: `∂({0, ∞} ⊗ 1) ≠ 0` in `𝔹₂(Γ₀(11); ℚ)`. -/
theorem witness_boundaryMap_gamma0_eleven_nontrivial :
    boundaryMap ℚ (Gamma0 11) 0
      (symbol (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) ∞
        ((homogeneousSubmoduleZeroEquiv ℚ).symm 1)) ≠ 0 := by
  classical
  intro h0
  have hval := congrArg (fun z ↦ boundarySymbolsZeroEquiv ℚ (Gamma0 11) z
    (cuspOrbitMk (Gamma0 11) ∞)) h0
  rw [boundaryMap_symbol, map_sub, boundarySymbolsZeroEquiv_boundaryCusp,
    boundarySymbolsZeroEquiv_boundaryCusp, LinearEquiv.apply_symm_apply, map_zero,
    Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply,
    Finsupp.single_apply] at hval
  have hne : cuspOrbitMk (Gamma0 11) ((0 : ℚ) : OnePoint ℚ) ≠ cuspOrbitMk (Gamma0 11) ∞ := by
    intro heq
    have h0' : ((0 : ℚ) : OnePoint ℚ) = mapGL ℚ S • ∞ := (mapGL_S_smul_infty (K := ℚ)).symm
    have hinf' : (∞ : OnePoint ℚ) = mapGL ℚ (1 : SL(2, ℤ)) • ∞ := by simp
    have hspec : cuspOrbitSpaceEquiv (Gamma0 11) (cuspOrbitMk (Gamma0 11) (mapGL ℚ S • ∞)) =
        cuspOrbitSpaceEquiv (Gamma0 11)
          (cuspOrbitMk (Gamma0 11) (mapGL ℚ (1 : SL(2, ℤ)) • ∞)) := by
      rw [← h0', ← hinf']
      exact congrArg (cuspOrbitSpaceEquiv (Gamma0 11)) heq
    rw [cuspOrbitSpaceEquiv_cuspOrbitMk_mapGL_smul_infty,
      cuspOrbitSpaceEquiv_cuspOrbitMk_mapGL_smul_infty, cuspOrbitOfSL2Z_Gamma0_eq_iff] at hspec
    obtain ⟨j, hdvd⟩ := hspec
    change (11 : ℤ) ∣ (S : SL(2, ℤ)) 1 0 * (1 : SL(2, ℤ)) 1 1 -
        (1 : SL(2, ℤ)) 1 0 * (S : SL(2, ℤ)) 1 1 +
        j * (S : SL(2, ℤ)) 1 0 * (1 : SL(2, ℤ)) 1 0 at hdvd
    simp only [ModularGroup.coe_S, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, sub_zero,
      add_zero] at hdvd
    omega
  simp [hne] at hval

/-- Witness: `dim_ℚ 𝔹₄(Γ₀(11); ℚ) = 2` (weight `k = 4`, `w = 2`). -/
theorem witness_finrank_boundarySymbols_gamma0_eleven_weight_two :
    Module.finrank ℚ (BoundarySymbols ℚ (Gamma0 11) 2) = 2 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [finrank_boundarySymbols_even (Gamma0 11) (by decide : Even 2),
    card_cuspOrbit_Gamma0_of_prime]

/-- Surjectivity witness for `∂ : 𝕄₄(Γ₀(11); ℚ) → 𝔹₄(Γ₀(11); ℚ)`. -/
theorem witness_boundaryMap_gamma0_eleven_weight_two_surjective :
    Function.Surjective (boundaryMap ℚ (Gamma0 11) 2) :=
  boundaryMap_surjective_of_pos (Gamma0 11) (by decide)

end Witnesses

section FreeAndWitnesses

/-- Freeness of weight-zero boundary symbols over any commutative ring `R`. -/
scoped instance instModuleFreeBoundarySymbolsZero (R : Type*) [CommRing R]
    (Γ : Subgroup SL(2, ℤ)) : Module.Free R (BoundarySymbols R Γ 0) :=
  Module.Free.of_equiv (boundarySymbolsZeroEquiv R Γ).symm

/-- Freeness of positive even-weight boundary symbols over a characteristic-zero field. -/
theorem free_boundarySymbols_even (K : Type*) [Field K] [CharZero K]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {w : ℕ} (hw : Even w) :
    Module.Free K (BoundarySymbols K Γ w) :=
  Module.Free.of_equiv (boundarySymbolsEvenEquiv Γ hw).symm

/-- Dimension relation `dim 𝕊_k(Γ; K) + |cusps(Γ)| = dim 𝕄_k(Γ; K)` for even weights `k ≥ 4`. -/
theorem finrank_cuspidal_add_cusps_of_pos_even (K : Type*) [Field K] [CharZero K]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {w : ℕ} (hw_pos : 0 < w) (hw_even : Even w) :
    Module.finrank K (CuspidalModularSymbols K Γ w) +
        Nat.card ((Γ.map sl2zToPSL2R).CuspOrbit) =
      Module.finrank K (ModularSymbols K Γ w) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (boundaryMap K Γ w)
  rw [range_boundaryMap_eq_top_of_pos Γ hw_pos, finrank_top,
    finrank_boundarySymbols_even Γ hw_even] at hrk
  linarith

/-- Integral rank witness: `rank_ℤ 𝕊₂(SL(2, ℤ); ℤ) = 0`. -/
theorem witness_finrank_cuspidal_gamma0_one_int_eq_zero :
    Module.finrank ℤ (CuspidalModularSymbols ℤ (Gamma0 1) 0) = 0 := by
  have : Subsingleton (ModularSymbols ℤ (Gamma0 1) 0) :=
    modularSymbols_gamma0_one_subsingleton ℤ
  exact Module.finrank_zero_of_subsingleton

/-- Boundary cancellation witness for the continued-fraction chain `{0, 5 / 7}` in weight `4`. -/
theorem witness_boundary_cancellation_five_sevenths (Γ : Subgroup SL(2, ℤ)) :
    let P : homogeneousSubmodule (Fin 2) ℤ 2 :=
      ⟨MvPolynomial.X 0 ^ 2, MvPolynomial.isHomogeneous_X_pow (R := ℤ) 0 2⟩
    boundaryMap ℤ Γ 2
        (((unimodularChainFromZero (5 / 7 : ℚ)).map fun g ↦ maninSymbol Γ g P).sum) =
      boundaryCusp Γ ((0 : ℚ) : OnePoint ℚ) P -
        boundaryCusp Γ ((5 / 7 : ℚ) : OnePoint ℚ) P := by
  intro P
  rw [sum_maninSymbol_unimodularChainFromZero, boundaryMap_symbol]

/-- Boundary cancellation witness for the continued-fraction chain `{0, 3 / 11}` in weight `4`. -/
theorem witness_boundary_cancellation_three_elevenths (Γ : Subgroup SL(2, ℤ)) :
    let P : homogeneousSubmodule (Fin 2) ℤ 2 :=
      ⟨MvPolynomial.X 0 ^ 2, MvPolynomial.isHomogeneous_X_pow (R := ℤ) 0 2⟩
    boundaryMap ℤ Γ 2
        (((unimodularChainFromZero (3 / 11 : ℚ)).map fun g ↦ maninSymbol Γ g P).sum) =
      boundaryCusp Γ ((0 : ℚ) : OnePoint ℚ) P -
        boundaryCusp Γ ((3 / 11 : ℚ) : OnePoint ℚ) P := by
  intro P
  rw [sum_maninSymbol_unimodularChainFromZero, boundaryMap_symbol]

end FreeAndWitnesses

end ModularForm.ModularSymbols
