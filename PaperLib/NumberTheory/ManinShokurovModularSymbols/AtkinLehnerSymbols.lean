/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ManinShokurovModularSymbols.MerelHeckeOperators
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.DoubleCoset
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Gamma1
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hecke.Commutation
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.AtkinLehner
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Composite
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.AtkinLehner
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv

/-!
# Base-Change, Boundary Hecke Algebras, and Atkin–Lehner Operators on Modular Symbols

This module extends the modular symbol and boundary symbol formalism with:
1. Coefficient base-change (`modularSymbolsCoe`, `boundarySymbolsCoe`), `boundaryMap` equivariance,
   weight-zero injectivity over `ℚ`, and denominator clearing over `ℚ`.
2. Diamond operators `diamondBoundary` on `BoundarySymbols R (Gamma1 N) w`, `boundaryMap`
   equivariance, cuspidal invariance, and commutation with `starInvolution`.
3. Composition, commutativity, and coprime multiplicativity of `heckeBoundary` and `heckeTBoundary`,
   plus level-`Γ₀(N)` operators `heckeTBoundaryGamma0` and `heckeTSymbolGamma0`.
4. Atkin–Lehner operators `atkinLehnerSymbolGamma0`, `atkinLehnerBoundaryGamma0`,
   `atkinLehnerSymbolGamma1`, and `atkinLehnerBoundaryGamma1` induced by
   `TauCeti.IsAtkinLehnerMatrix N Q M`, including `W_Q^2 = Q^w` on `Γ₀(N)`, commutation with `T_n`
   (`Nat.Coprime n Q`), `starInvolution`, and coprime `Q, Q'`, and `W_Q ∘ ⟨d⟩ = ⟨ι_Q d⟩ ∘ W_Q`.
5. Non-vacuity witnesses (`T₂ T₃ = T₆` and star eigenspace splitting over `ℤ[1/2]`).

All proofs use standard Lean axioms.
-/

public section

open DoubleCoset HeckeRing.GL2 HeckeRing.GLn Matrix MulOpposite MvPolynomial OnePoint
open Representation TensorProduct Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open TauCeti TauCeti.ModularSymbols
open scoped MatrixGroups MonoidAlgebra Pointwise

namespace ModularForm.ModularSymbols

private lemma symbol_span_eq {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    {Γ : Subgroup SL(2, ℤ)} {w : ℕ} (f g : ModularSymbols R Γ w →ₗ[R] M)
    (h : ∀ α β P, f (symbol Γ α β P) = g (symbol Γ α β P)) : f = g := LinearMap.ext fun x ↦ by
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
    (fun _ _ _ h₁ ↦ by simp [h₁]) (show x ∈ Submodule.span R (Set.range fun p : OnePoint ℚ ×
      OnePoint ℚ × homogeneousSubmodule (Fin 2) R w ↦ symbol Γ p.1 p.2.1 p.2.2) from
        (span_symbol_eq_top (R := R) (Γ := Γ) (w := w)) ▸ Submodule.mem_top)
  rintro _ ⟨⟨α, β, P⟩, rfl⟩; exact h α β P

section BaseChange
private noncomputable def divisorBaseChange (R : Type*) [CommRing R] :
    ℤ[OnePoint ℚ] →ₗ[ℤ] R[OnePoint ℚ] :=
  let toF := (MonoidAlgebra.coeffAddEquiv : ℤ[OnePoint ℚ] ≃+ (OnePoint ℚ →₀ ℤ)).toAddMonoidHom
  let ofF :=
    (MonoidAlgebra.coeffAddEquiv : R[OnePoint ℚ] ≃+ (OnePoint ℚ →₀ R)).symm.toAddMonoidHom
  (ofF.comp ((Finsupp.mapRange.addMonoidHom (algebraMap ℤ R).toAddMonoidHom).comp toF))
    |>.toIntLinearMap

private lemma divisorBaseChange_single (R : Type*) [CommRing R] (α : OnePoint ℚ) (n : ℤ) :
    divisorBaseChange R (MonoidAlgebra.single α n) = MonoidAlgebra.single α (n : R) := by
  dsimp only [divisorBaseChange]
  rw [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  apply MonoidAlgebra.ext; ext β; simp [MonoidAlgebra.coeffAddEquiv]

private lemma degree_divisorBaseChange (R : Type*) [CommRing R] (D : ℤ[OnePoint ℚ]) :
    degree R (divisorBaseChange R D) = (algebraMap ℤ R) (degree ℤ D) := by
  induction D using MonoidAlgebra.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | single _ _ => rw [divisorBaseChange_single, degree_single, degree_single]; rfl

private noncomputable def degreeZeroBaseChange (R : Type*) [CommRing R] :
    degreeZero ℤ →ₗ[ℤ] degreeZero R where
  toFun D := ⟨divisorBaseChange R D.1, by rw [mem_degreeZero_iff, degree_divisorBaseChange,
    (mem_degreeZero_iff (R := ℤ)).mp D.2, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add (divisorBaseChange R) _ _)
  map_smul' n _ := Subtype.ext (_root_.map_smul (divisorBaseChange R) n _)

private lemma divisorBaseChange_divisorRep (R : Type*) [CommRing R] (g : SL(2, ℤ))
    (D : ℤ[OnePoint ℚ]) :
    divisorBaseChange R (divisorRep ℤ g D) = divisorRep R g (divisorBaseChange R D) := by
  induction D using MonoidAlgebra.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | single _ _ => simp only [divisorRep_single, divisorBaseChange_single]

private lemma degreeZeroBaseChange_equivariant (R : Type*) [CommRing R] (g : SL(2, ℤ))
    (D : degreeZero ℤ) :
    degreeZeroBaseChange R (degreeZeroRep ℤ g D) =
      degreeZeroRep R g (degreeZeroBaseChange R D) := Subtype.ext <| by
  change divisorBaseChange R (degreeZeroRep ℤ g D : ℤ[OnePoint ℚ]) =
    (degreeZeroRep R g (degreeZeroBaseChange R D) : R[OnePoint ℚ])
  rw [coe_degreeZeroRep_apply, coe_degreeZeroRep_apply]; exact divisorBaseChange_divisorRep R g D.1

private noncomputable def binaryFormBaseChange (R : Type*) [CommRing R] (w : ℕ) :
    homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] homogeneousSubmodule (Fin 2) R w :=
  (@mapHomogeneousSubmodule (Fin 2) ℤ R _ _ (algebraMap ℤ R) w).toAddMonoidHom.toIntLinearMap

private lemma binaryFormBaseChange_equivariant (R : Type*) [CommRing R] (w : ℕ) (γ : SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) ℤ w) :
    binaryFormBaseChange R w (binaryFormSLRep ℤ w γ P) =
      binaryFormSLRep R w γ (binaryFormBaseChange R w P) := by
  change mapHomogeneousSubmodule (algebraMap ℤ R) w (binaryFormSLRep ℤ w γ P) =
    binaryFormSLRep R w γ (mapHomogeneousSubmodule (algebraMap ℤ R) w P)
  rw [binaryFormSLRep_apply, binaryFormSLRep_apply, mapHomogeneousSubmodule_binaryFormRep]

private noncomputable def intTensorBaseChange {R M₁ M₂ : Type*} {w : ℕ} [CommRing R]
    [AddCommGroup M₁] [AddCommGroup M₂] [Module R M₂] (f : M₁ →ₗ[ℤ] M₂)
    (g : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] homogeneousSubmodule (Fin 2) R w) :
    M₁ ⊗[ℤ] homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] M₂ ⊗[R] homogeneousSubmodule (Fin 2) R w :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun D P ↦ f D ⊗ₜ[R] g P)
    (fun _ _ _ ↦ by simp [map_add, TensorProduct.add_tmul])
    (fun n D _ ↦ by rw [_root_.map_zsmul]; exact (TensorProduct.smul_tmul' n (f D) _).symm)
    (fun _ _ _ ↦ by simp [map_add, TensorProduct.tmul_add])
    (by intro n D P; rw [_root_.map_zsmul]; exact (TensorProduct.smul_tmul n (f D) (g P)).symm))

/-- Base-change homomorphism `ModularSymbols ℤ Γ w →ₗ[ℤ] ModularSymbols R Γ w`. -/
noncomputable def modularSymbolsCoe (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) (w : ℕ) :
    ModularSymbols ℤ Γ w →ₗ[ℤ] ModularSymbols R Γ w :=
  let liftF := intTensorBaseChange (degreeZeroBaseChange R) (binaryFormBaseChange R w)
  (Coinvariants.lift ((symbolRep ℤ w).comp Γ.subtype)
    ((Coinvariants.mk ((symbolRep R w).comp Γ.subtype)).restrictScalars ℤ ∘ₗ liftF) fun γ ↦ by
      refine TensorProduct.ext' fun D P ↦ ?_
      have heq := Coinvariants.mk_self_apply ((symbolRep R w).comp Γ.subtype) γ
        (degreeZeroBaseChange R D ⊗ₜ[R] binaryFormBaseChange R w P)
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, MonoidHom.comp_apply,
        Subgroup.coe_subtype, symbolRep_tmul, liftF, intTensorBaseChange, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply] at heq ⊢
      rw [degreeZeroBaseChange_equivariant, binaryFormBaseChange_equivariant]; exact heq)
    |>.toAddMonoidHom.toIntLinearMap

theorem modularSymbolsCoe_symbol (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) (w : ℕ)
    (α β : OnePoint ℚ) (P : homogeneousSubmodule (Fin 2) ℤ w) :
    modularSymbolsCoe R Γ w (symbol Γ α β P) =
      symbol Γ α β (mapHomogeneousSubmodule (algebraMap ℤ R) w P) := by
  rw [symbol_apply, symbol_apply, modularSymbolsCoe, AddMonoidHom.coe_toIntLinearMap,
    LinearMap.toAddMonoidHom_coe, Coinvariants.lift_mk]
  dsimp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, intTensorBaseChange]
  rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]; congr 1; congr 1; apply Subtype.ext
  change divisorBaseChange R (MonoidAlgebra.single α (1 : ℤ) - MonoidAlgebra.single β 1) =
    MonoidAlgebra.single α (1 : R) - MonoidAlgebra.single β 1
  simp [map_sub, divisorBaseChange_single]

theorem modularSymbolsCoe_maninSymbol (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) (w : ℕ)
    (g : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) ℤ w) :
    modularSymbolsCoe R Γ w (maninSymbol Γ g P) =
      maninSymbol Γ g (mapHomogeneousSubmodule (algebraMap ℤ R) w P) := by
  rw [maninSymbol_apply, maninSymbol_apply, modularSymbolsCoe_symbol]

/-- Base-change homomorphism `BoundarySymbols ℤ Γ w →ₗ[ℤ] BoundarySymbols R Γ w`. -/
noncomputable def boundarySymbolsCoe (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) (w : ℕ) :
    BoundarySymbols ℤ Γ w →ₗ[ℤ] BoundarySymbols R Γ w :=
  let liftF := intTensorBaseChange (divisorBaseChange R) (binaryFormBaseChange R w)
  (Coinvariants.lift (((divisorRep ℤ).tprod (binaryFormSLRep ℤ w)).comp Γ.subtype)
    ((Coinvariants.mk (((divisorRep R).tprod (binaryFormSLRep R w)).comp
      Γ.subtype)).restrictScalars ℤ ∘ₗ liftF) fun γ ↦ by
      refine TensorProduct.ext' fun D P ↦ ?_
      have heq := Coinvariants.mk_self_apply (((divisorRep R).tprod (binaryFormSLRep R w)).comp
        Γ.subtype) γ (divisorBaseChange R D ⊗ₜ[R] binaryFormBaseChange R w P)
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, MonoidHom.comp_apply,
        Subgroup.coe_subtype, Representation.tprod_apply, TensorProduct.map_tmul, liftF,
        intTensorBaseChange, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at heq ⊢
      rw [divisorBaseChange_divisorRep, binaryFormBaseChange_equivariant]; exact heq)
    |>.toAddMonoidHom.toIntLinearMap

@[simp] theorem boundarySymbolsCoe_boundaryCusp (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (w : ℕ) (α : OnePoint ℚ) (P : homogeneousSubmodule (Fin 2) ℤ w) :
    boundarySymbolsCoe R Γ w (boundaryCusp Γ α P) =
      boundaryCusp Γ α (mapHomogeneousSubmodule (algebraMap ℤ R) w P) := by
  rw [boundaryCusp_apply, boundaryCusp_apply, boundarySymbolsCoe, AddMonoidHom.coe_toIntLinearMap,
    LinearMap.toAddMonoidHom_coe, Coinvariants.lift_mk]
  dsimp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, intTensorBaseChange]
  rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, divisorBaseChange_single, Int.cast_one]; rfl

theorem boundaryMap_modularSymbolsCoe (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) (w : ℕ)
    (x : ModularSymbols ℤ Γ w) :
  boundaryMap R Γ w (modularSymbolsCoe R Γ w x) =
      boundarySymbolsCoe R Γ w (boundaryMap ℤ Γ w x) := by
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])
    (fun n _ _ h₁ ↦ by simp only [map_zsmul, h₁]) (show x ∈ Submodule.span ℤ (Set.range fun
      p : OnePoint ℚ × OnePoint ℚ × homogeneousSubmodule (Fin 2) ℤ w ↦ symbol Γ p.1 p.2.1 p.2.2)
        from (span_symbol_eq_top (R := ℤ) (Γ := Γ) (w := w)) ▸ Submodule.mem_top)
  rintro _ ⟨⟨α, β, P⟩, rfl⟩
  simp only [modularSymbolsCoe_symbol, boundaryMap_symbol, map_sub, boundarySymbolsCoe_boundaryCusp]

/-- Base-change from `ℤ` to `ℚ` is injective on weight-zero boundary symbols. -/
theorem boundarySymbolsCoe_zero_injective (Γ : Subgroup SL(2, ℤ)) :
    Function.Injective (boundarySymbolsCoe ℚ Γ 0) := by
  rw [injective_iff_map_eq_zero]; intro b hb
  apply (boundarySymbolsZeroEquiv ℤ Γ).injective; rw [map_zero]
  have hbQ : boundarySymbolsZeroEquiv ℚ Γ (boundarySymbolsCoe ℚ Γ 0 b) = 0 := by rw [hb, map_zero]
  have hcomm : boundarySymbolsZeroEquiv ℚ Γ (boundarySymbolsCoe ℚ Γ 0 b) =
      Finsupp.mapRange (algebraMap ℤ ℚ) (map_zero _) (boundarySymbolsZeroEquiv ℤ Γ b) := by
    have hb_span : b ∈ Submodule.span ℤ (Set.range fun p : OnePoint ℚ ×
        homogeneousSubmodule (Fin 2) ℤ 0 ↦ boundaryCusp Γ p.1 p.2) :=
      (span_boundaryCusp_eq_top (R := ℤ) (Γ := Γ) (w := 0)) ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by simp only [map_add, hu, hv]; ext c; simp)
      (fun _ _ _ hu ↦ by
        simp only [map_zsmul, hu]; ext c; simp [Finsupp.coe_smul, Pi.smul_apply, zsmul_eq_mul])
      hb_span
    rintro _ ⟨⟨α, P⟩, rfl⟩; dsimp only
    rw [boundarySymbolsCoe_boundaryCusp, boundarySymbolsZeroEquiv_boundaryCusp,
      boundarySymbolsZeroEquiv_boundaryCusp, Finsupp.mapRange_single]
    congr 1; simp [homogeneousSubmoduleZeroEquiv_apply, coe_mapHomogeneousSubmodule_apply]
  rw [hcomm] at hbQ; ext c; simpa using congrFun (congrArg DFunLike.coe hbQ) c

/-- Every weight-zero rational modular symbol has a positive integer multiple in the image of
`modularSymbolsCoe ℚ Γ 0`. -/
theorem exists_nat_smul_eq_modularSymbolsCoe (Γ : Subgroup SL(2, ℤ))
    (y : ModularSymbols ℚ Γ 0) :
    ∃ (d : ℕ) (y₀ : ModularSymbols ℤ Γ 0), 0 < d ∧ modularSymbolsCoe ℚ Γ 0 y₀ = (d : ℚ) • y := by
  have hspan : Submodule.span ℚ (Set.range fun p : OnePoint ℚ × OnePoint ℚ ↦
      modularSymbolsCoe ℚ Γ 0 (symbol Γ p.1 p.2 ((homogeneousSubmoduleZeroEquiv ℤ).symm 1))) =
        ⊤ := by
    rw [eq_top_iff, ← span_symbol_eq_top (R := ℚ) (Γ := Γ) (w := 0), Submodule.span_le]
    rintro _ ⟨⟨α, β, P⟩, rfl⟩; dsimp only
    let r : ℚ := homogeneousSubmoduleZeroEquiv ℚ P
    have hP : P = r • (homogeneousSubmoduleZeroEquiv ℚ).symm 1 :=
      (homogeneousSubmoduleZeroEquiv ℚ).injective (by simp [r])
    rw [hP, _root_.map_smul]; refine Submodule.smul_mem _ r (Submodule.subset_span ⟨(α, β), ?_⟩)
    dsimp only; rw [modularSymbolsCoe_symbol]; congr 1
    apply (homogeneousSubmoduleZeroEquiv ℚ).injective
    simp [homogeneousSubmoduleZeroEquiv_apply, coe_mapHomogeneousSubmodule_apply,
      homogeneousSubmoduleZeroEquiv_symm_apply]
  refine Submodule.span_induction ?_ ⟨1, 0, one_pos, by simp⟩ (fun _ _ _ _ ⟨d₁, u₀, hd₁, hu⟩
      ⟨d₂, v₀, hd₂, hv⟩ ↦ ⟨d₁ * d₂, (d₂ : ℤ) • u₀ + (d₁ : ℤ) • v₀, Nat.mul_pos hd₁ hd₂, by
        rw [map_add, map_zsmul, map_zsmul, hu, hv, ← Int.cast_smul_eq_zsmul ℚ,
          ← Int.cast_smul_eq_zsmul ℚ]; push_cast; module⟩)
      (fun q _ _ ⟨d, u₀, hd, hu⟩ ↦ ⟨d * q.den, q.num • u₀, Nat.mul_pos hd q.den_pos, by
        rw [map_zsmul, hu, ← Int.cast_smul_eq_zsmul ℚ, ← Rat.mul_den_eq_num]; push_cast
        rw [smul_smul, smul_smul]; congr 1
        have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero; field_simp [hqd]⟩)
      (show y ∈ Submodule.span ℚ _ from hspan ▸ Submodule.mem_top)
  rintro _ ⟨⟨α, β⟩, rfl⟩
  exact ⟨1, symbol Γ α β ((homogeneousSubmoduleZeroEquiv ℤ).symm 1), one_pos, by simp⟩

end BaseChange

section BoundaryDiamond
private lemma starMatrix_eq : starMatrix = !![-1, 0; 0, 1] := by
  refine Matrix.map_injective (Int.cast_injective (α := ℝ)) ?_
  have hJ := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ)) map_starGL_eq_J
  ext i j; have hij := congrFun (congrFun hJ i) j
  fin_cases i <;> fin_cases j <;> simpa [coe_starGL, UpperHalfPlane.J] using hij

private lemma starGL_mul_mapGL_eq (γ : SL(2, ℤ)) :
    starGL * mapGL ℚ γ = mapGL ℚ (conjJ γ) * starGL := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_starGL, starMatrix_eq,
    Matrix.SpecialLinearGroup.coe_conjJ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma starMatrix_mul_coe_inv_eq (γ : SL(2, ℤ)) :
    ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * starMatrix =
      starMatrix * (((conjJ γ)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [← conjJ_inv γ]; ext i j; fin_cases i <;> fin_cases j <;> simp [starMatrix_eq,
    Matrix.SpecialLinearGroup.coe_conjJ, Matrix.adjugate_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]

private lemma conjJ_mem_Gamma0 {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    conjJ γ ∈ Gamma0 N := by
  rw [mem_Gamma0_iff_dvd] at hγ ⊢
  simpa [Matrix.SpecialLinearGroup.coe_conjJ] using dvd_neg.mpr hγ

private lemma heckeBoundary_mk_eq_sum_of_rightCosets {R : Type*} [CommRing R] {w : ℕ}
    (Γ₁ Γ₂ : Subgroup SL(2, ℤ)) {Δ : Submonoid (GL (Fin 2) ℚ)}
    (D : HeckeCoset Δ (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)))
    (hD : (D.out : GL (Fin 2) ℚ) ∈ intEntries 2)
    [Finite (DecompQuotient (Γ₂.map (mapGL ℚ)) (Γ₁.map (mapGL ℚ)) (D.out : GL (Fin 2) ℚ)⁻¹)]
    {ι : Type*} [Fintype ι] (a : ι → GL (Fin 2) ℚ)
    (hcover : doubleCoset (D.out : GL (Fin 2) ℚ) (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)) =
      ⋃ i, op (a i) • (Γ₁.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦ op (a i) • (Γ₁.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (x : R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w) :
    heckeBoundary Γ₁ Γ₂ D hD (Coinvariants.mk _ x) =
      ∑ i, (Coinvariants.mk _ : R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
        BoundarySymbols R Γ₁ w)
        (boundaryIntRep R w ⟨a i, mem_intEntries_of_cover 2 hD hcover i⟩ x) := by
  let _ : Fintype (DecompQuotient (Γ₂.map (mapGL ℚ)) (Γ₁.map (mapGL ℚ))
      (D.out : GL (Fin 2) ℚ)⁻¹) := Fintype.ofFinite _
  rw [heckeBoundary_mk_eq_heckeSum, HeckeCoset.heckeSum_eq_sum_of_rightCosets D
    (boundaryIntRep R w) hD (map_mapGL_le_intEntries 2 Γ₂) (map_mapGL_le_intEntries 2 Γ₁)
    (fun _ hγ ↦ mk_comp_boundaryIntRep_of_mem Γ₁ hγ) a
    (mem_intEntries_of_cover 2 hD hcover) hcover hinj, LinearMap.sum_apply]; rfl

/-- On boundary symbols for `Γ₁(N)`, the diamond double coset acts by a single lift `g ∈ Γ₀(N)`.
-/
theorem heckeBoundary_diamondCosetGamma1_mk {R : Type*} [CommRing R] {w N : ℕ} [NeZero N]
    (g : ↥(Gamma0 N)) (x : R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w) :
    heckeBoundary (Gamma1 N) (Gamma1 N) (diamondCosetGamma1 N g)
        (Delta0_le_intEntries N (diamondCosetGamma1 N g).out.2) (Coinvariants.mk _ x) =
      Coinvariants.mk _
        (boundaryIntRep R w ⟨mapGL ℚ (g : SL(2, ℤ)), mapGL_mem_intEntries 2 g⟩ x) := by
  rw [heckeBoundary_mk_eq_sum_of_rightCosets (Gamma1 N) (Gamma1 N) (diamondCosetGamma1 N g) _
    (fun _ : Unit ↦ mapGL ℚ (g : SL(2, ℤ)))
    (doubleCoset_out_diamondCosetGamma1_eq_iUnion_rightCosets g)
    (Function.injective_of_subsingleton _), Fintype.sum_unique]

/-- The diamond operator `⟨d⟩` on `BoundarySymbols R (Gamma1 N) w`. -/
noncomputable def diamondBoundary (R : Type*) [CommRing R] (w N : ℕ) [NeZero N]
    (d : (ZMod N)ˣ) : Module.End R (BoundarySymbols R (Gamma1 N) w) :=
  let g := (Gamma0Map_toHomUnits_surjective d).choose
  heckeBoundary (Gamma1 N) (Gamma1 N) (diamondCosetGamma1 N g)
    (Delta0_le_intEntries N (diamondCosetGamma1 N g).out.2)

/-- Compute `diamondBoundary` using any lift in `Γ₀(N)` with the prescribed diamond label. -/
theorem diamondBoundary_eq_heckeBoundary {R : Type*} [CommRing R] {w N : ℕ} [NeZero N]
    {d : (ZMod N)ˣ} (g : ↥(Gamma0 N)) (hg : (Gamma0Map N).toHomUnits g = d) :
    diamondBoundary R w N d = heckeBoundary (Gamma1 N) (Gamma1 N) (diamondCosetGamma1 N g)
      (Delta0_le_intEntries N (diamondCosetGamma1 N g).out.2) :=
  congrArg (fun D ↦ heckeBoundary (Gamma1 N) (Gamma1 N) D (Delta0_le_intEntries N D.out.2))
    (diamondCosetGamma1_eq_iff.mpr ((Gamma0Map_toHomUnits_surjective d).choose_spec.trans hg.symm))

theorem diamondBoundary_mk {R : Type*} [CommRing R] {w N : ℕ} [NeZero N] {d : (ZMod N)ˣ}
    (g : ↥(Gamma0 N)) (hg : (Gamma0Map N).toHomUnits g = d)
    (x : R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w) :
    diamondBoundary R w N d (Coinvariants.mk _ x) =
      Coinvariants.mk _
        (boundaryIntRep R w ⟨mapGL ℚ (g : SL(2, ℤ)), mapGL_mem_intEntries 2 g⟩ x) := by
  rw [diamondBoundary_eq_heckeBoundary g hg, heckeBoundary_diamondCosetGamma1_mk]

theorem diamondBoundary_boundaryCusp {R : Type*} [CommRing R] {w N : ℕ} [NeZero N]
    {d : (ZMod N)ˣ} (g : ↥(Gamma0 N)) (hg : (Gamma0Map N).toHomUnits g = d) (α : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    diamondBoundary R w N d (boundaryCusp (Gamma1 N) α P) =
      boundaryCusp (Gamma1 N) (mapGL ℚ (g : SL(2, ℤ)) • α) (binaryFormRep R w
        (op (adjugate (intMatrix 2 ⟨mapGL ℚ (g : SL(2, ℤ)), mapGL_mem_intEntries 2 g⟩))) P) := by
  rw [boundaryCusp_apply, diamondBoundary_mk g hg, mk_boundaryIntRep_tmul]

@[simp] theorem diamondBoundary_one (R : Type*) [CommRing R] (w N : ℕ) [NeZero N] :
    diamondBoundary R w N 1 = 1 := by
  refine Coinvariants.hom_ext (LinearMap.ext fun x ↦ ?_)
  rw [LinearMap.comp_apply, Module.End.one_eq_id, LinearMap.comp_apply, LinearMap.id_apply,
    diamondBoundary_mk 1 (map_one _), show (⟨mapGL ℚ ((1 : Gamma0 N) : SL(2, ℤ)),
      mapGL_mem_intEntries 2 (1 : Gamma0 N)⟩ : intEntries 2) = 1 from Subtype.ext (by simp),
    map_one, Module.End.one_eq_id, LinearMap.id_apply]

/-- `boundaryMap` intertwines `diamondSymbol` and `diamondBoundary`. -/
theorem boundaryMap_diamondSymbol {R : Type*} [CommRing R] {w N : ℕ} [NeZero N]
    (d : (ZMod N)ˣ) (x : ModularSymbols R (Gamma1 N) w) :
    boundaryMap R (Gamma1 N) w (diamondSymbol R w N d x) =
      diamondBoundary R w N d (boundaryMap R (Gamma1 N) w x) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  rw [diamondSymbol_eq_heckeSymbol g hg, diamondBoundary_eq_heckeBoundary g hg,
    boundaryMap_heckeSymbol]

theorem diamondSymbol_mem_cuspidalModularSymbols {R : Type*} [CommRing R] {w N : ℕ} [NeZero N]
    (d : (ZMod N)ˣ) {x : ModularSymbols R (Gamma1 N) w}
    (hx : x ∈ CuspidalModularSymbols R (Gamma1 N) w) :
    diamondSymbol R w N d x ∈ CuspidalModularSymbols R (Gamma1 N) w := by
  rw [mem_cuspidalModularSymbols_iff, boundaryMap_diamondSymbol,
    mem_cuspidalModularSymbols_iff.mp hx, map_zero]

/-- `starInvolution` commutes with every diamond operator `diamondSymbol R w N d`. -/
theorem commute_starInvolution_diamondSymbol (R : Type*) [CommRing R] (w N : ℕ) [NeZero N]
    (hΓ : ∀ γ ∈ Gamma1 N, conjJ γ ∈ Gamma1 N) (d : (ZMod N)ˣ) :
    Commute (starInvolution R (Gamma1 N) hΓ w) (diamondSymbol R w N d) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  have hconj : (Gamma0Map N).toHomUnits ⟨conjJ (g : SL(2, ℤ)), conjJ_mem_Gamma0 g.2⟩ = d := by
    rw [← hg]; refine Units.ext ?_; simp [Gamma0Map_apply, Matrix.SpecialLinearGroup.coe_conjJ]
  have hadj_sl (u : SL(2, ℤ)) :
      adjugate (u : Matrix (Fin 2) (Fin 2) ℤ) = ((u⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) :=
    (Matrix.SpecialLinearGroup.coe_inv u).symm
  rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  exact symbol_span_eq _ _ fun α β P ↦ by
    simp only [LinearMap.comp_apply]
    rw [diamondSymbol_symbol g hg, starInvolution_symbol, starInvolution_symbol,
      diamondSymbol_symbol ⟨conjJ (g : SL(2, ℤ)), conjJ_mem_Gamma0 g.2⟩ hconj,
      intMatrix_mapGL, intMatrix_mapGL, hadj_sl (g : SL(2, ℤ)), hadj_sl (conjJ (g : SL(2, ℤ))),
      ← mul_smul, ← mul_smul, starGL_mul_mapGL_eq, mul_smul, mul_smul,
      ← binaryFormRep_op_mul_apply, ← binaryFormRep_op_mul_apply,
      starMatrix_mul_coe_inv_eq (g : SL(2, ℤ))]

end BoundaryDiamond

section BoundaryCompositionAndGamma0

/-- Local finiteness instance for double-coset decomposition quotients. -/
noncomputable local instance instFintypeDecompQuotientALS
    {H₁ H₂ : Subgroup (GL (Fin 2) ℚ)} {x : GL (Fin 2) ℚ} [Finite (DecompQuotient H₁ H₂ x)] :
    Fintype (DecompQuotient H₁ H₂ x) := Fintype.ofFinite _

/-- Local decidable equality instance for Hecke double cosets. -/
noncomputable local instance instDecidableEqHeckeCosetALS
    {Δ : Submonoid (GL (Fin 2) ℚ)} {H₁ H₂ : Subgroup (GL (Fin 2) ℚ)} :
    DecidableEq (HeckeCoset Δ H₁ H₂) := Classical.decEq _

private abbrev G0 (N : ℕ) : Subgroup (GL (Fin 2) ℚ) := (Gamma0 N).map (mapGL ℚ)

private noncomputable abbrev diagCoset0 (N k : ℕ) :=
  diagCosetGamma0 N ![1, k] fun _ ↦ Nat.coprime_one_left N

private theorem sum_mk_boundaryIntRep_eq_nsmul_heckeBoundary_mk {R : Type*} [CommRing R] {w : ℕ}
    (Γ₁ Γ₂ : Subgroup SL(2, ℤ)) {Δ : Submonoid (GL (Fin 2) ℚ)}
    (D : HeckeCoset Δ (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)))
    (hD : (D.out : GL (Fin 2) ℚ) ∈ intEntries 2)
    [Finite (DecompQuotient (Γ₂.map (mapGL ℚ)) (Γ₁.map (mapGL ℚ)) (D.out : GL (Fin 2) ℚ)⁻¹)]
    {ι : Type*} [Fintype ι] (a : ι → GL (Fin 2) ℚ) (m : ℕ)
    (hmem : ∀ i, a i ∈ doubleCoset (D.out : GL (Fin 2) ℚ) (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)))
    (hcard : ∀ x ∈ doubleCoset (D.out : GL (Fin 2) ℚ) (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)),
      Nat.card {i // op (a i) • (Γ₁.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
        op x • (Γ₁.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))} = m)
    (x : R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w) :
    ∑ i, (Coinvariants.mk _ : R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
        BoundarySymbols R Γ₁ w)
        (boundaryIntRep R w ⟨a i, mem_intEntries_of_mem_doubleCoset 2 hD (hmem i)⟩ x) =
      m • heckeBoundary Γ₁ Γ₂ D hD (Coinvariants.mk _ x) := by
  classical
  choose g hg using fun i ↦ exists_rightCosetRep_smul_eq D (hmem i)
  let q : R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R] BoundarySymbols R Γ₁ w :=
    Coinvariants.mk _
  rw [heckeBoundary_mk, Finset.smul_sum, ← Finset.sum_fiberwise_of_maps_to
    (fun i _ ↦ Finset.mem_univ (g i))
    fun i ↦ q (boundaryIntRep R w ⟨a i, mem_intEntries_of_mem_doubleCoset 2 hD (hmem i)⟩ x)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← card_filter_eq_of_rightCosetRep_smul_eq D hcard hg v, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi ↦ mk_boundaryIntRep_eq_of_rightCoset_eq Γ₁
    (mem_intEntries_of_mem_doubleCoset 2 hD (hmem i)) ((Finset.mem_filter.mp hi).2 ▸ hg i) x

/-- Single-coset composition law for `heckeBoundary`. -/
theorem heckeBoundary_comp_heckeBoundary_eq_heckeBoundary {R : Type*} [CommRing R] {w : ℕ}
    (Γ₁ Γ₂ Γ₃ : Subgroup SL(2, ℤ)) {Δ : Submonoid (GL (Fin 2) ℚ)}
    (D₁ : HeckeCoset Δ (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)))
    (D₂ : HeckeCoset Δ (Γ₂.map (mapGL ℚ)) (Γ₃.map (mapGL ℚ)))
    (hD₁ : (D₁.out : GL (Fin 2) ℚ) ∈ intEntries 2)
    (hD₂ : (D₂.out : GL (Fin 2) ℚ) ∈ intEntries 2)
    [Finite (DecompQuotient (Γ₂.map (mapGL ℚ)) (Γ₁.map (mapGL ℚ)) (D₁.out : GL (Fin 2) ℚ)⁻¹)]
    [Finite (DecompQuotient (Γ₃.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)) (D₂.out : GL (Fin 2) ℚ)⁻¹)]
    {ι κ : Type*} [Finite ι] [Finite κ] (a : ι → GL (Fin 2) ℚ) (b : κ → GL (Fin 2) ℚ)
    (hcover₁ : doubleCoset (D₁.out : GL (Fin 2) ℚ) (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)) =
      ⋃ i, op (a i) • (Γ₁.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj₁ : Function.Injective fun i ↦ op (a i) • (Γ₁.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hcover₂ : doubleCoset (D₂.out : GL (Fin 2) ℚ) (Γ₂.map (mapGL ℚ)) (Γ₃.map (mapGL ℚ)) =
      ⋃ j, op (b j) • (Γ₂.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj₂ : Function.Injective fun j ↦ op (b j) • (Γ₂.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (D₃ : HeckeCoset Δ (Γ₁.map (mapGL ℚ)) (Γ₃.map (mapGL ℚ)))
    [Finite (DecompQuotient (Γ₃.map (mapGL ℚ)) (Γ₁.map (mapGL ℚ)) (D₃.out : GL (Fin 2) ℚ)⁻¹)]
    (hmul : doubleCoset (D₃.out : GL (Fin 2) ℚ) (Γ₁.map (mapGL ℚ)) (Γ₃.map (mapGL ℚ)) =
      doubleCoset (D₁.out : GL (Fin 2) ℚ) (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)) *
        doubleCoset (D₂.out : GL (Fin 2) ℚ) (Γ₂.map (mapGL ℚ)) (Γ₃.map (mapGL ℚ)))
    (hinj₃ : Function.Injective
      fun p : ι × κ ↦ op (a p.1 * b p.2) • (Γ₁.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    (heckeBoundary Γ₁ Γ₂ D₁ hD₁ ∘ₗ heckeBoundary Γ₂ Γ₃ D₂ hD₂ :
      BoundarySymbols R Γ₃ w →ₗ[R] BoundarySymbols R Γ₁ w) =
      heckeBoundary Γ₁ Γ₃ D₃ (mem_intEntries_of_mem_doubleCoset_mul_doubleCoset 2 hD₁ hD₂
        (hmul ▸ mem_doubleCoset_self _ _ _)) := by
  let _ : Fintype ι := Fintype.ofFinite ι; let _ : Fintype κ := Fintype.ofFinite κ
  refine Coinvariants.hom_ext (LinearMap.ext fun x ↦ ?_); simp only [LinearMap.comp_apply]
  rw [heckeBoundary_mk_eq_sum_of_rightCosets Γ₂ Γ₃ D₂ hD₂ b hcover₂ hinj₂, map_sum,
    heckeBoundary_mk_eq_sum_of_rightCosets Γ₁ Γ₃ D₃ _ (fun p : ι × κ ↦ a p.1 * b p.2)
      (hmul.trans (doubleCoset_mul_doubleCoset_eq_iUnion_rightCosets a b hcover₁ hcover₂)) hinj₃,
    Fintype.sum_prod_type]
  simp_rw [heckeBoundary_mk_eq_sum_of_rightCosets Γ₁ Γ₂ D₁ hD₁ a hcover₁ hinj₁]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, Submonoid.mk_mul_mk]

/-- Multiplicity-weighted composition law for `heckeBoundary`. -/
theorem heckeBoundary_comp_heckeBoundary_eq_sum_nsmul {R : Type*} [CommRing R] {w : ℕ}
    (Γ₁ Γ₂ Γ₃ : Subgroup SL(2, ℤ)) {Δ : Submonoid (GL (Fin 2) ℚ)}
    [IsHeckeTriple Δ (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ))]
    [IsHeckeTriple Δ (Γ₂.map (mapGL ℚ)) (Γ₃.map (mapGL ℚ))]
    (D₁ : HeckeCoset Δ (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)))
    (D₂ : HeckeCoset Δ (Γ₂.map (mapGL ℚ)) (Γ₃.map (mapGL ℚ)))
    (hD₁ : (D₁.out : GL (Fin 2) ℚ) ∈ intEntries 2)
    (hD₂ : (D₂.out : GL (Fin 2) ℚ) ∈ intEntries 2) :
    let _ : IsHeckeTriple Δ (Γ₁.map (mapGL ℚ)) (Γ₃.map (mapGL ℚ)) :=
      IsHeckeTriple.trans (H₂ := Γ₂.map (mapGL ℚ))
    heckeBoundary Γ₁ Γ₂ D₁ hD₁ ∘ₗ heckeBoundary Γ₂ Γ₃ D₂ hD₂ =
      ∑ D ∈ (Finset.univ.image (pairCoset D₁ D₂)).attach,
        DoubleCoset.multiplicity (Γ₃.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)) (Γ₁.map (mapGL ℚ))
          (D₂.out : GL (Fin 2) ℚ)⁻¹ (D₁.out : GL (Fin 2) ℚ)⁻¹ (D.1.out : GL (Fin 2) ℚ)⁻¹ •
            (heckeBoundary Γ₁ Γ₃ D.1 (mem_intEntries_of_mem_image_pairCoset Γ₁ Γ₂ Γ₃ D₁ D₂ hD₁ hD₂
              D.2) : BoundarySymbols R Γ₃ w →ₗ[R] BoundarySymbols R Γ₁ w) := by
  classical
  let _ : IsHeckeTriple Δ (Γ₁.map (mapGL ℚ)) (Γ₃.map (mapGL ℚ)) :=
    IsHeckeTriple.trans (H₂ := Γ₂.map (mapGL ℚ))
  refine Coinvariants.hom_ext (LinearMap.ext fun x ↦ ?_)
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  let q : R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R] BoundarySymbols R Γ₁ w :=
    Coinvariants.mk _
  have hdouble : heckeBoundary Γ₁ Γ₂ D₁ hD₁ (heckeBoundary Γ₂ Γ₃ D₂ hD₂ (Coinvariants.mk _ x)) =
      ∑ v, ∑ u, q (boundaryIntRep R w ⟨rightCosetRep D₁ v * rightCosetRep D₂ u, mul_mem
        (rightCosetRep_mem D₁ hD₁ (map_mapGL_le_intEntries 2 Γ₂) v)
        (rightCosetRep_mem D₂ hD₂ (map_mapGL_le_intEntries 2 Γ₃) u)⟩ x) := by
    rw [heckeBoundary_mk, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ (heckeBoundary_mk _ _ _ _ _).trans <|
      Finset.sum_congr rfl fun v _ ↦ by rw [← Submonoid.mk_mul_mk, map_mul, mul_apply_eq_comp]
  rw [hdouble, ← Fintype.sum_prod_type', TauCeti.sum_eq_sum_image_fiber (pairCoset D₁ D₂) fun r ↦
    q (boundaryIntRep R w ⟨rightCosetRep D₁ r.1 * rightCosetRep D₂ r.2,
      mul_mem (rightCosetRep_mem D₁ hD₁ (map_mapGL_le_intEntries 2 Γ₂) r.1)
        (rightCosetRep_mem D₂ hD₂ (map_mapGL_le_intEntries 2 Γ₃) r.2)⟩ x),
    ← Finset.sum_attach (Finset.univ.image (pairCoset D₁ D₂))]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  convert sum_mk_boundaryIntRep_eq_nsmul_heckeBoundary_mk (ι := {r // pairCoset D₁ D₂ r = D.1})
    Γ₁ Γ₃ D.1 (mem_intEntries_of_mem_image_pairCoset Γ₁ Γ₂ Γ₃ D₁ D₂ hD₁ hD₂ D.2) _ _
    (fun i ↦ pairCoset_eq_iff.mp i.2)
    (fun _ hx ↦ card_pairs_pairCoset_rightCoset_eq_multiplicity hx) x

private lemma pairCoset_multiplicity_eq_zero {Δ : Submonoid (GL (Fin 2) ℚ)}
    {H : Subgroup (GL (Fin 2) ℚ)} [IsHeckeTriple Δ H H]
    {a b d : HeckeCoset Δ H H} (hd : d ∉ Finset.univ.image (pairCoset a b)) :
    DoubleCoset.multiplicity H H H (b.out : GL (Fin 2) ℚ)⁻¹ (a.out : GL (Fin 2) ℚ)⁻¹
      (d.out : GL (Fin 2) ℚ)⁻¹ = 0 := by
  classical
  have : IsEmpty (PairCosetFiber a b d (d.out : GL (Fin 2) ℚ)) :=
    ⟨fun i ↦ hd (Finset.mem_image.mpr ⟨i.1.1, Finset.mem_univ _, i.1.2⟩)⟩
  rw [← card_pairs_pairCoset_rightCoset_eq_multiplicity (mem_doubleCoset_self _ _ _),
    Nat.card_of_isEmpty]

private lemma commute_of_mul_attach {R M ι : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    (p : ι → ι → Finset ι) (m : ι → ι → ι → ℕ)
    (hm : ∀ a b d, m a b d = m b a d) (T : ι → Module.End R M)
    (hmul : ∀ a b, T a * T b = ∑ D ∈ (p a b).attach, m a b D.1 • T D.1)
    (hzero : ∀ a b d, d ∉ p a b → m a b d = 0) (a b : ι) : Commute (T a) (T b) := by
  classical
  have h (x y) (hxy : p x y ⊆ p a b ∪ p b a) : T x * T y = ∑ d ∈ p a b ∪ p b a, m x y d • T d :=
    (hmul x y).trans <| (Finset.sum_attach _ fun d ↦ m x y d • T d).trans <|
      Finset.sum_subset hxy fun d _ hd ↦ by rw [hzero x y d hd, zero_smul]
  rw [commute_iff_eq, h a b Finset.subset_union_left, h b a Finset.subset_union_right]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [hm a b d]

private theorem commute_heckeBoundary_of_multiplicity_comm {R : Type*} [CommRing R] {w N : ℕ}
    (Γ : Subgroup SL(2, ℤ)) [IsHeckeTriple (Delta0 N) (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ))]
    (hmult : ∀ {δ₁ δ₂ d : GL (Fin 2) ℚ}, δ₁ ∈ Delta0 N → δ₂ ∈ Delta0 N → d ∈ Delta0 N →
      DoubleCoset.multiplicity (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ))
          δ₂⁻¹ δ₁⁻¹ d⁻¹ =
        DoubleCoset.multiplicity (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ))
          δ₁⁻¹ δ₂⁻¹ d⁻¹)
    (D₁ D₂ : HeckeCoset (Delta0 N) (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ))) :
    Commute (heckeBoundary (R := R) (w := w) Γ Γ D₁ (Delta0_le_intEntries N D₁.out.2))
      (heckeBoundary Γ Γ D₂ (Delta0_le_intEntries N D₂.out.2)) :=
  commute_of_mul_attach (fun a b ↦ Finset.univ.image (pairCoset a b))
    (fun a b d ↦ DoubleCoset.multiplicity (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ))
      (b.out : GL (Fin 2) ℚ)⁻¹ (a.out : GL (Fin 2) ℚ)⁻¹ (d.out : GL (Fin 2) ℚ)⁻¹)
    (fun a b d ↦ hmult a.out.2 b.out.2 d.out.2)
    (fun D ↦ heckeBoundary (R := R) (w := w) Γ Γ D (Delta0_le_intEntries N D.out.2))
    (fun a b ↦ by rw [Module.End.mul_eq_comp, heckeBoundary_comp_heckeBoundary_eq_sum_nsmul])
    (fun _ _ _ hd ↦ pairCoset_multiplicity_eq_zero hd) D₁ D₂

/-- Any two `Γ₁(N)` Hecke operators in `Δ₀(N)` commute on `BoundarySymbols`. -/
theorem commute_heckeBoundary_Gamma1 {R : Type*} [CommRing R] {w N : ℕ} [NeZero N]
    (D₁ D₂ : HeckeCoset (Delta0 N) ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))) :
    Commute (heckeBoundary (R := R) (w := w) (Gamma1 N) (Gamma1 N) D₁
        (Delta0_le_intEntries N D₁.out.2))
      (heckeBoundary (Gamma1 N) (Gamma1 N) D₂ (Delta0_le_intEntries N D₂.out.2)) :=
  commute_heckeBoundary_of_multiplicity_comm (Gamma1 N)
    (fun h₁ h₂ hd ↦ HeckeRing.GL2.multiplicity_inv_comm_Gamma1 N h₁ h₂ hd) D₁ D₂

theorem commute_heckeTBoundary {R : Type*} [CommRing R] {w N : ℕ} [NeZero N] (m n : ℕ) :
    Commute (heckeTBoundary R w N m) (heckeTBoundary R w N n) := by
  rw [heckeTBoundary_def, heckeTBoundary_def]; exact commute_heckeBoundary_Gamma1 _ _

theorem commute_heckeTBoundary_diamondBoundary {R : Type*} [CommRing R] {w N : ℕ} [NeZero N]
    (n : ℕ) (d : (ZMod N)ˣ) :
    Commute (heckeTBoundary R w N n) (diamondBoundary R w N d) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  rw [heckeTBoundary_def, diamondBoundary_eq_heckeBoundary g hg]
  exact commute_heckeBoundary_Gamma1 _ _

theorem diamondBoundary_mul {R : Type*} [CommRing R] {w N : ℕ} [NeZero N] (d₁ d₂ : (ZMod N)ˣ) :
    diamondBoundary R w N (d₁ * d₂) = diamondBoundary R w N d₁ * diamondBoundary R w N d₂ := by
  obtain ⟨g₁, hg₁⟩ := Gamma0Map_toHomUnits_surjective d₁
  obtain ⟨g₂, hg₂⟩ := Gamma0Map_toHomUnits_surjective d₂
  refine Coinvariants.hom_ext (LinearMap.ext fun x ↦ ?_)
  simp only [LinearMap.comp_apply, mul_apply_eq_comp]
  rw [diamondBoundary_mk (g₁ * g₂) (by rw [map_mul, hg₁, hg₂]), diamondBoundary_mk g₂ hg₂,
    diamondBoundary_mk g₁ hg₁, ← mul_apply_eq_comp, ← map_mul]
  simp only [Subgroup.coe_mul, map_mul, Submonoid.mk_mul_mk]

theorem commute_diamondBoundary {R : Type*} [CommRing R] {w N : ℕ} [NeZero N]
    (d₁ d₂ : (ZMod N)ˣ) : Commute (diamondBoundary R w N d₁) (diamondBoundary R w N d₂) := by
  rw [commute_iff_eq, ← diamondBoundary_mul, ← diamondBoundary_mul]
  exact congrArg (diamondBoundary R w N) (mul_comm d₁ d₂)

theorem heckeTBoundary_mul_of_coprime {R : Type*} [CommRing R] {w N m n : ℕ} [NeZero N]
    (hmn : m.Coprime n) :
    heckeTBoundary R w N (m * n) = heckeTBoundary R w N m * heckeTBoundary R w N n := by
  have hmem {p : ℕ} (v) : rightCosetRep (diagCosetGamma1 N p) v ∈
      doubleCoset (natDiagGL 2 ![1, p]) ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) :=
    doubleCoset_out_diagCosetGamma1_eq_doubleCoset_natDiagGL ▸ rightCosetRep_mem_doubleCoset _ v
  rw [Module.End.mul_eq_comp, heckeTBoundary_def, heckeTBoundary_def, heckeTBoundary_def]
  refine (heckeBoundary_comp_heckeBoundary_eq_heckeBoundary (Gamma1 N) (Gamma1 N) (Gamma1 N)
    (diagCosetGamma1 N m) (diagCosetGamma1 N n) _ _ (rightCosetRep (diagCosetGamma1 N m))
    (rightCosetRep (diagCosetGamma1 N n)) (doubleCoset_eq_iUnion_rightCosetRep _)
    (op_rightCosetRep_smul_injective _) (doubleCoset_eq_iUnion_rightCosetRep _)
    (op_rightCosetRep_smul_injective _) (diagCosetGamma1 N (m * n))
    (by simp only [doubleCoset_out_diagCosetGamma1_eq_doubleCoset_natDiagGL]
        exact doubleCoset_natDiagGL_mul_of_coprime hmn) ?_).symm
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  obtain rfl : j = l := op_rightCosetRep_smul_injective _
    (op_smul_eq_of_op_mul_smul_eq hmn (hmem i) (hmem k) (hmem j) (hmem l) h)
  refine Prod.ext (op_rightCosetRep_smul_injective _ ?_) rfl
  rw [rightCoset_eq_iff] at h ⊢
  simpa only [_root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left] using h

/-- The `n`-th Hecke operator on `BoundarySymbols R (Gamma0 N) w`. -/
noncomputable def heckeTBoundaryGamma0 (R : Type*) [CommRing R] (w N n : ℕ)
    [NeZero N] : Module.End R (BoundarySymbols R (Gamma0 N) w) :=
  heckeBoundary (Gamma0 N) (Gamma0 N) (diagCoset0 N n)
    (Delta0_le_intEntries N (diagCoset0 N n).out.2)

theorem heckeTBoundaryGamma0_def (R : Type*) [CommRing R] (w N n : ℕ) [NeZero N] :
    heckeTBoundaryGamma0 R w N n = heckeBoundary (Gamma0 N) (Gamma0 N)
      (diagCosetGamma0 N ![1, n] fun _ ↦ Nat.coprime_one_left N)
      (Delta0_le_intEntries N (diagCosetGamma0 N ![1,
        n] fun _ ↦ Nat.coprime_one_left N).out.2) := by
  rw [heckeTBoundaryGamma0]

theorem boundaryMap_heckeTSymbolGamma0 {R : Type*} [CommRing R] {w N n : ℕ}
    [NeZero N] (x : ModularSymbols R (Gamma0 N) w) :
    boundaryMap R (Gamma0 N) w (heckeTSymbolGamma0 R w N n x) =
      heckeTBoundaryGamma0 R w N n (boundaryMap R (Gamma0 N) w x) := by
  rw [heckeTSymbolGamma0_def, heckeTBoundaryGamma0_def, boundaryMap_heckeSymbol]

/-- Symmetry of Shimura's multiplicity at inverted arguments for `Γ₀(N)`. -/
theorem multiplicity_inv_comm_Gamma0 (N : ℕ) [NeZero N] {δ₁ δ₂ d : GL (Fin 2) ℚ}
    (h₁ : δ₁ ∈ Delta0 N) (h₂ : δ₂ ∈ Delta0 N) (hd : d ∈ Delta0 N) :
    DoubleCoset.multiplicity ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))
        ((Gamma0 N).map (mapGL ℚ)) δ₂⁻¹ δ₁⁻¹ d⁻¹ =
      DoubleCoset.multiplicity ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))
        ((Gamma0 N).map (mapGL ℚ)) δ₁⁻¹ δ₂⁻¹ d⁻¹ := by
  set ι := HeckeRing.GL2.atkinLehnerAntiInvolution N
  have key (a b : GL (Fin 2) ℚ) (ha : a ∈ Delta0 N) (hb : b ∈ Delta0 N) :
      DoubleCoset.multiplicity (G0 N) (G0 N) (G0 N) a⁻¹ b⁻¹ d⁻¹ =
        DoubleCoset.multiplicity (G0 N) (G0 N) (G0 N) (ι.bar a ha) (ι.bar b hb) (ι.bar d hd) := by
    rw [← DoubleCoset.multiplicity_map_equiv (HeckeRing.GL2.atkinLehnerAutomorphism N),
      HeckeRing.GL2.atkinLehnerAutomorphism_map_Gamma0,
      HeckeRing.GL2.atkinLehnerAutomorphism_inv_apply N ha,
      HeckeRing.GL2.atkinLehnerAutomorphism_inv_apply N hb,
      HeckeRing.GL2.atkinLehnerAutomorphism_inv_apply N hd]
  rw [key δ₂ δ₁ h₂ h₁, key δ₁ δ₂ h₁ h₂]
  exact ι.multiplicity_comm (HeckeRing.GL2.atkinLehnerAntiInvolution_onHeckeCoset_eq_self N)
    ⟨_, ι.bar_mem_Δ δ₂ h₂⟩ ⟨_, ι.bar_mem_Δ δ₁ h₁⟩ ⟨_, ι.bar_mem_Δ d hd⟩

theorem commute_heckeSymbol_Gamma0 {R : Type*} [CommRing R] {w N : ℕ} [NeZero N]
    (D₁ D₂ : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))) :
    Commute (heckeSymbol (R := R) (w := w) (Gamma0 N) (Gamma0 N) D₁
        (Delta0_le_intEntries N D₁.out.2))
      (heckeSymbol (Gamma0 N) (Gamma0 N) D₂ (Delta0_le_intEntries N D₂.out.2)) :=
  commute_of_mul_attach (fun a b ↦ Finset.univ.image (pairCoset a b))
    (fun a b d ↦ DoubleCoset.multiplicity (G0 N) (G0 N) (G0 N)
      (b.out : GL (Fin 2) ℚ)⁻¹ (a.out : GL (Fin 2) ℚ)⁻¹ (d.out : GL (Fin 2) ℚ)⁻¹)
    (fun a b d ↦ multiplicity_inv_comm_Gamma0 N a.out.2 b.out.2 d.out.2)
    (fun D ↦ heckeSymbol (R := R) (w := w) (Gamma0 N) (Gamma0 N) D (Delta0_le_intEntries N D.out.2))
    (fun a b ↦ by rw [Module.End.mul_eq_comp, heckeSymbol_comp_heckeSymbol_eq_sum_nsmul])
    (fun _ _ _ hd ↦ pairCoset_multiplicity_eq_zero hd) D₁ D₂

theorem commute_heckeTSymbolGamma0 {R : Type*} [CommRing R] {w N : ℕ} [NeZero N] (m n : ℕ) :
    Commute (heckeTSymbolGamma0 R w N m) (heckeTSymbolGamma0 R w N n) := by
  rw [heckeTSymbolGamma0_def, heckeTSymbolGamma0_def]; exact commute_heckeSymbol_Gamma0 _ _

theorem commute_heckeBoundary_Gamma0 {R : Type*} [CommRing R] {w N : ℕ} [NeZero N]
    (D₁ D₂ : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))) :
    Commute (heckeBoundary (R := R) (w := w) (Gamma0 N) (Gamma0 N) D₁
        (Delta0_le_intEntries N D₁.out.2))
      (heckeBoundary (Gamma0 N) (Gamma0 N) D₂ (Delta0_le_intEntries N D₂.out.2)) :=
  commute_heckeBoundary_of_multiplicity_comm (Gamma0 N)
    (fun h₁ h₂ hd ↦ multiplicity_inv_comm_Gamma0 N h₁ h₂ hd) D₁ D₂

theorem commute_heckeTBoundaryGamma0 {R : Type*} [CommRing R] {w N : ℕ} [NeZero N] (m n : ℕ) :
    Commute (heckeTBoundaryGamma0 R w N m) (heckeTBoundaryGamma0 R w N n) := by
  rw [heckeTBoundaryGamma0_def, heckeTBoundaryGamma0_def]; exact commute_heckeBoundary_Gamma0 _ _

private lemma doubleCoset_out_diagCoset0_eq {N k : ℕ} :
    doubleCoset ((diagCoset0 N k).out : GL (Fin 2) ℚ) (G0 N) (G0 N) =
      doubleCoset (natDiagGL 2 ![1, k]) (G0 N) (G0 N) := by
  rw [← HeckeCoset.rep_def, ← HeckeCoset.toSet_eq_doubleCoset_rep]
  exact diagCosetGamma0_toSet N ![1, k] fun _ ↦ Nat.coprime_one_left N

private lemma doubleCoset_natDiagGL_Gamma0_mul_of_coprime {N m n : ℕ} [NeZero N] [NeZero m]
    [NeZero n] (hmn : m.Coprime n) :
    doubleCoset (natDiagGL 2 ![1, m * n]) (G0 N) (G0 N) =
      doubleCoset (natDiagGL 2 ![1, m]) (G0 N) (G0 N) *
        doubleCoset (natDiagGL 2 ![1, n]) (G0 N) (G0 N) := by
  have hm := Nat.pos_of_ne_zero (NeZero.ne m); have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hδ : natDiagGL 2 ![1, m] * natDiagGL 2 ![1, n] = natDiagGL 2 ![1, m * n] := by
    rw [natDiagGL_mul 2 _ _ (fun i ↦ by fin_cases i <;> simp [hm])
      fun i ↦ by fin_cases i <;> simp [hn]]; congr 1; ext i; fin_cases i <;> simp
  ext x; constructor
  · intro hx; obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := mem_doubleCoset.mp hx
    rw [show h₁ * natDiagGL 2 ![1, m * n] * h₂ =
        h₁ * natDiagGL 2 ![1, m] * (natDiagGL 2 ![1, n] * h₂) by rw [← hδ]; group]
    exact Set.mul_mem_mul (mem_doubleCoset.mpr ⟨h₁, hh₁, 1, one_mem _, by group⟩)
      (mem_doubleCoset.mpr ⟨1, one_mem _, h₂, hh₂, by group⟩)
  · rintro ⟨_, hy, _, hz, rfl⟩; obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := mem_doubleCoset.mp hy
    obtain ⟨h₃, hh₃, h₄, hh₄, rfl⟩ := mem_doubleCoset.mp hz
    obtain ⟨γ, hγ, hγeq⟩ := Subgroup.mem_map.mp (mul_mem hh₂ hh₃)
    have hX : (↑(natDiagGL 2 ![1, m] * mapGL ℚ γ * natDiagGL 2 ![1, n]) : Matrix (Fin 2) (Fin 2)
        ℚ) = (!![γ 0 0, γ 0 1 * n; m * γ 1 0, m * n * γ 1 1]).map (Int.cast : ℤ → ℚ) := by
      rw [Units.val_mul, Units.val_mul, coe_natDiagGL_one hm, coe_natDiagGL_one hn,
        coe_mapGL_int_rat_fin_two, mul_fin_two, mul_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp; ring
    have hdet := γ.fin_two_mul_sub_mul_eq_one
    have hsand : natDiagGL 2 ![1, m] * mapGL ℚ γ * natDiagGL 2 ![1, n] ∈
        doubleCoset (natDiagGL 2 ![1, m * n]) (G0 N) (G0 N) := by
      refine mem_doubleCoset_natDiagGL_of_primitive N (m * n) _ _ hX
        (dvd_mul_of_dvd_right (mem_Gamma0_iff_dvd.mp hγ) _) ?_ ?_ ?_
      · simp only [of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one]
        obtain ⟨r, hr⟩ := mem_Gamma0_iff_dvd.mp hγ
        exact Int.isCoprime_iff_gcd_eq_one.mp
          ⟨γ 1 1, -(γ 0 1 * r), by linear_combination hdet + γ 0 1 * hr⟩
      · rw [hX, ← Int.cast_det, det_fin_two_of]; push_cast
        linear_combination ((m : ℚ) * n) * (by exact_mod_cast hdet :
          ((γ 0 0 : ℤ) : ℚ) * (γ 1 1 : ℤ) - (γ 0 1 : ℤ) * (γ 1 0 : ℤ) = 1)
      · rintro p hp ⟨ha, hb, hc, -⟩; have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
          cons_val_fin_one] at ha hb hc
        rcases hp'.dvd_or_dvd hb with hb | hb
        · exact hp'.not_dvd_one <| hdet ▸
            dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
        · have hpm : ¬(p : ℤ) ∣ m := fun hpm ↦ hp.one_lt.ne' <| Nat.dvd_one.mp <|
            hmn ▸ Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hpm) (Int.natCast_dvd_natCast.mp hb)
          exact hp'.not_dvd_one <| hdet ▸ dvd_sub (dvd_mul_of_dvd_left ha _)
            (dvd_mul_of_dvd_right ((hp'.dvd_or_dvd hc).resolve_left hpm) _)
    obtain ⟨k₁, hk₁, k₂, hk₂, hk⟩ := mem_doubleCoset.mp hsand
    refine mem_doubleCoset.mpr ⟨h₁ * k₁, mul_mem hh₁ hk₁, k₂ * h₄, mul_mem hk₂ hh₄, ?_⟩
    dsimp only; rw [show (h₁ * natDiagGL 2 ![1, m] * h₂) * (h₃ * natDiagGL 2 ![1, n] * h₄) =
      h₁ * (natDiagGL 2 ![1, m] * (h₂ * h₃) * natDiagGL 2 ![1, n]) * h₄ by group, ← hγeq, hk]
    group

private lemma wit_of_mem_dc0 {N k : ℕ} (hk : 0 < k) {y : GL (Fin 2) ℚ}
    (hy : y ∈ doubleCoset (natDiagGL 2 ![1, k]) (G0 N) (G0 N)) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℤ, (↑y : Matrix (Fin 2) (Fin 2) ℚ) = B.map Int.cast ∧
      (↑y : Matrix (Fin 2) (Fin 2) ℚ).det = k ∧ (N : ℤ) ∣ B 1 0 ∧
        IsUnit ((B 0 0 : ℤ) : ZMod N) := by
  have hyΔ : y ∈ Delta0 N := by
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := mem_doubleCoset.mp hy
    have hle : (G0 N).toSubmonoid ≤ Delta0 N := by
      rw [G0, ← Gamma0Image_def]; exact Gamma0Image_le_Delta0 N
    exact mul_mem (mul_mem (hle hh₁) (natDiagGL_mem_Delta0_of_coprime N ![1, k]
      fun _ ↦ Nat.coprime_one_left N)) (hle hh₂)
  obtain ⟨B, hB, -, hB10, hB00⟩ := (mem_Delta0_iff N).mp hyΔ; refine ⟨B, hB, ?_, hB10, hB00⟩
  rw [det_eq_of_mem_doubleCoset_of_le_SLnZ 2 (Gamma0_map_le_SLnZ N) (Gamma0_map_le_SLnZ N) hy,
    natDiagGL_det 2 _ fun i ↦ by fin_cases i <;> simp [hk]]; simp

private lemma op_smul_eq_of_op_mul_smul_eq_Gamma0 {N m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m.Coprime n) {a a' b b' : GL (Fin 2) ℚ}
    (ha : a ∈ doubleCoset (natDiagGL 2 ![1, m]) (G0 N) (G0 N))
    (ha' : a' ∈ doubleCoset (natDiagGL 2 ![1, m]) (G0 N) (G0 N))
    (hb : b ∈ doubleCoset (natDiagGL 2 ![1, n]) (G0 N) (G0 N))
    (hb' : b' ∈ doubleCoset (natDiagGL 2 ![1, n]) (G0 N) (G0 N))
    (h : op (a * b) • (G0 N : Set (GL (Fin 2) ℚ)) = op (a' * b') • (G0 N : Set (GL (Fin 2) ℚ))) :
    op b • (G0 N : Set (GL (Fin 2) ℚ)) = op b' • (G0 N : Set (GL (Fin 2) ℚ)) := by
  have hm := Nat.pos_of_ne_zero (NeZero.ne m); have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨A, hA, -, -, -⟩ := wit_of_mem_dc0 hm ha; obtain ⟨A', hA', hda', -, -⟩ :=
    wit_of_mem_dc0 hm ha'
  obtain ⟨B, hB, hdb, hB10, hB00⟩ := wit_of_mem_dc0 hn hb
  obtain ⟨B', hB', hdb', hB'10, -⟩ := wit_of_mem_dc0 hn hb'
  obtain ⟨σh, -, hσh⟩ := Subgroup.mem_map.mp ((rightCoset_eq_iff _).mp h)
  obtain ⟨H, hH⟩ := (hasIntEntries_iff 2).mp (hasIntEntries_of_mem_SLnZ 2 (coe_mem_SLnZ 2 σh))
  set Y := b' * b⁻¹ with hYdef
  have hYn : (n : ℚ) • (↑Y : Matrix (Fin 2) (Fin 2) ℚ) = (B' * B.adjugate).map Int.cast := by
    rw [hYdef, Units.val_mul, ← Matrix.mul_smul, ← hdb,
      Matrix.GeneralLinearGroup.det_smul_coe_inv_eq_adjugate_map (Int.castRingHom ℚ) hB,
      Int.coe_castRingHom, hB', Matrix.map_mul_intCast]
  have hYm : (m : ℚ) • (↑Y : Matrix (Fin 2) (Fin 2) ℚ) = (A'.adjugate * H * A).map Int.cast := by
    rw [show Y = a'⁻¹ * mapGL ℚ σh * a by rw [hσh, hYdef]; group, Units.val_mul, Units.val_mul,
      ← Matrix.smul_mul, ← Matrix.smul_mul, ← hda',
      Matrix.GeneralLinearGroup.det_smul_coe_inv_eq_adjugate_map (Int.castRingHom ℚ) hA',
      Int.coe_castRingHom, hA, hH, Matrix.map_mul_intCast, Matrix.map_mul_intCast]
  have hYdet : (↑Y : Matrix (Fin 2) (Fin 2) ℚ).det = 1 := by
    rw [hYdef, Units.val_mul, Matrix.det_mul, Matrix.coe_units_inv, Matrix.det_nonsing_inv,
      hdb', hdb, Ring.inverse_eq_inv', mul_inv_cancel₀ (by exact_mod_cast hn.ne')]
  obtain ⟨σ, hσ⟩ := (mem_SLnZ_iff 2).mp <| mem_SLnZ_of_coprime_scaling 2 Y m n hmn hYdet
    (fun i j ↦ ⟨_, by simpa using congrFun (congrFun hYm i) j⟩)
    (fun i j ↦ ⟨_, by simpa using congrFun (congrFun hYn i) j⟩)
  have hσB : (σ : Matrix (Fin 2) (Fin 2) ℤ) * B = B' := by
    have hmul : (mapGL ℚ σ : GL (Fin 2) ℚ) * b = b' := by rw [hσ, hYdef, inv_mul_cancel_right]
    have hQ : ((σ : Matrix (Fin 2) (Fin 2) ℤ) * B).map (Int.cast : ℤ → ℚ) = B'.map Int.cast := by
      rw [Matrix.map_mul_intCast, ← hB, ← hB', ← hmul, Units.val_mul]
      simp [mapGL_coe_matrix, algebraMap_int_eq]
    exact Matrix.map_injective Int.cast_injective hQ
  have hσ10 : ((σ 1 0 : ℤ) : ZMod N) = 0 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod N) (congrFun (congrFun hσB 1) 0)
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hcast; push_cast at hcast
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hB10,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hB'10, mul_zero, add_zero] at hcast
    exact hB00.mul_left_eq_zero.mp hcast
  rw [rightCoset_eq_iff, ← hYdef, ← hσ]; exact Subgroup.mem_map_of_mem _ (Gamma0_mem.mpr hσ10)

private lemma diagCoset0_pair_inj {N m n : ℕ} [NeZero m] [NeZero n] (hmn : m.Coprime n) :
    Function.Injective fun p : DecompQuotient (G0 N) (G0 N)
      ((diagCoset0 N m).out : GL (Fin 2) ℚ)⁻¹ ×
        DecompQuotient (G0 N) (G0 N) ((diagCoset0 N n).out : GL (Fin 2) ℚ)⁻¹ ↦
      op (rightCosetRep (diagCoset0 N m) p.1 * rightCosetRep (diagCoset0 N n) p.2) •
        (G0 N : Set (GL (Fin 2) ℚ)) := by
  have hmem {p : ℕ} (v) :
      rightCosetRep (diagCoset0 N p) v ∈ doubleCoset (natDiagGL 2 ![1, p]) (G0 N) (G0 N) :=
    doubleCoset_out_diagCoset0_eq ▸ rightCosetRep_mem_doubleCoset _ v
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  obtain rfl : j = l := op_rightCosetRep_smul_injective _
    (op_smul_eq_of_op_mul_smul_eq_Gamma0 hmn (hmem i) (hmem k) (hmem j) (hmem l) h)
  refine Prod.ext (op_rightCosetRep_smul_injective _ ?_) rfl
  rw [rightCoset_eq_iff] at h ⊢; simpa only [_root_.mul_inv_rev, mul_assoc,
    mul_inv_cancel_left] using h

private lemma doubleCoset_out_diagCoset0_mul {N m n : ℕ} [NeZero N] [NeZero m] [NeZero n]
    (hmn : m.Coprime n) :
    doubleCoset ((diagCoset0 N (m * n)).out : GL (Fin 2) ℚ) (G0 N) (G0 N) =
      doubleCoset ((diagCoset0 N m).out : GL (Fin 2) ℚ) (G0 N) (G0 N) *
        doubleCoset ((diagCoset0 N n).out : GL (Fin 2) ℚ) (G0 N) (G0 N) := by
  simp only [doubleCoset_out_diagCoset0_eq]; exact doubleCoset_natDiagGL_Gamma0_mul_of_coprime hmn

theorem heckeTSymbolGamma0_mul_of_coprime {R : Type*} [CommRing R] {w N m n : ℕ} [NeZero N]
    [NeZero m] [NeZero n] (hmn : m.Coprime n) :
    heckeTSymbolGamma0 R w N (m * n) =
      heckeTSymbolGamma0 R w N m * heckeTSymbolGamma0 R w N n := by
  rw [Module.End.mul_eq_comp, heckeTSymbolGamma0_def, heckeTSymbolGamma0_def,
    heckeTSymbolGamma0_def]
  exact (heckeSymbol_comp_heckeSymbol_eq_heckeSymbol (Gamma0 N) (Gamma0 N) (Gamma0 N)
    (diagCoset0 N m) (diagCoset0 N n) _ _ (rightCosetRep (diagCoset0 N m))
    (rightCosetRep (diagCoset0 N n)) (doubleCoset_eq_iUnion_rightCosetRep _)
    (op_rightCosetRep_smul_injective _) (doubleCoset_eq_iUnion_rightCosetRep _)
    (op_rightCosetRep_smul_injective _) (diagCoset0 N (m * n))
    (doubleCoset_out_diagCoset0_mul hmn) (diagCoset0_pair_inj hmn)).symm

theorem heckeTBoundaryGamma0_mul_of_coprime {R : Type*} [CommRing R] {w N m n : ℕ} [NeZero N]
    [NeZero m] [NeZero n] (hmn : m.Coprime n) :
    heckeTBoundaryGamma0 R w N (m * n) =
      heckeTBoundaryGamma0 R w N m * heckeTBoundaryGamma0 R w N n := by
  rw [Module.End.mul_eq_comp, heckeTBoundaryGamma0_def, heckeTBoundaryGamma0_def,
    heckeTBoundaryGamma0_def]
  exact (heckeBoundary_comp_heckeBoundary_eq_heckeBoundary (Gamma0 N) (Gamma0 N) (Gamma0 N)
    (diagCoset0 N m) (diagCoset0 N n) _ _ (rightCosetRep (diagCoset0 N m))
    (rightCosetRep (diagCoset0 N n)) (doubleCoset_eq_iUnion_rightCosetRep _)
    (op_rightCosetRep_smul_injective _) (doubleCoset_eq_iUnion_rightCosetRep _)
    (op_rightCosetRep_smul_injective _) (diagCoset0 N (m * n))
    (doubleCoset_out_diagCoset0_mul hmn) (diagCoset0_pair_inj hmn)).symm

end BoundaryCompositionAndGamma0

section AtkinLehner

/-- An Atkin–Lehner matrix read in `GL (Fin 2) ℚ`. -/
noncomputable def atkinLehnerGLRat {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : 0 < Q) (h : IsAtkinLehnerMatrix N Q M) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (M.map (Int.cast : ℤ → ℚ)) <| by
    rw [← Int.cast_det, h.det_eq]; exact_mod_cast hQ.ne'

@[simp] theorem coe_atkinLehnerGLRat {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : 0 < Q) (h : IsAtkinLehnerMatrix N Q M) :
    (↑(atkinLehnerGLRat hQ h) : Matrix (Fin 2) (Fin 2) ℚ) = M.map (Int.cast : ℤ → ℚ) := by
  simp [atkinLehnerGLRat]

theorem atkinLehnerGLRat_mem_intEntries {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : 0 < Q) (h : IsAtkinLehnerMatrix N Q M) : atkinLehnerGLRat hQ h ∈ intEntries 2 :=
  (mem_intEntries 2).mpr ((hasIntEntries_iff 2).mpr ⟨M, coe_atkinLehnerGLRat hQ h⟩)

private noncomputable abbrev alGL {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : 0 < Q) (h : IsAtkinLehnerMatrix N Q M) : intEntries 2 :=
  ⟨atkinLehnerGLRat hQ h, atkinLehnerGLRat_mem_intEntries hQ h⟩

private lemma intMatrix_alGL {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : 0 < Q) (h : IsAtkinLehnerMatrix N Q M) : intMatrix 2 (alGL hQ h) = M :=
  (intMatrix_eq_iff 2).mpr (coe_atkinLehnerGLRat hQ h)

private lemma mul_alGL_eq {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : 0 < Q) (h : IsAtkinLehnerMatrix N Q M) {γ δ : SL(2, ℤ)}
    (hmul : M * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * M) :
    alGL hQ h * ⟨mapGL ℚ γ, mapGL_mem_intEntries 2 γ⟩ =
      ⟨mapGL ℚ δ, mapGL_mem_intEntries 2 δ⟩ * alGL hQ h := by
  refine Subtype.ext (Units.ext ?_)
  simp only [Submonoid.coe_mul, Units.val_mul, coe_atkinLehnerGLRat, coe_mapGL_int,
    ← Matrix.map_mul_intCast, hmul]

private abbrev NormBy (Γ : Subgroup SL(2, ℤ)) (g : intEntries 2) : Prop :=
  ∀ γ : Γ, ∃ δ : Γ, g * ⟨mapGL ℚ γ.1, mapGL_mem_intEntries 2 γ.1⟩ =
    ⟨mapGL ℚ δ.1, mapGL_mem_intEntries 2 δ.1⟩ * g

private noncomputable def liftIntSymbol (R : Type*) [CommRing R] (w : ℕ) (Γ : Subgroup SL(2, ℤ))
    (g : intEntries 2) (hnorm : NormBy Γ g) : Module.End R (ModularSymbols R Γ w) :=
  Coinvariants.lift ((symbolRep R w).comp Γ.subtype)
    (Coinvariants.mk ((symbolRep R w).comp Γ.subtype) ∘ₗ symbolIntRep R w g) fun γ ↦ by
      obtain ⟨δ, hmul⟩ := hnorm γ; refine LinearMap.ext fun x ↦ ?_
      simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype]
      rw [← symbolIntRep_mapGL (γ := γ.1), ← mul_apply_eq_comp, ← map_mul, hmul, map_mul,
        mul_apply_eq_comp, symbolIntRep_mapGL]; exact Coinvariants.mk_self_apply _ δ _

private noncomputable def liftIntBoundary (R : Type*) [CommRing R] (w : ℕ) (Γ : Subgroup SL(2, ℤ))
    (g : intEntries 2) (hnorm : NormBy Γ g) : Module.End R (BoundarySymbols R Γ w) :=
  Coinvariants.lift (((divisorRep R).tprod (binaryFormSLRep R w)).comp Γ.subtype)
    (Coinvariants.mk (((divisorRep R).tprod (binaryFormSLRep R w)).comp Γ.subtype) ∘ₗ
      boundaryIntRep R w g) fun γ ↦ by
      obtain ⟨δ, hmul⟩ := hnorm γ; refine LinearMap.ext fun x ↦ ?_
      simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype]
      rw [← boundaryIntRep_mapGL (γ := γ.1), ← mul_apply_eq_comp, ← map_mul, hmul, map_mul,
        mul_apply_eq_comp, boundaryIntRep_mapGL]; exact Coinvariants.mk_self_apply _ δ _

private lemma boundaryMap_liftIntSymbol {R : Type*} [CommRing R] {w : ℕ} {Γ : Subgroup SL(2, ℤ)}
    {g : intEntries 2} {hnorm : NormBy Γ g} (x : ModularSymbols R Γ w) :
    boundaryMap R Γ w (liftIntSymbol R w Γ g hnorm x) =
      liftIntBoundary R w Γ g hnorm (boundaryMap R Γ w x) :=
  LinearMap.congr_fun (symbol_span_eq (boundaryMap R Γ w ∘ₗ liftIntSymbol R w Γ g hnorm)
    (liftIntBoundary R w Γ g hnorm ∘ₗ boundaryMap R Γ w) fun α β P ↦ by
      simp only [LinearMap.comp_apply]
      conv_lhs => rw [symbol_apply, liftIntSymbol, Coinvariants.lift_mk, LinearMap.comp_apply,
        mk_symbolIntRep_tmul, boundaryMap_symbol]
      conv_rhs => rw [boundaryMap_symbol, map_sub, liftIntBoundary, boundaryCusp_apply,
        boundaryCusp_apply, Coinvariants.lift_mk, Coinvariants.lift_mk, LinearMap.comp_apply,
        LinearMap.comp_apply, mk_boundaryIntRep_tmul, mk_boundaryIntRep_tmul]) x

private lemma atkinLehner_norm_Gamma0 {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ} (hQ : 0 < Q)
    (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M) : NormBy (Gamma0 N) (alGL hQ h) := fun γ ↦ by
  obtain ⟨δ, hδ, hmul⟩ := h.exists_mem_Gamma0_mul_eq_mul_left hQN γ.2
  exact ⟨⟨δ, hδ⟩, mul_alGL_eq hQ h hmul⟩

/-- The Atkin–Lehner operator `W_Q` on `ModularSymbols R (Gamma0 N) w`. -/
noncomputable def atkinLehnerSymbolGamma0 (R : Type*) [CommRing R] (w : ℕ) {N Q : ℕ}
    (hQ : 0 < Q) (hQN : Q ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ} (h : IsAtkinLehnerMatrix N Q M) :
    Module.End R (ModularSymbols R (Gamma0 N) w) :=
  liftIntSymbol R w (Gamma0 N) (alGL hQ h) (atkinLehner_norm_Gamma0 hQ hQN h)

/-- The Atkin–Lehner operator `W_Q` on `BoundarySymbols R (Gamma0 N) w`. -/
noncomputable def atkinLehnerBoundaryGamma0 (R : Type*) [CommRing R] (w : ℕ) {N Q : ℕ}
    (hQ : 0 < Q) (hQN : Q ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ} (h : IsAtkinLehnerMatrix N Q M) :
    Module.End R (BoundarySymbols R (Gamma0 N) w) :=
  liftIntBoundary R w (Gamma0 N) (alGL hQ h) (atkinLehner_norm_Gamma0 hQ hQN h)

theorem atkinLehnerSymbolGamma0_symbol {R : Type*} [CommRing R] {w N Q : ℕ}
    (hQ : 0 < Q) (hQN : Q ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ} (h : IsAtkinLehnerMatrix N Q M)
    (α β : OnePoint ℚ) (P : homogeneousSubmodule (Fin 2) R w) :
    atkinLehnerSymbolGamma0 R w hQ hQN h (symbol (Gamma0 N) α β P) =
      symbol (Gamma0 N) (atkinLehnerGLRat hQ h • α) (atkinLehnerGLRat hQ h • β)
        (binaryFormRep R w (op (adjugate M)) P) := by
  rw [symbol_apply, atkinLehnerSymbolGamma0, liftIntSymbol, Coinvariants.lift_mk,
    LinearMap.comp_apply, mk_symbolIntRep_tmul, intMatrix_alGL]

@[simp] theorem atkinLehnerBoundaryGamma0_boundaryCusp {R : Type*} [CommRing R] {w N Q : ℕ}
    (hQ : 0 < Q) (hQN : Q ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ} (h : IsAtkinLehnerMatrix N Q M)
    (α : OnePoint ℚ) (P : homogeneousSubmodule (Fin 2) R w) :
    atkinLehnerBoundaryGamma0 R w hQ hQN h (boundaryCusp (Gamma0 N) α P) =
      boundaryCusp (Gamma0 N) (atkinLehnerGLRat hQ h • α)
        (binaryFormRep R w (op (adjugate M)) P) := by
  rw [boundaryCusp_apply, atkinLehnerBoundaryGamma0, liftIntBoundary, Coinvariants.lift_mk,
    LinearMap.comp_apply, mk_boundaryIntRep_tmul, intMatrix_alGL]

theorem boundaryMap_atkinLehnerSymbolGamma0 {R : Type*} [CommRing R] {w N Q : ℕ}
    (hQ : 0 < Q) (hQN : Q ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ} (h : IsAtkinLehnerMatrix N Q M)
    (x : ModularSymbols R (Gamma0 N) w) :
    boundaryMap R (Gamma0 N) w (atkinLehnerSymbolGamma0 R w hQ hQN h x) =
      atkinLehnerBoundaryGamma0 R w hQ hQN h (boundaryMap R (Gamma0 N) w x) :=
  boundaryMap_liftIntSymbol x

theorem atkinLehnerSymbolGamma0_mem_cuspidal {R : Type*} [CommRing R] {w N Q : ℕ}
    (hQ : 0 < Q) (hQN : Q ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ} (h : IsAtkinLehnerMatrix N Q M)
    {x : ModularSymbols R (Gamma0 N) w} (hx : x ∈ CuspidalModularSymbols R (Gamma0 N) w) :
    atkinLehnerSymbolGamma0 R w hQ hQN h x ∈ CuspidalModularSymbols R (Gamma0 N) w := by
  rw [mem_cuspidalModularSymbols_iff, boundaryMap_atkinLehnerSymbolGamma0,
    mem_cuspidalModularSymbols_iff.mp hx, map_zero]

private lemma coe_natDiagGL_const (Q : ℕ) (hQ : 0 < Q) :
    (↑(natDiagGL 2 (fun _ ↦ Q)) : Matrix (Fin 2) (Fin 2) ℚ) =
      (!![(Q : ℤ), 0; 0, Q]).map (Int.cast : ℤ → ℚ) := by
  rw [natDiagGL_coe 2 _ fun _ ↦ hQ]; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma natDiagGL_const_mem_intEntries (Q : ℕ) (hQ : 0 < Q) :
    natDiagGL 2 (fun _ ↦ Q) ∈ intEntries 2 :=
  (mem_intEntries 2).mpr ((hasIntEntries_iff 2).mpr ⟨_, coe_natDiagGL_const Q hQ⟩)

private lemma symbolIntRep_natDiagGL_const {R : Type*} [CommRing R] (w : ℕ) {Q : ℕ} (hQ : 0 < Q) :
    symbolIntRep R w ⟨natDiagGL 2 (fun _ ↦ Q), natDiagGL_const_mem_intEntries Q hQ⟩ =
      (Q : R) ^ w • (1 : Module.End R _) := by
  refine TensorProduct.ext' fun D P ↦ ?_
  have hsmul (α : OnePoint ℚ) : natDiagGL 2 (fun _ ↦ Q) • α = α := by
    induction α with
    | infty => rw [OnePoint.smul_infty_eq_ite]; simp [coe_natDiagGL_const Q hQ]
    | coe _ => rw [OnePoint.smul_some_eq_ite]; simp [coe_natDiagGL_const Q hQ, hQ.ne']
  have hD : degreeZeroGLRep R (natDiagGL 2 (fun _ ↦ Q)) D = D := Subtype.ext <| by
    rw [coe_degreeZeroGLRep_apply]; induction D.1 using MonoidAlgebra.induction_linear with
    | zero => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | single α _ => rw [ofMulAction_single, hsmul α]
  have hadj : adjugate (!![(Q : ℤ), 0; 0, Q] : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(Q : ℤ), 0; 0, Q] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  rw [symbolIntRep_tmul, hD, binaryFormAdjugateRep_apply,
    (intMatrix_eq_iff 2).mpr (coe_natDiagGL_const Q hQ), hadj, binaryFormRep_op_scalar,
    LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply,
    LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply, TensorProduct.tmul_smul]
  norm_cast

private lemma atkinLehnerSymbolGamma0_mk {R : Type*} [CommRing R] (w : ℕ) {N E : ℕ}
    (hE : 0 < E) (hEN : E ∣ N) {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsAtkinLehnerMatrix N E A)
    (y : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w) :
    atkinLehnerSymbolGamma0 R w hE hEN hA (Coinvariants.mk _ y) =
      Coinvariants.mk _ (symbolIntRep R w (alGL hE hA) y) := by
  rw [atkinLehnerSymbolGamma0, liftIntSymbol, Coinvariants.lift_mk, LinearMap.comp_apply]

/-- On `ModularSymbols R (Gamma0 N) w`, the square of `W_Q` is `(Q : R) ^ w • 1`. -/
theorem atkinLehnerSymbolGamma0_sq (R : Type*) [CommRing R] (w : ℕ) {N Q : ℕ}
    (hQ : 0 < Q) (hQN : Q ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ} (h : IsAtkinLehnerMatrix N Q M) :
    atkinLehnerSymbolGamma0 R w hQ hQN h * atkinLehnerSymbolGamma0 R w hQ hQN h =
      (Q : R) ^ w • (1 : Module.End R (ModularSymbols R (Gamma0 N) w)) := by
  obtain ⟨γ, hγ, hsq⟩ := h.exists_mem_Gamma0_mul_self
  have hsq_mat : M * M = (γ : Matrix (Fin 2) (Fin 2) ℤ) * !![(Q : ℤ), 0; 0, Q] := by
    rw [hsq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hsq' : alGL hQ h * alGL hQ h = ⟨mapGL ℚ γ, mapGL_mem_intEntries 2 γ⟩ *
      ⟨natDiagGL 2 (fun _ ↦ Q), natDiagGL_const_mem_intEntries Q hQ⟩ :=
    Subtype.ext (Units.ext <| by simp only [Submonoid.coe_mul, Units.val_mul,
      coe_atkinLehnerGLRat, coe_mapGL_int, coe_natDiagGL_const Q hQ, ← Matrix.map_mul_intCast,
      hsq_mat])
  refine Coinvariants.hom_ext (LinearMap.ext fun x ↦ ?_)
  simp only [LinearMap.comp_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    Module.End.one_eq_id, LinearMap.id_apply]
  rw [atkinLehnerSymbolGamma0_mk, atkinLehnerSymbolGamma0_mk, ← mul_apply_eq_comp, ← map_mul,
    hsq', map_mul, mul_apply_eq_comp, symbolIntRep_mapGL]
  exact (Coinvariants.mk_self_apply _ (⟨γ, hγ⟩ : Gamma0 N) _).trans <| by
    rw [symbolIntRep_natDiagGL_const w hQ, LinearMap.smul_apply, Module.End.one_eq_id,
      LinearMap.id_apply, _root_.map_smul]

/-- For `Nat.Coprime n Q`, `W_Q` commutes with `T_n` on `ModularSymbols R (Gamma0 N) w`. -/
theorem commute_atkinLehnerSymbolGamma0_heckeTSymbolGamma0 (R : Type*) [CommRing R] (w : ℕ)
    {N Q n : ℕ} [NeZero N] [NeZero n] (hQ : 0 < Q) (hQN : Q ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsAtkinLehnerMatrix N Q M) (hnQ : Nat.Coprime n Q) :
    Commute (atkinLehnerSymbolGamma0 R w hQ hQN h) (heckeTSymbolGamma0 R w N n) := by
  let D := diagCoset0 N n; set W := atkinLehnerGLRat hQ h
  have hnorm : W ∈ Subgroup.normalizer (G0 N : Set (GL (Fin 2) ℚ)) :=
    h.mem_normalizer_map_mapGL hQN (coe_atkinLehnerGLRat hQ h)
  obtain ⟨A, hA, -, -, -⟩ := (mem_Delta0_iff N).mp D.out.2
  have hAdet : Int.gcd A.det Q = 1 := by
    obtain ⟨_, _, hdetD, -, -⟩ := wit_of_mem_dc0 (Nat.pos_of_ne_zero (NeZero.ne n))
      (doubleCoset_out_diagCoset0_eq ▸ mem_doubleCoset_self _ _ _ :
        (D.out : GL (Fin 2) ℚ) ∈ doubleCoset (natDiagGL 2 ![1, n]) (G0 N) (G0 N))
    have hAint : A.det = (n : ℤ) := Int.cast_injective (α := ℚ)
      (by rw [Int.cast_det, ← hA, hdetD, Int.cast_natCast])
    simpa [hAint] using hnQ
  let q : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
      ModularSymbols R (Gamma0 N) w := Coinvariants.mk ((symbolRep R w).comp (Gamma0 N).subtype)
  have hu : atkinLehnerSymbolGamma0 R w hQ hQN h ∘ₗ q = q ∘ₗ symbolIntRep R w (alGL hQ h) :=
    LinearMap.ext fun x ↦ atkinLehnerSymbolGamma0_mk w hQ hQN h x
  have hcomm := HeckeCoset.heckeSum_comp_of_mem_normalizer D (symbolIntRep R w)
    (Delta0_le_intEntries N D.out.2) (map_mapGL_le_intEntries 2 (Gamma0 N))
    (map_mapGL_le_intEntries 2 (Gamma0 N)) (fun _ hγ ↦ mk_comp_symbolIntRep_of_mem (Gamma0 N) hγ)
    (atkinLehnerGLRat_mem_intEntries hQ h) hnorm hnorm
    (h.inv_mul_mul_mem_doubleCoset hQN (coe_atkinLehnerGLRat hQ h) D.out.2 hA hAdet)
    (atkinLehnerSymbolGamma0 R w hQ hQN h) hu
  rw [commute_iff_eq]; refine Coinvariants.hom_ext (LinearMap.ext fun x ↦ ?_)
  have hx := LinearMap.congr_fun hcomm x
  simp only [LinearMap.comp_apply, mul_apply_eq_comp] at hx ⊢
  rw [show atkinLehnerSymbolGamma0 R w hQ hQN h (q x) = q (symbolIntRep R w (alGL hQ h) x) from
    LinearMap.congr_fun hu x, heckeTSymbolGamma0_def, heckeSymbol_mk_eq_heckeSum,
    heckeSymbol_mk_eq_heckeSum, ← hx]

private lemma starMatrix_conj (A : Matrix (Fin 2) (Fin 2) ℤ) :
    starMatrix * A * starMatrix = !![A 0 0, -A 0 1; -A 1 0, A 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [starMatrix_eq, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma starMatrix_mul_eq_inv_mul_starMatrix {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : 0 < Q) (h : IsAtkinLehnerMatrix N Q M) {γ : SL(2, ℤ)}
    (hmul : starMatrix * M * starMatrix = (γ : Matrix (Fin 2) (Fin 2) ℤ) * M) :
    starMatrix * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * starMatrix := by
  let W := atkinLehnerGLRat hQ h
  have hGL : starGL * W * starGL = mapGL ℚ γ * W := Units.ext <| by
    simp only [W, Units.val_mul, coe_starGL, coe_atkinLehnerGLRat, coe_mapGL_int,
      ← Matrix.map_mul_intCast, hmul]
  have hmul_eq : mapGL ℚ (conjJ γ * γ) = 1 := by
    rw [map_mul]; refine mul_right_cancel (b := W) ?_
    rw [mul_assoc, ← hGL, ← mul_assoc (mapGL ℚ (conjJ γ)), ← mul_assoc (mapGL ℚ (conjJ γ)),
      ← starGL_mul_mapGL_eq, mul_assoc starGL, ← hGL, one_mul]
    simp only [mul_assoc, starGL_mul_starGL, mul_one]; rw [← mul_assoc, starGL_mul_starGL, one_mul]
  have hinv : conjJ γ = γ⁻¹ := eq_inv_of_mul_eq_one_left <| by
    ext i j; refine Int.cast_injective (α := ℚ) ?_
    have hij := congrFun (congrFun (congrArg
      (fun g : GL (Fin 2) ℚ ↦ (g : Matrix (Fin 2) (Fin 2) ℚ)) hmul_eq) i) j
    simpa only [coe_mapGL_int, Units.val_one, Matrix.map_apply, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply, Int.cast_ite, Int.cast_one, Int.cast_zero] using hij
  have hmat : starMatrix * (γ : Matrix (Fin 2) (Fin 2) ℤ) * starMatrix =
      ((conjJ γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [starMatrix_conj]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_conjJ]
  rw [← hinv, ← hmat, Matrix.mul_assoc, starMatrix_mul_starMatrix, Matrix.mul_one]

/-- `atkinLehnerSymbolGamma0` commutes with `starInvolution` on `ModularSymbols R (Gamma0 N) w`.
-/
theorem commute_atkinLehnerSymbolGamma0_starInvolution (R : Type*) [CommRing R] (w : ℕ)
    {N Q : ℕ} (hQ : 0 < Q) (hQN : Q ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsAtkinLehnerMatrix N Q M) (hΓ : ∀ γ ∈ Gamma0 N, conjJ γ ∈ Gamma0 N) :
    Commute (atkinLehnerSymbolGamma0 R w hQ hQN h) (starInvolution R (Gamma0 N) hΓ w) := by
  have hstar : IsAtkinLehnerMatrix N Q (starMatrix * M * starMatrix) := by
    rw [starMatrix_conj]
    exact ⟨by simpa using h.dvd_apply_zero_zero, by simpa using dvd_neg.mpr h.dvd_apply_one_zero,
      by simpa using h.dvd_apply_one_one,
      by rw [Matrix.det_fin_two_of]; simpa [Matrix.det_fin_two] using h.det_eq⟩
  obtain ⟨γ, hγ, hmul⟩ := h.exists_mem_Gamma0_eq_mul_left hQ.ne' hQN hstar
  have hGL : starGL * atkinLehnerGLRat hQ h = mapGL ℚ γ * (atkinLehnerGLRat hQ h * starGL) := by
    refine Units.ext ?_
    have heq : starMatrix * M = (γ : Matrix (Fin 2) (Fin 2) ℤ) * (M * starMatrix) := by
      rw [← Matrix.mul_assoc, ← hmul, Matrix.mul_assoc, Matrix.mul_assoc,
        starMatrix_mul_starMatrix, Matrix.mul_one]
    simp only [Units.val_mul, coe_starGL, coe_atkinLehnerGLRat, coe_mapGL_int,
      ← Matrix.map_mul_intCast, heq]
  have hadj_star : adjugate starMatrix = -starMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [starMatrix_eq, Matrix.adjugate_fin_two]
  have hadj_γ : adjugate (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := (Matrix.SpecialLinearGroup.coe_inv γ).symm
  have hadj_mul : adjugate M * (starMatrix * (γ : Matrix (Fin 2) (Fin 2) ℤ)) =
      starMatrix * adjugate M := by
    have hconj_adj := congrArg Matrix.adjugate hmul
    simp only [Matrix.adjugate_mul_distrib, hadj_star, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      hadj_γ] at hconj_adj
    rw [starMatrix_mul_eq_inv_mul_starMatrix hQ h hmul, ← Matrix.mul_assoc, ← hconj_adj,
      Matrix.mul_assoc, Matrix.mul_assoc, starMatrix_mul_starMatrix, Matrix.mul_one]
  rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  exact symbol_span_eq _ _ fun α β P ↦ by
    simp only [LinearMap.comp_apply, starInvolution_symbol, atkinLehnerSymbolGamma0_symbol]
    conv_lhs => rw [← mul_smul, ← mul_smul]
    conv_rhs => rw [← mul_smul, ← mul_smul, hGL]; simp only [mul_smul]
                rw [symbol_mapGL_smul (Gamma0 N) hγ]
    rw [← binaryFormRep_op_mul_apply, ← binaryFormRep_op_mul_apply, ← binaryFormRep_op_mul_apply,
      hadj_mul, ← mul_smul, ← mul_smul]

/-- Atkin–Lehner operators for coprime divisors `Q` and `Q'` commute on `Γ₀(N)`. -/
theorem commute_atkinLehnerSymbolGamma0_of_coprime (R : Type*) [CommRing R] (w : ℕ)
    {N Q Q' : ℕ} (hQ : 0 < Q) (hQ' : 0 < Q') (hQN : Q ∣ N) (hQ'N : Q' ∣ N)
    (hQQ' : Nat.Coprime Q Q') {M M' : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsAtkinLehnerMatrix N Q M) (h' : IsAtkinLehnerMatrix N Q' M') :
    Commute (atkinLehnerSymbolGamma0 R w hQ hQN h)
      (atkinLehnerSymbolGamma0 R w hQ' hQ'N h') := by
  have hQQ'N : Q * Q' ∣ N := hQQ'.mul_dvd_of_dvd_of_dvd hQN hQ'N
  obtain ⟨γ, hγ, hmul⟩ := (h'.mul (mul_comm Q Q' ▸ hQQ'N) h).exists_mem_Gamma0_eq_mul_left
    (Nat.mul_pos hQ' hQ).ne' (mul_comm Q Q' ▸ hQQ'N)
    (by simpa [mul_comm Q' Q] using h.mul hQQ'N h')
  have hGL : alGL hQ h * alGL hQ' h' =
      ⟨mapGL ℚ γ, mapGL_mem_intEntries 2 γ⟩ * (alGL hQ' h' * alGL hQ h) := Subtype.ext <|
    Units.ext <| by simp only [Submonoid.coe_mul, Units.val_mul, coe_atkinLehnerGLRat,
      coe_mapGL_int, ← Matrix.map_mul_intCast, hmul]
  rw [commute_iff_eq]; refine Coinvariants.hom_ext (LinearMap.ext fun x ↦ ?_)
  simp only [LinearMap.comp_apply, mul_apply_eq_comp]
  rw [atkinLehnerSymbolGamma0_mk, atkinLehnerSymbolGamma0_mk, atkinLehnerSymbolGamma0_mk,
    atkinLehnerSymbolGamma0_mk, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
    hGL, map_mul, mul_apply_eq_comp, symbolIntRep_mapGL]
  exact Coinvariants.mk_self_apply _ (⟨γ, hγ⟩ : Gamma0 N) _

private lemma toHomUnits_atkinLehner_conj {N Q : ℕ} (hQ : 0 < Q) (hQN : Q ∣ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (h : IsAtkinLehnerMatrix N Q M) {γ δ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) (hδ : δ ∈ Gamma0 N)
    (hmul : M * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * M) :
    (Gamma0Map N).toHomUnits ⟨δ, hδ⟩ =
      (h.isExactDivisor hQ.ne' hQN).unitsInvPart ((Gamma0Map N).toHomUnits ⟨γ, hγ⟩) := by
  have hinv := h.toHomUnits_gamma0Map_of_mul_eq_mul hQ.ne' hQN hδ hγ hmul.symm
  simpa [Nat.IsExactDivisor.unitsInvPart_unitsInvPart] using
    (congrArg (h.isExactDivisor hQ.ne' hQN).unitsInvPart hinv).symm

private lemma atkinLehner_norm_Gamma1 {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ} (hQ : 0 < Q)
    (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M) : NormBy (Gamma1 N) (alGL hQ h) := fun γ ↦ by
  obtain ⟨δ, hδ, hmul⟩ := h.exists_mem_Gamma0_mul_eq_mul_left hQN (Gamma1_in_Gamma0 N γ.2)
  have hδlabel : (Gamma0Map N).toHomUnits ⟨δ, hδ⟩ = 1 := by
    rw [toHomUnits_atkinLehner_conj hQ hQN h (Gamma1_in_Gamma0 N γ.2) hδ hmul,
      (mem_Gamma1_iff_toHomUnits_eq_one ⟨γ.1, Gamma1_in_Gamma0 N γ.2⟩).mp γ.2, map_one]
  exact ⟨⟨δ, (mem_Gamma1_iff_toHomUnits_eq_one ⟨δ, hδ⟩).mpr hδlabel⟩, mul_alGL_eq hQ h hmul⟩

/-- The Atkin–Lehner operator `W_Q` on `ModularSymbols R (Gamma1 N) w`. -/
noncomputable def atkinLehnerSymbolGamma1 (R : Type*) [CommRing R] (w : ℕ) {N Q : ℕ}
    (hQ : 0 < Q) (hQN : Q ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ} (h : IsAtkinLehnerMatrix N Q M) :
    Module.End R (ModularSymbols R (Gamma1 N) w) :=
  liftIntSymbol R w (Gamma1 N) (alGL hQ h) (atkinLehner_norm_Gamma1 hQ hQN h)

/-- The Atkin–Lehner operator `W_Q` on `BoundarySymbols R (Gamma1 N) w`. -/
noncomputable def atkinLehnerBoundaryGamma1 (R : Type*) [CommRing R] (w : ℕ) {N Q : ℕ}
    (hQ : 0 < Q) (hQN : Q ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ} (h : IsAtkinLehnerMatrix N Q M) :
    Module.End R (BoundarySymbols R (Gamma1 N) w) :=
  liftIntBoundary R w (Gamma1 N) (alGL hQ h) (atkinLehner_norm_Gamma1 hQ hQN h)

theorem atkinLehnerSymbolGamma1_symbol {R : Type*} [CommRing R] {w N Q : ℕ}
    (hQ : 0 < Q) (hQN : Q ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ} (h : IsAtkinLehnerMatrix N Q M)
    (α β : OnePoint ℚ) (P : homogeneousSubmodule (Fin 2) R w) :
    atkinLehnerSymbolGamma1 R w hQ hQN h (symbol (Gamma1 N) α β P) =
      symbol (Gamma1 N) (atkinLehnerGLRat hQ h • α) (atkinLehnerGLRat hQ h • β)
        (binaryFormRep R w (op (adjugate M)) P) := by
  rw [symbol_apply, atkinLehnerSymbolGamma1, liftIntSymbol, Coinvariants.lift_mk,
    LinearMap.comp_apply, mk_symbolIntRep_tmul, intMatrix_alGL]

@[simp] theorem atkinLehnerBoundaryGamma1_boundaryCusp {R : Type*} [CommRing R] {w N Q : ℕ}
    (hQ : 0 < Q) (hQN : Q ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ} (h : IsAtkinLehnerMatrix N Q M)
    (α : OnePoint ℚ) (P : homogeneousSubmodule (Fin 2) R w) :
    atkinLehnerBoundaryGamma1 R w hQ hQN h (boundaryCusp (Gamma1 N) α P) =
      boundaryCusp (Gamma1 N) (atkinLehnerGLRat hQ h • α)
        (binaryFormRep R w (op (adjugate M)) P) := by
  rw [boundaryCusp_apply, atkinLehnerBoundaryGamma1, liftIntBoundary, Coinvariants.lift_mk,
    LinearMap.comp_apply, mk_boundaryIntRep_tmul, intMatrix_alGL]

theorem boundaryMap_atkinLehnerSymbolGamma1 {R : Type*} [CommRing R] {w N Q : ℕ}
    (hQ : 0 < Q) (hQN : Q ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ} (h : IsAtkinLehnerMatrix N Q M)
    (x : ModularSymbols R (Gamma1 N) w) :
    boundaryMap R (Gamma1 N) w (atkinLehnerSymbolGamma1 R w hQ hQN h x) =
      atkinLehnerBoundaryGamma1 R w hQ hQN h (boundaryMap R (Gamma1 N) w x) :=
  boundaryMap_liftIntSymbol x

theorem atkinLehnerSymbolGamma1_mem_cuspidal {R : Type*} [CommRing R] {w N Q : ℕ}
    (hQ : 0 < Q) (hQN : Q ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ} (h : IsAtkinLehnerMatrix N Q M)
    {x : ModularSymbols R (Gamma1 N) w} (hx : x ∈ CuspidalModularSymbols R (Gamma1 N) w) :
    atkinLehnerSymbolGamma1 R w hQ hQN h x ∈ CuspidalModularSymbols R (Gamma1 N) w := by
  rw [mem_cuspidalModularSymbols_iff, boundaryMap_atkinLehnerSymbolGamma1,
    mem_cuspidalModularSymbols_iff.mp hx, map_zero]

/-- On `ModularSymbols R (Gamma1 N) w`, `W_Q ∘ ⟨d⟩ = ⟨ι_Q d⟩ ∘ W_Q`, where `ι_Q` inverts `d`
modulo `Q` and fixes it modulo `N / Q`. -/
theorem atkinLehnerSymbolGamma1_comp_diamondSymbol (R : Type*) [CommRing R] (w : ℕ)
    {N Q : ℕ} [NeZero N] (hQ : 0 < Q) (hQN : Q ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsAtkinLehnerMatrix N Q M) (d : (ZMod N)ˣ) :
    (atkinLehnerSymbolGamma1 R w hQ hQN h).comp (diamondSymbol R w N d) =
      (diamondSymbol R w N ((h.isExactDivisor hQ.ne' hQN).unitsInvPart d)).comp
        (atkinLehnerSymbolGamma1 R w hQ hQN h) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  obtain ⟨δ, hδ, hmul⟩ := h.exists_mem_Gamma0_mul_eq_mul_left hQN g.2
  have hδlabel : (Gamma0Map N).toHomUnits ⟨δ, hδ⟩ =
      (h.isExactDivisor hQ.ne' hQN).unitsInvPart d := by
    rw [toHomUnits_atkinLehner_conj hQ hQN h g.2 hδ hmul, hg]
  refine Coinvariants.hom_ext (LinearMap.ext fun x ↦ ?_); simp only [LinearMap.comp_apply]
  have hmk (y) : atkinLehnerSymbolGamma1 R w hQ hQN h (Coinvariants.mk _ y) =
      Coinvariants.mk _ (symbolIntRep R w (alGL hQ h) y) := by
    rw [atkinLehnerSymbolGamma1, liftIntSymbol, Coinvariants.lift_mk, LinearMap.comp_apply]
  rw [diamondSymbol_mk g hg, hmk, hmk, diamondSymbol_mk ⟨δ, hδ⟩ hδlabel, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_alGL_eq hQ h hmul]

end AtkinLehner
section NonVacuityWitnesses
/-- Non-vacuity witness for coprime multiplicativity and commutativity of `T_2` and `T_3`. -/
theorem witness_heckeT2_T3_eq_T6 (R : Type*) [CommRing R] (w N : ℕ) [NeZero N] :
    heckeTSymbol R w N 2 * heckeTSymbol R w N 3 = heckeTSymbol R w N 6 ∧
      Commute (heckeTSymbol R w N 2) (heckeTSymbol R w N 3) ∧
      heckeTSymbolGamma0 R w N 2 * heckeTSymbolGamma0 R w N 3 = heckeTSymbolGamma0 R w N 6 ∧
      Commute (heckeTSymbolGamma0 R w N 2) (heckeTSymbolGamma0 R w N 3) ∧
      heckeTBoundary R w N 2 * heckeTBoundary R w N 3 = heckeTBoundary R w N 6 ∧
      Commute (heckeTBoundary R w N 2) (heckeTBoundary R w N 3) :=
  ⟨(heckeTSymbol_mul_of_coprime N (by decide : Nat.Coprime 2 3)).symm, commute_heckeTSymbol 2 3,
    (heckeTSymbolGamma0_mul_of_coprime (by decide : Nat.Coprime 2 3)).symm,
    commute_heckeTSymbolGamma0 2 3,
    (heckeTBoundary_mul_of_coprime (by decide : Nat.Coprime 2 3)).symm, commute_heckeTBoundary 2 3⟩

/-- Non-vacuity witness instantiating the `±1` star eigenspace splitting over `ℤ[1/2]`. -/
theorem witness_starInvolution_isCompl_localization_two (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) (w : ℕ) :
    IsCompl (modularSymbolsPlus (Localization.Away (2 : ℤ)) Γ hΓ w)
        (modularSymbolsMinus (Localization.Away (2 : ℤ)) Γ hΓ w) ∧
      cuspidalModularSymbolsPlus (Localization.Away (2 : ℤ)) Γ hΓ w ⊔
          cuspidalModularSymbolsMinus (Localization.Away (2 : ℤ)) Γ hΓ w =
        CuspidalModularSymbols (Localization.Away (2 : ℤ)) Γ w := by
  have hunit : IsUnit (2 : Localization.Away (2 : ℤ)) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (R := ℤ)
      (S := Localization.Away (2 : ℤ)) 2
  let _ : Invertible (2 : Localization.Away (2 : ℤ)) := hunit.invertible
  exact ⟨isCompl_modularSymbolsPlus_minus _ Γ hΓ w, sup_cuspidalModularSymbolsPlus_minus _ Γ hΓ w⟩
end NonVacuityWitnesses

end ModularForm.ModularSymbols
