/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ManinShokurovModularSymbols.BoundaryExactSequence
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjJ
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Coset
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeCosets
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hecke.Commutation

/-!
# Hecke Operators on Boundary Symbols, the Star Involution, and Heilbronn–Merel Matrices

This module develops Hecke operators on `BoundarySymbols R Γ w`, proves equivariance of the
boundary map `boundaryMap R Γ w` under Hecke correspondences (yielding Hecke invariance of
`CuspidalModularSymbols`), establishes the `p ≡ 1 [MOD N]` eigenvalue formula on weight-zero
boundary symbols, constructs the star involution (`±1` eigenspaces and Hecke commutation),
defines Heilbronn–Merel matrices and Merel's condition `(C_n)` with a full proof for `H_n`,
introduces `heckeTSymbolGamma0` on `ModularSymbols R (Gamma0 N) w` with star commutation, and
provides concrete witnesses for `heilbronnMatrices 2` and `heckeTBoundary ℚ 0 5 11`.

## Main definitions

* `ModularForm.ModularSymbols.boundaryIntRep` and `ModularForm.ModularSymbols.heckeBoundary`:
  the action of integral matrices on `R[ℙ¹(ℚ)] ⊗ Sym^w(R²)` and the induced Hecke operator on
  `BoundarySymbols`.
* `ModularForm.ModularSymbols.heckeTBoundary`: the `n`-th Hecke operator on
  `BoundarySymbols R (Gamma1 N) w`.
* `ModularForm.ModularSymbols.starInvolution` and
  `ModularForm.ModularSymbols.starBoundaryInvolution`: the star involution induced by
  `diag(-1, 1)` when `conjJ Γ ≤ Γ`, with eigenspaces `modularSymbolsPlus`,
  `modularSymbolsMinus`, `cuspidalModularSymbolsPlus`, `cuspidalModularSymbolsMinus`.
* `ModularForm.ModularSymbols.IsHeilbronnMerel`, `ModularForm.ModularSymbols.heilbronnMatrices`,
  and `ModularForm.ModularSymbols.IsMerelConditionC`: Heilbronn–Merel matrices and Merel's
  condition `(C_n)`.
-/

public section

open DoubleCoset HeckeRing.GL2 HeckeRing.GLn Matrix MulOpposite MvPolynomial OnePoint
open Representation TensorProduct
open Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open TauCeti TauCeti.ModularSymbols
open scoped MatrixGroups MonoidAlgebra Pointwise

namespace ModularForm.ModularSymbols

section BoundaryHecke

variable (R : Type*) [CommRing R] (w : ℕ)

/-- The action of integral matrices `intEntries 2` on `R[ℙ¹(ℚ)] ⊗[R] Sym^w(R²)`:
`δ · (D ⊗ P) = δD ⊗ (P ∣ adj δ)`. -/
noncomputable def boundaryIntRep :
    Representation R (intEntries 2) (R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w) :=
  Representation.tprod
    ((ofMulAction R (GL (Fin 2) ℚ) (OnePoint ℚ)).comp (intEntries 2).subtype)
    ((binaryFormAdjugateRep R w).comp (intMatrix 2))

variable {R w}

@[simp]
theorem boundaryIntRep_tmul (δ : intEntries 2) (D : R[OnePoint ℚ])
    (P : homogeneousSubmodule (Fin 2) R w) :
    boundaryIntRep R w δ (D ⊗ₜ P) =
      ofMulAction R (GL (Fin 2) ℚ) (OnePoint ℚ) δ D ⊗ₜ
        binaryFormAdjugateRep R w (intMatrix 2 δ) P := by
  simp [boundaryIntRep]

@[simp]
theorem boundaryIntRep_mapGL (γ : SL(2, ℤ)) :
    boundaryIntRep R w ⟨mapGL ℚ γ, mapGL_mem_intEntries 2 γ⟩ =
      (divisorRep R).tprod (binaryFormSLRep R w) γ := by
  refine TensorProduct.ext' fun D P ↦ ?_
  induction D using MonoidAlgebra.induction_linear with
  | zero => simp
  | add D₁ D₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
  | single α r =>
    simp [boundaryIntRep, divisorRep_single, ofMulAction_single, intMatrix_mapGL,
      binaryFormAdjugateRep_coe]

theorem mk_boundaryIntRep_tmul (Γ : Subgroup SL(2, ℤ)) (δ : intEntries 2) (α : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    (Coinvariants.mk _ : R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
        BoundarySymbols R Γ w)
        (boundaryIntRep R w δ (MonoidAlgebra.single α (1 : R) ⊗ₜ P)) =
      boundaryCusp Γ ((δ : GL (Fin 2) ℚ) • α)
        (binaryFormRep R w (op (adjugate (intMatrix 2 δ))) P) := by
  rw [boundaryIntRep_tmul, ofMulAction_single, binaryFormAdjugateRep_apply, boundaryCusp_apply]

theorem mk_comp_boundaryIntRep_of_mem (Γ₁ : Subgroup SL(2, ℤ)) {γ : GL (Fin 2) ℚ}
    (hγ : γ ∈ Γ₁.map (mapGL ℚ)) :
    (Coinvariants.mk _ : R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
        BoundarySymbols R Γ₁ w) ∘ₗ
        boundaryIntRep R w ⟨γ, map_mapGL_le_intEntries 2 Γ₁ hγ⟩ =
      Coinvariants.mk _ := by
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hγ
  rw [boundaryIntRep_mapGL]
  refine LinearMap.ext fun x ↦ ?_
  exact Coinvariants.mk_self_apply _ (⟨g, hg⟩ : Γ₁) x

theorem mk_boundaryIntRep_eq_of_rightCoset_eq (Γ₁ : Subgroup SL(2, ℤ))
    {δ₁ δ₂ : GL (Fin 2) ℚ} (h₁ : δ₁ ∈ intEntries 2)
    (h : op δ₁ • (Γ₁.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
      op δ₂ • (Γ₁.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (x : R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w) :
    (Coinvariants.mk _ : R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
        BoundarySymbols R Γ₁ w) (boundaryIntRep R w ⟨δ₁, h₁⟩ x) =
      Coinvariants.mk _
        (boundaryIntRep R w ⟨δ₂, mem_intEntries_of_rightCoset_eq 2 h₁ h⟩ x) :=
  LinearMap.congr_fun (Representation.comp_eq_of_rightCoset_eq (boundaryIntRep R w)
    (map_mapGL_le_intEntries 2 Γ₁) (fun _ hγ ↦ mk_comp_boundaryIntRep_of_mem Γ₁ hγ) h₁
    (mem_intEntries_of_rightCoset_eq 2 h₁ h) h) x

section DoubleCoset

variable (Γ₁ Γ₂ : Subgroup SL(2, ℤ)) {Δ : Submonoid (GL (Fin 2) ℚ)}
  (D : HeckeCoset Δ (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)))
  (hD : (D.out : GL (Fin 2) ℚ) ∈ intEntries 2)
  [Finite (DecompQuotient (Γ₂.map (mapGL ℚ)) (Γ₁.map (mapGL ℚ)) (D.out : GL (Fin 2) ℚ)⁻¹)]

/-- Local finiteness instance for double-coset decomposition quotients on boundary symbols. -/
noncomputable local instance instFintypeDecompQuotientBoundary :
    Fintype (DecompQuotient (Γ₂.map (mapGL ℚ)) (Γ₁.map (mapGL ℚ)) (D.out : GL (Fin 2) ℚ)⁻¹) :=
  Fintype.ofFinite _

/-- The Hecke operator of a double coset `D` on `BoundarySymbols`. -/
noncomputable def heckeBoundary : BoundarySymbols R Γ₂ w →ₗ[R] BoundarySymbols R Γ₁ w :=
  Coinvariants.lift _
    (HeckeCoset.heckeSum D (boundaryIntRep R w) hD (map_mapGL_le_intEntries 2 Γ₂)
      (Coinvariants.mk _ : R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
        BoundarySymbols R Γ₁ w))
    fun γ ↦ by
      have h := HeckeCoset.heckeSum_comp_of_mem D (boundaryIntRep R w) hD
        (map_mapGL_le_intEntries 2 Γ₂) (map_mapGL_le_intEntries 2 Γ₁)
        (fun _ hγ ↦ mk_comp_boundaryIntRep_of_mem Γ₁ hγ) (Subgroup.mem_map_of_mem (mapGL ℚ) γ.2)
      rwa [boundaryIntRep_mapGL] at h

theorem heckeBoundary_mk_eq_heckeSum
    (x : R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w) :
    heckeBoundary Γ₁ Γ₂ D hD (Coinvariants.mk _ x) =
      HeckeCoset.heckeSum D (boundaryIntRep R w) hD (map_mapGL_le_intEntries 2 Γ₂)
        (Coinvariants.mk _ : R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
          BoundarySymbols R Γ₁ w) x := by
  rw [heckeBoundary]
  exact Coinvariants.lift_mk _ _ _ x

theorem heckeBoundary_mk (x : R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w) :
    heckeBoundary Γ₁ Γ₂ D hD (Coinvariants.mk _ x) =
      ∑ v, (Coinvariants.mk _ : R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
        BoundarySymbols R Γ₁ w)
        (boundaryIntRep R w ⟨rightCosetRep D v, rightCosetRep_mem D hD
          (map_mapGL_le_intEntries 2 Γ₂) v⟩ x) := by
  rw [heckeBoundary_mk_eq_heckeSum, HeckeCoset.heckeSum_apply]

theorem heckeBoundary_boundaryCusp (α : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    heckeBoundary Γ₁ Γ₂ D hD (boundaryCusp Γ₂ α P) =
      ∑ v, boundaryCusp Γ₁ (rightCosetRep D v • α)
        (binaryFormRep R w (op (adjugate (intMatrix 2
          ⟨rightCosetRep D v, rightCosetRep_mem D hD (map_mapGL_le_intEntries 2 Γ₂) v⟩))) P) := by
  rw [boundaryCusp_apply, heckeBoundary_mk]
  exact Finset.sum_congr rfl fun v _ ↦ mk_boundaryIntRep_tmul Γ₁ _ α P

theorem heckeBoundary_boundaryCusp_eq_sum_of_rightCosets {ι : Type*} [Fintype ι]
    (a : ι → GL (Fin 2) ℚ) (A : ι → Matrix (Fin 2) (Fin 2) ℤ)
    (hA : ∀ i, (a i : Matrix (Fin 2) (Fin 2) ℚ) = (A i).map (Int.cast : ℤ → ℚ))
    (hcover : doubleCoset (D.out : GL (Fin 2) ℚ) (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)) =
      ⋃ i, op (a i) • (Γ₁.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦ op (a i) • (Γ₁.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (α : OnePoint ℚ) (P : homogeneousSubmodule (Fin 2) R w) :
    heckeBoundary Γ₁ Γ₂ D hD (boundaryCusp Γ₂ α P) =
      ∑ i, boundaryCusp Γ₁ (a i • α) (binaryFormRep R w (op (adjugate (A i))) P) := by
  have ha : ∀ i, a i ∈ intEntries 2 := fun i ↦
    (mem_intEntries 2).mpr ((hasIntEntries_iff 2).mpr ⟨A i, hA i⟩)
  rw [boundaryCusp_apply, heckeBoundary_mk_eq_heckeSum,
    HeckeCoset.heckeSum_eq_sum_of_rightCosets D (boundaryIntRep R w) hD
      (map_mapGL_le_intEntries 2 Γ₂) (map_mapGL_le_intEntries 2 Γ₁)
      (fun _ hγ ↦ mk_comp_boundaryIntRep_of_mem Γ₁ hγ) a ha hcover hinj,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.comp_apply, mk_boundaryIntRep_tmul, (intMatrix_eq_iff 2).mpr (hA i)]

/-- `boundaryMap` intertwines `heckeSymbol` and `heckeBoundary`. -/
theorem boundaryMap_comp_heckeSymbol :
    boundaryMap R Γ₁ w ∘ₗ heckeSymbol Γ₁ Γ₂ D hD =
      heckeBoundary Γ₁ Γ₂ D hD ∘ₗ boundaryMap R Γ₂ w := by
  refine LinearMap.ext fun x ↦ ?_
  have hx : x ∈ Submodule.span R (Set.range fun p : OnePoint ℚ × OnePoint ℚ ×
      homogeneousSubmodule (Fin 2) R w ↦ symbol Γ₂ p.1 p.2.1 p.2.2) := by
    rw [span_symbol_eq_top]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨α, β, P⟩, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, heckeSymbol_symbol, map_sum,
      boundaryMap_symbol, map_sub, heckeBoundary_boundaryCusp, heckeBoundary_boundaryCusp,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [boundaryMap_symbol]
  · simp
  · intro u v _ _ hu hv
    simp only [LinearMap.comp_apply] at hu hv ⊢
    rw [map_add, map_add, map_add, map_add, hu, hv]
  · intro r u _ hu
    simp only [LinearMap.comp_apply] at hu ⊢
    rw [_root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul, hu]

theorem boundaryMap_heckeSymbol (x : ModularSymbols R Γ₂ w) :
    boundaryMap R Γ₁ w (heckeSymbol Γ₁ Γ₂ D hD x) =
      heckeBoundary Γ₁ Γ₂ D hD (boundaryMap R Γ₂ w x) :=
  LinearMap.congr_fun (boundaryMap_comp_heckeSymbol Γ₁ Γ₂ D hD) x

theorem heckeSymbol_mem_cuspidalModularSymbols {x : ModularSymbols R Γ₂ w}
    (hx : x ∈ CuspidalModularSymbols R Γ₂ w) :
    heckeSymbol Γ₁ Γ₂ D hD x ∈ CuspidalModularSymbols R Γ₁ w := by
  rw [mem_cuspidalModularSymbols_iff, boundaryMap_heckeSymbol,
    mem_cuspidalModularSymbols_iff.mp hx, map_zero]

end DoubleCoset

end BoundaryHecke

section Gamma1Boundary

variable (R : Type*) [CommRing R] (w N n : ℕ) [NeZero N]

/-- The `n`-th Hecke operator on `BoundarySymbols R (Gamma1 N) w`. -/
noncomputable def heckeTBoundary : Module.End R (BoundarySymbols R (Gamma1 N) w) :=
  heckeBoundary (Gamma1 N) (Gamma1 N) (diagCosetGamma1 N n)
    (Delta0_le_intEntries N (diagCosetGamma1 N n).out.2)

theorem heckeTBoundary_def :
    heckeTBoundary R w N n =
      heckeBoundary (Gamma1 N) (Gamma1 N) (diagCosetGamma1 N n)
        (Delta0_le_intEntries N (diagCosetGamma1 N n).out.2) := by
  rw [heckeTBoundary]

theorem boundaryMap_heckeTSymbol [NeZero n] (x : ModularSymbols R (Gamma1 N) w) :
    boundaryMap R (Gamma1 N) w (heckeTSymbol R w N n x) =
      heckeTBoundary R w N n (boundaryMap R (Gamma1 N) w x) := by
  rw [heckeTSymbol_def, heckeTBoundary_def, boundaryMap_heckeSymbol]

theorem heckeTSymbol_mem_cuspidalModularSymbols [NeZero n] {x : ModularSymbols R (Gamma1 N) w}
    (hx : x ∈ CuspidalModularSymbols R (Gamma1 N) w) :
    heckeTSymbol R w N n x ∈ CuspidalModularSymbols R (Gamma1 N) w := by
  rw [heckeTSymbol_def]
  exact heckeSymbol_mem_cuspidalModularSymbols _ _ _ _ hx

end Gamma1Boundary

section PrimeBoundaryModEq

private lemma cuspOrbitMk_mat_smul_eq_of_modEq {N p : ℕ} [NeZero N] (hp : p.Prime)
    (hmod : p ≡ 1 [MOD N]) (γM : GL (Fin 2) ℚ) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hγM : (γM : Matrix (Fin 2) (Fin 2) ℚ) = M.map (Int.cast : ℤ → ℚ))
    (hdetM : M.det = (p : ℤ))
    (hM10 : ((M 1 0 : ℤ) : ZMod N) = 0)
    (hM00 : ((M 0 0 : ℤ) : ZMod N) = 1)
    (hM11 : ((M 1 1 : ℤ) : ZMod N) = 1)
    (g : SL(2, ℤ)) :
    cuspOrbitMk (Gamma1 N) (γM • (mapGL ℚ g • (∞ : OnePoint ℚ))) =
      cuspOrbitMk (Gamma1 N) (mapGL ℚ g • ∞) := by
  let a' : ℤ := M 0 0 * g 0 0 + M 0 1 * g 1 0
  let c' : ℤ := M 1 0 * g 0 0 + M 1 1 * g 1 0
  let d : ℤ := Int.gcd a' c'
  have hd_dvd_p : d ∣ (p : ℤ) := by
    have h1 : d ∣ a' := Int.gcd_dvd_left a' c'
    have h2 : d ∣ c' := Int.gcd_dvd_right a' c'
    have hdet := g.det_coe
    rw [Matrix.det_fin_two] at hdet
    rw [Matrix.det_fin_two] at hdetM
    have hcomb : (p : ℤ) =
        (g 1 1 * M 1 1 + g 0 1 * M 1 0) * a' - (g 1 1 * M 0 1 + g 0 1 * M 0 0) * c' := by
      dsimp only [a', c']
      calc
        (p : ℤ) = (p : ℤ) * 1 := (mul_one _).symm
        _ = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (g 0 0 * g 1 1 - g 0 1 * g 1 0) := by
            rw [hdetM, hdet]
        _ = (g 1 1 * M 1 1 + g 0 1 * M 1 0) * (M 0 0 * g 0 0 + M 0 1 * g 1 0) -
              (g 1 1 * M 0 1 + g 0 1 * M 0 0) * (M 1 0 * g 0 0 + M 1 1 * g 1 0) := by ring
    rw [hcomb]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  have hd_pos : 0 < d := by
    by_contra hle
    have hd0 : d = 0 := by omega
    rw [hd0, zero_dvd_iff] at hd_dvd_p
    exact hp.ne_zero (Int.natCast_eq_zero.mp hd_dvd_p)
  have hd_val : d = 1 ∨ d = (p : ℤ) := by
    have hd_nat_dvd : d.natAbs ∣ p := Int.natCast_dvd_natCast.mp (Int.natAbs_dvd.mpr hd_dvd_p)
    rcases (Nat.dvd_prime hp).mp hd_nat_dvd with h1 | hp'
    · left; omega
    · right; omega
  have hcol : a' = d * (a' / d) ∧ c' = d * (c' / d) :=
    ⟨(Int.mul_ediv_cancel' (Int.gcd_dvd_left a' c')).symm,
      (Int.mul_ediv_cancel' (Int.gcd_dvd_right a' c')).symm⟩
  have hcop : IsCoprime (a' / d) (c' / d) := by
    have hbez := Int.gcd_eq_gcd_ab a' c'
    refine ⟨a'.gcdA c', a'.gcdB c', ?_⟩
    have hxy' : d * (a'.gcdA c' * (a' / d) + a'.gcdB c' * (c' / d)) = d * 1 := by
      calc
        d * (a'.gcdA c' * (a' / d) + a'.gcdB c' * (c' / d))
          = a'.gcdA c' * (d * (a' / d)) + a'.gcdB c' * (d * (c' / d)) := by ring
        _ = a'.gcdA c' * a' + a'.gcdB c' * c' := by rw [← hcol.1, ← hcol.2]
        _ = a' * a'.gcdA c' + c' * a'.gcdB c' := by ring
        _ = d * 1 := by rw [mul_one]; exact hbez.symm
    exact mul_left_cancel₀ hd_pos.ne' hxy'
  let u : SL(2, ℤ) :=
    ⟨!![a' / d, -Int.gcdB (a' / d) (c' / d); c' / d, Int.gcdA (a' / d) (c' / d)], by
      have hgcd : (Int.gcd (a' / d) (c' / d) : ℤ) = 1 := by
        have h : (a' / d).gcd (c' / d) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
        exact_mod_cast h
      have hbez := Int.gcd_eq_gcd_ab (a' / d) (c' / d)
      rw [hgcd] at hbez
      rw [Matrix.det_fin_two_of]
      linarith⟩
  have husmul : mapGL ℚ u • (∞ : OnePoint ℚ) =
      γM • (mapGL ℚ g • (∞ : OnePoint ℚ)) := by
    have hu10_z : u 1 0 = c' / d := rfl
    have hu00_z : u 0 0 = a' / d := rfl
    have hu10 : ((mapGL ℚ u : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 =
        ((c' / d : ℤ) : ℚ) := by simp [hu10_z]
    have hu00 : ((mapGL ℚ u : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 =
        ((a' / d : ℤ) : ℚ) := by simp [hu00_z]
    have hmul10 : ((γM * mapGL ℚ g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = (c' : ℚ) := by
      rw [Matrix.GeneralLinearGroup.coe_mul, hγM, Matrix.mul_apply, Fin.sum_univ_two]
      simp [c']
    have hmul00 : ((γM * mapGL ℚ g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = (a' : ℚ) := by
      rw [Matrix.GeneralLinearGroup.coe_mul, hγM, Matrix.mul_apply, Fin.sum_univ_two]
      simp [a']
    rw [← mul_smul, OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite, hu10, hu00,
      hmul10, hmul00]
    have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_pos.ne'
    have hcdq : ((c' / d : ℤ) : ℚ) * (d : ℚ) = (c' : ℚ) := by
      exact_mod_cast (Int.ediv_mul_cancel (Int.gcd_dvd_right a' c'))
    have hadq : ((a' / d : ℤ) : ℚ) * (d : ℚ) = (a' : ℚ) := by
      exact_mod_cast (Int.ediv_mul_cancel (Int.gcd_dvd_left a' c'))
    by_cases hc0 : (c' : ℤ) = 0
    · have hcdiv0 : c' / d = 0 := by rw [hc0, Int.zero_ediv]
      rw [hcdiv0]
      simp [hc0]
    · have hcdne : ((c' / d : ℤ) : ℚ) ≠ 0 := by
        intro hz
        apply hc0
        have := congrArg (· * (d : ℚ)) hz
        rw [zero_mul, hcdq] at this
        exact Int.cast_eq_zero.mp this
      have hcne : (c' : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc0
      simp only [Int.cast_eq_zero, hc0, ↓reduceIte, hcdne]
      congr 1
      rw [← hadq, ← hcdq]
      field_simp
  rw [← husmul]
  apply (cuspOrbitSpaceEquiv (Gamma1 N)).injective
  rw [cuspOrbitSpaceEquiv_cuspOrbitMk_mapGL_smul_infty,
    cuspOrbitSpaceEquiv_cuspOrbitMk_mapGL_smul_infty,
    cuspOrbitOfSL2Z_Gamma1_eq_iff_gamma1CuspLabel, gamma1CuspLabel_eq_iff]
  left
  have hpZ : ((p : ℤ) : ZMod N) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff p 1 N).mpr hmod
    simpa using h
  have hdZ : (d : ZMod N) = 1 := by
    rcases hd_val with hd1 | hdp
    · rw [hd1]; simp
    · rw [hdp]; exact hpZ
  have h10_mod : ((g 1 0 : ℤ) : ZMod N) = ((u 1 0 : ℤ) : ZMod N) := by
    have hcZ : (c' : ZMod N) = ((g 1 0 : ℤ) : ZMod N) := by
      simp [c', hM10, hM11]
    have hd_mul : (d : ZMod N) * ((u 1 0 : ℤ) : ZMod N) = (c' : ZMod N) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod N) hcol.2.symm
    rw [hdZ, one_mul] at hd_mul
    rw [hd_mul, hcZ]
  have hu00_mod : ((u 0 0 : ℤ) : ZMod N) = ((g 0 0 + M 0 1 * g 1 0 : ℤ) : ZMod N) := by
    have haZ : (a' : ZMod N) = ((g 0 0 + M 0 1 * g 1 0 : ℤ) : ZMod N) := by
      simp [a', hM00]
    have hd_mul : (d : ZMod N) * ((u 0 0 : ℤ) : ZMod N) = (a' : ZMod N) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod N) hcol.1.symm
    rw [hdZ, one_mul, haZ] at hd_mul
    exact hd_mul
  refine ⟨h10_mod, ?_⟩
  let m : ℤ := Int.gcd (u 1 0) N
  have hm_u10 : m ∣ u 1 0 := Int.gcd_dvd_left (u 1 0) N
  have hm_N : m ∣ (N : ℤ) := Int.gcd_dvd_right (u 1 0) N
  have hm_g10 : m ∣ g 1 0 := by
    have hsub : (N : ℤ) ∣ u 1 0 - g 1 0 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h10_mod, sub_self]
    have := dvd_sub hm_u10 (dvd_trans hm_N hsub)
    simpa using this
  have hmod_u00 : m ∣ u 0 0 - g 0 0 := by
    have hsub : (N : ℤ) ∣ u 0 0 - (g 0 0 + M 0 1 * g 1 0) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hu00_mod, sub_self]
    have h1 : m ∣ u 0 0 - (g 0 0 + M 0 1 * g 1 0) := dvd_trans hm_N hsub
    have h2 : m ∣ M 0 1 * g 1 0 := dvd_mul_of_dvd_right hm_g10 _
    have heq : u 0 0 - g 0 0 = (u 0 0 - (g 0 0 + M 0 1 * g 1 0)) + M 0 1 * g 1 0 := by ring
    rw [heq]
    exact dvd_add h1 h2
  have hm_diff : m ∣ g 1 1 - u 1 1 := by
    have hdetu := u.det_coe
    have hdetg := g.det_coe
    rw [Matrix.det_fin_two] at hdetu hdetg
    have h1 : m ∣ u 0 0 * u 1 1 - 1 := by
      rw [show u 0 0 * u 1 1 - 1 = u 1 0 * u 0 1 by linarith]
      exact dvd_mul_of_dvd_left hm_u10 _
    have h2 : m ∣ g 0 0 * g 1 1 - 1 := by
      rw [show g 0 0 * g 1 1 - 1 = g 1 0 * g 0 1 by linarith]
      exact dvd_mul_of_dvd_left hm_g10 _
    have h3 : m ∣ u 0 0 * (g 1 1 - u 1 1) := by
      have hid : u 0 0 * (g 1 1 - u 1 1) =
          (u 0 0 - g 0 0) * g 1 1 + (g 0 0 * g 1 1 - 1) - (u 0 0 * u 1 1 - 1) := by ring
      rw [hid]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hmod_u00 _) h2) h1
    have hid2 : g 1 1 - u 1 1 =
        u 1 1 * (u 0 0 * (g 1 1 - u 1 1)) - u 0 1 * (u 1 0 * (g 1 1 - u 1 1)) := by
      linear_combination (g 1 1 - u 1 1) * (-hdetu)
    rw [hid2]
    exact dvd_sub (dvd_mul_of_dvd_right h3 _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hm_u10 _) _)
  obtain ⟨k, hk⟩ := hm_diff
  have hbez := Int.gcd_eq_gcd_ab (u 1 0) N
  refine ⟨(u 1 0).gcdA N * k, ?_⟩
  have hid : (g 1 1 : ℤ) - u 1 1 - (u 1 0).gcdA N * k * u 1 0 =
      (u 1 0).gcdB N * k * (N : ℤ) := by
    calc
      (g 1 1 : ℤ) - u 1 1 - (u 1 0).gcdA N * k * u 1 0
        = m * k - (u 1 0).gcdA N * k * u 1 0 := by rw [hk]
      _ = (u 1 0 * (u 1 0).gcdA N + (N : ℤ) * (u 1 0).gcdB N) * k -
            (u 1 0).gcdA N * k * u 1 0 := by rw [← hbez]
      _ = (u 1 0).gcdB N * k * (N : ℤ) := by ring
  have hdvd : (N : ℤ) ∣ (g 1 1 : ℤ) - (u 1 1 + (u 1 0).gcdA N * k * u 1 0) := by
    refine ⟨(u 1 0).gcdB N * k, ?_⟩
    linear_combination hid
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero] at hdvd
  simpa using hdvd

/-- For a prime `p ≡ 1 [MOD N]`, `T_p` acts as scalar multiplication by `p + 1` on weight-zero
boundary symbols for `Gamma1 N`. -/
theorem heckeTBoundary_zero_eq_add_one_smul_of_modEq {R : Type*} [CommRing R]
    {N p : ℕ} [NeZero N] (hp : p.Prime) (hmod : p ≡ 1 [MOD N]) :
    heckeTBoundary R 0 N p = ((p + 1 : ℕ) : R) • 1 := by
  have hpZ : ((p : ℤ) : ZMod N) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff p 1 N).mpr hmod
    simpa using h
  have hpN : Nat.Coprime p N := Nat.coprime_iff_gcd_eq_one.mpr (by simpa using hmod.gcd_eq)
  let σ : SL(2, ℤ) := gamma0Twist N p hpN
  have hσ10 : σ 1 0 = (N : ℤ) := gamma0Twist_apply_one_zero hpN
  have hσ11 : σ 1 1 = (p : ℤ) := gamma0Twist_apply_one_one hpN
  have hσ_mem : σ ∈ Gamma1 N := by
    refine mem_Gamma1_of_dvd_lowerRow ?_ ?_
    · rw [hσ10]
    · rw [hσ11, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, hpZ, sub_self]
  let A : Option (Fin p) → Matrix (Fin 2) (Fin 2) ℤ := fun i ↦
    match i with
    | Option.some b => !![1, (b : ℤ); 0, (p : ℤ)]
    | Option.none => (σ : Matrix (Fin 2) (Fin 2) ℤ) * !![(p : ℤ), 0; 0, 1]
  have hA : ∀ i, (primeRep σ p i : Matrix (Fin 2) (Fin 2) ℚ) = (A i).map (Int.cast : ℤ → ℚ) := by
    intro i
    rcases i with _ | b
    · rw [primeRep_none, Matrix.GeneralLinearGroup.coe_mul, coe_scaleRep p hp.pos]
      ext r c
      fin_cases r <;> fin_cases c <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [primeRep_some, coe_upperTriRep]
      ext r c
      fin_cases r <;> fin_cases c <;> simp [A]
  have hcover :=
    doubleCoset_out_diagCosetGamma1_eq_iUnion_rightCosets_of_prime (N := N) hp hσ10 hσ11
  have hinj := op_primeRep_smul_injective (σ := σ) (G := Gamma1 N) hp.one_lt
  have : NeZero p := ⟨hp.ne_zero⟩
  have hspan := span_boundaryCusp_eq_top (R := R) (Γ := Gamma1 N) (w := 0)
  refine LinearMap.ext fun y ↦ ?_
  have hy : y ∈ Submodule.span R (Set.range fun x : OnePoint ℚ ×
      homogeneousSubmodule (Fin 2) R 0 ↦ boundaryCusp (Gamma1 N) x.1 x.2) := by
    rw [hspan]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨⟨α, P⟩, rfl⟩
    dsimp only
    rw [heckeTBoundary_def, heckeBoundary_boundaryCusp_eq_sum_of_rightCosets _ _ _ _
      (primeRep σ p) A hA hcover hinj]
    have hterm : ∀ i : Option (Fin p),
        boundaryCusp (Gamma1 N) (primeRep σ p i • α)
            (binaryFormRep R 0 (op (adjugate (A i))) P) =
          boundaryCusp (Gamma1 N) α P := by
      intro i
      rw [binaryFormRep_zero_eq_one, one_apply_eq_self]
      obtain ⟨g, rfl⟩ := OnePoint.exists_mem_SL2 ℤ α
      have horb : cuspOrbitMk (Gamma1 N) (primeRep σ p i • mapGL ℚ g • ∞) =
          cuspOrbitMk (Gamma1 N) (mapGL ℚ g • ∞) := by
        rcases i with _ | b
        · rw [primeRep_none, mul_smul]
          have hs := cuspOrbitMk_mat_smul_eq_of_modEq hp hmod (scaleRep p)
            !![(p : ℤ), 0; 0, 1]
            (by rw [coe_scaleRep p hp.pos]; ext r c; fin_cases r <;> fin_cases c <;> simp)
            (by rw [Matrix.det_fin_two_of]; ring) (by simp) (by simpa using hpZ) (by simp) g
          obtain ⟨γ, hγ, hγα⟩ := (cuspOrbitMk_eq_iff (Gamma1 N) _ _).mp hs
          rw [cuspOrbitMk_eq_iff]
          refine ⟨γ * σ⁻¹, (Gamma1 N).mul_mem hγ ((Gamma1 N).inv_mem hσ_mem), ?_⟩
          rw [map_mul, map_inv, mul_smul, inv_smul_smul, hγα]
        · rw [primeRep_some]
          refine cuspOrbitMk_mat_smul_eq_of_modEq hp hmod (upperTriRep p b)
            !![1, (b : ℤ); 0, (p : ℤ)] (by simpa using hA (Option.some b)) ?_ ?_ ?_ ?_ g
          · rw [Matrix.det_fin_two_of]; ring
          · simp
          · simp
          · simpa using hpZ
      obtain ⟨γ, hγ, hγα⟩ := (cuspOrbitMk_eq_iff (Gamma1 N) _ _).mp horb
      have hbc := boundaryCusp_mapGL_smul (R := R) (Gamma1 N) hγ (primeRep σ p i • mapGL ℚ g • ∞) P
      rw [hγα, binaryFormRep_zero_eq_one, one_apply_eq_self] at hbc
      exact hbc.symm
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      LinearMap.smul_apply, one_apply_eq_self, Nat.cast_smul_eq_nsmul]
  · simp
  · intro u v _ _ hu hv
    rw [map_add, LinearMap.smul_apply, one_apply_eq_self, hu, hv, LinearMap.smul_apply,
      LinearMap.smul_apply, one_apply_eq_self, one_apply_eq_self, smul_add]
  · intro r u _ hu
    rw [_root_.map_smul, LinearMap.smul_apply, one_apply_eq_self, hu, LinearMap.smul_apply,
      one_apply_eq_self, smul_comm]

end PrimeBoundaryModEq

section StarInvolution

/-- The reflection matrix `diag(-1, 1) ∈ M₂(ℤ)`. -/
def starMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; 0, 1]

/-- The rational matrix `diag(-1, 1) ∈ GL₂(ℚ)`. -/
def starGL : GL (Fin 2) ℚ where
  val := !![-1, 0; 0, 1]
  inv := !![-1, 0; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem coe_starGL : (starGL : Matrix (Fin 2) (Fin 2) ℚ) = starMatrix.map (Int.cast : ℤ → ℚ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [starGL, starMatrix]

@[simp]
theorem starGL_mul_starGL : starGL * starGL = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [starGL, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem starMatrix_mul_starMatrix : starMatrix * starMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [starMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem map_starGL_eq_J :
    Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) starGL = UpperHalfPlane.J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [starGL, UpperHalfPlane.J]

@[simp]
theorem starGL_smul_infty : starGL • (∞ : OnePoint ℚ) = ∞ := by
  rw [OnePoint.smul_infty_eq_ite]
  simp [starGL]

@[simp]
theorem starGL_smul_coe (q : ℚ) : starGL • (q : OnePoint ℚ) = ((-q : ℚ) : OnePoint ℚ) := by
  have h10 : (starGL : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := by simp [starGL]
  have h11 : (starGL : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 1 := by simp [starGL]
  have h00 : (starGL : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = -1 := by simp [starGL]
  have h01 : (starGL : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 := by simp [starGL]
  rw [OnePoint.smul_some_eq_ite, h10, h11, h00, h01]
  simp

private lemma starGL_mul_mapGL_eq (γ : SL(2, ℤ)) :
    starGL * mapGL ℚ γ = mapGL ℚ (conjJ γ) * starGL := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [starGL, Matrix.SpecialLinearGroup.coe_conjJ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma starMatrix_mul_coe_inv_eq (γ : SL(2, ℤ)) :
    ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * starMatrix =
      starMatrix * (((conjJ γ)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [← conjJ_inv γ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [starMatrix, Matrix.SpecialLinearGroup.coe_conjJ, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]

private lemma ofMulAction_starGL_divisorRep (R : Type*) [CommRing R] (γ : SL(2, ℤ))
    (D : R[OnePoint ℚ]) :
    ofMulAction R (GL (Fin 2) ℚ) (OnePoint ℚ) starGL (divisorRep R γ D) =
      divisorRep R (conjJ γ) (ofMulAction R (GL (Fin 2) ℚ) (OnePoint ℚ) starGL D) := by
  induction D using MonoidAlgebra.induction_linear with
  | zero => simp
  | add D₁ D₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single α r =>
    rw [divisorRep_single, ofMulAction_single, ofMulAction_single, divisorRep_single, ← mul_smul,
      starGL_mul_mapGL_eq, mul_smul]

private noncomputable def starPreMap (R : Type*) [CommRing R] (w : ℕ) :
    degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
      degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w :=
  TensorProduct.map (degreeZeroGLRep R starGL) (binaryFormRep R w (op starMatrix))

private noncomputable def starBoundaryPreMap (R : Type*) [CommRing R] (w : ℕ) :
    R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
      R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w :=
  TensorProduct.map (ofMulAction R (GL (Fin 2) ℚ) (OnePoint ℚ) starGL)
    (binaryFormRep R w (op starMatrix))

/-- The star involution on `ModularSymbols R Γ w` induced by `diag(-1, 1)` when `conjJ Γ ≤ Γ`. -/
noncomputable def starInvolution (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) (w : ℕ) :
    ModularSymbols R Γ w →ₗ[R] ModularSymbols R Γ w :=
  Coinvariants.lift _ (Coinvariants.mk ((symbolRep R w).comp Γ.subtype) ∘ₗ starPreMap R w)
    fun γ ↦ by
      refine TensorProduct.ext' fun D P ↦ ?_
      simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, symbolRep_tmul,
        starPreMap, TensorProduct.map_tmul]
      have hD : degreeZeroGLRep R starGL (degreeZeroRep R (γ : SL(2, ℤ)) D) =
          degreeZeroRep R (conjJ (γ : SL(2, ℤ))) (degreeZeroGLRep R starGL D) := by
        apply Subtype.ext
        rw [degreeZeroRep_apply, coe_degreeZeroGLRep_apply, coe_degreeZeroGLRep_apply,
          ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, starGL_mul_mapGL_eq,
          map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, ← coe_degreeZeroGLRep_apply,
          ← coe_degreeZeroGLRep_apply, degreeZeroRep_apply]
      have hP : binaryFormRep R w (op starMatrix) (binaryFormSLRep R w (γ : SL(2, ℤ)) P) =
          binaryFormSLRep R w (conjJ (γ : SL(2, ℤ))) (binaryFormRep R w (op starMatrix) P) := by
        rw [binaryFormSLRep_apply, binaryFormSLRep_apply, ← binaryFormRep_op_mul_apply,
          ← binaryFormRep_op_mul_apply, starMatrix_mul_coe_inv_eq (γ : SL(2, ℤ))]
      rw [hD, hP, ← symbolRep_tmul]
      exact Coinvariants.mk_self_apply _ (⟨conjJ (γ : SL(2, ℤ)), hΓ γ γ.2⟩ : Γ) _

theorem starInvolution_symbol {R : Type*} [CommRing R] {Γ : Subgroup SL(2, ℤ)}
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {w : ℕ} (α β : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    starInvolution R Γ hΓ w (symbol Γ α β P) =
      symbol Γ (starGL • α) (starGL • β) (binaryFormRep R w (op starMatrix) P) := by
  rw [symbol_apply, starInvolution, Coinvariants.lift_mk, LinearMap.comp_apply, starPreMap,
    TensorProduct.map_tmul, degreeZeroGLRep_single_sub_single, symbol_apply]

theorem starInvolution_maninSymbol {R : Type*} [CommRing R] {Γ : Subgroup SL(2, ℤ)}
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {w : ℕ} (g : SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) R w) :
    starInvolution R Γ hΓ w (maninSymbol Γ g P) =
      maninSymbol Γ (conjJ g) (binaryFormRep R w (op starMatrix) P) := by
  rw [maninSymbol_apply, starInvolution_symbol, maninSymbol_apply, ← mul_smul, ← mul_smul,
    starGL_mul_mapGL_eq, mul_smul, mul_smul, starGL_smul_infty, starGL_smul_coe, neg_zero]

@[simp]
theorem starInvolution_comp_starInvolution {R : Type*} [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) (w : ℕ) :
    starInvolution R Γ hΓ w ∘ₗ starInvolution R Γ hΓ w = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  have hx : x ∈ Submodule.span R (Set.range fun p : OnePoint ℚ × OnePoint ℚ ×
      homogeneousSubmodule (Fin 2) R w ↦ symbol Γ p.1 p.2.1 p.2.2) := by
    rw [span_symbol_eq_top]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨α, β, P⟩, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, starInvolution_symbol, ← mul_smul,
      starGL_mul_starGL, one_smul, ← binaryFormRep_op_mul_apply,
      starMatrix_mul_starMatrix, op_one, map_one, one_apply_eq_self]
  · simp
  · intro u v _ _ hu hv
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hu hv ⊢
    rw [map_add, map_add, hu, hv]
  · intro r u _ hu
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hu ⊢
    rw [_root_.map_smul, _root_.map_smul, hu]

@[simp]
theorem starInvolution_starInvolution {R : Type*} [CommRing R] {Γ : Subgroup SL(2, ℤ)}
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {w : ℕ} (x : ModularSymbols R Γ w) :
    starInvolution R Γ hΓ w (starInvolution R Γ hΓ w x) = x :=
  LinearMap.congr_fun (starInvolution_comp_starInvolution Γ hΓ w) x

theorem starInvolution_involutive {R : Type*} [CommRing R] {Γ : Subgroup SL(2, ℤ)}
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) (w : ℕ) :
    Function.Involutive (starInvolution R Γ hΓ w) :=
  starInvolution_starInvolution hΓ

/-- The star involution on `BoundarySymbols R Γ w` induced by `diag(-1, 1)` when `conjJ Γ ≤ Γ`. -/
noncomputable def starBoundaryInvolution (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) (w : ℕ) :
    BoundarySymbols R Γ w →ₗ[R] BoundarySymbols R Γ w :=
  Coinvariants.lift _
    (Coinvariants.mk (((divisorRep R).tprod (binaryFormSLRep R w)).comp Γ.subtype) ∘ₗ
      starBoundaryPreMap R w)
    fun γ ↦ by
      refine TensorProduct.ext' fun D P ↦ ?_
      simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, tprod_apply,
        starBoundaryPreMap, TensorProduct.map_tmul]
      have hD : ofMulAction R (GL (Fin 2) ℚ) (OnePoint ℚ) starGL (divisorRep R (γ : SL(2, ℤ)) D) =
          divisorRep R (conjJ (γ : SL(2, ℤ)))
            (ofMulAction R (GL (Fin 2) ℚ) (OnePoint ℚ) starGL D) :=
        ofMulAction_starGL_divisorRep R (γ : SL(2, ℤ)) D
      have hP : binaryFormRep R w (op starMatrix) (binaryFormSLRep R w (γ : SL(2, ℤ)) P) =
          binaryFormSLRep R w (conjJ (γ : SL(2, ℤ))) (binaryFormRep R w (op starMatrix) P) := by
        rw [binaryFormSLRep_apply, binaryFormSLRep_apply, ← binaryFormRep_op_mul_apply,
          ← binaryFormRep_op_mul_apply, starMatrix_mul_coe_inv_eq (γ : SL(2, ℤ))]
      have hmk := Coinvariants.mk_self_apply
        (((divisorRep R).tprod (binaryFormSLRep R w)).comp Γ.subtype)
        (⟨conjJ (γ : SL(2, ℤ)), hΓ γ γ.2⟩ : Γ)
        (ofMulAction R (GL (Fin 2) ℚ) (OnePoint ℚ) starGL D ⊗ₜ
          binaryFormRep R w (op starMatrix) P)
      simp only [MonoidHom.comp_apply, tprod_apply, TensorProduct.map_tmul] at hmk
      rw [hD, hP]
      exact hmk

@[simp]
theorem starBoundaryInvolution_boundaryCusp {R : Type*} [CommRing R] {Γ : Subgroup SL(2, ℤ)}
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {w : ℕ} (α : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    starBoundaryInvolution R Γ hΓ w (boundaryCusp Γ α P) =
      boundaryCusp Γ (starGL • α) (binaryFormRep R w (op starMatrix) P) := by
  rw [boundaryCusp_apply, starBoundaryInvolution, Coinvariants.lift_mk, LinearMap.comp_apply,
    starBoundaryPreMap, TensorProduct.map_tmul, ofMulAction_single, boundaryCusp_apply]

theorem boundaryMap_starInvolution {R : Type*} [CommRing R] {Γ : Subgroup SL(2, ℤ)}
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {w : ℕ} (x : ModularSymbols R Γ w) :
    boundaryMap R Γ w (starInvolution R Γ hΓ w x) =
      starBoundaryInvolution R Γ hΓ w (boundaryMap R Γ w x) := by
  have hx : x ∈ Submodule.span R (Set.range fun p : OnePoint ℚ × OnePoint ℚ ×
      homogeneousSubmodule (Fin 2) R w ↦ symbol Γ p.1 p.2.1 p.2.2) := by
    rw [span_symbol_eq_top]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨α, β, P⟩, rfl⟩
    rw [starInvolution_symbol, boundaryMap_symbol, boundaryMap_symbol, map_sub,
      starBoundaryInvolution_boundaryCusp, starBoundaryInvolution_boundaryCusp]
  · simp
  · intro u v _ _ hu hv; rw [map_add, map_add, map_add, map_add, hu, hv]
  · intro r u _ hu; rw [_root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul, hu]

theorem starInvolution_mem_cuspidalModularSymbols {R : Type*} [CommRing R]
    {Γ : Subgroup SL(2, ℤ)} (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {w : ℕ}
    {x : ModularSymbols R Γ w} (hx : x ∈ CuspidalModularSymbols R Γ w) :
    starInvolution R Γ hΓ w x ∈ CuspidalModularSymbols R Γ w := by
  rw [mem_cuspidalModularSymbols_iff, boundaryMap_starInvolution,
    mem_cuspidalModularSymbols_iff.mp hx, map_zero]

/-- The `+1` eigenspace of `starInvolution` on `ModularSymbols R Γ w`. -/
noncomputable def modularSymbolsPlus (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) (w : ℕ) : Submodule R (ModularSymbols R Γ w) :=
  LinearMap.ker (starInvolution R Γ hΓ w - LinearMap.id)

/-- The `-1` eigenspace of `starInvolution` on `ModularSymbols R Γ w`. -/
noncomputable def modularSymbolsMinus (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) (w : ℕ) : Submodule R (ModularSymbols R Γ w) :=
  LinearMap.ker (starInvolution R Γ hΓ w + LinearMap.id)

/-- The `+1` eigenspace of `starInvolution` on `CuspidalModularSymbols R Γ w`. -/
noncomputable def cuspidalModularSymbolsPlus (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) (w : ℕ) : Submodule R (ModularSymbols R Γ w) :=
  CuspidalModularSymbols R Γ w ⊓ modularSymbolsPlus R Γ hΓ w

/-- The `-1` eigenspace of `starInvolution` on `CuspidalModularSymbols R Γ w`. -/
noncomputable def cuspidalModularSymbolsMinus (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) (w : ℕ) : Submodule R (ModularSymbols R Γ w) :=
  CuspidalModularSymbols R Γ w ⊓ modularSymbolsMinus R Γ hΓ w

theorem mem_modularSymbolsPlus_iff {R : Type*} [CommRing R] {Γ : Subgroup SL(2, ℤ)}
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {w : ℕ} {x : ModularSymbols R Γ w} :
    x ∈ modularSymbolsPlus R Γ hΓ w ↔ starInvolution R Γ hΓ w x = x := by
  rw [modularSymbolsPlus, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

theorem mem_modularSymbolsMinus_iff {R : Type*} [CommRing R] {Γ : Subgroup SL(2, ℤ)}
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {w : ℕ} {x : ModularSymbols R Γ w} :
    x ∈ modularSymbolsMinus R Γ hΓ w ↔ starInvolution R Γ hΓ w x = -x := by
  rw [modularSymbolsMinus, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]

theorem mem_cuspidalModularSymbolsPlus_iff {R : Type*} [CommRing R] {Γ : Subgroup SL(2, ℤ)}
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {w : ℕ} {x : ModularSymbols R Γ w} :
    x ∈ cuspidalModularSymbolsPlus R Γ hΓ w ↔
      x ∈ CuspidalModularSymbols R Γ w ∧ starInvolution R Γ hΓ w x = x := by
  rw [cuspidalModularSymbolsPlus, Submodule.mem_inf, mem_modularSymbolsPlus_iff]

theorem mem_cuspidalModularSymbolsMinus_iff {R : Type*} [CommRing R] {Γ : Subgroup SL(2, ℤ)}
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {w : ℕ} {x : ModularSymbols R Γ w} :
    x ∈ cuspidalModularSymbolsMinus R Γ hΓ w ↔
      x ∈ CuspidalModularSymbols R Γ w ∧ starInvolution R Γ hΓ w x = -x := by
  rw [cuspidalModularSymbolsMinus, Submodule.mem_inf, mem_modularSymbolsMinus_iff]

theorem isCompl_modularSymbolsPlus_minus (R : Type*) [CommRing R] [Invertible (2 : R)]
    (Γ : Subgroup SL(2, ℤ)) (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) (w : ℕ) :
    IsCompl (modularSymbolsPlus R Γ hΓ w) (modularSymbolsMinus R Γ hΓ w) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff]
    refine Submodule.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ by simp_all⟩
    rw [Submodule.mem_inf, mem_modularSymbolsPlus_iff, mem_modularSymbolsMinus_iff] at hx
    have h2 : (2 : R) • x = 0 := by
      calc
        (2 : R) • x = x + x := two_smul R x
        _ = x + -x := by conv_lhs => rhs; rw [← hx.1, hx.2]
        _ = 0 := add_neg_cancel _
    rw [Submodule.mem_bot, ← invOf_smul_smul (2 : R) x, h2, smul_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let xp : ModularSymbols R Γ w := ⅟(2 : R) • (x + starInvolution R Γ hΓ w x)
    let xm : ModularSymbols R Γ w := ⅟(2 : R) • (x - starInvolution R Γ hΓ w x)
    have hxp : xp ∈ modularSymbolsPlus R Γ hΓ w := by
      rw [mem_modularSymbolsPlus_iff]
      simp [xp, _root_.map_smul, map_add, starInvolution_starInvolution, add_comm]
    have hxm : xm ∈ modularSymbolsMinus R Γ hΓ w := by
      rw [mem_modularSymbolsMinus_iff]
      simp only [xm, _root_.map_smul, map_sub, starInvolution_starInvolution, ← smul_neg, neg_sub]
    have hsum : xp + xm = x := by
      rw [← smul_add, show (x + starInvolution R Γ hΓ w x) + (x - starInvolution R Γ hΓ w x) =
        (2 : R) • x by rw [two_smul R]; abel, invOf_smul_smul]
    rw [← hsum]
    exact Submodule.add_mem_sup hxp hxm

theorem disjoint_cuspidalModularSymbolsPlus_minus (R : Type*) [CommRing R] [Invertible (2 : R)]
    (Γ : Subgroup SL(2, ℤ)) (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) (w : ℕ) :
    Disjoint (cuspidalModularSymbolsPlus R Γ hΓ w) (cuspidalModularSymbolsMinus R Γ hΓ w) :=
  ((isCompl_modularSymbolsPlus_minus R Γ hΓ w).disjoint).mono inf_le_right inf_le_right

theorem sup_cuspidalModularSymbolsPlus_minus (R : Type*) [CommRing R] [Invertible (2 : R)]
    (Γ : Subgroup SL(2, ℤ)) (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) (w : ℕ) :
    cuspidalModularSymbolsPlus R Γ hΓ w ⊔ cuspidalModularSymbolsMinus R Γ hΓ w =
      CuspidalModularSymbols R Γ w := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  intro x hx
  let xp : ModularSymbols R Γ w := ⅟(2 : R) • (x + starInvolution R Γ hΓ w x)
  let xm : ModularSymbols R Γ w := ⅟(2 : R) • (x - starInvolution R Γ hΓ w x)
  have hxstar : starInvolution R Γ hΓ w x ∈ CuspidalModularSymbols R Γ w :=
    starInvolution_mem_cuspidalModularSymbols hΓ hx
  have hxp : xp ∈ cuspidalModularSymbolsPlus R Γ hΓ w := by
    refine Submodule.mem_inf.mpr ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ hx hxstar), ?_⟩
    rw [mem_modularSymbolsPlus_iff]
    simp [xp, _root_.map_smul, map_add, starInvolution_starInvolution, add_comm]
  have hxm : xm ∈ cuspidalModularSymbolsMinus R Γ hΓ w := by
    refine Submodule.mem_inf.mpr ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ hx hxstar), ?_⟩
    rw [mem_modularSymbolsMinus_iff]
    simp only [xm, _root_.map_smul, map_sub, starInvolution_starInvolution, ← smul_neg, neg_sub]
  have hsum : xp + xm = x := by
    rw [← smul_add, show (x + starInvolution R Γ hΓ w x) + (x - starInvolution R Γ hΓ w x) =
      (2 : R) • x by rw [two_smul R]; abel, invOf_smul_smul]
  rw [← hsum]
  exact Submodule.add_mem_sup hxp hxm

end StarInvolution

section StarHeckeCommutation

private lemma conjJ_mem_Gamma0 {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    conjJ γ ∈ Gamma0 N := by
  rw [mem_Gamma0_iff_dvd] at hγ ⊢
  simpa [Matrix.SpecialLinearGroup.coe_conjJ] using dvd_neg.mpr hγ

private lemma conjJ_mem_Gamma1 {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    conjJ γ ∈ Gamma1 N := by
  rw [mem_Gamma1_iff] at hγ ⊢
  refine ⟨conjJ_mem_Gamma0 hγ.1, ?_⟩
  simpa [Matrix.SpecialLinearGroup.coe_conjJ] using hγ.2

private lemma starGL_mem_intEntries : starGL ∈ intEntries 2 :=
  (mem_intEntries 2).mpr ((hasIntEntries_iff 2).mpr ⟨starMatrix, coe_starGL⟩)

private lemma starGL_inv_eq : starGL⁻¹ = starGL :=
  inv_eq_of_mul_eq_one_left starGL_mul_starGL

private lemma starGL_mem_normalizer_Gamma (Γ : Subgroup SL(2, ℤ)) (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) :
    starGL ∈ Subgroup.normalizer ((Γ.map (mapGL ℚ) : Subgroup (GL (Fin 2) ℚ)) :
      Set (GL (Fin 2) ℚ)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨conjJ γ, hΓ γ hγ, ?_⟩
    rw [starGL_inv_eq, starGL_mul_mapGL_eq, mul_assoc, starGL_mul_starGL, mul_one]
  · intro hh
    obtain ⟨γ, hγ, hγeq⟩ := Subgroup.mem_map.mp hh
    have heq : h = mapGL ℚ (conjJ γ) := by
      calc
        h = starGL * (starGL * h * starGL⁻¹) * starGL := by
            rw [starGL_inv_eq, mul_assoc, mul_assoc, starGL_mul_starGL, mul_one,
              ← mul_assoc, starGL_mul_starGL, one_mul]
        _ = starGL * mapGL ℚ γ * starGL := by rw [hγeq]
        _ = mapGL ℚ (conjJ γ) := by
            rw [starGL_mul_mapGL_eq, mul_assoc, starGL_mul_starGL, mul_one]
    rw [heq]
    exact Subgroup.mem_map_of_mem (mapGL ℚ) (hΓ γ hγ)

private lemma starGL_mul_natDiagGL_eq (n : ℕ) [NeZero n] :
    starGL * natDiagGL 2 ![1, n] = natDiagGL 2 ![1, n] * starGL := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [starGL, coe_natDiagGL_one hn, Matrix.mul_apply, Fin.sum_univ_two]

private lemma starGL_conj_out_diagCosetGamma1 (N n : ℕ) [NeZero n] :
    starGL⁻¹ * ((diagCosetGamma1 N n).out : GL (Fin 2) ℚ) * starGL ∈
      doubleCoset ((diagCosetGamma1 N n).out : GL (Fin 2) ℚ)
        ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) := by
  have hout : ((diagCosetGamma1 N n).out : GL (Fin 2) ℚ) ∈
      doubleCoset (natDiagGL 2 ![1, n]) ((Gamma1 N).map (mapGL ℚ))
        ((Gamma1 N).map (mapGL ℚ)) := by
    have hself := DoubleCoset.mem_doubleCoset_self ((Gamma1 N).map (mapGL ℚ))
      ((Gamma1 N).map (mapGL ℚ)) ((diagCosetGamma1 N n).out : GL (Fin 2) ℚ)
    rwa [doubleCoset_out_diagCosetGamma1_eq_doubleCoset_natDiagGL] at hself
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hout_eq⟩ := DoubleCoset.mem_doubleCoset.mp hout
  obtain ⟨g₁, hg₁, rfl⟩ := Subgroup.mem_map.mp hγ₁
  obtain ⟨g₂, hg₂, rfl⟩ := Subgroup.mem_map.mp hγ₂
  have hmem_nat : starGL⁻¹ * (mapGL ℚ g₁ * natDiagGL 2 ![1, n] * mapGL ℚ g₂) * starGL ∈
      doubleCoset (natDiagGL 2 ![1, n]) ((Gamma1 N).map (mapGL ℚ))
        ((Gamma1 N).map (mapGL ℚ)) := by
    have heq : starGL⁻¹ * (mapGL ℚ g₁ * natDiagGL 2 ![1, n] * mapGL ℚ g₂) * starGL =
        mapGL ℚ (conjJ g₁) * natDiagGL 2 ![1, n] * mapGL ℚ (conjJ g₂) := by
      rw [starGL_inv_eq]
      calc
        starGL * (mapGL ℚ g₁ * natDiagGL 2 ![1, n] * mapGL ℚ g₂) * starGL
          = (starGL * mapGL ℚ g₁) * natDiagGL 2 ![1, n] * (mapGL ℚ g₂ * starGL) := by
              simp only [mul_assoc]
        _ = (mapGL ℚ (conjJ g₁) * starGL) * natDiagGL 2 ![1, n] *
              (starGL * mapGL ℚ (conjJ g₂)) := by
              rw [starGL_mul_mapGL_eq,
                show mapGL ℚ g₂ * starGL = starGL * mapGL ℚ (conjJ g₂) from by
                calc
                  mapGL ℚ g₂ * starGL = starGL * (starGL * mapGL ℚ g₂ * starGL) := by
                      rw [← mul_assoc, ← mul_assoc, starGL_mul_starGL, one_mul]
                  _ = starGL * mapGL ℚ (conjJ g₂) := by
                      rw [starGL_mul_mapGL_eq, mul_assoc, starGL_mul_starGL, mul_one]]
        _ = mapGL ℚ (conjJ g₁) * (starGL * natDiagGL 2 ![1, n] * starGL) *
              mapGL ℚ (conjJ g₂) := by simp only [mul_assoc]
        _ = mapGL ℚ (conjJ g₁) * natDiagGL 2 ![1, n] * mapGL ℚ (conjJ g₂) := by
              rw [starGL_mul_natDiagGL_eq, mul_assoc (natDiagGL 2 ![1, n]),
                starGL_mul_starGL, mul_one]
    rw [heq]
    exact DoubleCoset.mem_doubleCoset.mpr
      ⟨mapGL ℚ (conjJ g₁),
       Subgroup.mem_map_of_mem (mapGL ℚ) (conjJ_mem_Gamma1 hg₁),
       mapGL ℚ (conjJ g₂),
       Subgroup.mem_map_of_mem (mapGL ℚ) (conjJ_mem_Gamma1 hg₂), rfl⟩
  rw [doubleCoset_out_diagCosetGamma1_eq_doubleCoset_natDiagGL, hout_eq]
  exact hmem_nat

/-- `starInvolution` commutes with `heckeTSymbol R w N n` on `ModularSymbols R (Gamma1 N) w`. -/
theorem commute_starInvolution_heckeTSymbol (R : Type*) [CommRing R] (w N n : ℕ)
    [NeZero N] [NeZero n] (hΓ : ∀ γ ∈ Gamma1 N, conjJ γ ∈ Gamma1 N) :
    Commute (starInvolution R (Gamma1 N) hΓ w) (heckeTSymbol R w N n) := by
  let D := diagCosetGamma1 N n
  let hD : (D.out : GL (Fin 2) ℚ) ∈ intEntries 2 := Delta0_le_intEntries N D.out.2
  let ε : R := (-1 : R) ^ w
  have hε2 : ε * ε = 1 := by
    dsimp [ε]
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hadj : adjugate starMatrix = -starMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [starMatrix, Matrix.adjugate_fin_two]
  have hsym : symbolIntRep R w ⟨starGL, starGL_mem_intEntries⟩ = ε • starPreMap R w := by
    refine TensorProduct.ext' fun D₀ P ↦ ?_
    rw [symbolIntRep_tmul, LinearMap.smul_apply, starPreMap, TensorProduct.map_tmul,
      binaryFormAdjugateRep_apply, (intMatrix_eq_iff 2).mpr coe_starGL, hadj,
      binaryFormRep_op_neg, LinearMap.smul_apply, TensorProduct.tmul_smul]
  let q : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
      ModularSymbols R (Gamma1 N) w :=
    Coinvariants.mk ((symbolRep R w).comp (Gamma1 N).subtype)
  have hnorm : starGL ∈ Subgroup.normalizer
      (((Gamma1 N).map (mapGL ℚ) : Subgroup (GL (Fin 2) ℚ)) : Set (GL (Fin 2) ℚ)) :=
    starGL_mem_normalizer_Gamma (Gamma1 N) hΓ
  have hst (x : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w) :
      starInvolution R (Gamma1 N) hΓ w (q x) = q (starPreMap R w x) := by
    simp only [q, starInvolution, Coinvariants.lift_mk, LinearMap.comp_apply]
  have hu : (ε • starInvolution R (Gamma1 N) hΓ w) ∘ₗ q =
      q ∘ₗ symbolIntRep R w ⟨starGL, starGL_mem_intEntries⟩ := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hst, hsym, _root_.map_smul]
  have hcomm_sum := HeckeCoset.heckeSum_comp_of_mem_normalizer D (symbolIntRep R w) hD
    (map_mapGL_le_intEntries 2 (Gamma1 N)) (map_mapGL_le_intEntries 2 (Gamma1 N))
    (fun _ hγ ↦ mk_comp_symbolIntRep_of_mem (Gamma1 N) hγ) starGL_mem_intEntries hnorm hnorm
    (starGL_conj_out_diagCosetGamma1 N n) (ε • starInvolution R (Gamma1 N) hΓ w) hu
  change starInvolution R (Gamma1 N) hΓ w ∘ₗ heckeTSymbol R w N n =
    heckeTSymbol R w N n ∘ₗ starInvolution R (Gamma1 N) hΓ w
  refine Coinvariants.hom_ext <| LinearMap.ext fun x ↦ ?_
  have hx := LinearMap.congr_fun hcomm_sum x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hx
  have hleft : starInvolution R (Gamma1 N) hΓ w (heckeTSymbol R w N n (q x)) =
      ε • (ε • starInvolution R (Gamma1 N) hΓ w
        (HeckeCoset.heckeSum D (symbolIntRep R w) hD
          (map_mapGL_le_intEntries 2 (Gamma1 N)) q x)) := by
    dsimp only [q]
    rw [heckeTSymbol_def, heckeSymbol_mk_eq_heckeSum, smul_smul, hε2, one_smul]
  have hright : heckeTSymbol R w N n (starInvolution R (Gamma1 N) hΓ w (q x)) =
      ε • HeckeCoset.heckeSum D (symbolIntRep R w) hD (map_mapGL_le_intEntries 2 (Gamma1 N)) q
        (symbolIntRep R w ⟨starGL, starGL_mem_intEntries⟩ x) := by
    rw [hst]
    dsimp only [q]
    rw [heckeTSymbol_def, heckeSymbol_mk_eq_heckeSum, hsym, LinearMap.smul_apply,
      _root_.map_smul, smul_smul, hε2, one_smul]
  simp only [LinearMap.comp_apply]
  rw [hleft, hright, hx]

theorem heckeTSymbol_mem_cuspidalModularSymbolsPlus {R : Type*} [CommRing R] {w N n : ℕ}
    [NeZero N] [NeZero n] {hΓ : ∀ γ ∈ Gamma1 N, conjJ γ ∈ Gamma1 N}
    {x : ModularSymbols R (Gamma1 N) w}
    (hx : x ∈ cuspidalModularSymbolsPlus R (Gamma1 N) hΓ w) :
    heckeTSymbol R w N n x ∈ cuspidalModularSymbolsPlus R (Gamma1 N) hΓ w := by
  refine Submodule.mem_inf.mpr ⟨heckeTSymbol_mem_cuspidalModularSymbols R w N n hx.1, ?_⟩
  have hx2 := (mem_modularSymbolsPlus_iff hΓ).mp hx.2
  rw [mem_modularSymbolsPlus_iff]
  have hc := LinearMap.congr_fun (commute_starInvolution_heckeTSymbol R w N n hΓ) x
  simpa [mul_apply_eq_comp, hx2] using hc

theorem heckeTSymbol_mem_cuspidalModularSymbolsMinus {R : Type*} [CommRing R] {w N n : ℕ}
    [NeZero N] [NeZero n] {hΓ : ∀ γ ∈ Gamma1 N, conjJ γ ∈ Gamma1 N}
    {x : ModularSymbols R (Gamma1 N) w}
    (hx : x ∈ cuspidalModularSymbolsMinus R (Gamma1 N) hΓ w) :
    heckeTSymbol R w N n x ∈ cuspidalModularSymbolsMinus R (Gamma1 N) hΓ w := by
  refine Submodule.mem_inf.mpr ⟨heckeTSymbol_mem_cuspidalModularSymbols R w N n hx.1, ?_⟩
  have hx2 := (mem_modularSymbolsMinus_iff hΓ).mp hx.2
  rw [mem_modularSymbolsMinus_iff]
  have hc := LinearMap.congr_fun (commute_starInvolution_heckeTSymbol R w N n hΓ) x
  simpa [mul_apply_eq_comp, hx2, map_neg] using hc

end StarHeckeCommutation

section HeilbronnMerel

/-- Merel's Heilbronn condition for a `2 × 2` integer matrix of determinant `n`:
`M.det = n`, `M 0 0 > M 0 1 ≥ 0`, and `M 1 1 > M 1 0 ≥ 0`. -/
def IsHeilbronnMerel (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  M.det = (n : ℤ) ∧ M 0 1 < M 0 0 ∧ 0 ≤ M 0 1 ∧ M 1 0 < M 1 1 ∧ 0 ≤ M 1 0

instance instDecidablePredIsHeilbronnMerel (n : ℕ) :
    DecidablePred (IsHeilbronnMerel n) := fun M ↦
  inferInstanceAs (Decidable (M.det = (n : ℤ) ∧ M 0 1 < M 0 0 ∧ 0 ≤ M 0 1 ∧
    M 1 0 < M 1 1 ∧ 0 ≤ M 1 0))

/-- Explicit finite set of all Heilbronn–Merel matrices of determinant `n` (empty if `n = 0`). -/
def heilbronnMatrices (n : ℕ) : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  let B : ℤ := (n : ℤ) * ((n : ℤ) + 1)
  ((Finset.Icc (1 : ℤ) B ×ˢ Finset.Icc (0 : ℤ) (n : ℤ)) ×ˢ
    (Finset.Icc (0 : ℤ) (n : ℤ) ×ˢ Finset.Icc (1 : ℤ) B)).image
      (fun t ↦ !![t.1.1, t.1.2; t.2.1, t.2.2]) |>.filter (IsHeilbronnMerel n)

theorem mem_heilbronnMatrices_iff {n : ℕ} (hn : 0 < n) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M ∈ heilbronnMatrices n ↔ IsHeilbronnMerel n M := by
  rw [heilbronnMatrices, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨⟨((M 0 0, M 0 1), (M 1 0, M 1 1)), ?_, ?_⟩, h⟩
    · rcases h with ⟨hdet, hb, hb0, hc, hc0⟩
      rw [Matrix.det_fin_two] at hdet
      have ha_pos : 1 ≤ M 0 0 := by omega
      have hd_pos : 1 ≤ M 1 1 := by omega
      have hbc : M 0 1 + M 1 0 + 1 ≤ (n : ℤ) := by
        nlinarith
      have hb_le : M 0 1 ≤ (n : ℤ) := by omega
      have hc_le : M 1 0 ≤ (n : ℤ) := by omega
      have ha_le : M 0 0 ≤ (n : ℤ) * ((n : ℤ) + 1) := by
        have hmul : M 0 0 * 1 ≤ M 0 0 * M 1 1 := mul_le_mul_of_nonneg_left hd_pos (by omega)
        nlinarith
      have hd_le : M 1 1 ≤ (n : ℤ) * ((n : ℤ) + 1) := by
        have hmul : 1 * M 1 1 ≤ M 0 0 * M 1 1 := mul_le_mul_of_nonneg_right ha_pos (by omega)
        nlinarith
      simp [Finset.mem_product, Finset.mem_Icc, ha_pos, ha_le, hb0, hb_le, hc0, hc_le,
        hd_pos, hd_le]
    · ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Merel's condition `(C_n)` on a formal `R`-linear combination of `2 × 2` integer matrices:
every matrix in the support has determinant `n`, and for every strictly positive vector `(x, y)`
the signed column incidence counts match. -/
def IsMerelConditionC (R : Type*) [CommRing R] (n : ℕ)
    (f : Matrix (Fin 2) (Fin 2) ℤ →₀ R) : Prop :=
  (∀ M ∈ f.support, M.det = (n : ℤ)) ∧
    ∀ x y : ℤ, 0 < x → 0 < y →
      (∑ M ∈ f.support.filter (fun M ↦ M 0 0 = x ∧ M 1 0 = y), f M) =
        (∑ M ∈ f.support.filter (fun M ↦ M 0 1 = x ∧ M 1 1 = y), f M)

/-- The formal sum of all Heilbronn–Merel matrices of determinant `n`. -/
noncomputable def heilbronnSum (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin 2) (Fin 2) ℤ →₀ R :=
  ∑ M ∈ heilbronnMatrices n, Finsupp.single M 1

theorem heilbronnSum_apply {R : Type*} [CommRing R] (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    heilbronnSum R n M = if M ∈ heilbronnMatrices n then 1 else 0 := by
  classical
  change (Finsupp.applyAddHom M) (heilbronnSum R n) = _
  rw [heilbronnSum, map_sum]
  simp [Finsupp.single_apply]

/-- For every `n > 0` and every commutative ring `R`, the Heilbronn–Merel sum `heilbronnSum R n`
satisfies Merel's condition `(C_n)`. -/
theorem heilbronnSum_isMerelConditionC (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) :
    IsMerelConditionC R n (heilbronnSum R n) := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · have hsup : (heilbronnSum R n).support = ∅ := by
      simp [Subsingleton.elim (heilbronnSum R n) 0]
    exact ⟨fun M hM ↦ by simp [hsup] at hM, fun x y _ _ ↦ by simp [hsup]⟩
  constructor
  · intro M hM
    have hmem : M ∈ heilbronnMatrices n := by
      by_contra hnm
      have h0 : heilbronnSum R n M = 0 := by simp [heilbronnSum_apply, hnm]
      exact (Finsupp.mem_support_iff.mp hM) h0
    exact ((mem_heilbronnMatrices_iff hn M).mp hmem).1
  · intro x y hx hy
    let S : Finset (ℤ × ℤ) :=
      (Finset.Icc (1 : ℤ) (n : ℤ) ×ˢ Finset.Icc (1 : ℤ) (n : ℤ)).filter
        (fun p ↦ x * p.1 + y * p.2 = (n : ℤ))
    let A : Finset (ℤ × ℤ) := S.filter (fun p ↦ p.2 ≤ x)
    let B : Finset (ℤ × ℤ) := S.filter (fun p ↦ p.1 ≤ y)
    have heq_card : A.card = B.card := by
      let SminusB : Finset (ℤ × ℤ) := S.filter (fun p ↦ y < p.1)
      let SminusA : Finset (ℤ × ℤ) := S.filter (fun p ↦ x < p.2)
      have hSB : SminusB.card = SminusA.card := by
        refine Finset.card_bij (fun p _ ↦ (p.1 - y, p.2 + x)) ?_ ?_ ?_
        · intro p hp
          simp only [SminusB, SminusA, S, Finset.mem_filter, Finset.mem_product,
            Finset.mem_Icc] at hp ⊢
          rcases hp with ⟨⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, heq⟩, hyu⟩
          have hu'1 : 1 ≤ p.1 - y := by omega
          have hv'1 : 1 ≤ p.2 + x := by omega
          have hlin : x * (p.1 - y) + y * (p.2 + x) = (n : ℤ) := by linarith
          have hu'n : p.1 - y ≤ (n : ℤ) := by nlinarith
          have hv'n : p.2 + x ≤ (n : ℤ) := by nlinarith
          exact ⟨⟨⟨⟨hu'1, hu'n⟩, ⟨hv'1, hv'n⟩⟩, hlin⟩, by omega⟩
        · intro p₁ _ p₂ _ heq
          ext <;> simp_all
        · intro q hq
          simp only [SminusA, SminusB, S, Finset.mem_filter, Finset.mem_product,
            Finset.mem_Icc] at hq ⊢
          rcases hq with ⟨⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, heq⟩, hxv⟩
          refine ⟨(q.1 + y, q.2 - x), ?_, by ext <;> simp⟩
          have hu'1 : 1 ≤ q.1 + y := by omega
          have hv'1 : 1 ≤ q.2 - x := by omega
          have hlin : x * (q.1 + y) + y * (q.2 - x) = (n : ℤ) := by linarith
          have hu'n : q.1 + y ≤ (n : ℤ) := by nlinarith
          have hv'n : q.2 - x ≤ (n : ℤ) := by nlinarith
          exact ⟨⟨⟨⟨hu'1, hu'n⟩, ⟨hv'1, hv'n⟩⟩, hlin⟩, by omega⟩
      have hpartA : A.card + SminusA.card = S.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext p
          simp only [A, SminusA, Finset.mem_union, Finset.mem_filter]
          by_cases hp : p ∈ S
          · simp [hp]; omega
          · simp [hp]
        · rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [A, SminusA, Finset.mem_filter] at hp1 hp2
          omega
      have hpartB : B.card + SminusB.card = S.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext p
          simp only [B, SminusB, Finset.mem_union, Finset.mem_filter]
          by_cases hp : p ∈ S
          · simp [hp]; omega
          · simp [hp]
        · rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [B, SminusB, Finset.mem_filter] at hp1 hp2
          omega
      omega
    let L1 : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
      (heilbronnSum R n).support.filter (fun M ↦ M 0 0 = x ∧ M 1 0 = y)
    let L2 : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
      (heilbronnSum R n).support.filter (fun M ↦ M 0 1 = x ∧ M 1 1 = y)
    have hL1_card : L1.card = A.card := by
      refine Finset.card_bij (fun M _ ↦ (M 1 1 - y, x - M 0 1)) ?_ ?_ ?_
      · intro M hM
        simp only [L1, Finset.mem_filter, Finsupp.mem_support_iff, heilbronnSum_apply] at hM
        have hmem : M ∈ heilbronnMatrices n := by
          by_contra hnm; simp [hnm] at hM
        have hHM := (mem_heilbronnMatrices_iff hn M).mp hmem
        rcases hHM with ⟨hdet, hb, hb0, hc, _⟩
        rw [Matrix.det_fin_two, hM.2.1, hM.2.2] at hdet
        have hu1 : 1 ≤ M 1 1 - y := by omega
        have hv1 : 1 ≤ x - M 0 1 := by omega
        have hlin : x * (M 1 1 - y) + y * (x - M 0 1) = (n : ℤ) := by linarith
        have hun : M 1 1 - y ≤ (n : ℤ) := by nlinarith
        have hvn : x - M 0 1 ≤ (n : ℤ) := by nlinarith
        simp only [A, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨hu1, hun⟩, ⟨hv1, hvn⟩⟩, hlin⟩, by omega⟩
      · intro M₁ hM₁ M₂ hM₂ heq
        simp only [L1, Finset.mem_filter] at hM₁ hM₂
        have h01 : M₁ 0 1 = M₂ 0 1 := by
          have := congrArg Prod.snd heq
          dsimp at this; omega
        have h11 : M₁ 1 1 = M₂ 1 1 := by
          have := congrArg Prod.fst heq
          dsimp at this; omega
        ext i j; fin_cases i <;> fin_cases j
        · exact hM₁.2.1.trans hM₂.2.1.symm
        · exact h01
        · exact hM₁.2.2.trans hM₂.2.2.symm
        · exact h11
      · intro p hp
        simp only [A, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        rcases hp with ⟨⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, hlin⟩, hvx⟩
        let M : Matrix (Fin 2) (Fin 2) ℤ := !![x, x - p.2; y, p.1 + y]
        refine ⟨M, ?_, by ext <;> simp [M]⟩
        have hHM : IsHeilbronnMerel n M := by
          refine ⟨?_, by simp [M]; omega, by simp [M]; omega,
            by simp [M]; omega, by simp [M]; omega⟩
          rw [Matrix.det_fin_two]; simp [M]; linarith
        have hmem : M ∈ heilbronnMatrices n := (mem_heilbronnMatrices_iff hn M).mpr hHM
        simp only [L1, Finset.mem_filter, Finsupp.mem_support_iff, heilbronnSum_apply, hmem,
          ↓reduceIte]
        exact ⟨one_ne_zero, rfl, rfl⟩
    have hL2_card : L2.card = B.card := by
      refine Finset.card_bij (fun M _ ↦ (y - M 1 0, M 0 0 - x)) ?_ ?_ ?_
      · intro M hM
        simp only [L2, Finset.mem_filter, Finsupp.mem_support_iff, heilbronnSum_apply] at hM
        have hmem : M ∈ heilbronnMatrices n := by
          by_contra hnm; simp [hnm] at hM
        have hHM := (mem_heilbronnMatrices_iff hn M).mp hmem
        rcases hHM with ⟨hdet, hb, _, hc, hc0⟩
        rw [Matrix.det_fin_two, hM.2.1, hM.2.2] at hdet
        have hu1 : 1 ≤ y - M 1 0 := by omega
        have hv1 : 1 ≤ M 0 0 - x := by omega
        have hlin : x * (y - M 1 0) + y * (M 0 0 - x) = (n : ℤ) := by linarith
        have hun : y - M 1 0 ≤ (n : ℤ) := by nlinarith
        have hvn : M 0 0 - x ≤ (n : ℤ) := by nlinarith
        simp only [B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨hu1, hun⟩, ⟨hv1, hvn⟩⟩, hlin⟩, by omega⟩
      · intro M₁ hM₁ M₂ hM₂ heq
        simp only [L2, Finset.mem_filter] at hM₁ hM₂
        have h00 : M₁ 0 0 = M₂ 0 0 := by
          have := congrArg Prod.snd heq
          dsimp at this; omega
        have h10 : M₁ 1 0 = M₂ 1 0 := by
          have := congrArg Prod.fst heq
          dsimp at this; omega
        ext i j; fin_cases i <;> fin_cases j
        · exact h00
        · exact hM₁.2.1.trans hM₂.2.1.symm
        · exact h10
        · exact hM₁.2.2.trans hM₂.2.2.symm
      · intro p hp
        simp only [B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        rcases hp with ⟨⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, hlin⟩, huy⟩
        let M : Matrix (Fin 2) (Fin 2) ℤ := !![p.2 + x, x; y - p.1, y]
        refine ⟨M, ?_, by ext <;> simp [M]⟩
        have hHM : IsHeilbronnMerel n M := by
          refine ⟨?_, by simp [M]; omega, hx.le, by simp [M]; omega, by simp [M]; omega⟩
          rw [Matrix.det_fin_two]; simp [M]; linarith
        have hmem : M ∈ heilbronnMatrices n := (mem_heilbronnMatrices_iff hn M).mpr hHM
        simp only [L2, Finset.mem_filter, Finsupp.mem_support_iff, heilbronnSum_apply, hmem,
          ↓reduceIte]
        exact ⟨one_ne_zero, rfl, rfl⟩
    have hsum1 : ∑ M ∈ L1, heilbronnSum R n M = (L1.card : R) := by
      trans ∑ _ ∈ L1, (1 : R)
      · refine Finset.sum_congr rfl fun M hM ↦ ?_
        have hmem : M ∈ heilbronnMatrices n := by
          have hs := (Finset.mem_filter.mp hM).1
          by_contra hnm
          exact (Finsupp.mem_support_iff.mp hs) (by simp [heilbronnSum_apply, hnm])
        simp [heilbronnSum_apply, hmem]
      · simp
    have hsum2 : ∑ M ∈ L2, heilbronnSum R n M = (L2.card : R) := by
      trans ∑ _ ∈ L2, (1 : R)
      · refine Finset.sum_congr rfl fun M hM ↦ ?_
        have hmem : M ∈ heilbronnMatrices n := by
          have hs := (Finset.mem_filter.mp hM).1
          by_contra hnm
          exact (Finsupp.mem_support_iff.mp hs) (by simp [heilbronnSum_apply, hnm])
        simp [heilbronnSum_apply, hmem]
      · simp
    change ∑ M ∈ L1, heilbronnSum R n M = ∑ M ∈ L2, heilbronnSum R n M
    rw [hsum1, hsum2, hL1_card, hL2_card, heq_card]

end HeilbronnMerel

section Gamma0HeckeAndWitnesses

/-- The `n`-th Hecke operator on `ModularSymbols R (Gamma0 N) w`, defined via the double coset
`diagCosetGamma0 N ![1, n]`. -/
noncomputable def heckeTSymbolGamma0 (R : Type*) [CommRing R] (w N n : ℕ)
    [NeZero N] : Module.End R (ModularSymbols R (Gamma0 N) w) :=
  heckeSymbol (Gamma0 N) (Gamma0 N)
    (diagCosetGamma0 N ![1, n] fun _ ↦ Nat.coprime_one_left N)
    (Delta0_le_intEntries N (diagCosetGamma0 N ![1, n] fun _ ↦ Nat.coprime_one_left N).out.2)

theorem heckeTSymbolGamma0_def (R : Type*) [CommRing R] (w N n : ℕ) [NeZero N] :
    heckeTSymbolGamma0 R w N n =
      heckeSymbol (Gamma0 N) (Gamma0 N)
        (diagCosetGamma0 N ![1, n] fun _ ↦ Nat.coprime_one_left N)
        (Delta0_le_intEntries N
          (diagCosetGamma0 N ![1, n] fun _ ↦ Nat.coprime_one_left N).out.2) := by
  rw [heckeTSymbolGamma0]

@[simp]
theorem heckeTSymbolGamma0_one (R : Type*) [CommRing R] (w N : ℕ) [NeZero N] :
    heckeTSymbolGamma0 R w N 1 = 1 := by
  have h1 : (diagCosetGamma0 N ![1, 1] fun _ ↦ Nat.coprime_one_left N) = 1 := by
    have hfun : (![1, 1] : Fin 2 → ℕ) = fun _ ↦ 1 := by
      ext i; fin_cases i <;> rfl
    simp_rw [hfun]
    exact diagCosetGamma0_one N fun _ ↦ Nat.coprime_one_left N
  rw [heckeTSymbolGamma0_def]
  simp_rw [h1]
  exact heckeSymbol_one (Gamma0 N) (Delta0_le_intEntries N
    (1 : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))).out.2)

theorem heckeTSymbolGamma0_mem_cuspidalModularSymbols {R : Type*} [CommRing R] {w N n : ℕ}
    [NeZero N] {x : ModularSymbols R (Gamma0 N) w}
    (hx : x ∈ CuspidalModularSymbols R (Gamma0 N) w) :
    heckeTSymbolGamma0 R w N n x ∈ CuspidalModularSymbols R (Gamma0 N) w := by
  rw [heckeTSymbolGamma0_def]
  exact heckeSymbol_mem_cuspidalModularSymbols _ _ _ _ hx

private lemma starGL_conj_out_diagCosetGamma0 (N n : ℕ) [NeZero n] :
    starGL⁻¹ * ((diagCosetGamma0 N ![1, n] fun _ ↦ Nat.coprime_one_left N).out : GL (Fin 2) ℚ) *
        starGL ∈
      doubleCoset ((diagCosetGamma0 N ![1, n] fun _ ↦ Nat.coprime_one_left N).out : GL (Fin 2) ℚ)
        ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) := by
  let D := diagCosetGamma0 N ![1, n] fun _ ↦ Nat.coprime_one_left N
  have hset : doubleCoset (D.out : GL (Fin 2) ℚ) ((Gamma0 N).map (mapGL ℚ))
      ((Gamma0 N).map (mapGL ℚ)) =
      doubleCoset (natDiagGL 2 ![1, n]) ((Gamma0 N).map (mapGL ℚ))
        ((Gamma0 N).map (mapGL ℚ)) := by
    rw [← HeckeCoset.rep_def, ← HeckeCoset.toSet_eq_doubleCoset_rep]
    exact diagCosetGamma0_toSet N ![1, n] fun _ ↦ Nat.coprime_one_left N
  have hout : (D.out : GL (Fin 2) ℚ) ∈ doubleCoset (natDiagGL 2 ![1, n])
      ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) := by
    rw [← hset]
    exact DoubleCoset.mem_doubleCoset_self ((Gamma0 N).map (mapGL ℚ))
      ((Gamma0 N).map (mapGL ℚ)) (D.out : GL (Fin 2) ℚ)
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hout_eq⟩ := DoubleCoset.mem_doubleCoset.mp hout
  obtain ⟨g₁, hg₁, rfl⟩ := Subgroup.mem_map.mp hγ₁
  obtain ⟨g₂, hg₂, rfl⟩ := Subgroup.mem_map.mp hγ₂
  have hmem_nat : starGL⁻¹ * (mapGL ℚ g₁ * natDiagGL 2 ![1, n] * mapGL ℚ g₂) * starGL ∈
      doubleCoset (natDiagGL 2 ![1, n]) ((Gamma0 N).map (mapGL ℚ))
        ((Gamma0 N).map (mapGL ℚ)) := by
    have heq : starGL⁻¹ * (mapGL ℚ g₁ * natDiagGL 2 ![1, n] * mapGL ℚ g₂) * starGL =
        mapGL ℚ (conjJ g₁) * natDiagGL 2 ![1, n] * mapGL ℚ (conjJ g₂) := by
      rw [starGL_inv_eq]
      calc
        starGL * (mapGL ℚ g₁ * natDiagGL 2 ![1, n] * mapGL ℚ g₂) * starGL
          = (starGL * mapGL ℚ g₁) * natDiagGL 2 ![1, n] * (mapGL ℚ g₂ * starGL) := by
              simp only [mul_assoc]
        _ = (mapGL ℚ (conjJ g₁) * starGL) * natDiagGL 2 ![1, n] *
              (starGL * mapGL ℚ (conjJ g₂)) := by
              rw [starGL_mul_mapGL_eq,
                show mapGL ℚ g₂ * starGL = starGL * mapGL ℚ (conjJ g₂) from by
                calc
                  mapGL ℚ g₂ * starGL = starGL * (starGL * mapGL ℚ g₂ * starGL) := by
                      rw [← mul_assoc, ← mul_assoc, starGL_mul_starGL, one_mul]
                  _ = starGL * mapGL ℚ (conjJ g₂) := by
                      rw [starGL_mul_mapGL_eq, mul_assoc, starGL_mul_starGL, mul_one]]
        _ = mapGL ℚ (conjJ g₁) * (starGL * natDiagGL 2 ![1, n] * starGL) *
              mapGL ℚ (conjJ g₂) := by simp only [mul_assoc]
        _ = mapGL ℚ (conjJ g₁) * natDiagGL 2 ![1, n] * mapGL ℚ (conjJ g₂) := by
              rw [starGL_mul_natDiagGL_eq, mul_assoc (natDiagGL 2 ![1, n]),
                starGL_mul_starGL, mul_one]
    rw [heq]
    exact DoubleCoset.mem_doubleCoset.mpr
      ⟨mapGL ℚ (conjJ g₁),
       Subgroup.mem_map_of_mem (mapGL ℚ) (conjJ_mem_Gamma0 hg₁),
       mapGL ℚ (conjJ g₂),
       Subgroup.mem_map_of_mem (mapGL ℚ) (conjJ_mem_Gamma0 hg₂), rfl⟩
  rw [hset, hout_eq]
  exact hmem_nat

/-- `starInvolution` commutes with `heckeTSymbolGamma0 R w N n` on
`ModularSymbols R (Gamma0 N) w`. -/
theorem commute_starInvolution_heckeTSymbolGamma0 (R : Type*) [CommRing R] (w N n : ℕ)
    [NeZero N] [NeZero n] (hΓ : ∀ γ ∈ Gamma0 N, conjJ γ ∈ Gamma0 N) :
    Commute (starInvolution R (Gamma0 N) hΓ w) (heckeTSymbolGamma0 R w N n) := by
  let D := diagCosetGamma0 N ![1, n] fun _ ↦ Nat.coprime_one_left N
  let hD : (D.out : GL (Fin 2) ℚ) ∈ intEntries 2 := Delta0_le_intEntries N D.out.2
  let ε : R := (-1 : R) ^ w
  have hε2 : ε * ε = 1 := by
    dsimp [ε]
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hadj : adjugate starMatrix = -starMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [starMatrix, Matrix.adjugate_fin_two]
  have hsym : symbolIntRep R w ⟨starGL, starGL_mem_intEntries⟩ = ε • starPreMap R w := by
    refine TensorProduct.ext' fun D₀ P ↦ ?_
    rw [symbolIntRep_tmul, LinearMap.smul_apply, starPreMap, TensorProduct.map_tmul,
      binaryFormAdjugateRep_apply, (intMatrix_eq_iff 2).mpr coe_starGL, hadj,
      binaryFormRep_op_neg, LinearMap.smul_apply, TensorProduct.tmul_smul]
  let q : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
      ModularSymbols R (Gamma0 N) w :=
    Coinvariants.mk ((symbolRep R w).comp (Gamma0 N).subtype)
  have hnorm : starGL ∈ Subgroup.normalizer
      (((Gamma0 N).map (mapGL ℚ) : Subgroup (GL (Fin 2) ℚ)) : Set (GL (Fin 2) ℚ)) :=
    starGL_mem_normalizer_Gamma (Gamma0 N) hΓ
  have hst (x : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w) :
      starInvolution R (Gamma0 N) hΓ w (q x) = q (starPreMap R w x) := by
    simp only [q, starInvolution, Coinvariants.lift_mk, LinearMap.comp_apply]
  have hu : (ε • starInvolution R (Gamma0 N) hΓ w) ∘ₗ q =
      q ∘ₗ symbolIntRep R w ⟨starGL, starGL_mem_intEntries⟩ := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hst, hsym, _root_.map_smul]
  have hcomm_sum := HeckeCoset.heckeSum_comp_of_mem_normalizer D (symbolIntRep R w) hD
    (map_mapGL_le_intEntries 2 (Gamma0 N)) (map_mapGL_le_intEntries 2 (Gamma0 N))
    (fun _ hγ ↦ mk_comp_symbolIntRep_of_mem (Gamma0 N) hγ) starGL_mem_intEntries hnorm hnorm
    (starGL_conj_out_diagCosetGamma0 N n) (ε • starInvolution R (Gamma0 N) hΓ w) hu
  change starInvolution R (Gamma0 N) hΓ w ∘ₗ heckeTSymbolGamma0 R w N n =
    heckeTSymbolGamma0 R w N n ∘ₗ starInvolution R (Gamma0 N) hΓ w
  refine Coinvariants.hom_ext <| LinearMap.ext fun x ↦ ?_
  have hx := LinearMap.congr_fun hcomm_sum x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hx
  have hleft : starInvolution R (Gamma0 N) hΓ w (heckeTSymbolGamma0 R w N n (q x)) =
      ε • (ε • starInvolution R (Gamma0 N) hΓ w
        (HeckeCoset.heckeSum D (symbolIntRep R w) hD
          (map_mapGL_le_intEntries 2 (Gamma0 N)) q x)) := by
    dsimp only [q]
    rw [heckeTSymbolGamma0_def, heckeSymbol_mk_eq_heckeSum, smul_smul, hε2, one_smul]
  have hright : heckeTSymbolGamma0 R w N n (starInvolution R (Gamma0 N) hΓ w (q x)) =
      ε • HeckeCoset.heckeSum D (symbolIntRep R w) hD (map_mapGL_le_intEntries 2 (Gamma0 N)) q
        (symbolIntRep R w ⟨starGL, starGL_mem_intEntries⟩ x) := by
    rw [hst]
    dsimp only [q]
    rw [heckeTSymbolGamma0_def, heckeSymbol_mk_eq_heckeSum, hsym, LinearMap.smul_apply,
      _root_.map_smul, smul_smul, hε2, one_smul]
  simp only [LinearMap.comp_apply]
  rw [hleft, hright, hx]

/-- Non-degeneracy witness for `heilbronnMatrices 2` and Merel's condition `(C_2)` over `ℚ`. -/
theorem witness_heilbronnMatrices_two :
    !![1, 0; 1, 2] ∈ heilbronnMatrices 2 ∧ !![2, 1; 0, 1] ∈ heilbronnMatrices 2 ∧
      IsMerelConditionC ℚ 2 (heilbronnSum ℚ 2) := by
  refine ⟨(mem_heilbronnMatrices_iff (by decide) _).mpr (by decide),
    (mem_heilbronnMatrices_iff (by decide) _).mpr (by decide),
    heilbronnSum_isMerelConditionC ℚ (by decide)⟩

/-- Concrete boundary Hecke congruence witness at level `N = 5` and prime `p = 11 ≡ 1 [MOD 5]`. -/
theorem witness_heckeTBoundary_eleven_mod_five :
    heckeTBoundary ℚ 0 5 11 = (12 : ℚ) • (1 : Module.End ℚ (BoundarySymbols ℚ (Gamma1 5) 0)) := by
  simpa using heckeTBoundary_zero_eq_add_one_smul_of_modEq (R := ℚ) (N := 5)
    Nat.prime_eleven (by decide)

end Gamma0HeckeAndWitnesses

end ModularForm.ModularSymbols
