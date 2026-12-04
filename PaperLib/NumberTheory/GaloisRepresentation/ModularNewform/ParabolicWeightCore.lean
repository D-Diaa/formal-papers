module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hecke.Diamond

import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Cuspidal Weight-Two Modular Symbols and Bounded Torsion of Parabolic `1`-Cocycles

This module develops (under standard Lean axioms) the weight-two cuspidal modular symbol submodule
`CuspidalModularSymbols` together with the algebraic Vandermonde and congruence-subgroup
cohomology machinery controlling the bounded torsion of parabolic `1`-cocycles on `Γ₁(M)` that
vanish on `X₁^w` along `Γ₁(M p^r)`—uniformly for every positive level `M ≥ 1` and every rational
prime `p` (including the case `p ∣ M`).

## Main definitions

* `ParabolicWeightCore.cuspOrbitBoundary`: the weight-two (`w = 0`) `Γ`-orbit boundary map on
  `ModularSymbols R Γ 0`.
* `ParabolicWeightCore.CuspidalModularSymbols`: the submodule `ker (cuspOrbitBoundary R Γ)` of
  weight-two cuspidal modular symbols.
* `ParabolicWeightCore.cuspidalHeckeT`, `ParabolicWeightCore.cuspidalDiamond`: the restricted Hecke
  and diamond endomorphisms on `CuspidalModularSymbols R (Gamma1 L)`.
* `ParabolicWeightCore.IsParabolicCocycle`, `ParabolicWeightCore.CoboundaryEquiv`: parabolic
  `1`-cocycles and coboundary equivalence on `Γ₁(M)` with values in `V_w*`.

## Main results

* `binaryFormSLRep_zero_apply`, `binaryFormAdjugateRep_zero_apply`: triviality of the degree-zero
  `SL(2, ℤ)` and integral adjugate actions on `homogeneousSubmodule (Fin 2) R 0`.
* `ParabolicWeightCore.heckeSymbol_mem_cuspidalModularSymbols`,
  `ParabolicWeightCore.heckeTSymbol_mem_cuspidalModularSymbols`,
  `ParabolicWeightCore.diamondSymbol_mem_cuspidalModularSymbols`: stability of
  `CuspidalModularSymbols` under integral double-coset Hecke and diamond operators.
* `ParabolicWeightCore.exists_vandermonde_int_annihilator`: uniform integer Vandermonde annihilator
  for polynomial linear relations in an abelian group.
* `ParabolicWeightCore.exists_coboundary_of_ker_normal`: corestriction/transfer coboundary
  annihilation for cocycles vanishing on a finite-index subgroup.
* `ParabolicWeightCore.exists_parabolicCocycle_coboundary_annihilator`: uniform level-independent
  (`r`-independent) integer annihilator `K_tot > 0` for parabolic `1`-cocycles on `Γ₁(M)` vanishing
  on `X₁^w` along `Γ₁(M p^r)` over rings of characteristic dividing `M p^r`, valid for all `M ≥ 1`
  and all primes `p` (including `p ∣ M`).

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press (1971), Chapter 8.
* H. Hida, *Galois representations into `GL₂(ℤ_p[[X]])` attached to ordinary cusp forms*,
  Invent. Math. **85** (1986), 545–613.
* A. Ash and G. Stevens, *Cohomology of arithmetic groups and congruences between systems of
  Hecke eigenvalues*, J. Reine Angew. Math. **365** (1986), 192–220.
-/

public section

open CongruenceSubgroup DoubleCoset HeckeRing.GL2 HeckeRing.GLn
open Matrix Matrix.SpecialLinearGroup MonoidAlgebra MulOpposite MvPolynomial
open OnePoint hiding map_smul
open Representation TauCeti TauCeti.ModularSymbols TensorProduct
open scoped MatrixGroups MonoidAlgebra

namespace PaperLib.GaloisRepresentation.ModularNewform.ParabolicWeightCore

/-! ### 1. Cuspidal Weight-Two Modular Symbols and Hecke Stability -/

section CuspidalModularSymbols

/-- Möbius action of `SL(2, ℤ)` on `ℙ¹(ℚ) = OnePoint ℚ` via `Matrix.SpecialLinearGroup.mapGL ℚ`. -/
noncomputable scoped instance instMulActionSL2ZOnePointRat : MulAction SL(2, ℤ) (OnePoint ℚ) :=
  MulAction.compHom (OnePoint ℚ) (mapGL ℚ)

private theorem subgroup_smul_onePoint {Γ : Subgroup SL(2, ℤ)} (g : Γ) (α : OnePoint ℚ) :
    g • α = mapGL ℚ (g : SL(2, ℤ)) • α := rfl

/-- Every homogeneous binary form of degree `0` is its constant term times `1`. -/
theorem binaryForm_zero_eq_constantCoeff_smul {R : Type*} [CommRing R]
    (P : homogeneousSubmodule (Fin 2) R 0) :
    P = MvPolynomial.constantCoeff P.1 • (1 : homogeneousSubmodule (Fin 2) R 0) := by
  have h1 : (binaryFormMonomialBasis R 0 0 : homogeneousSubmodule (Fin 2) R 0) = 1 := by
    apply Subtype.ext; rw [coe_binaryFormMonomialBasis]; simp
  have hsum := (binaryFormMonomialBasis R 0).sum_repr P
  rw [Fin.sum_univ_one, h1] at hsum
  have hc : (binaryFormMonomialBasis R 0).repr P 0 = MvPolynomial.constantCoeff P.1 := by
    simpa [Algebra.smul_def] using
      congrArg (fun Q : homogeneousSubmodule (Fin 2) R 0 ↦ MvPolynomial.constantCoeff Q.1) hsum
  rw [← hc]; exact hsum.symm

/-- At weight `w = 0`, `binaryFormRep` acts trivially for every integral `2 × 2` matrix. -/
theorem binaryFormRep_zero_apply {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) ℤ) (P : homogeneousSubmodule (Fin 2) R 0) :
    binaryFormRep R 0 (op M) P = P := by
  rw [binaryForm_zero_eq_constantCoeff_smul P, map_smul]; congr 1
  apply Subtype.ext; rw [coe_binaryFormRep_apply]; simp

/-- At weight `w = 0`, `binaryFormSLRep` acts trivially for every `γ ∈ SL(2, ℤ)`. -/
theorem binaryFormSLRep_zero_apply {R : Type*} [CommRing R]
    (γ : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) R 0) :
    binaryFormSLRep R 0 γ P = P := by rw [binaryFormSLRep_apply, binaryFormRep_zero_apply]

/-- At weight `w = 0`, `binaryFormAdjugateRep` acts trivially for every integral `2 × 2` matrix. -/
theorem binaryFormAdjugateRep_zero_apply {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) ℤ) (P : homogeneousSubmodule (Fin 2) R 0) :
    binaryFormAdjugateRep R 0 M P = P := by
  rw [binaryFormAdjugateRep_apply, binaryFormRep_zero_apply]

/-- Parabolic `1`-cocycle relation on modular symbols `{γ • ∞, ∞} ⊗ P` for `γ ∈ Γ`. -/
theorem symbol_mul_smul_infty {Γ : Subgroup SL(2, ℤ)} {w : ℕ} {x y : SL(2, ℤ)}
    (hx : x ∈ Γ) (P : homogeneousSubmodule (Fin 2) ℤ w) :
    symbol Γ (mapGL ℚ (x * y) • ∞) ∞ P =
      symbol Γ (mapGL ℚ y • ∞) ∞ (binaryFormRep ℤ w (op (x : Matrix (Fin 2) (Fin 2) ℤ)) P) +
        symbol Γ (mapGL ℚ x • ∞) ∞ P := by
  rw [map_mul, mul_smul, ← symbol_mapGL_smul Γ hx (mapGL ℚ y • ∞) ∞ P,
    ← LinearMap.add_apply, symbol_add_symbol]

/-- Linear projection from cusp divisors `R[ℙ¹(ℚ)]` to finitely supported functions on `Γ`-orbits
of cusps. -/
private noncomputable def orbitPushforward (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) :
    R[OnePoint ℚ] →ₗ[R] (Quotient (MulAction.orbitRel Γ (OnePoint ℚ)) →₀ R) :=
  (MonoidAlgebra.basis (OnePoint ℚ) R).constr R fun α ↦
    Finsupp.single (Quotient.mk (MulAction.orbitRel Γ (OnePoint ℚ)) α) (1 : R)

@[simp]
private theorem orbitPushforward_single {R : Type*} [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (α : OnePoint ℚ) (r : R) :
    orbitPushforward R Γ (MonoidAlgebra.single α r) =
      Finsupp.single (Quotient.mk (MulAction.orbitRel Γ (OnePoint ℚ)) α) r := by
  have hsingle : MonoidAlgebra.single α r = r • MonoidAlgebra.basis (OnePoint ℚ) R α := by
    simp [MonoidAlgebra.basis_apply]
  rw [hsingle, map_smul, orbitPushforward, Module.Basis.constr_basis, Finsupp.smul_single,
    smul_eq_mul, mul_one]

private noncomputable def divIntRep (R : Type*) [CommRing R] :
    Representation R (intEntries 2) R[OnePoint ℚ] :=
  (Representation.ofMulAction R (GL (Fin 2) ℚ) (OnePoint ℚ)).comp (intEntries 2).subtype

@[simp]
private theorem divIntRep_single {R : Type*} [CommRing R] (δ : intEntries 2)
    (α : OnePoint ℚ) (r : R) :
    divIntRep R δ (MonoidAlgebra.single α r) = MonoidAlgebra.single ((δ : GL (Fin 2) ℚ) • α) r := by
  simp [divIntRep]

private theorem orbitPushforward_comp_divIntRep_of_mem {R : Type*} [CommRing R]
    (Γ : Subgroup SL(2, ℤ)) {γ : GL (Fin 2) ℚ} (hγ : γ ∈ Γ.map (mapGL ℚ)) :
    orbitPushforward R Γ ∘ₗ divIntRep R ⟨γ, map_mapGL_le_intEntries 2 Γ hγ⟩ =
      orbitPushforward R Γ := by
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hγ
  refine (MonoidAlgebra.basis (OnePoint ℚ) R).ext fun α ↦ ?_
  simp only [LinearMap.comp_apply, MonoidAlgebra.basis_apply, divIntRep_single,
    orbitPushforward_single]
  exact congrArg (Finsupp.single · 1) (Quotient.sound ⟨⟨g, hg⟩, rfl⟩)

private noncomputable def rawCuspOrbitBoundary (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) :
    degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R 0 →ₗ[R]
      (Quotient (MulAction.orbitRel Γ (OnePoint ℚ)) →₀ R) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun D P ↦ MvPolynomial.constantCoeff P.1 • orbitPushforward R Γ D.1)
    (fun _ _ _ ↦ by simp [smul_add]) (fun c _ _ ↦ by simp [smul_comm c])
    (fun _ _ _ ↦ by simp [add_smul]) (fun _ _ _ ↦ by simp [Algebra.smul_def, mul_smul])

@[simp]
private theorem rawCuspOrbitBoundary_tmul {R : Type*} [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (D : degreeZero R) (P : homogeneousSubmodule (Fin 2) R 0) :
    rawCuspOrbitBoundary R Γ (D ⊗ₜ P) = MvPolynomial.constantCoeff P.1 • orbitPushforward R Γ D.1 :=
  rfl

private theorem rawCuspOrbitBoundary_comp_symbolRep {R : Type*} [CommRing R]
    (Γ : Subgroup SL(2, ℤ)) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) :
    rawCuspOrbitBoundary R Γ ∘ₗ symbolRep R 0 γ = rawCuspOrbitBoundary R Γ := by
  refine TensorProduct.ext' fun D P ↦ ?_
  rw [LinearMap.comp_apply, symbolRep_tmul, binaryFormSLRep_zero_apply,
    rawCuspOrbitBoundary_tmul, rawCuspOrbitBoundary_tmul, coe_degreeZeroRep_apply]
  congr 1
  have hmem : mapGL ℚ γ ∈ Γ.map (mapGL ℚ) := Subgroup.mem_map_of_mem _ hγ
  have heq :
      divisorRep R γ D.1 = divIntRep R ⟨mapGL ℚ γ, map_mapGL_le_intEntries 2 Γ hmem⟩ D.1 :=
    LinearMap.congr_fun ((MonoidAlgebra.basis (OnePoint ℚ) R).ext fun α ↦ by
      simp [MonoidAlgebra.basis_apply]) D.1
  rw [heq]; exact LinearMap.congr_fun (orbitPushforward_comp_divIntRep_of_mem Γ hmem) D.1

/-- The weight-two (`w = 0`) cusp-orbit boundary map on `ModularSymbols R Γ 0`, sending
`symbol Γ α β 1` to `Finsupp.single ⟦α⟧ 1 - Finsupp.single ⟦β⟧ 1` in the free `R`-module on
`Γ`-orbits of cusps `OnePoint ℚ`. -/
noncomputable def cuspOrbitBoundary (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) :
    ModularSymbols R Γ 0 →ₗ[R] (Quotient (MulAction.orbitRel Γ (OnePoint ℚ)) →₀ R) :=
  Coinvariants.lift _ (rawCuspOrbitBoundary R Γ) fun γ ↦ by
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype]; exact rawCuspOrbitBoundary_comp_symbolRep Γ γ.2

private theorem cuspOrbitBoundary_mk {R : Type*} [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (x : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R 0) :
    cuspOrbitBoundary R Γ (Coinvariants.mk _ x) = rawCuspOrbitBoundary R Γ x :=
  Coinvariants.lift_mk _ _ _ x

/-- On a weight-two modular symbol `symbol Γ α β 1`, `cuspOrbitBoundary R Γ` evaluates to the
formal difference `Finsupp.single ⟦α⟧ 1 - Finsupp.single ⟦β⟧ 1` of `Γ`-cusp orbits. -/
theorem cuspOrbitBoundary_symbol_one {R : Type*} [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (α β : OnePoint ℚ) :
    cuspOrbitBoundary R Γ (symbol Γ α β 1) =
      Finsupp.single (Quotient.mk (MulAction.orbitRel Γ (OnePoint ℚ)) α) 1 -
        Finsupp.single (Quotient.mk (MulAction.orbitRel Γ (OnePoint ℚ)) β) 1 := by
  have h1 : MvPolynomial.constantCoeff ((1 : homogeneousSubmodule (Fin 2) R 0).1) = 1 := by
    change MvPolynomial.constantCoeff (1 : MvPolynomial (Fin 2) R) = 1; simp
  rw [symbol_apply, cuspOrbitBoundary_mk, rawCuspOrbitBoundary_tmul, h1, one_smul]; simp

/-- The submodule of weight-two cuspidal modular symbols `CuspidalModularSymbols R Γ`, defined as
the kernel of the cusp-orbit boundary map `cuspOrbitBoundary R Γ`. -/
noncomputable def CuspidalModularSymbols (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) :
    Submodule R (ModularSymbols R Γ 0) :=
  LinearMap.ker (cuspOrbitBoundary R Γ)

@[simp]
theorem mem_cuspidalModularSymbols_iff {R : Type*} [CommRing R] {Γ : Subgroup SL(2, ℤ)}
    {x : ModularSymbols R Γ 0} :
    x ∈ CuspidalModularSymbols R Γ ↔ cuspOrbitBoundary R Γ x = 0 := by simp [CuspidalModularSymbols]

/-- Every symbol `{γ • α, α} ⊗ 1` with `γ ∈ Γ` lies in `CuspidalModularSymbols R Γ`. -/
theorem symbol_smul_mem_cuspidalModularSymbols {R : Type*} [CommRing R]
    (Γ : Subgroup SL(2, ℤ)) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (α : OnePoint ℚ) :
    symbol Γ (mapGL ℚ γ • α) α 1 ∈ CuspidalModularSymbols R Γ := by
  rw [mem_cuspidalModularSymbols_iff, cuspOrbitBoundary_symbol_one, sub_eq_zero]
  exact congrArg (Finsupp.single · 1) (Quotient.sound ⟨⟨γ, hγ⟩, rfl⟩)

/-- Induced Hecke operator on cusp-orbit formal sums: right multiplication by `Γ₂` permutes right
cosets of `Γ₁` in `Γ₁ δ Γ₂`, so `HeckeCoset.heckeSum` on `orbitPushforward R Γ₁` factors through
`orbitPushforward R Γ₂`. -/
private noncomputable def heckeOrbitBoundary {R : Type*} [CommRing R]
    (Γ₁ Γ₂ : Subgroup SL(2, ℤ)) {Δ : Submonoid (GL (Fin 2) ℚ)}
    (D : HeckeCoset Δ (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)))
    (hD : (D.out : GL (Fin 2) ℚ) ∈ intEntries 2)
    [Finite (DecompQuotient (Γ₂.map (mapGL ℚ)) (Γ₁.map (mapGL ℚ)) (D.out : GL (Fin 2) ℚ)⁻¹)] :
    (Quotient (MulAction.orbitRel Γ₂ (OnePoint ℚ)) →₀ R) →ₗ[R]
      (Quotient (MulAction.orbitRel Γ₁ (OnePoint ℚ)) →₀ R) :=
  let H := HeckeCoset.heckeSum D (divIntRep R) hD (map_mapGL_le_intEntries 2 Γ₂)
    (orbitPushforward R Γ₁)
  Finsupp.lsum R fun q ↦
    LinearMap.id.smulRight <|
      Quotient.lift (s := MulAction.orbitRel Γ₂ (OnePoint ℚ))
        (fun α ↦ H (MonoidAlgebra.single α 1))
        (fun α β hαβ ↦ by
          obtain ⟨g, rfl⟩ := hαβ
          have hmem : mapGL ℚ (g : SL(2, ℤ)) ∈ Γ₂.map (mapGL ℚ) := Subgroup.mem_map_of_mem _ g.2
          have hinv := HeckeCoset.heckeSum_comp_of_mem D (divIntRep R) hD
            (map_mapGL_le_intEntries 2 Γ₂) (map_mapGL_le_intEntries 2 Γ₁)
            (fun _ hγ ↦ orbitPushforward_comp_divIntRep_of_mem Γ₁ hγ) hmem
          simpa [H, subgroup_smul_onePoint] using
            LinearMap.congr_fun hinv (MonoidAlgebra.single β 1))
        q

private theorem cuspOrbitBoundary_comp_heckeSymbol {R : Type*} [CommRing R]
    (Γ₁ Γ₂ : Subgroup SL(2, ℤ)) {Δ : Submonoid (GL (Fin 2) ℚ)}
    (D : HeckeCoset Δ (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)))
    (hD : (D.out : GL (Fin 2) ℚ) ∈ intEntries 2)
    [Finite (DecompQuotient (Γ₂.map (mapGL ℚ)) (Γ₁.map (mapGL ℚ)) (D.out : GL (Fin 2) ℚ)⁻¹)] :
    cuspOrbitBoundary R Γ₁ ∘ₗ heckeSymbol Γ₁ Γ₂ D hD =
      heckeOrbitBoundary Γ₁ Γ₂ D hD ∘ₗ cuspOrbitBoundary R Γ₂ := by
  let _ : Fintype (DecompQuotient (Γ₂.map (mapGL ℚ)) (Γ₁.map (mapGL ℚ))
      (D.out : GL (Fin 2) ℚ)⁻¹) := Fintype.ofFinite _
  have hOrb : heckeOrbitBoundary Γ₁ Γ₂ D hD ∘ₗ orbitPushforward R Γ₂ =
      HeckeCoset.heckeSum D (divIntRep R) hD (map_mapGL_le_intEntries 2 Γ₂)
        (orbitPushforward R Γ₁) := by
    refine (MonoidAlgebra.basis (OnePoint ℚ) R).ext fun α ↦ ?_
    simp [heckeOrbitBoundary, MonoidAlgebra.basis_apply]
  have hdiv (δ : intEntries 2) (D₀ : degreeZero R) :
      ((degreeZeroGLRep R δ D₀ : degreeZero R) : R[OnePoint ℚ]) = divIntRep R δ D₀.1 := by
    rw [coe_degreeZeroGLRep_apply]
    exact LinearMap.congr_fun ((MonoidAlgebra.basis (OnePoint ℚ) R).ext fun α ↦ by
      simp [MonoidAlgebra.basis_apply]) D₀.1
  refine Coinvariants.hom_ext <| TensorProduct.ext' fun D₀ P ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    cuspOrbitBoundary_mk, rawCuspOrbitBoundary_tmul, map_smul, heckeSymbol_mk, map_sum]
  have hterms :
      (∑ v, cuspOrbitBoundary R Γ₁
        (Coinvariants.mk _
          (symbolIntRep R 0 ⟨rightCosetRep D v,
            rightCosetRep_mem D hD (map_mapGL_le_intEntries 2 Γ₂) v⟩ (D₀ ⊗ₜ P)))) =
      MvPolynomial.constantCoeff P.1 •
        HeckeCoset.heckeSum D (divIntRep R) hD (map_mapGL_le_intEntries 2 Γ₂)
          (orbitPushforward R Γ₁) D₀.1 := by
    rw [HeckeCoset.heckeSum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [symbolIntRep_tmul, binaryFormAdjugateRep_zero_apply, cuspOrbitBoundary_mk,
      rawCuspOrbitBoundary_tmul, hdiv]
  rw [hterms, ← hOrb, LinearMap.comp_apply]

/-- Every integral double-coset Hecke operator at weight `w = 0` maps `CuspidalModularSymbols`
into `CuspidalModularSymbols`. -/
theorem heckeSymbol_mem_cuspidalModularSymbols {R : Type*} [CommRing R]
    (Γ₁ Γ₂ : Subgroup SL(2, ℤ)) {Δ : Submonoid (GL (Fin 2) ℚ)}
    (D : HeckeCoset Δ (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)))
    (hD : (D.out : GL (Fin 2) ℚ) ∈ intEntries 2)
    [Finite (DecompQuotient (Γ₂.map (mapGL ℚ)) (Γ₁.map (mapGL ℚ)) (D.out : GL (Fin 2) ℚ)⁻¹)]
    {x : ModularSymbols R Γ₂ 0} (hx : x ∈ CuspidalModularSymbols R Γ₂) :
    heckeSymbol Γ₁ Γ₂ D hD x ∈ CuspidalModularSymbols R Γ₁ := by
  rw [mem_cuspidalModularSymbols_iff] at hx ⊢
  have h := LinearMap.congr_fun (cuspOrbitBoundary_comp_heckeSymbol Γ₁ Γ₂ D hD) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hx, map_zero] at h
  exact h

/-- `heckeTSymbol R 0 L ℓ` preserves `CuspidalModularSymbols R (Gamma1 L)`. -/
theorem heckeTSymbol_mem_cuspidalModularSymbols (R : Type*) [CommRing R] (L ℓ : ℕ)
    [NeZero L] [NeZero ℓ] {x : ModularSymbols R (Gamma1 L) 0}
    (hx : x ∈ CuspidalModularSymbols R (Gamma1 L)) :
    heckeTSymbol R 0 L ℓ x ∈ CuspidalModularSymbols R (Gamma1 L) := by
  rw [heckeTSymbol_def]
  exact heckeSymbol_mem_cuspidalModularSymbols (Gamma1 L) (Gamma1 L) (diagCosetGamma1 L ℓ)
    (Delta0_le_intEntries L (diagCosetGamma1 L ℓ).out.2) hx

/-- `diamondSymbol R 0 L u` preserves `CuspidalModularSymbols R (Gamma1 L)`. -/
theorem diamondSymbol_mem_cuspidalModularSymbols (R : Type*) [CommRing R] (L : ℕ) [NeZero L]
    (u : (ZMod L)ˣ) {x : ModularSymbols R (Gamma1 L) 0}
    (hx : x ∈ CuspidalModularSymbols R (Gamma1 L)) :
    diamondSymbol R 0 L u x ∈ CuspidalModularSymbols R (Gamma1 L) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective u
  rw [diamondSymbol_eq_heckeSymbol g hg]
  exact heckeSymbol_mem_cuspidalModularSymbols (Gamma1 L) (Gamma1 L) (diamondCosetGamma1 L g)
    (Delta0_le_intEntries L (diamondCosetGamma1 L g).out.2) hx

/-- Restricted Hecke operator `T_ℓ` on `CuspidalModularSymbols R (Gamma1 L)`. -/
noncomputable def cuspidalHeckeT (R : Type*) [CommRing R] (L ℓ : ℕ) [NeZero L] :
    Module.End R (CuspidalModularSymbols R (Gamma1 L)) :=
  LinearMap.restrict
    (heckeSymbol (Gamma1 L) (Gamma1 L) (diagCosetGamma1 L ℓ)
      (Delta0_le_intEntries L (diagCosetGamma1 L ℓ).out.2))
    fun _ hx ↦ heckeSymbol_mem_cuspidalModularSymbols (Gamma1 L) (Gamma1 L) (diagCosetGamma1 L ℓ)
      (Delta0_le_intEntries L (diagCosetGamma1 L ℓ).out.2) hx

@[simp]
theorem coe_cuspidalHeckeT_apply {R : Type*} [CommRing R] (L ℓ : ℕ) [NeZero L] [NeZero ℓ]
    (x : CuspidalModularSymbols R (Gamma1 L)) :
    (cuspidalHeckeT R L ℓ x : ModularSymbols R (Gamma1 L) 0) =
      heckeTSymbol R 0 L ℓ (x : ModularSymbols R (Gamma1 L) 0) := by
  rw [heckeTSymbol_def]
  simp [cuspidalHeckeT]

/-- Restricted diamond operator `⟨u⟩` on `CuspidalModularSymbols R (Gamma1 L)`. -/
noncomputable def cuspidalDiamond (R : Type*) [CommRing R] (L : ℕ) [NeZero L] (u : (ZMod L)ˣ) :
    Module.End R (CuspidalModularSymbols R (Gamma1 L)) :=
  LinearMap.restrict (diamondSymbol R 0 L u)
    fun _ hx ↦ diamondSymbol_mem_cuspidalModularSymbols R L u hx

@[simp]
theorem coe_cuspidalDiamond_apply {R : Type*} [CommRing R] (L : ℕ) [NeZero L] (u : (ZMod L)ˣ)
    (x : CuspidalModularSymbols R (Gamma1 L)) :
    (cuspidalDiamond R L u x : ModularSymbols R (Gamma1 L) 0) =
      diamondSymbol R 0 L u (x : ModularSymbols R (Gamma1 L) 0) := by
  simp [cuspidalDiamond]

end CuspidalModularSymbols

/-! ### 2. Vandermonde Lower-Unipotent Span and Bounded `H¹` Torsion -/

section ParabolicCocycleTorsion

/-- Uniform positive integer Vandermonde annihilator: any `(n + 1)`-tuple of elements in an abelian
group whose polynomial evaluations at `0, 1, …, n` vanish is killed by `K_v > 0`. -/
theorem exists_vandermonde_int_annihilator (n : ℕ) :
    ∃ K_v : ℕ, 0 < K_v ∧ ∀ {A : Type*} [AddCommGroup A] (a : Fin (n + 1) → A),
      (∀ t : Fin (n + 1), ∑ j : Fin (n + 1), ((t : ℕ) : ℤ) ^ (j : ℕ) • a j = 0) →
      ∀ i : Fin (n + 1), (K_v : ℤ) • a i = 0 := by
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.vandermonde fun t : Fin (n + 1) ↦ ((t : ℕ) : ℤ)
  have hdet_pos : 0 < V.det := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
    have hij : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
    omega
  refine ⟨V.det.natAbs, Int.natAbs_pos.mpr hdet_pos.ne', fun {A} _ a ha i ↦ ?_⟩
  rw [Int.natAbs_of_nonneg hdet_pos.le]
  have h0 : ∑ t : Fin (n + 1), V.adjugate i t • ∑ j : Fin (n + 1), V t j • a j = 0 := by
    simp [V, ha]
  have hswap : (∑ t : Fin (n + 1), V.adjugate i t • ∑ j : Fin (n + 1), V t j • a j) =
      ∑ j : Fin (n + 1), (V.adjugate * V) i j • a j := by
    simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  rw [hswap, Matrix.adjugate_mul, Finset.sum_eq_single i
    (fun j _ hji ↦ by simp [Matrix.one_apply_ne (Ne.symm hji)]) (by simp)] at h0
  simpa using h0

/-- A `1`-cocycle on `Γ₁(M)` with values in `Hom_ℤ(V_w, B)` for the right `SL(2, ℤ)` action
`binaryFormRep ℤ w (op ·)`. -/
@[expose]
def IsParabolicCocycle (M w : ℕ) {B : Type} [CommRing B]
    (c : ↥(Gamma1 M) → (homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B)) : Prop :=
  ∀ x y : ↥(Gamma1 M), ∀ P,
    c (x * y) P = c y (binaryFormRep ℤ w (op (x.1 : Matrix (Fin 2) (Fin 2) ℤ)) P) + c x P

/-- Two `1`-cocycles `c₁, c₂` on `Γ₁(M)` differ by a `1`-coboundary `P ↦ v₀(P ∣ g) - v₀(P)`. -/
@[expose]
def CoboundaryEquiv (M w : ℕ) {B : Type} [CommRing B]
    (c₁ c₂ : ↥(Gamma1 M) → (homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B)) : Prop :=
  ∃ v₀ : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B,
    ∀ g : ↥(Gamma1 M), ∀ P,
      c₁ g P - c₂ g P = v₀ (binaryFormRep ℤ w (op (g.1 : Matrix (Fin 2) (Fin 2) ℤ)) P) - v₀ P

/-- Transitivity of `CoboundaryEquiv`. -/
theorem coboundaryEquiv_trans {M w : ℕ} {B : Type} [CommRing B]
    {c₁ c₂ c₃ : ↥(Gamma1 M) → (homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B)}
    (h₁₂ : CoboundaryEquiv M w c₁ c₂) (h₂₃ : CoboundaryEquiv M w c₂ c₃) :
    CoboundaryEquiv M w c₁ c₃ := by
  obtain ⟨v₁, hv₁⟩ := h₁₂; obtain ⟨v₂, hv₂⟩ := h₂₃
  refine ⟨v₁ + v₂, fun g P ↦ ?_⟩
  have h1 := hv₁ g P; have h2 := hv₂ g P
  simp only [LinearMap.add_apply]; abel_nf; linear_combination h1 + h2

/-- Scalar compatibility of `CoboundaryEquiv` under `ℤ`-scaling. -/
theorem coboundaryEquiv_zsmul {M w : ℕ} {B : Type} [CommRing B] (k : ℤ)
    {c₁ c₂ : ↥(Gamma1 M) → (homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B)}
    (h : CoboundaryEquiv M w c₁ c₂) :
    CoboundaryEquiv M w (fun g ↦ k • c₁ g) (fun g ↦ k • c₂ g) := by
  obtain ⟨v₀, hv₀⟩ := h
  refine ⟨k • v₀, fun g P ↦ ?_⟩
  simp only [LinearMap.smul_apply, ← smul_sub, hv₀ g P]

/-- Finite-index corestriction annihilation: any parabolic `1`-cocycle on `Γ₁(M)` vanishing on a
finite-index subgroup `H ≤ SL(2, ℤ)` becomes a `1`-coboundary after multiplication by the index
`[Γ₁(M) : Γ₁(M) ∩ H]`. -/
theorem exists_coboundary_of_ker_normal (M w : ℕ) {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] :
    ∃ K_tr : ℕ, 0 < K_tr ∧ ∀ {B : Type} [CommRing B]
      (c : ↥(Gamma1 M) → (homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B)),
      IsParabolicCocycle M w c → (∀ h : ↥(Gamma1 M), h.1 ∈ H → c h = 0) →
      CoboundaryEquiv M w (fun g ↦ (K_tr : ℤ) • c g) 0 := by
  let N_sub : Subgroup ↥(Gamma1 M) := H.subgroupOf (Gamma1 M)
  let _ : Fintype (↥(Gamma1 M) ⧸ N_sub) := Subgroup.fintypeOfIndexNeZero N_sub.index_ne_zero
  refine ⟨Fintype.card (↥(Gamma1 M) ⧸ N_sub), Fintype.card_pos, fun {B} _ c hcoc hker ↦ ?_⟩
  let v₀ : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B :=
    -∑ q : ↥(Gamma1 M) ⧸ N_sub, c (Quotient.out q)
  refine ⟨v₀, fun g P ↦ ?_⟩
  have hcoset (q : ↥(Gamma1 M) ⧸ N_sub) :
      c g P = c (Quotient.out (g • q)) P -
        c (Quotient.out q) (binaryFormRep ℤ w (op (g.1 : Matrix (Fin 2) (Fin 2) ℤ)) P) := by
    let h_q : ↥(Gamma1 M) := (Quotient.out (g • q))⁻¹ * (g * Quotient.out q)
    have hmem : h_q ∈ N_sub := QuotientGroup.eq.mp <| by
      have hout1 : (QuotientGroup.mk (Quotient.out (g • q)) : ↥(Gamma1 M) ⧸ N_sub) = g • q :=
        Quotient.out_eq' (g • q)
      have hout2 : (QuotientGroup.mk (g * Quotient.out q) : ↥(Gamma1 M) ⧸ N_sub) = g • q := by
        conv_rhs => rw [← Quotient.out_eq' q]
        rfl
      exact hout1.trans hout2.symm
    have hmul : g * Quotient.out q = Quotient.out (g • q) * h_q := by simp [h_q]
    have hc_eq := congrArg (fun f : _ →ₗ[ℤ] B ↦ f P) (congrArg c hmul)
    rw [hcoc, hcoc, hker h_q hmem, LinearMap.zero_apply, zero_add] at hc_eq
    exact eq_sub_of_add_eq' hc_eq
  have hsum := Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) ↦ hcoset q
  have hperm : ∑ x : ↥(Gamma1 M) ⧸ N_sub, c (Quotient.out (g • x)) P =
      ∑ x : ↥(Gamma1 M) ⧸ N_sub, c (Quotient.out x) P := by
    simpa [MulAction.toPerm_apply] using
      Equiv.sum_comp (MulAction.toPerm g) (fun x : ↥(Gamma1 M) ⧸ N_sub ↦ c (Quotient.out x) P)
  rw [Finset.sum_const, Finset.card_univ, ← natCast_zsmul, Finset.sum_sub_distrib, hperm] at hsum
  simp only [Pi.zero_apply, LinearMap.zero_apply, sub_zero, LinearMap.smul_apply, hsum, v₀,
    LinearMap.neg_apply, LinearMap.sum_apply]; abel

private theorem exists_inv_mod_level {M p r : ℕ} (hr : 1 ≤ r) {z : ℤ}
    (hz : ((M * p : ℕ) : ℤ) ∣ z) :
    ∃ v : ℤ, ((M * p ^ r : ℕ) : ℤ) ∣ (1 + z) * v - 1 := by
  let v : ℤ := ∑ k ∈ Finset.range r, (-z) ^ k
  have hgeom : ∀ n : ℕ, (1 + z) * (∑ k ∈ Finset.range n, (-z) ^ k) = 1 - (-z) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  refine ⟨v, ?_⟩
  rw [show (1 + z) * v - 1 = -((-z) ^ r) by linarith [hgeom r], dvd_neg]
  have hL : ((M * p ^ r : ℕ) : ℤ) ∣ (((M * p) ^ r : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr
    (mul_pow M p r ▸ Nat.mul_dvd_mul_right (dvd_pow_self M (by omega)) (p ^ r))
  exact hL.trans (by simpa using pow_dvd_pow_of_dvd (dvd_neg.mpr hz) r)

private theorem dvd_binaryFormMonomialBasis_repr_of_map_eq_zero {L w : ℕ}
    (Q : homogeneousSubmodule (Fin 2) ℤ w)
    (hmap : MvPolynomial.map (Int.castRingHom (ZMod L)) Q.1 = 0) (j : Fin (w + 1)) :
    (L : ℤ) ∣ (binaryFormMonomialBasis ℤ w).repr Q j := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h0 : mapHomogeneousSubmodule (Int.castRingHom (ZMod L)) w Q = 0 :=
    Subtype.ext (by rw [coe_mapHomogeneousSubmodule_apply, hmap]; rfl)
  have hterm (k : Fin (w + 1)) :
      mapHomogeneousSubmodule (Int.castRingHom (ZMod L)) w
          (((binaryFormMonomialBasis ℤ w).repr Q k) • binaryFormMonomialBasis ℤ w k) =
        (((binaryFormMonomialBasis ℤ w).repr Q k : ℤ) : ZMod L) •
          binaryFormMonomialBasis (ZMod L) w k := by
    apply Subtype.ext
    rw [coe_mapHomogeneousSubmodule_apply, Submodule.coe_smul, Submodule.coe_smul,
      coe_binaryFormMonomialBasis, coe_binaryFormMonomialBasis, zsmul_eq_mul, smul_eq_C_mul,
      map_mul, map_intCast, map_mul, map_pow, map_pow, map_X, map_X,
      map_intCast (C (σ := Fin 2) (R := ZMod L))]
  have hsum : ∑ k : Fin (w + 1), (((binaryFormMonomialBasis ℤ w).repr Q k : ℤ) : ZMod L) •
      binaryFormMonomialBasis (ZMod L) w k = 0 := by
    rw [← h0]
    conv_rhs => rw [← (binaryFormMonomialBasis ℤ w).sum_repr Q]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (hterm k).symm
  exact (Fintype.linearIndependent_iff.mp
    (binaryFormMonomialBasis (ZMod L) w).linearIndependent _ hsum) j

private theorem binaryFormRep_eq_of_mem_Gamma_level {B : Type} [CommRing B] {L w : ℕ}
    (hLB : (L : B) = 0) {h : SL(2, ℤ)} (hh : h ∈ Gamma L)
    (v : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B) (P : homogeneousSubmodule (Fin 2) ℤ w) :
    v (binaryFormRep ℤ w (op (h : Matrix (Fin 2) (Fin 2) ℤ)) P) = v P := by
  refine sub_eq_zero.mp ?_
  rw [← map_sub]
  set Q := binaryFormRep ℤ w (op (h : Matrix (Fin 2) (Fin 2) ℤ)) P - P
  rw [← (binaryFormMonomialBasis ℤ w).sum_repr Q, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  obtain ⟨q, hq⟩ : (L : ℤ) ∣ (binaryFormMonomialBasis ℤ w).repr Q j := by
    refine dvd_binaryFormMonomialBasis_repr_of_map_eq_zero Q ?_ j
    have h1 : linearSubst (1 : Matrix (Fin 2) (Fin 2) (ZMod L)) = AlgHom.id _ _ :=
      algHom_ext fun i ↦ by fin_cases i <;> simp
    have hm : (h : Matrix (Fin 2) (Fin 2) ℤ).map
        (⇑(Int.castRingHom (ZMod L)) ∘ (Int.cast : ℤ → ℤ)) = 1 := by
      simpa [Function.comp_def] using map_eq_one_of_mem_Gamma hh
    simp only [Q, Submodule.coe_sub, coe_binaryFormRep_apply, map_sub, map_linearSubst,
      Matrix.map_map, hm, h1, AlgHom.id_apply, sub_self]
  rw [map_zsmul, hq, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, hLB, zero_mul, zero_mul]

private theorem apply_binaryFormRep_diag_mod {B : Type} [CommRing B] {L w : ℕ}
    (hLB : (L : B) = 0) {D : SL(2, ℤ)} {u v : ℤ}
    (hD : (D : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L)) =
      !![(u : ZMod L), 0; 0, (v : ZMod L)])
    (φ : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B) (i : Fin (w + 1)) :
    φ (binaryFormRep ℤ w (op (D : Matrix (Fin 2) (Fin 2) ℤ)) (binaryFormMonomialBasis ℤ w i)) =
      ((u : B) ^ (i : ℕ) * (v : B) ^ (w - i)) * φ (binaryFormMonomialBasis ℤ w i) := by
  set Q := binaryFormRep ℤ w (op (D : Matrix (Fin 2) (Fin 2) ℤ)) (binaryFormMonomialBasis ℤ w i) -
    (u ^ (i : ℕ) * v ^ (w - i)) • binaryFormMonomialBasis ℤ w i
  suffices φ Q = 0 by
    dsimp only [Q] at this
    rw [map_sub, map_zsmul, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow] at this
    exact sub_eq_zero.mp this
  rw [← (binaryFormMonomialBasis ℤ w).sum_repr Q, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  obtain ⟨q, hq⟩ : (L : ℤ) ∣ (binaryFormMonomialBasis ℤ w).repr Q j := by
    refine dvd_binaryFormMonomialBasis_repr_of_map_eq_zero Q ?_ j
    have hm : (D : Matrix (Fin 2) (Fin 2) ℤ).map
        (⇑(Int.castRingHom (ZMod L)) ∘ (Int.cast : ℤ → ℤ)) =
        !![(u : ZMod L), 0; 0, (v : ZMod L)] := by simpa [Function.comp_def] using hD
    simp only [Q, Submodule.coe_sub, Submodule.coe_smul, coe_binaryFormRep_apply,
      coe_binaryFormMonomialBasis, zsmul_eq_mul, map_sub, map_mul, map_pow, map_X,
      map_linearSubst, Matrix.map_map, map_intCast, hm]
    simp only [linearSubst_X, Fin.sum_univ_two, Matrix.of_apply, cons_val_zero,
      cons_val_one, cons_val_fin_one, map_zero, zero_mul, add_zero, zero_add, mul_pow,
      Int.cast_mul, Int.cast_pow, map_intCast (C (σ := Fin 2) (R := ZMod L))]
    ring
  rw [map_zsmul, hq, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, hLB, zero_mul, zero_mul]

private theorem binaryFormRep_upperUnip_monomial (w : ℕ) (z : ℤ) (i : Fin (w + 1)) :
    binaryFormRep ℤ w (op !![1, z; 0, 1]) (binaryFormMonomialBasis ℤ w i) =
      ∑ k : Fin (i.1 + 1), ((i.1.choose k.1 : ℤ) * z ^ (i.1 - k.1)) •
        binaryFormMonomialBasis ℤ w ⟨k.1, by omega⟩ := by
  apply Subtype.ext
  rw [coe_binaryFormRep_apply, coe_binaryFormMonomialBasis, Submodule.coe_sum]
  have hX0 : linearSubst ((!![1, z; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℤ))
      (X 0) = X 0 + C z * X 1 := by simp [linearSubst_X, Fin.sum_univ_two]
  have hX1 : linearSubst ((!![1, z; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℤ))
      (X 1) = X 1 := by simp [linearSubst_X, Fin.sum_univ_two]
  rw [map_mul, map_pow, map_pow, hX0, hX1, add_pow, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.1 ≤ i.1 := Nat.lt_succ_iff.mp k.2
  have hexp : i.1 - k.1 + (w - i.1) = w - k.1 := by omega
  have hCz : C (σ := Fin 2) z = (z : MvPolynomial (Fin 2) ℤ) := by simp
  rw [Submodule.coe_smul, coe_binaryFormMonomialBasis, zsmul_eq_mul, mul_pow,
    Int.cast_mul, Int.cast_natCast, Int.cast_pow, hCz]
  change X 0 ^ k.1 * ((z : MvPolynomial _ ℤ) ^ (i.1 - k.1) * X 1 ^ (i.1 - k.1)) *
      (i.1.choose k.1 : MvPolynomial _ ℤ) * X 1 ^ (w - i.1) =
    (i.1.choose k.1 : MvPolynomial _ ℤ) * (z : MvPolynomial _ ℤ) ^ (i.1 - k.1) *
      (X 0 ^ k.1 * X 1 ^ (w - k.1))
  rw [← hexp, pow_add]; ring

private theorem binaryFormRep_lowerUnip_monomial (w : ℕ) (z : ℤ) (i : Fin (w + 1)) :
    binaryFormRep ℤ w (op !![1, 0; z, 1]) (binaryFormMonomialBasis ℤ w i) =
      ∑ l : Fin (w - i.1 + 1), (((w - i.1).choose l.1 : ℤ) * z ^ l.1) •
        binaryFormMonomialBasis ℤ w ⟨i.1 + l.1, by omega⟩ := by
  apply Subtype.ext
  rw [coe_binaryFormRep_apply, coe_binaryFormMonomialBasis, Submodule.coe_sum]
  have hX0 : linearSubst ((!![1, 0; z, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℤ))
      (X 0) = X 0 := by simp [linearSubst_X, Fin.sum_univ_two]
  have hX1 : linearSubst ((!![1, 0; z, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℤ))
      (X 1) = C z * X 0 + X 1 := by simp [linearSubst_X, Fin.sum_univ_two]
  rw [map_mul, map_pow, map_pow, hX0, hX1, add_pow, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have _hl : l.1 ≤ w - i.1 := Nat.lt_succ_iff.mp l.2
  have hexp : w - (i.1 + l.1) = w - i.1 - l.1 := by omega
  have hCz : C (σ := Fin 2) z = (z : MvPolynomial (Fin 2) ℤ) := by simp
  rw [Submodule.coe_smul, coe_binaryFormMonomialBasis, zsmul_eq_mul, mul_pow,
    Int.cast_mul, Int.cast_natCast, Int.cast_pow, hCz]
  change X 0 ^ i.1 * (((z : MvPolynomial _ ℤ) ^ l.1 * X 0 ^ l.1) * X 1 ^ (w - i.1 - l.1) *
      ((w - i.1).choose l.1 : MvPolynomial _ ℤ)) =
    ((w - i.1).choose l.1 : MvPolynomial _ ℤ) * (z : MvPolynomial _ ℤ) ^ l.1 *
      (X 0 ^ (i.1 + l.1) * X 1 ^ (w - (i.1 + l.1)))
  rw [pow_add, hexp]; ring

private theorem map_fin_two_zmod (L : ℕ) (a b c d : ℤ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L)) =
      !![(a : ZMod L), (b : ZMod L); (c : ZMod L), (d : ZMod L)] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem map_coe_mul_zmod {M L : ℕ} (x y : ↥(Gamma1 M)) :
    ((x * y).1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L)) =
      (x.1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L)) *
        (y.1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L)) := by
  rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  simpa only [RingHom.mapMatrix_apply] using map_mul (Int.castRingHom (ZMod L)).mapMatrix
    ((x.1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ((y.1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)

private theorem cocycle_eq_of_mod_eq {M L w : ℕ} {B : Type} [CommRing B]
    {c : ↥(Gamma1 M) → (homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B)}
    (hcoc : IsParabolicCocycle M w c) (hker : ∀ h : ↥(Gamma1 M), h.1 ∈ Gamma L → c h = 0)
    {x y : ↥(Gamma1 M)}
    (heq : (x.1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L)) =
      (y.1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L))) :
    c x = c y := by
  let h : ↥(Gamma1 M) := x⁻¹ * y
  have hmap_eq : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod L)) x.1 =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod L)) y.1 := Subtype.ext heq
  have hh_mem : h.1 ∈ Gamma L := Gamma_mem'.mpr <| by simp [h, map_mul, map_inv, hmap_eq]
  have hmul : y = x * h := by simp [h]
  ext P; rw [hmul, hcoc, hker h hh_mem, LinearMap.zero_apply, zero_add]

private theorem cocycle_one_eq_zero {M w : ℕ} {B : Type} [CommRing B]
    {c : ↥(Gamma1 M) → (homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B)}
    (hcoc : IsParabolicCocycle M w c) : c 1 = 0 := LinearMap.ext fun P ↦ by
  have h := hcoc 1 1 P
  simp only [mul_one, Subgroup.coe_one, Matrix.SpecialLinearGroup.coe_one, op_one, map_one,
    one_apply_eq_self] at h
  have h' := congrArg (· - c 1 P) h
  simp only [sub_self, add_sub_cancel_left] at h'
  exact h'.symm

private theorem cocycle_zpow_eq_zero {M w : ℕ} {B : Type} [CommRing B]
    {c : ↥(Gamma1 M) → (homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B)}
    (hcoc : IsParabolicCocycle M w c) {g : ↥(Gamma1 M)} (hg : c g = 0) (z : ℤ) :
    c (g ^ z) = 0 := by
  have hc1 : c 1 = 0 := cocycle_one_eq_zero hcoc
  have hpow : ∀ n : ℕ, c (g ^ n) = 0 := fun n ↦ by
    induction n with
    | zero => simpa using hc1
    | succ n ih =>
      ext P; rw [pow_succ', hcoc, ih, hg, LinearMap.zero_apply, LinearMap.zero_apply, add_zero]
  cases z with
  | ofNat n => simpa using hpow n
  | negSucc n =>
    ext P
    have h := hcoc (g ^ (n + 1)) (g ^ (n + 1))⁻¹
      (binaryFormRep ℤ w (op (((g ^ (n + 1))⁻¹).1 : Matrix (Fin 2) (Fin 2) ℤ)) P)
    rw [mul_inv_cancel, hc1, hpow (n + 1), LinearMap.zero_apply, add_zero,
      ← binaryFormRep_op_mul_apply, ← Matrix.SpecialLinearGroup.coe_mul, ← Subgroup.coe_mul,
      inv_mul_cancel, Subgroup.coe_one, Matrix.SpecialLinearGroup.coe_one, op_one, map_one,
      one_apply_eq_self] at h
    rw [Int.negSucc_eq, _root_.zpow_neg, ← Nat.cast_succ, zpow_natCast]
    exact h.symm

private theorem lift_diag_mem_Gamma1 {M L q : ℕ} (hqM : M ∣ q) (hqL : q ∣ L)
    {u v : ℤ} (huv : (L : ℤ) ∣ u * v - 1) (huq : (q : ℤ) ∣ u - 1) :
    ∃ D : ↥(Gamma1 M),
      (D.1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L)) =
        !![(u : ZMod L), 0; 0, (v : ZMod L)] := by
  have hdet : (!![(u : ZMod L), 0; 0, (v : ZMod L)] : Matrix (Fin 2) (Fin 2) (ZMod L)).det = 1 := by
    rw [det_fin_two_of, mul_zero, sub_zero, ← Int.cast_mul, ← sub_eq_zero, ← Int.cast_one,
      ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mpr huv
  obtain ⟨g, hg⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective ⟨_, hdet⟩
  have hmat : (g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L)) =
      !![(u : ZMod L), 0; 0, (v : ZMod L)] := by
    simpa [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply] using
      congrArg Subtype.val hg
  have hgM : g ∈ Gamma1 M := by
    refine Gamma_le_Gamma1 M (Gamma_le_Gamma_of_dvd hqM (Gamma_mem'.mpr (Subtype.ext ?_)))
    have hcast_fn : (Int.castRingHom (ZMod q) : ℤ → ZMod q) =
        (ZMod.castHom hqL (ZMod q)) ∘ (Int.castRingHom (ZMod L)) := funext fun z ↦ by simp
    have hu1 : (u : ZMod q) = 1 := by
      rw [← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr huq
    have hv1 : (v : ZMod q) = 1 := by
      have hmv : (u : ZMod q) * (v : ZMod q) - 1 = 0 := by
        rw [← Int.cast_mul, ← Int.cast_one, ← Int.cast_sub]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr
          ((Int.natCast_dvd_natCast.mpr hqL).trans huv)
      rw [hu1, one_mul, sub_eq_zero] at hmv; exact hmv
    rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.coe_one,
      hcast_fn, ← Matrix.map_map, hmat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hu1, hv1]
  exact ⟨⟨g, hgM⟩, hmat⟩

private theorem kill_diag_below_last {M L w : ℕ} {B : Type} [CommRing B] (hw : 1 ≤ w)
    {c : ↥(Gamma1 M) → (homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B)}
    (hcoc : IsParabolicCocycle M w c) (hker : ∀ h : ↥(Gamma1 M), h.1 ∈ Gamma L → c h = 0)
    (hcT : c ⟨ModularGroup.T, by simp⟩ = 0)
    {D : ↥(Gamma1 M)} {u : ℕ} {v : ℤ} (huv : (L : ℤ) ∣ (u : ℤ) * v - 1)
    (hD : (D.1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L)) =
      !![((u : ℤ) : ZMod L), 0; 0, (v : ZMod L)]) :
    ∀ i : Fin (w + 1), i.1 < w →
      ((w.factorial * (u ^ 2) ^ w : ℕ) : ℤ) • c D (binaryFormMonomialBasis ℤ w i) = 0 := by
  let T_M : ↥(Gamma1 M) := ⟨ModularGroup.T, by simp⟩
  have hcT' : c T_M = 0 := hcT
  have huv_mod : ((u : ZMod L)) * (v : ZMod L) = 1 := by
    rw [← sub_eq_zero, ← Int.cast_natCast, ← Int.cast_mul, ← Int.cast_one, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mpr huv
  have hT_pow : ((T_M ^ (u ^ 2)).1 : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, ((u ^ 2 : ℕ) : ℤ); 0, 1] := by
    rw [Subgroup.coe_pow, ← zpow_natCast]; exact ModularGroup.coe_T_zpow _
  have hT1 : (T_M.1 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := by
    change (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1]; simp
  have hcomm : c (D * T_M) = c (T_M ^ (u ^ 2) * D) := by
    apply cocycle_eq_of_mod_eq hcoc hker
    rw [map_coe_mul_zmod, map_coe_mul_zmod, hD, hT_pow, hT1]
    have h01 : (u : ZMod L) ^ 2 * (v : ZMod L) = (u : ZMod L) := by
      linear_combination (u : ZMod L) * huv_mod
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h01]
  have hrel (j : Fin (w + 1)) :
      c D (binaryFormRep ℤ w (op !![1, ((u ^ 2 : ℕ) : ℤ); 0, 1]) (binaryFormMonomialBasis ℤ w j) -
        binaryFormMonomialBasis ℤ w j) = 0 := by
    have heq := congrArg (fun f : _ →ₗ[ℤ] B ↦ f (binaryFormMonomialBasis ℤ w j)) hcomm
    have hcTm : c (T_M ^ (u ^ 2)) = 0 := by
      simpa using cocycle_zpow_eq_zero hcoc hcT' ((u ^ 2 : ℕ) : ℤ)
    rw [hcoc, hcoc, hcT', hcTm, LinearMap.zero_apply, LinearMap.zero_apply, zero_add, add_zero,
      hT_pow] at heq
    rw [map_sub, heq, sub_self]
  have hind : ∀ n : ℕ, ∀ (hn : n < w),
      (((n + 1).factorial * (u ^ 2) ^ (n + 1) : ℕ) : ℤ) •
        c D (binaryFormMonomialBasis ℤ w ⟨n, by omega⟩) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        intro _
        have hr := hrel ⟨1, by omega⟩
        rw [binaryFormRep_upperUnip_monomial, Fin.sum_univ_two] at hr
        simp only [Fin.val_zero, Fin.val_one, Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero,
          pow_one, Nat.sub_self, pow_zero] at hr
        rw [show ((1 : ℕ) : ℤ) * 1 = 1 by norm_num, one_smul, add_sub_cancel_right, map_zsmul] at hr
        simpa using hr
      | succ n =>
        intro hn
        have hr := hrel ⟨n + 2, by omega⟩
        rw [binaryFormRep_upperUnip_monomial, Fin.sum_univ_castSucc] at hr
        simp only [Fin.val_last, Nat.choose_self, Nat.sub_self, pow_zero] at hr
        rw [show ((1 : ℕ) : ℤ) * 1 = 1 by norm_num, one_smul, add_sub_cancel_right,
          Fin.sum_univ_castSucc, map_add, map_sum, map_zsmul] at hr
        simp only [Fin.val_last, Fin.val_castSucc] at hr
        rw [Nat.choose_succ_self_right (n + 1), show n + 2 - (n + 1) = 1 by omega, pow_one] at hr
        let M_prev : ℕ := (n + 1).factorial * (u ^ 2) ^ (n + 1)
        have hmul := congrArg ((M_prev : ℤ) • ·) hr
        rw [smul_add, smul_zero, Finset.smul_sum] at hmul
        have hprev_zero : (∑ x : Fin (n + 1), (M_prev : ℤ) •
            (c D ((((n + 2).choose x.1 : ℤ) * ((u ^ 2 : ℕ) : ℤ) ^ (n + 2 - x.1)) •
              binaryFormMonomialBasis ℤ w ⟨x.1, by omega⟩))) = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          obtain ⟨q_f, hq_f⟩ := mul_dvd_mul
            (Nat.factorial_dvd_factorial (by omega : x.1 + 1 ≤ n + 1))
            (pow_dvd_pow (u ^ 2) (by omega : x.1 + 1 ≤ n + 1))
          rw [map_zsmul, smul_comm (M_prev : ℤ),
            show (M_prev : ℤ) = (q_f : ℤ) * (((x.1 + 1).factorial *
              (u ^ 2) ^ (x.1 + 1) : ℕ) : ℤ) by exact_mod_cast hq_f.trans (mul_comm _ _),
            mul_smul (q_f : ℤ), ih x.1 (by omega) (by omega), smul_zero, smul_zero]
        rw [hprev_zero, zero_add, smul_smul] at hmul
        have hgoal_eq : (M_prev : ℤ) * (((n + 2 : ℕ) : ℤ) * ((u ^ 2 : ℕ) : ℤ)) =
            (((n + 2).factorial * (u ^ 2) ^ (n + 2) : ℕ) : ℤ) := by
          dsimp only [M_prev]; rw [Nat.factorial_succ (n + 1), pow_succ (u ^ 2) (n + 1)]
          push_cast; ring
        rwa [hgoal_eq] at hmul
  intro i hi
  obtain ⟨q_d, hq_d⟩ := mul_dvd_mul (Nat.factorial_dvd_factorial (Nat.succ_le_of_lt hi))
    (pow_dvd_pow (u ^ 2) (Nat.succ_le_of_lt hi))
  rw [show ((w.factorial * (u ^ 2) ^ w : ℕ) : ℤ) =
    (q_d : ℤ) * (((i.1 + 1).factorial * (u ^ 2) ^ (i.1 + 1) : ℕ) : ℤ) by
      exact_mod_cast hq_d.trans (mul_comm _ _),
    mul_smul, hind i.1 hi, smul_zero]

private def lowerUnipElem {M q : ℕ} (hqM : M ∣ q) : ↥(Gamma1 M) :=
  ⟨⟨!![1, 0; (q : ℤ), 1], by simp [det_fin_two_of]⟩,
    mem_Gamma1_of_dvd_lowerRow
      (by change (M : ℤ) ∣ (q : ℤ); exact Int.natCast_dvd_natCast.mpr hqM)
      (by change (M : ℤ) ∣ (1 : ℤ) - 1; simp)⟩

private def upperUnipElem (M q : ℕ) : ↥(Gamma1 M) :=
  (⟨ModularGroup.T, by simp⟩ : ↥(Gamma1 M)) ^ q

private theorem lowerUnipElem_zpow {M q : ℕ} (hqM : M ∣ q) (z : ℤ) :
    ((lowerUnipElem hqM ^ z).1 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; z * (q : ℤ), 1] := by
  have hnat : ∀ n : ℕ, ((lowerUnipElem hqM ^ n).1 : Matrix _ _ ℤ) =
      !![1, 0; (n : ℤ) * (q : ℤ), 1] := fun n ↦ by
    induction n with
    | zero => ext a b; fin_cases a <;> fin_cases b <;> simp
    | succ n ih =>
      rw [pow_succ, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ih]
      change !![1, 0; (n : ℤ) * (q : ℤ), 1] * !![1, 0; (q : ℤ), 1] = _
      rw [Matrix.mul_fin_two]; congrm !![?_, ?_; ?_, ?_] <;> push_cast <;> ring
  cases z with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [Int.negSucc_eq, _root_.zpow_neg, ← Nat.cast_succ, zpow_natCast, Subgroup.coe_inv,
      Matrix.SpecialLinearGroup.coe_inv, hnat (n + 1), adjugate_fin_two_of]
    congrm !![_, ?_; ?_, _]
    · simp
    · push_cast; ring

private theorem lowerUnipElem_pow {M q : ℕ} (hqM : M ∣ q) (n : ℕ) :
    ((lowerUnipElem hqM ^ n).1 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (n : ℤ) * (q : ℤ), 1] := by
  rw [← zpow_natCast]; exact lowerUnipElem_zpow hqM (n : ℤ)

private theorem upperUnipElem_zpow (M q : ℕ) (z : ℤ) :
    ((upperUnipElem M q ^ z).1 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, z * (q : ℤ); 0, 1] := by
  have h1 : (upperUnipElem M q ^ z).1 = ModularGroup.T ^ ((q : ℤ) * z) := by
    rw [upperUnipElem, Subgroup.coe_zpow, Subgroup.coe_pow, ← zpow_natCast, ← _root_.zpow_mul]
  rw [h1, mul_comm]; exact ModularGroup.coe_T_zpow (z * (q : ℤ))

/-- Steps 1–3 of bounded parabolic `H¹` torsion: annihilates `c₀` on `Γ(L)`, `T`, the base diagonal
lift `δ₀`, and all Bruhat diagonal lifts `D_t` (`0 ≤ t ≤ ⌊w/2⌋`), up to a `1`-coboundary with an
`r`-independent multiplier `K₁₂₃₄₅ > 0`. -/
private theorem exists_diag_vanishing_cocycle {M p w : ℕ} [NeZero M] (hp : p.Prime) (hw : 1 ≤ w) :
    let q : ℕ := M * p ^ 2; let w₀ : ℕ := w / 2
    ∃ K₁₂₃₄₅ : ℕ, 0 < K₁₂₃₄₅ ∧
      ∀ {r : ℕ}, 2 ≤ r → let L : ℕ := M * p ^ r
      ∀ {B : Type} [CommRing B], (L : B) = 0 →
      ∀ (c₀ : ↥(Gamma1 M) → (homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B)),
        IsParabolicCocycle M w c₀ →
        (∀ g : ↥(Gamma1 M), g.1 ∈ Gamma1 L → c₀ g ⟨X 1 ^ w, isHomogeneous_X_pow 1 w⟩ = 0) →
        ∃ (c₅ : ↥(Gamma1 M) → (homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B))
          (δ₀ : ↥(Gamma1 M)) (v_inv0 : ℤ),
          IsParabolicCocycle M w c₅ ∧ CoboundaryEquiv M w (fun g ↦ (K₁₂₃₄₅ : ℤ) • c₀ g) c₅ ∧
          (∀ h : ↥(Gamma1 M), h.1 ∈ Gamma L → c₅ h = 0) ∧ c₅ ⟨ModularGroup.T, by simp⟩ = 0 ∧
          (L : ℤ) ∣ ((1 + q : ℕ) : ℤ) * v_inv0 - 1 ∧
          (δ₀.1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L)) =
            !![(((1 + q : ℕ) : ℤ) : ZMod L), 0; 0, (v_inv0 : ZMod L)] ∧
          c₅ δ₀ = 0 ∧
          (∀ (t : Fin (w₀ + 1)) {D_t : ↥(Gamma1 M)} {v_t : ℤ},
            (L : ℤ) ∣ ((1 + t.1 * q ^ 2 : ℕ) : ℤ) * v_t - 1 →
            (D_t.1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L)) =
              !![(((1 + t.1 * q ^ 2 : ℕ) : ℤ) : ZMod L), 0; 0, (v_t : ZMod L)] →
            c₅ D_t = 0) := by
  set q : ℕ := M * p ^ 2; set w₀ : ℕ := w / 2
  have hq_ge : 4 ≤ q := by
    have hM1 : 1 ≤ M := NeZero.pos M; have hp2 : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
    dsimp only [q]; nlinarith
  obtain ⟨K_v_w, hKv_w_pos, hKv_w⟩ := exists_vandermonde_int_annihilator w
  let K₁ : ℕ := K_v_w * w.factorial * M ^ w; let K₂ : ℕ := w.factorial
  let K₃ : ℕ := (1 + q) ^ w - 1; let K₄ : ℕ := w.factorial * ((1 + q) ^ 2) ^ w
  let K₅_prod : ℕ := ∏ t ∈ Finset.Icc 1 w₀, (w.factorial * ((1 + t * q ^ 2) ^ 2) ^ w)
  let K₅ : ℕ := K₅_prod * K₃; let K₁₂₃₄₅ : ℕ := K₅ * (K₄ * (K₃ * (K₂ * K₁)))
  have hK₃_pos : 0 < K₃ := by
    have hpow : 1 < (1 + q) ^ w := one_lt_pow₀ (by omega) (by omega); dsimp only [K₃]; omega
  have hK₅_pos : 0 < K₅ := mul_pos (Finset.prod_pos fun _ _ ↦
    mul_pos (Nat.factorial_pos w) (pow_pos (pow_pos (by positivity) 2) w)) hK₃_pos
  have hK_pos : 0 < K₁₂₃₄₅ := mul_pos hK₅_pos <| mul_pos
    (mul_pos (Nat.factorial_pos w) (pow_pos (pow_pos (by omega) 2) w)) <|
    mul_pos hK₃_pos <| mul_pos (Nat.factorial_pos w) <|
      mul_pos (mul_pos hKv_w_pos (Nat.factorial_pos w)) (pow_pos (NeZero.pos M) w)
  refine ⟨K₁₂₃₄₅, hK_pos, fun {r} hr {B} _ hLB c₀ hcoc₀ hc₀_cusp ↦ ?_⟩
  set L : ℕ := M * p ^ r
  have hqM : M ∣ q := dvd_mul_right M (p ^ 2)
  have hqL : q ∣ L := Nat.mul_dvd_mul_left M (pow_dvd_pow p hr)
  let x1w : homogeneousSubmodule (Fin 2) ℤ w := ⟨X 1 ^ w, isHomogeneous_X_pow 1 w⟩
  have hm0_eq : binaryFormMonomialBasis ℤ w 0 = x1w := Subtype.ext (by simp [x1w])
  let c₁ : ↥(Gamma1 M) → _ := fun g ↦ (K₁ : ℤ) • c₀ g
  have hcoc₁ : IsParabolicCocycle M w c₁ := fun x y P ↦ by simp [c₁, hcoc₀ x y P, smul_add]
  have hker₁ (h : ↥(Gamma1 M)) (hh : h.1 ∈ Gamma L) : c₁ h = 0 := by
    have ha_zero (t : Fin (w + 1)) :
        ∑ j : Fin (w + 1), ((t : ℕ) : ℤ) ^ (j : ℕ) •
          (((w.choose j.1 : ℤ) * (M : ℤ) ^ j.1) • c₀ h (binaryFormMonomialBasis ℤ w j)) = 0 := by
      let γ_t : SL(2, ℤ) := ⟨!![1, 0; (M : ℤ) * (t : ℕ), 1], by simp [det_fin_two_of]⟩
      let g_t : ↥(Gamma1 M) := ⟨γ_t, mem_Gamma1_of_dvd_lowerRow
        (by change (M : ℤ) ∣ (M : ℤ) * (t : ℕ); exact dvd_mul_right _ _)
        (by change (M : ℤ) ∣ (1 : ℤ) - 1; simp)⟩
      let h'_t : ↥(Gamma1 M) := g_t * h * g_t⁻¹
      have hh'_L : h'_t.1 ∈ Gamma L := (Gamma_normal L).conj_mem _ hh γ_t
      have hmul_gt : h'_t * g_t = g_t * h := by dsimp only [h'_t]; group
      have hh'_0 : c₀ h'_t x1w = 0 := hc₀_cusp h'_t (Gamma_le_Gamma1 L hh'_L)
      have heval := congrArg (fun f : _ →ₗ[ℤ] B ↦ f x1w) (congrArg c₀ hmul_gt)
      conv_lhs at heval => rw [hcoc₀]
      conv_rhs at heval => rw [hcoc₀]
      rw [hh'_0, binaryFormRep_eq_of_mem_Gamma_level hLB hh'_L (c₀ g_t), add_zero] at heval
      have hvan : c₀ h (binaryFormRep ℤ w (op (γ_t : Matrix (Fin 2) (Fin 2) ℤ)) x1w) = 0 := by
        linear_combination -heval
      rw [← hm0_eq, show (γ_t : Matrix _ _ ℤ) = !![1, 0; (M : ℤ) * (t : ℕ), 1] from rfl,
        binaryFormRep_lowerUnip_monomial w ((M : ℤ) * (t : ℕ)) 0] at hvan
      simp only [Fin.val_zero, Nat.sub_zero, zero_add, map_sum, map_zsmul] at hvan
      rw [← hvan]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, smul_smul]; congr 1; ring
    refine (binaryFormMonomialBasis ℤ w).ext fun j ↦ ?_
    have hdvd_c : w.choose j.1 ∣ w.factorial := ⟨j.1.factorial * (w - j.1).factorial, by
      linarith [Nat.choose_mul_factorial_mul_factorial j.is_le]⟩
    obtain ⟨q_m, hq_m⟩ := mul_dvd_mul hdvd_c (pow_dvd_pow M j.is_le)
    simp only [c₁, LinearMap.smul_apply, LinearMap.zero_apply]
    rw [show (K₁ : ℤ) = (q_m : ℤ) * ((K_v_w : ℤ) * ((w.choose j.1 : ℤ) * (M : ℤ) ^ j.1)) by
      dsimp only [K₁]; rw [mul_assoc, hq_m]; push_cast; ring,
      mul_smul, mul_smul, hKv_w _ ha_zero j, smul_zero]
  let cobOf (v : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B) : ↥(Gamma1 M) → _ := fun g ↦
    AddMonoidHom.toIntLinearMap
      { toFun := fun P ↦ v (binaryFormRep ℤ w (op (g.1 : Matrix (Fin 2) (Fin 2) ℤ)) P) - v P
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp only [map_add]; abel }
  have hcobOf_coc (v) : IsParabolicCocycle M w (cobOf v) := fun x y P ↦ by
    simp only [cobOf, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, binaryFormRep_op_mul_apply]; abel
  have hcobOf_ker (v) (h : ↥(Gamma1 M)) (hh : h.1 ∈ Gamma L) : cobOf v h = 0 := by
    ext P; simp [cobOf, binaryFormRep_eq_of_mem_Gamma_level hLB hh v P]
  let coordMap (idx : Fin (w + 1)) (b : B) : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun P ↦ ((binaryFormMonomialBasis ℤ w).repr P idx : B) * b
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp [add_mul] }
  have hcoord_basis (idx j : Fin (w + 1)) (b : B) :
      coordMap idx b (binaryFormMonomialBasis ℤ w j) = if j = idx then b else 0 := by
    simp [coordMap, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  have hcoord_upper (idx j : Fin (w + 1)) (b : B) :
      coordMap idx b (binaryFormRep ℤ w (op !![1, 1; 0, 1]) (binaryFormMonomialBasis ℤ w j)) =
        if idx.1 ≤ j.1 then (j.1.choose idx.1 : ℤ) • b else 0 := by
    rw [binaryFormRep_upperUnip_monomial, map_sum]
    split_ifs with hle
    · rw [Finset.sum_eq_single ⟨idx.1, by omega⟩]
      · simp [hcoord_basis]
      · intro k _ hk_ne
        have hne : (⟨k.1, by omega⟩ : Fin (w + 1)) ≠ idx := fun he ↦
          hk_ne (Fin.ext (by simpa using congrArg Fin.val he))
        rw [map_zsmul, hcoord_basis, ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · exact Finset.sum_eq_zero fun k _ ↦ by
        have hk_lt : k.1 < j.1 + 1 := k.isLt
        have hne : (⟨k.1, by omega⟩ : Fin (w + 1)) ≠ idx := Fin.ne_of_val_ne (by dsimp only; omega)
        rw [map_zsmul, hcoord_basis, ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]
  let T_M : ↥(Gamma1 M) := ⟨ModularGroup.T, by simp⟩
  have hT_coe : (T_M.1 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := by
    change (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1]; simp
  have hkill_T : ∀ n : ℕ, n ≤ w → ∃ c' : ↥(Gamma1 M) → _,
      IsParabolicCocycle M w c' ∧ CoboundaryEquiv M w (fun g ↦ (n.factorial : ℤ) • c₁ g) c' ∧
      (∀ h : ↥(Gamma1 M), h.1 ∈ Gamma L → c' h = 0) ∧
      (∀ j : Fin (w + 1), j.1 ≤ n → c' T_M (binaryFormMonomialBasis ℤ w j) = 0) := fun n ↦ by
    induction n with
    | zero =>
      intro _
      refine ⟨c₁, hcoc₁, ⟨0, fun _ _ ↦ by simp⟩, hker₁, fun j hj ↦ ?_⟩
      have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
      rw [hj0, hm0_eq]; have hTL : T_M.1 ∈ Gamma1 L := by simp [T_M]
      simp [c₁, x1w, hc₀_cusp T_M hTL]
    | succ n ih =>
      intro hn; obtain ⟨c', hcoc', heq', hker', hj'⟩ := ih (by omega)
      let v_n := coordMap ⟨n, by omega⟩ (c' T_M (binaryFormMonomialBasis ℤ w ⟨n + 1, by omega⟩))
      let c'' : ↥(Gamma1 M) → _ := fun g ↦ ((n + 1 : ℕ) : ℤ) • c' g - cobOf v_n g
      have hstep : CoboundaryEquiv M w (fun g ↦ ((n + 1 : ℕ) : ℤ) • c' g) c'' :=
        ⟨v_n, fun g P ↦ by
          simp only [c'', cobOf, LinearMap.sub_apply, LinearMap.smul_apply,
            AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; abel⟩
      refine ⟨c'', fun x y P ↦ ?_, ?_, fun h hh ↦ by simp [c'', hker' h hh, hcobOf_ker v_n h hh],
        fun j hj ↦ ?_⟩
      · simp only [c'', LinearMap.sub_apply, LinearMap.smul_apply, hcoc' x y P,
          hcobOf_coc v_n x y P, smul_add]; abel
      · refine coboundaryEquiv_trans ?_ hstep
        rw [Nat.factorial_succ, Nat.cast_mul]
        simpa [mul_smul] using coboundaryEquiv_zsmul ((n + 1 : ℕ) : ℤ) heq'
      · simp only [c'', LinearMap.sub_apply, LinearMap.smul_apply]
        change ((n + 1 : ℕ) : ℤ) • c' T_M (binaryFormMonomialBasis ℤ w j) -
          (v_n (binaryFormRep ℤ w (op (T_M.1 : Matrix _ _ ℤ)) (binaryFormMonomialBasis ℤ w j)) -
            v_n (binaryFormMonomialBasis ℤ w j)) = 0
        rw [hT_coe, hcoord_upper, hcoord_basis]
        rcases Nat.lt_or_eq_of_le hj with hlt | heq_j
        · rw [hj' j (by omega), smul_zero, zero_sub, neg_eq_zero]
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt2 | heq2
          · have hnotle : ¬ n ≤ j.1 := by omega
            have hne : j ≠ ⟨n, by omega⟩ := Fin.ne_of_val_ne hlt2.ne
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotle,
              ite_eq_right_iff.mpr fun h ↦ absurd h hne, sub_self]
          · have hj_eq : j = ⟨n, by omega⟩ := Fin.ext heq2; rw [hj_eq]; simp
        · have hj_eq : j = ⟨n + 1, by omega⟩ := Fin.ext heq_j
          have hne : (⟨n + 1, by omega⟩ : Fin (w + 1)) ≠ ⟨n, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp only; omega)
          rw [hj_eq, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : n ≤ n + 1) h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          simp [Nat.choose_succ_self_right]
  obtain ⟨c₂, hcoc₂, heq₂, hker₂, hc₂_T_all⟩ := hkill_T w le_rfl
  have hc₂_T : c₂ T_M = 0 := (binaryFormMonomialBasis ℤ w).ext fun j ↦ hc₂_T_all j j.is_le
  obtain ⟨v_inv0, hv_inv0⟩ := exists_inv_mod_level (M := M) (p := p) (r := r) (by omega)
    (z := (q : ℤ)) ⟨p, by dsimp only [q]; push_cast; ring⟩
  have hv_inv0_L : (L : ℤ) ∣ ((1 + q : ℕ) : ℤ) * v_inv0 - 1 := by
    simpa [L, Nat.cast_add] using hv_inv0
  obtain ⟨δ₀, hδ₀_mat⟩ := lift_diag_mem_Gamma1 hqM hqL hv_inv0_L ⟨1, by push_cast; ring⟩
  let v_w := coordMap ⟨w, lt_add_one w⟩ (c₂ δ₀ (binaryFormMonomialBasis ℤ w ⟨w, lt_add_one w⟩))
  let c₃ : ↥(Gamma1 M) → _ := fun g ↦ (K₃ : ℤ) • c₂ g - cobOf v_w g
  have hcoc₃ : IsParabolicCocycle M w c₃ := fun x y P ↦ by
    simp only [c₃, LinearMap.sub_apply, LinearMap.smul_apply, hcoc₂ x y P,
      hcobOf_coc v_w x y P, smul_add]; abel
  have hker₃ (h : ↥(Gamma1 M)) (hh : h.1 ∈ Gamma L) : c₃ h = 0 := by
    simp [c₃, hker₂ h hh, hcobOf_ker v_w h hh]
  have heq₃ : CoboundaryEquiv M w (fun g ↦ ((K₃ * K₂ : ℕ) : ℤ) • c₁ g) c₃ := by
    have hstep : CoboundaryEquiv M w (fun g ↦ (K₃ : ℤ) • c₂ g) c₃ :=
      ⟨v_w, fun g P ↦ by
        simp only [c₃, cobOf, LinearMap.sub_apply, LinearMap.smul_apply,
          AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; abel⟩
    refine coboundaryEquiv_trans ?_ hstep
    rw [Nat.cast_mul]; simpa [K₂, mul_smul] using coboundaryEquiv_zsmul (K₃ : ℤ) heq₂
  have hc₃_T : c₃ T_M = 0 := (binaryFormMonomialBasis ℤ w).ext fun j ↦ by
    simp only [c₃, hc₂_T, smul_zero, zero_sub, LinearMap.neg_apply, LinearMap.zero_apply,
      neg_eq_zero]
    change v_w (binaryFormRep ℤ w (op (T_M.1 : Matrix _ _ ℤ)) (binaryFormMonomialBasis ℤ w j)) -
      v_w (binaryFormMonomialBasis ℤ w j) = 0
    rw [hT_coe, hcoord_upper, hcoord_basis]
    rcases Nat.lt_or_eq_of_le j.is_le with hlt | heq_w
    · have hnotle : ¬ w ≤ j.1 := by omega
      have hne : j ≠ ⟨w, lt_add_one w⟩ := Fin.ne_of_val_ne hlt.ne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotle,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, sub_self]
    · have hj_eq : j = ⟨w, lt_add_one w⟩ := Fin.ext heq_w; rw [hj_eq]; simp
  have hK₃_cast : ((K₃ : ℤ) : B) = (((1 + q : ℕ) : ℤ) : B) ^ w - 1 := by
    dsimp only [K₃]; rw [Nat.cast_sub (Nat.one_le_pow w (1 + q) (by omega))]; simp
  have hc₃_δ₀_w : c₃ δ₀ (binaryFormMonomialBasis ℤ w ⟨w, lt_add_one w⟩) = 0 := by
    simp only [c₃, LinearMap.sub_apply, LinearMap.smul_apply]
    change (K₃ : ℤ) • c₂ δ₀ (binaryFormMonomialBasis ℤ w ⟨w, lt_add_one w⟩) -
      (v_w (binaryFormRep ℤ w (op (δ₀.1 : Matrix _ _ ℤ))
        (binaryFormMonomialBasis ℤ w ⟨w, lt_add_one w⟩)) -
        v_w (binaryFormMonomialBasis ℤ w ⟨w, lt_add_one w⟩)) = 0
    rw [apply_binaryFormRep_diag_mod hLB hδ₀_mat v_w ⟨w, lt_add_one w⟩]
    simp only [Nat.sub_self, pow_zero, mul_one, v_w, hcoord_basis, ↓reduceIte,
      zsmul_eq_mul, hK₃_cast]; ring
  let c₄ : ↥(Gamma1 M) → _ := fun g ↦ (K₄ : ℤ) • c₃ g
  have hcoc₄ : IsParabolicCocycle M w c₄ := fun x y P ↦ by simp [c₄, hcoc₃ x y P, smul_add]
  have hker₄ (h : ↥(Gamma1 M)) (hh : h.1 ∈ Gamma L) : c₄ h = 0 := by simp [c₄, hker₃ h hh]
  have hc₄_T : c₄ T_M = 0 := by simp [c₄, hc₃_T]
  have hc₄_δ₀ : c₄ δ₀ = 0 := (binaryFormMonomialBasis ℤ w).ext fun j ↦ by
    rcases Nat.lt_or_eq_of_le j.is_le with hlt | heq_w
    · exact kill_diag_below_last hw hcoc₃ hker₃ hc₃_T (u := 1 + q) hv_inv0_L hδ₀_mat j hlt
    · have hj_eq : j = ⟨w, lt_add_one w⟩ := Fin.ext heq_w; rw [hj_eq]; simp [c₄, hc₃_δ₀_w]
  let c₅ : ↥(Gamma1 M) → _ := fun g ↦ (K₅ : ℤ) • c₄ g
  have hcoc₅ : IsParabolicCocycle M w c₅ := fun x y P ↦ by simp [c₅, hcoc₄ x y P, smul_add]
  have hker₅ (h : ↥(Gamma1 M)) (hh : h.1 ∈ Gamma L) : c₅ h = 0 := by simp [c₅, hker₄ h hh]
  have hc₅_T : c₅ T_M = 0 := by simp [c₅, hc₄_T]
  have hc₅_δ₀ : c₅ δ₀ = 0 := by simp [c₅, hc₄_δ₀]
  have heq₅ : CoboundaryEquiv M w (fun g ↦ (K₁₂₃₄₅ : ℤ) • c₀ g) c₅ := by
    simpa [K₁₂₃₄₅, c₅, c₄, c₁, Nat.cast_mul, mul_smul, mul_assoc] using
      coboundaryEquiv_zsmul ((K₅ * K₄ : ℕ) : ℤ) heq₃
  refine ⟨c₅, δ₀, v_inv0, hcoc₅, heq₅, hker₅, hc₅_T, hv_inv0_L, hδ₀_mat, hc₅_δ₀, ?_⟩
  intro t D_t v_t huv_t hDt_mat
  rcases Nat.eq_zero_or_pos t.1 with ht0 | ht_pos
  · have h1 : c₅ D_t = c₅ 1 := cocycle_eq_of_mod_eq hcoc₅ hker₅ <| by
      have hv1 : (v_t : ZMod L) = 1 := by
        have h0 : (((1 + t.1 * q ^ 2 : ℕ) : ℤ) : ZMod L) * (v_t : ZMod L) - 1 = 0 := by
          rw [← Int.cast_mul, ← Int.cast_one, ← Int.cast_sub]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mpr huv_t
        simpa [ht0] using sub_eq_zero.mp h0
      rw [Subgroup.coe_one, Matrix.SpecialLinearGroup.coe_one, hDt_mat, ht0]
      ext a b; fin_cases a <;> fin_cases b <;> simp [hv1]
    rw [h1]; exact cocycle_one_eq_zero hcoc₅
  · refine (binaryFormMonomialBasis ℤ w).ext fun j ↦ ?_
    rcases Nat.lt_or_eq_of_le j.is_le with hlt | heq_w
    · obtain ⟨q_p, hq_p⟩ := Finset.dvd_prod_of_mem
        (fun s ↦ w.factorial * ((1 + s * q ^ 2) ^ 2) ^ w)
        (Finset.mem_Icc.mpr ⟨ht_pos, by omega⟩ : t.1 ∈ Finset.Icc 1 w₀)
      have hkill := kill_diag_below_last hw hcoc₄ hker₄ hc₄_T (u := 1 + t.1 * q ^ 2)
        huv_t hDt_mat j hlt
      simp only [c₅, LinearMap.smul_apply, LinearMap.zero_apply]
      rw [show (K₅ : ℤ) = ((q_p * K₃ : ℕ) : ℤ) *
        ((w.factorial * ((1 + t.1 * q ^ 2) ^ 2) ^ w : ℕ) : ℤ) by
          dsimp only [K₅, K₅_prod]; rw [hq_p]; push_cast; ring, mul_smul, hkill, smul_zero]
    · have hj_eq : j = ⟨w, lt_add_one w⟩ := Fin.ext heq_w; rw [hj_eq]
      have hcomm_D : c₄ (δ₀ * D_t) = c₄ (D_t * δ₀) := cocycle_eq_of_mod_eq hcoc₄ hker₄ <| by
        rw [map_coe_mul_zmod, map_coe_mul_zmod, hδ₀_mat, hDt_mat]
        ext a b; fin_cases a <;> fin_cases b <;> simp [mul_comm]
      have heval := congrArg
        (fun f : _ →ₗ[ℤ] B ↦ f (binaryFormMonomialBasis ℤ w ⟨w, lt_add_one w⟩)) hcomm_D
      rw [hcoc₄, hcoc₄, hc₄_δ₀, LinearMap.zero_apply, LinearMap.zero_apply, add_zero, zero_add,
        apply_binaryFormRep_diag_mod hLB hδ₀_mat (c₄ D_t) ⟨w, lt_add_one w⟩] at heval
      simp only [Nat.sub_self, pow_zero, mul_one] at heval
      have hK₃_zero : (K₃ : ℤ) • c₄ D_t (binaryFormMonomialBasis ℤ w ⟨w, lt_add_one w⟩) = 0 := by
        rw [zsmul_eq_mul, hK₃_cast, sub_mul, one_mul, heval, sub_self]
      simp only [c₅, K₅, Nat.cast_mul, mul_smul, LinearMap.smul_apply, hK₃_zero, smul_zero,
        LinearMap.zero_apply]

/-- Steps 4–5 of bounded parabolic `H¹` torsion: given a cocycle `c₅` vanishing on `Γ(L)`, `T`,
`δ₀`, and all Bruhat diagonals `D_t`, multiplies by an `r`-independent constant `K₆₇ > 0` to
annihilate `c₅` on the lower unipotent `E_minus = lowerUnipElem (dvd_mul_right M (p ^ 2))`. -/
private theorem kill_lowerUnip_of_diag_vanishing {M p w : ℕ} [NeZero M] (hp : p.Prime)
    (hw : 1 ≤ w) :
    let q : ℕ := M * p ^ 2; let w₀ : ℕ := w / 2
    ∃ K₆₇ : ℕ, 0 < K₆₇ ∧
      ∀ {r : ℕ}, 2 ≤ r → let L : ℕ := M * p ^ r
      ∀ {B : Type} [CommRing B], (L : B) = 0 →
      ∀ (c₅ : ↥(Gamma1 M) → (homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B))
        (δ₀ : ↥(Gamma1 M)) (v_inv0 : ℤ),
        IsParabolicCocycle M w c₅ →
        (∀ h : ↥(Gamma1 M), h.1 ∈ Gamma L → c₅ h = 0) → c₅ ⟨ModularGroup.T, by simp⟩ = 0 →
        (L : ℤ) ∣ ((1 + q : ℕ) : ℤ) * v_inv0 - 1 →
        (δ₀.1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L)) =
          !![(((1 + q : ℕ) : ℤ) : ZMod L), 0; 0, (v_inv0 : ZMod L)] →
        c₅ δ₀ = 0 →
        (∀ (t : Fin (w₀ + 1)) {D_t : ↥(Gamma1 M)} {v_t : ℤ},
          (L : ℤ) ∣ ((1 + t.1 * q ^ 2 : ℕ) : ℤ) * v_t - 1 →
          (D_t.1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L)) =
            !![(((1 + t.1 * q ^ 2 : ℕ) : ℤ) : ZMod L), 0; 0, (v_t : ZMod L)] →
          c₅ D_t = 0) →
        (K₆₇ : ℤ) • c₅ (lowerUnipElem (dvd_mul_right M (p ^ 2))) = 0 := by
  set q : ℕ := M * p ^ 2; set w₀ : ℕ := w / 2
  have hqM : M ∣ q := dvd_mul_right M (p ^ 2)
  have hq_ge : 4 ≤ q := by
    have hM1 : 1 ≤ M := NeZero.pos M; have hp2 : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
    dsimp only [q]; nlinarith
  obtain ⟨K_v_w0, hKv_w0_pos, hKv_w0⟩ := exists_vandermonde_int_annihilator w₀
  let f_em (i : ℕ) : ℕ := if w < 2 * i + 2 then (1 + q) ^ (2 * i + 2 - w) - 1 else 1
  let K₆ : ℕ := ∏ i ∈ Finset.Ico 0 (w + 1), f_em i; let K₇ : ℕ := K_v_w0 * w₀.factorial * q ^ w₀
  have hfem_pos (i : ℕ) : 0 < f_em i := by
    dsimp only [f_em]; split_ifs with h
    · have hpow : 1 < (1 + q) ^ (2 * i + 2 - w) := one_lt_pow₀ (by omega) (by omega); omega
    · exact zero_lt_one
  have hK₆₇_pos : 0 < K₇ * K₆ := mul_pos
    (mul_pos (mul_pos hKv_w0_pos (Nat.factorial_pos w₀)) (pow_pos (by omega) w₀))
    (Finset.prod_pos fun i _ ↦ hfem_pos i)
  refine ⟨K₇ * K₆, hK₆₇_pos, fun {r} hr {B} _ hLB c₅ δ₀ v_inv0 hcoc₅ hker₅ hc₅_T hv_inv0_L
    hδ₀_mat hc₅_δ₀ hc₅_diag ↦ ?_⟩
  set L : ℕ := M * p ^ r
  have hqL : q ∣ L := Nat.mul_dvd_mul_left M (pow_dvd_pow p hr)
  let E_minus : ↥(Gamma1 M) := lowerUnipElem hqM; let E_plus : ↥(Gamma1 M) := upperUnipElem M q
  have hc₅_Ep (z : ℤ) : c₅ (E_plus ^ z) = 0 :=
    cocycle_zpow_eq_zero hcoc₅
      (by simpa [E_plus, upperUnipElem] using cocycle_zpow_eq_zero hcoc₅ hc₅_T (q : ℤ)) z
  have hδ₀_inv_mat : ((δ₀⁻¹).1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L)) =
      !![(v_inv0 : ZMod L), 0; 0, (((1 + q : ℕ) : ℤ) : ZMod L)] := by
    rw [Subgroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv]
    have h1 : (((δ₀.1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).adjugate).map
        (Int.castRingHom (ZMod L)) =
        (((δ₀.1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map
          (Int.castRingHom (ZMod L))).adjugate := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [adjugate_fin_two]
    rw [h1, hδ₀_mat, adjugate_fin_two_of]; ext a b; fin_cases a <;> fin_cases b <;> simp [q]
  have hEm_pow_sum (φ_E : ↥(Gamma1 M) → (homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B))
      (hcoc_E : IsParabolicCocycle M w φ_E) (n : ℕ) (P : homogeneousSubmodule (Fin 2) ℤ w) :
      φ_E (E_minus ^ n) P = ∑ k ∈ Finset.range n,
        φ_E E_minus (binaryFormRep ℤ w (op !![1, 0; (k : ℤ) * (q : ℤ), 1]) P) := by
    induction n with
    | zero => simp only [pow_zero, Finset.range_zero, Finset.sum_empty, cocycle_one_eq_zero hcoc_E,
        LinearMap.zero_apply]
    | succ n ih =>
      rw [pow_succ, hcoc_E, ih, Finset.sum_range_succ, add_comm]
      congr 2; exact congrArg (fun M ↦ binaryFormRep ℤ w (op M) P) (lowerUnipElem_pow hqM n)
  have huv_B : ((1 + q : ℕ) : B) * (v_inv0 : B) = 1 := by
    obtain ⟨m, hm⟩ := hv_inv0_L
    have h0 : ((((1 + q : ℕ) : ℤ) * v_inv0 - 1 : ℤ) : B) = 0 := by
      rw [hm, Int.cast_mul, Int.cast_natCast, hLB, zero_mul]
    push_cast at h0 ⊢; exact sub_eq_zero.mp h0
  have hEm_desc : ∀ d : ℕ, d ≤ w + 1 → ∀ j : Fin (w + 1), w + 1 - d ≤ j.1 → w < 2 * j.1 + 2 →
      ((∏ i ∈ Finset.Ico (w + 1 - d) (w + 1), f_em i : ℕ) : ℤ) •
        c₅ E_minus (binaryFormMonomialBasis ℤ w j) = 0 := by
    intro d
    induction d with
    | zero => intro _ j hj _; omega
    | succ d ih =>
      intro hd j hj hgt
      have hexp_split : w + 1 - (d + 1) = w - d := by omega
      have hIco_eq : Finset.Ico (w - d) (w + 1) =
          insert (w - d) (Finset.Ico (w + 1 - d) (w + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotMem : w - d ∉ Finset.Ico (w + 1 - d) (w + 1) := by simp; omega
      rw [hexp_split] at hj ⊢; rw [hIco_eq, Finset.prod_insert hnotMem]
      let P_hi : ℕ := ∏ i ∈ Finset.Ico (w + 1 - d) (w + 1), f_em i
      rcases eq_or_lt_of_le hj with heq_d | hlt_d
      · let c_hi : ↥(Gamma1 M) → _ := fun g ↦ (P_hi : ℤ) • c₅ g
        have hcoc_hi : IsParabolicCocycle M w c_hi := fun x y P ↦ by
          simp [c_hi, hcoc₅ x y P, smul_add]
        have hker_hi (h : ↥(Gamma1 M)) (hh : h.1 ∈ Gamma L) : c_hi h = 0 := by
          simp [c_hi, hker₅ h hh]
        have hcomm : c_hi (δ₀⁻¹ * E_minus) = c_hi (E_minus ^ ((1 + q) ^ 2) * δ₀⁻¹) := by
          apply cocycle_eq_of_mod_eq hcoc_hi hker_hi
          have huv_mod : (((1 + q : ℕ) : ℤ) : ZMod L) * (v_inv0 : ZMod L) = 1 := by
            rw [← sub_eq_zero, ← Int.cast_mul, ← Int.cast_one, ← Int.cast_sub]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mpr hv_inv0_L
          rw [map_coe_mul_zmod, map_coe_mul_zmod, hδ₀_inv_mat,
            lowerUnipElem_pow hqM ((1 + q) ^ 2),
            show (E_minus.1 : Matrix _ _ ℤ) = !![1, 0; (q : ℤ), 1] from rfl]
          have h10 : (1 + (q : ZMod L)) * (q : ZMod L) =
              (1 + (q : ZMod L)) ^ 2 * (q : ZMod L) * (v_inv0 : ZMod L) := by
            have huv' : (1 + (q : ZMod L)) * (v_inv0 : ZMod L) = 1 := by simpa using huv_mod
            linear_combination -((1 + (q : ZMod L)) * (q : ZMod L)) * huv'
          ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
        have hc_δinv : c_hi δ₀⁻¹ = 0 := by
          simp [c_hi, show c₅ δ₀⁻¹ = 0 by simpa using cocycle_zpow_eq_zero hcoc₅ hc₅_δ₀ (-1)]
        have heval := congrArg (fun f : _ →ₗ[ℤ] B ↦ f (binaryFormMonomialBasis ℤ w j)) hcomm
        rw [hcoc_hi, hcoc_hi, hc_δinv, LinearMap.zero_apply, LinearMap.zero_apply, add_zero,
          zero_add, apply_binaryFormRep_diag_mod hLB hδ₀_inv_mat (c_hi E_minus) j,
          hEm_pow_sum c_hi hcoc_hi ((1 + q) ^ 2)] at heval
        have hsum_eq : (∑ k ∈ Finset.range ((1 + q) ^ 2),
            c_hi E_minus (binaryFormRep ℤ w (op !![1, 0; (k : ℤ) * (q : ℤ), 1])
              (binaryFormMonomialBasis ℤ w j))) =
            (((1 + q : ℕ) : B) ^ 2) * c_hi E_minus (binaryFormMonomialBasis ℤ w j) := by
          trans ∑ _k ∈ Finset.range ((1 + q) ^ 2), c_hi E_minus (binaryFormMonomialBasis ℤ w j)
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [binaryFormRep_lowerUnip_monomial, Fin.sum_univ_succ, map_add, map_sum]
            have htail0 : (∑ x : Fin (w - j.1), c_hi E_minus
                ((((w - j.1).choose x.succ.1 : ℤ) * ((k : ℤ) * (q : ℤ)) ^ x.succ.1) •
                  binaryFormMonomialBasis ℤ w ⟨j.1 + x.succ.1, by omega⟩)) = 0 :=
              Finset.sum_eq_zero fun x _ ↦ by
                have hx_lt : x.1 < w - j.1 := x.isLt; have _hj_lt : j.1 < w + 1 := j.isLt
                rw [map_zsmul]
                have hih := ih (by omega) ⟨j.1 + (x.1 + 1), by omega⟩ (by dsimp only; omega)
                  (by dsimp only; omega)
                simp only [c_hi, P_hi, Fin.val_succ, LinearMap.smul_apply]
                rw [hih, smul_zero]
            rw [htail0, add_zero]; simp
          · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
        rw [hsum_eq] at heval
        have hmul_u := congrArg (((1 + q : ℕ) : B) ^ j.1 * ·) heval
        have hlhs : ((1 + q : ℕ) : B) ^ j.1 *
            (((v_inv0 : B) ^ j.1 * (((1 + q : ℕ) : ℤ) : B) ^ (w - j.1)) *
              c_hi E_minus (binaryFormMonomialBasis ℤ w j)) =
            ((1 + q : ℕ) : B) ^ (w - j.1) * c_hi E_minus (binaryFormMonomialBasis ℤ w j) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_pow, huv_B, one_pow, one_mul, Int.cast_natCast]
        rw [hlhs, ← mul_assoc, ← pow_add] at hmul_u
        have hmul_v := congrArg ((v_inv0 : B) ^ (w - j.1) * ·) hmul_u
        have hlhs2 : (v_inv0 : B) ^ (w - j.1) *
            (((1 + q : ℕ) : B) ^ (w - j.1) * c_hi E_minus (binaryFormMonomialBasis ℤ w j)) =
            c_hi E_minus (binaryFormMonomialBasis ℤ w j) := by
          rw [← mul_assoc, mul_comm ((v_inv0 : B) ^ _), ← mul_pow, huv_B, one_pow, one_mul]
        have hrhs2 : (v_inv0 : B) ^ (w - j.1) *
            (((1 + q : ℕ) : B) ^ (j.1 + 2) * c_hi E_minus (binaryFormMonomialBasis ℤ w j)) =
            ((1 + q : ℕ) : B) ^ (2 * j.1 + 2 - w) *
              c_hi E_minus (binaryFormMonomialBasis ℤ w j) := by
          have hexp_add : j.1 + 2 = (w - j.1) + (2 * j.1 + 2 - w) := by omega
          rw [hexp_add, pow_add, ← mul_assoc, ← mul_assoc,
            mul_comm ((v_inv0 : B) ^ _), ← mul_pow, huv_B, one_pow, one_mul]
        rw [hlhs2, hrhs2] at hmul_v
        rw [Nat.cast_mul, mul_smul]
        change (f_em (w - d) : ℤ) • c_hi E_minus (binaryFormMonomialBasis ℤ w j) = 0
        rw [heq_d]; dsimp only [f_em]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h, zsmul_eq_mul, Int.cast_natCast,
          Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one,
          sub_mul, one_mul, ← hmul_v, sub_self]
      · rw [Nat.cast_mul, mul_smul, ih (by omega) j (by omega) hgt, smul_zero]
  let c₆ : ↥(Gamma1 M) → _ := fun g ↦ (K₆ : ℤ) • c₅ g
  have hcoc₆ : IsParabolicCocycle M w c₆ := fun x y P ↦ by simp [c₆, hcoc₅ x y P, smul_add]
  have hker₆ (h : ↥(Gamma1 M)) (hh : h.1 ∈ Gamma L) : c₆ h = 0 := by simp [c₆, hker₅ h hh]
  have hc₆_Ep (z : ℤ) : c₆ (E_plus ^ z) = 0 := by simp [c₆, hc₅_Ep z]
  have hc₆_Em_ge (j : Fin (w + 1)) (hj : w₀ ≤ j.1) :
      c₆ E_minus (binaryFormMonomialBasis ℤ w j) = 0 := by
    simpa [c₆, K₆] using hEm_desc (w + 1) le_rfl j (by omega) (by omega)
  have ha_zero (t : Fin (w₀ + 1)) :
      ∑ l : Fin (w₀ + 1), ((t : ℕ) : ℤ) ^ (l : ℕ) •
        (((w₀.choose (w₀ - l.1) : ℤ) * (q : ℤ) ^ l.1) •
          c₆ E_minus (binaryFormMonomialBasis ℤ w ⟨w₀ - l.1, by omega⟩)) = 0 := by
    obtain ⟨v_t, huv_t⟩ := exists_inv_mod_level (M := M) (p := p) (r := r) (by omega)
      (z := ((t.1 * q ^ 2 : ℕ) : ℤ)) ⟨t.1 * M * p ^ 3, by dsimp only [q]; push_cast; ring⟩
    have huv_t' : (L : ℤ) ∣ ((1 + t.1 * q ^ 2 : ℕ) : ℤ) * v_t - 1 := by
      simpa [L, Nat.cast_add] using huv_t
    obtain ⟨D_t, hDt_mat⟩ := lift_diag_mem_Gamma1 hqM hqL huv_t' ⟨t.1 * q, by push_cast; ring⟩
    let v_nat : ℕ := (v_t % (L : ℤ)).toNat
    have hv_mod : (v_nat : ZMod L) = (v_t : ZMod L) := by
      have hnn : 0 ≤ v_t % (L : ℤ) :=
        Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne M)
          (pow_ne_zero r hp.ne_zero)))
      have h1 : ((v_nat : ℤ) : ZMod L) = (v_t : ZMod L) := by
        rw [Int.toNat_of_nonneg hnn, ZMod.intCast_mod]
      simpa using h1
    have hbruhat : c₆ (E_plus ^ (t.1 : ℤ) * E_minus) =
        c₆ (E_minus ^ v_nat * (D_t * E_plus ^ ((t.1 : ℤ) * v_t))) := by
      apply cocycle_eq_of_mod_eq hcoc₆ hker₆
      have huv_poly : (1 + (t.1 : ZMod L) * (q : ZMod L) ^ 2) * (v_t : ZMod L) = 1 := by
        have h0 : (((1 + t.1 * q ^ 2 : ℕ) : ℤ) : ZMod L) * (v_t : ZMod L) - 1 = 0 := by
          rw [← Int.cast_mul, ← Int.cast_one, ← Int.cast_sub]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mpr huv_t'
        simpa using sub_eq_zero.mp h0
      rw [map_coe_mul_zmod, map_coe_mul_zmod, map_coe_mul_zmod, hDt_mat,
        upperUnipElem_zpow M q (t.1 : ℤ), upperUnipElem_zpow M q ((t.1 : ℤ) * v_t),
        lowerUnipElem_pow hqM v_nat,
        show (E_minus.1 : Matrix _ _ ℤ) = !![1, 0; (q : ℤ), 1] from rfl,
        map_fin_two_zmod, map_fin_two_zmod, map_fin_two_zmod, map_fin_two_zmod,
        Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
      ext a b; fin_cases a <;> fin_cases b <;> simp [hv_mod]
      · ring
      · linear_combination -((t.1 : ZMod L) * (q : ZMod L)) * huv_poly
      · linear_combination -(q : ZMod L) * huv_poly
      · linear_combination -(1 + (t.1 : ZMod L) * (q : ZMod L) ^ 2 * (v_t : ZMod L)) * huv_poly
    have hc₆_Dt : c₆ D_t = 0 := by simp [c₆, hc₅_diag t huv_t' hDt_mat]
    have hc₆_prod : c₆ (D_t * E_plus ^ ((t.1 : ℤ) * v_t)) = 0 := by
      ext P; rw [hcoc₆, hc₆_Ep, hc₆_Dt, LinearMap.zero_apply, LinearMap.zero_apply, add_zero]
    have heval := congrArg
      (fun f : _ →ₗ[ℤ] B ↦ f (binaryFormMonomialBasis ℤ w ⟨w₀, by omega⟩)) hbruhat
    rw [hcoc₆, hcoc₆, hc₆_Ep, hc₆_prod, LinearMap.zero_apply, LinearMap.zero_apply,
      add_zero, zero_add, hEm_pow_sum c₆ hcoc₆ v_nat] at heval
    have hrhs0 : (∑ k ∈ Finset.range v_nat,
        c₆ E_minus (binaryFormRep ℤ w (op !![1, 0; (k : ℤ) * (q : ℤ), 1])
          (binaryFormMonomialBasis ℤ w ⟨w₀, by omega⟩))) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [binaryFormRep_lowerUnip_monomial, map_sum]
        exact Finset.sum_eq_zero fun l _ ↦ by
          have hl_lt : l.1 < w - w₀ + 1 := by simpa using l.isLt
          rw [map_zsmul, hc₆_Em_ge ⟨w₀ + l.1, by omega⟩ (by dsimp only; omega), smul_zero]
    rw [hrhs0, upperUnipElem_zpow M q (t.1 : ℤ), binaryFormRep_upperUnip_monomial, map_sum] at heval
    rw [← Equiv.sum_comp Fin.revPerm]; simp only [Fin.revPerm_apply]; rw [← heval]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_le : k.1 ≤ w₀ := Nat.lt_succ_iff.mp k.2
    have hrev_val : (k.rev : ℕ) = w₀ - k.1 := by rw [Fin.val_rev]; omega
    have hsub_rev : w₀ - (w₀ - k.1) = k.1 := by omega
    rw [map_zsmul]; simp only [hrev_val, hsub_rev]; rw [mul_pow, smul_smul]; congr 1; ring
  have hvand := hKv_w0 _ ha_zero
  refine (binaryFormMonomialBasis ℤ w).ext fun j ↦ ?_
  rw [Nat.cast_mul, mul_smul]
  change (K₇ : ℤ) • c₆ E_minus (binaryFormMonomialBasis ℤ w j) = 0
  rcases le_or_gt w₀ j.1 with hge | hlt
  · rw [hc₆_Em_ge j hge, smul_zero]
  · let l_idx : Fin (w₀ + 1) := ⟨w₀ - j.1, by omega⟩
    have hl := hvand l_idx
    have hsub_eq : (⟨w₀ - l_idx.1, by omega⟩ : Fin (w + 1)) = j :=
      Fin.ext (by dsimp [l_idx]; omega)
    rw [hsub_eq] at hl
    have hdvd_c : w₀.choose j.1 ∣ w₀.factorial := ⟨j.1.factorial * (w₀ - j.1).factorial, by
      linarith [Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hlt)]⟩
    have hchoose_eq : w₀.choose (w₀ - l_idx.1) = w₀.choose j.1 := by congr 1; dsimp [l_idx]; omega
    rw [hchoose_eq] at hl
    obtain ⟨q_m, hq_m⟩ := mul_dvd_mul hdvd_c (pow_dvd_pow q l_idx.is_le)
    rw [show (K₇ : ℤ) = (q_m : ℤ) *
      ((K_v_w0 : ℤ) * ((w₀.choose j.1 : ℤ) * (q : ℤ) ^ l_idx.1)) by
        dsimp only [K₇]; rw [mul_assoc, hq_m]; push_cast; ring,
      mul_smul, mul_smul, hl, smul_zero]

/-- Step 6 of bounded parabolic `H¹` torsion: `4`-factor unipotent generation of `Γ(M p^{e + 4})`
modulo `L = M p^r` (`e = v_p(M)`, `r ≥ e + 4`) by `lowerUnipElem` and `upperUnipElem` at
parameter `q = M p^2`. Works for all `M ≥ 1` including `p ∣ M`. -/
private theorem ker_Gamma_of_unipotent_vanishing {M p w r : ℕ} [NeZero M] (hp : p.Prime)
    (hr : M.factorization p + 4 ≤ r) {B : Type} [CommRing B]
    {c₇ : ↥(Gamma1 M) → (homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B)}
    (hcoc₇ : IsParabolicCocycle M w c₇)
    (hker₇ : ∀ h : ↥(Gamma1 M), h.1 ∈ Gamma (M * p ^ r) → c₇ h = 0)
    (hc₇_Ep : ∀ z : ℤ, c₇ (upperUnipElem M (M * p ^ 2) ^ z) = 0)
    (hc₇_Em : c₇ (lowerUnipElem (dvd_mul_right M (p ^ 2))) = 0)
    (h : ↥(Gamma1 M)) (hh : h.1 ∈ Gamma (M * p ^ (M.factorization p + 4))) :
    c₇ h = 0 := by
  set e : ℕ := M.factorization p; set q : ℕ := M * p ^ 2
  set q' : ℕ := M * p ^ (e + 4); set L : ℕ := M * p ^ r
  have hqM : M ∣ q := dvd_mul_right M (p ^ 2)
  let E_minus : ↥(Gamma1 M) := lowerUnipElem hqM; let E_plus : ↥(Gamma1 M) := upperUnipElem M q
  have hc₇_Em_zpow (z : ℤ) : c₇ (E_minus ^ z) = 0 := cocycle_zpow_eq_zero hcoc₇ hc₇_Em z
  have hdvd_pe : p ^ e ∣ M := (hp.pow_dvd_iff_le_factorization (NeZero.ne M)).mpr le_rfl
  set M₀ : ℕ := M / p ^ e
  have hM_eq : M₀ * p ^ e = M := Nat.div_mul_cancel hdvd_pe
  have hnot_dvd : ¬ p ∣ M₀ := fun ⟨k, hk⟩ ↦ by
    have hpe1 : p ^ (e + 1) ∣ M := ⟨k, by rw [← hM_eq, hk]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization (NeZero.ne M)).mp hpe1
    omega
  obtain ⟨α_b, β_b, hbez⟩ : IsCoprime (M₀ : ℤ) ((p ^ r : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((hp.coprime_iff_not_dvd.mpr hnot_dvd).symm.pow_right r)
  have halpha_mod : (L : ℤ) ∣ α_b * (q : ℤ) ^ 2 - (q' : ℤ) := ⟨-β_b * (p : ℤ) ^ (e + 4), by
    have hq2 : (q : ℤ) ^ 2 = (M₀ : ℤ) * (q' : ℤ) := by
      dsimp only [q, q']; rw [← hM_eq]; push_cast; ring
    have hL_eq : (L : ℤ) = (M : ℤ) * ((p ^ r : ℕ) : ℤ) := by dsimp only [L]; push_cast; rfl
    have hqp_eq : (q' : ℤ) = (M : ℤ) * (p : ℤ) ^ (e + 4) := by dsimp only [q']; push_cast; rfl
    linear_combination (q' : ℤ) * hbez + α_b * hq2 - (-β_b * (p : ℤ) ^ (e + 4)) * hL_eq -
      β_b * ((p ^ r : ℕ) : ℤ) * hqp_eq⟩
  have hmap_one := map_eq_one_of_mem_Gamma hh
  obtain ⟨A_i, hA_i⟩ : (q' : ℤ) ∣ h.1 0 0 - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q').mp <| by
    simpa using congrArg (fun A : Matrix _ _ (ZMod q') ↦ A 0 0 - 1) hmap_one
  obtain ⟨B_i, hB_i⟩ : (q' : ℤ) ∣ h.1 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q').mp <| by
    simpa using congrArg (fun A : Matrix _ _ (ZMod q') ↦ A 0 1) hmap_one
  obtain ⟨C_i, hC_i⟩ : (q' : ℤ) ∣ h.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q').mp <| by
    simpa using congrArg (fun A : Matrix _ _ (ZMod q') ↦ A 1 0) hmap_one
  let X : ℤ := α_b * A_i; let Y : ℤ := α_b * B_i; let Z : ℤ := α_b * C_i
  let u : ℤ := 1 + (q : ℤ) ^ 2 * X
  obtain ⟨v, huv⟩ := exists_inv_mod_level (M := M) (p := p) (r := r) (by omega)
    (z := (q : ℤ) ^ 2 * X) ⟨(p : ℤ) ^ 3 * (M : ℤ) * X, by dsimp only [q]; push_cast; ring⟩
  let a_e : ℤ := ((q : ℤ) * Z - 1) * v; let b_e : ℤ := ((q : ℤ) * Y - X) * v
  let F : ↥(Gamma1 M) := E_minus ^ a_e * E_plus ^ X * E_minus * E_plus ^ b_e
  have hc₇_F : c₇ F = 0 := by
    ext P; dsimp only [F]
    rw [hcoc₇, hcoc₇, hcoc₇, hc₇_Ep b_e, hc₇_Em, hc₇_Ep X, hc₇_Em_zpow a_e]
    simp
  have hqp_mod : (q' : ZMod L) = (α_b : ZMod L) * (q : ZMod L) ^ 2 := by
    symm
    rw [← sub_eq_zero, ← Int.cast_natCast (R := ZMod L) q', ← Int.cast_natCast (R := ZMod L) q,
      ← Int.cast_pow, ← Int.cast_mul, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mpr halpha_mod
  have huv_mod : (u : ZMod L) * (v : ZMod L) = 1 := by
    rw [← sub_eq_zero, ← Int.cast_mul, ← Int.cast_one, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mpr (by simpa [L] using huv)
  have hF_mod : (h.1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L)) =
      (F.1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L)) := by
    have hF00_10_01 :
        (((F.1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L))) 0 0 =
          (u : ZMod L) ∧
        (((F.1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L))) 0 1 =
          (q : ZMod L) ^ 2 * (Y : ZMod L) ∧
        (((F.1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L))) 1 0 =
          (q : ZMod L) ^ 2 * (Z : ZMod L) := by
      dsimp only [F]
      rw [map_coe_mul_zmod, map_coe_mul_zmod, map_coe_mul_zmod,
        lowerUnipElem_zpow hqM a_e, upperUnipElem_zpow M q X, upperUnipElem_zpow M q b_e,
        show (E_minus.1 : Matrix _ _ ℤ) = !![1, 0; (q : ℤ), 1] from rfl]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply,
        cons_val_zero, cons_val_one, cons_val_fin_one, Int.coe_castRingHom]
      refine ⟨by push_cast [u]; ring, ?_, ?_⟩
      · calc _ = ((u : ZMod L) * (v : ZMod L) * ((q : ZMod L) * (Y : ZMod L) - (X : ZMod L)) +
                (X : ZMod L)) * (q : ZMod L) := by push_cast [u, b_e]; ring
          _ = (q : ZMod L) ^ 2 * (Y : ZMod L) := by rw [huv_mod]; ring
      · calc _ = ((u : ZMod L) * (v : ZMod L) * ((q : ZMod L) * (Z : ZMod L) - 1) + 1) *
                (q : ZMod L) := by push_cast [u, a_e]; ring
          _ = (q : ZMod L) ^ 2 * (Z : ZMod L) := by rw [huv_mod]; ring
    have hh00 : ((h.1 0 0 : ℤ) : ZMod L) = (u : ZMod L) := by
      rw [eq_add_of_sub_eq' hA_i]; push_cast [u, X]; rw [hqp_mod]; ring
    have hh01 : ((h.1 0 1 : ℤ) : ZMod L) = (q : ZMod L) ^ 2 * (Y : ZMod L) := by
      rw [hB_i]; push_cast [Y]; rw [hqp_mod]; ring
    have hh10 : ((h.1 1 0 : ℤ) : ZMod L) = (q : ZMod L) ^ 2 * (Z : ZMod L) := by
      rw [hC_i]; push_cast [Z]; rw [hqp_mod]; ring
    have hh11 : ((h.1 1 1 : ℤ) : ZMod L) =
        (((F.1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod L))) 1 1 := by
      have hdeth : (((h.1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map
          (Int.castRingHom (ZMod L))).det = 1 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det,
          Matrix.SpecialLinearGroup.det_coe, map_one]
      have hdetF : (((F.1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map
          (Int.castRingHom (ZMod L))).det = 1 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det,
          Matrix.SpecialLinearGroup.det_coe, map_one]
      rw [Matrix.det_fin_two] at hdeth hdetF
      simp only [Matrix.map_apply, Int.coe_castRingHom] at hdeth
      rw [hh00, hh01, hh10] at hdeth
      rw [hF00_10_01.1, hF00_10_01.2.1, hF00_10_01.2.2] at hdetF
      have hdiff : (u : ZMod L) * (((h.1 1 1 : ℤ) : ZMod L) -
          (((F.1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map
            (Int.castRingHom (ZMod L))) 1 1) = 0 := by linear_combination hdeth - hdetF
      have hv_mul := congrArg ((v : ZMod L) * ·) hdiff
      rw [mul_zero, ← mul_assoc, mul_comm (v : ZMod L), huv_mod, one_mul] at hv_mul
      exact sub_eq_zero.mp hv_mul
    ext i j; fin_cases i <;> fin_cases j
    · simpa [hh00] using hF00_10_01.1.symm
    · simpa [hh01] using hF00_10_01.2.1.symm
    · simpa [hh10] using hF00_10_01.2.2.symm
    · simpa using hh11
  rw [cocycle_eq_of_mod_eq hcoc₇ hker₇ hF_mod, hc₇_F]

/-- **Bounded Torsion of Parabolic `1`-Cocycles on `Γ₁(M) / Γ(M p^r)`.**
For any level `M ≥ 1`, rational prime `p` (allowing both `p ∤ M` and `p ∣ M`), and polynomial
degree `w : ℕ`, there exist constants `K_tot > 0` and `r₀ ≥ 1` (independent of `r`) such that for
every `r` (`r = 1` if `w = 0`, `r ≥ r₀` if `w ≥ 1`), every commutative ring `B` with `M p^r = 0`
in `B` (when `w ≥ 1`), and every parabolic `1`-cocycle `c : Γ₁(M) → Hom_ℤ(V_w, B)` vanishing on
`X₁^w` along `Γ₁(M p^r)`, the scaled cocycle `K_tot • c` is a `1`-coboundary on `Γ₁(M)`. -/
theorem exists_parabolicCocycle_coboundary_annihilator (M p w : ℕ) [NeZero M] (hp : p.Prime) :
    ∃ (K_tot r₀ : ℕ), 0 < K_tot ∧ 1 ≤ r₀ ∧
      ∀ {r : ℕ}, (w = 0 → r = 1) → (1 ≤ w → r₀ ≤ r) →
      ∀ {B : Type} [CommRing B], (1 ≤ w → ((M * p ^ r : ℕ) : B) = 0) →
      ∀ (c : ↥(Gamma1 M) → (homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B)),
        IsParabolicCocycle M w c →
        (∀ g : ↥(Gamma1 M), g.1 ∈ Gamma1 (M * p ^ r) →
          c g ⟨X 1 ^ w, isHomogeneous_X_pow 1 w⟩ = 0) →
        CoboundaryEquiv M w (fun g ↦ (K_tot : ℤ) • c g) 0 := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · let _ : NeZero (M * p) := ⟨mul_ne_zero (NeZero.ne M) hp.ne_zero⟩
    obtain ⟨K_tr, hK_pos, htr⟩ := exists_coboundary_of_ker_normal M 0 (H := Gamma1 (M * p))
    refine ⟨K_tr, 1, hK_pos, le_rfl, fun {r} hr0 _ {B} _ _ c hcoc hcusp ↦ ?_⟩
    have hr1 : r = 1 := hr0 rfl; subst hr1; rw [pow_one] at hcusp
    refine htr c hcoc fun h hh ↦ ?_
    ext P; rw [binaryForm_zero_eq_constantCoeff_smul P, map_zsmul, LinearMap.zero_apply]
    have h1 : (1 : homogeneousSubmodule (Fin 2) ℤ 0) = ⟨X 1 ^ 0, isHomogeneous_X_pow 1 0⟩ :=
      Subtype.ext (by simp)
    rw [h1, hcusp h hh, smul_zero]
  · set r₀ : ℕ := M.factorization p + 4; set q' : ℕ := M * p ^ r₀
    let _ : NeZero q' := ⟨mul_ne_zero (NeZero.ne M) (pow_ne_zero _ hp.ne_zero)⟩
    have _ : (Gamma q').FiniteIndex := ⟨by rw [index_Gamma]; exact Nat.card_pos.ne'⟩
    obtain ⟨K₁₂₃₄₅, hK₁_pos, hdiag⟩ := exists_diag_vanishing_cocycle (M := M) (w := w) hp hw
    obtain ⟨K₆₇, hK₆₇_pos, hlow⟩ := kill_lowerUnip_of_diag_vanishing (M := M) (w := w) hp hw
    obtain ⟨K_tr, hKtr_pos, htr⟩ := exists_coboundary_of_ker_normal M w (H := Gamma q')
    refine ⟨K_tr * (K₆₇ * K₁₂₃₄₅), r₀, mul_pos hKtr_pos (mul_pos hK₆₇_pos hK₁_pos), by omega,
      fun {r} _ hr {B} _ hLB_imp c₀ hcoc₀ hc₀_cusp ↦ ?_⟩
    have hr_ge : r₀ ≤ r := hr hw
    obtain ⟨c₅, δ₀, v_inv0, hcoc₅, heq₅, hker₅, hc₅_T, hv_inv0_L, hδ₀_mat, hc₅_δ₀, hc₅_diag⟩ :=
      hdiag (by omega : 2 ≤ r) (hLB_imp hw) c₀ hcoc₀ hc₀_cusp
    let c₇ : ↥(Gamma1 M) → _ := fun g ↦ (K₆₇ : ℤ) • c₅ g
    have hcoc₇ : IsParabolicCocycle M w c₇ := fun x y P ↦ by simp [c₇, hcoc₅ x y P, smul_add]
    have hker₇ (h : ↥(Gamma1 M)) (hh : h.1 ∈ Gamma (M * p ^ r)) : c₇ h = 0 := by
      simp [c₇, hker₅ h hh]
    have hc₇_Ep (z : ℤ) : c₇ (upperUnipElem M (M * p ^ 2) ^ z) = 0 := by
      have hEp : c₅ (upperUnipElem M (M * p ^ 2) ^ z) = 0 :=
        cocycle_zpow_eq_zero hcoc₅
          (by simpa [upperUnipElem] using cocycle_zpow_eq_zero hcoc₅ hc₅_T ((M * p ^ 2 : ℕ) : ℤ)) z
      simp [c₇, hEp]
    have hc₇_Em : c₇ (lowerUnipElem (dvd_mul_right M (p ^ 2))) = 0 :=
      hlow (by omega : 2 ≤ r) (hLB_imp hw) c₅ δ₀ v_inv0 hcoc₅ hker₅ hc₅_T hv_inv0_L hδ₀_mat
        hc₅_δ₀ hc₅_diag
    have h7 : CoboundaryEquiv M w (fun g ↦ ((K₆₇ * K₁₂₃₄₅ : ℕ) : ℤ) • c₀ g) c₇ := by
      simpa [c₇, Nat.cast_mul, mul_smul] using coboundaryEquiv_zsmul (K₆₇ : ℤ) heq₅
    have h8 := coboundaryEquiv_trans (coboundaryEquiv_zsmul (K_tr : ℤ) h7)
      (htr c₇ hcoc₇ (ker_Gamma_of_unipotent_vanishing hp hr_ge hcoc₇ hker₇ hc₇_Ep hc₇_Em))
    simpa [Nat.cast_mul, mul_smul, mul_assoc] using h8

end ParabolicCocycleTorsion

end PaperLib.GaloisRepresentation.ModularNewform.ParabolicWeightCore

end
