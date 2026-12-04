/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.AbelianReciprocityAttach
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.UnramifiedPeriodUnits
public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.DeRhamValuation

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
import TauCeti.NumberTheory.LocalField.InertiaDegree
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Ramified $\mathcal{O}_L$-Period Splitting and Local Algebraic $B_{\mathrm{dR}}$-Admissibility

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), proves Galois-equivariant
splitting of $L \otimes_{\mathbb{Q}_\ell} B_{\mathrm{dR}}^{(+)}$, Serre–Fontaine–Colmez local
algebraic period systems, local algebraic $B_{\mathrm{dR}}$-admissibility with $\mathbb{C}_\ell$-HT
bases, and parallel-weight unconditional admissibility with conjugate-self-dual sharpness (Serre
1968 Ch. III; Fontaine 1982, 1994; Colmez 1993). TeX (`RamifiedWittPeriods.tex`):
`\label{sec:pra-rwp-overview}`, `\label{sec:pra-rwp-splitting}`,
`\label{sec:pra-rwp-period-system}`, `\label{sec:pra-rwp-serre-fontaine}`,
`\label{sec:pra-rwp-parallel-sharpness}`. -/
public noncomputable section
open Complex Ideal IsDedekindDomain IsLocalRing Matrix NumberField Polynomial ValuativeRel
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.Huber TauCeti.Perfectoid
open Field (absoluteGaloisGroup absoluteGaloisGroupAbelianization)
open IntermediateField (fixingSubgroup mem_fixingSubgroup_iff)
open FractionalIdeal (coe_mk0 coeIdeal_mul coeIdeal_top)
open PadicHodge (IsPeriodAdmissible periodDiagLin fontaineDieudonne
  injective_fontaineComparisonMap isPeriodAdmissible_iff_bijective_comparisonMap)
open IsPerfectoidField (fontaineThetaDeRhamField ker_fontaineThetaDeRhamField_eq_maximalIdeal)
open PaperLib.AutomorphicForm (diagonalGL coe_diagonalGL conjPrime conjPrime_conjPrime
  mem_asIdeal_conjPrime_iff unramifiedSatakeInvPoly unramifiedSatakeInvPoly_def
  IsRegularCAlgebraicWeight isRegularCAlgebraicWeight_iff IsUnitaryCuspidalAutomorphicRep
  IsRegularAlgebraicArchimedeanOfWeight HasUnramifiedSatakeParameter)
open PaperLib.GaloisRepresentation (padicComplexGalEquiv bDeRhamPlusGalEquiv bDeRhamGalEquiv
  bDeRhamGalEquiv_algebraMap padicToBDeRhamPlus padicToBDeRham algebraMap_padicToBDeRhamPlus
  bDeRhamPlusGalEquiv_padicToBDeRhamPlus bDeRhamGalEquiv_padicToBDeRham
  fontaineThetaDeRhamField_bDeRhamPlusGalEquiv fontaineThetaDeRhamField_padicToBDeRhamPlus
  exists_padicBDeRham_cyclotomic_unit padicAlgClToBDeRhamPlus padicAlgClToBDeRham_apply
  fontaineThetaDeRhamField_padicAlgClToBDeRhamPlus bDeRhamPlusGalEquiv_padicAlgClToBDeRhamPlus
  padicAlgClToBDeRham injective_padicAlgClToBDeRham bDeRhamGalEquiv_padicAlgClToBDeRham
  isPeriodAdmissible_iff_of_normal_faithful_quotient exists_unramified_char_period_units
  cyclotomicCharacterPow_artinMap_unit unramified_twist_of_artinMap_norm_pow)
open scoped BigOperators PaperLib.FontaineTheory.DeRhamValuation
open scoped PaperLib.FontaineTheory.UnramifiedGaloisDescent MatrixGroups NumberField nonZeroDivisors
open scoped PaperLib.GaloisRepresentation TensorProduct Topology

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
local notation "BdrP(" ℓ ")" => BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ
local notation "Bdr(" ℓ ")" => BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ
local notation "θdR(" ℓ ")" => fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
local notation "χcyc(" ℓ ", " m ")" => cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m
local notation "PadicIF(" ℓ ")" => IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)

/-! ### 1. Galois-Equivariant Idempotent Splitting of $L \otimes_K R$ and Period Rings -/
section GaloisTensorSplitting
variable (K L R : Type*) [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
/-- Canonical $K$-algebra map $L \otimes_K R \to \prod_\gamma R$, $x \otimes r \mapsto (\gamma
\mapsto j(\gamma x) r)$. -/
@[expose] def galoisTensorSplitHom (j : L →ₐ[K] R) : (L ⊗[K] R) →ₐ[K] (Gal(L/K) → R) :=
  Algebra.TensorProduct.lift (AlgHom.pi fun γ : Gal(L/K) ↦ j.comp γ.toAlgHom)
    (AlgHom.pi fun _ : Gal(L/K) ↦ AlgHom.id K R) fun _ _ ↦ funext fun _ ↦ mul_comm _ _
/-- Pure-tensor evaluation formula for `galoisTensorSplitHom`. -/
@[simp, grind =] theorem galoisTensorSplitHom_tmul (j : L →ₐ[K] R) (x : L) (r : R)
    (γ : Gal(L/K)) : galoisTensorSplitHom K L R j (x ⊗ₜ[K] r) γ = j (γ x) * r := rfl
private lemma bijective_galoisTensorSplitHom_self [FiniteDimensional K L] [IsGalois K L] :
    Function.Bijective (galoisTensorSplitHom K L L (AlgHom.id K L)) := by
  classical
  let _ : Fintype Gal(L/K) := AlgEquiv.fintype K L
  let Φ := galoisTensorSplitHom K L L (AlgHom.id K L)
  have hsurj : Function.Surjective Φ := by
    obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
    have hα_ne : ∀ {γ δ : Gal(L/K)}, δ ≠ γ → γ α ≠ δ α := fun {γ δ} hne heq ↦ hne <|
      AlgEquiv.ext fun x ↦ by
        have hle : IntermediateField.adjoin K ({α} : Set L) ≤
            IntermediateField.fixedField (Subgroup.zpowers (γ⁻¹ * δ)) :=
          IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by
            rw [Set.mem_singleton_iff.mp hy, SetLike.mem_coe,
              IntermediateField.mem_fixedField_zpowers_iff]
            change γ⁻¹ (δ α) = α; rw [← heq]; exact γ.symm_apply_apply α
        simpa only [← AlgEquiv.mul_apply, mul_inv_cancel_left] using congrArg γ
          ((IntermediateField.mem_fixedField_zpowers_iff _ x).mp (hle (hα.symm ▸ trivial)))
    let p : Gal(L/K) → L ⊗[K] L := fun γ ↦ ∏ δ ∈ Finset.univ.erase γ,
      ((α ⊗ₜ[K] (1 : L) - (1 : L) ⊗ₜ[K] δ α) * ((1 : L) ⊗ₜ[K] (γ α - δ α)⁻¹))
    have hp : ∀ γ τ : Gal(L/K), Φ (p γ) τ = if τ = γ then 1 else 0 := fun γ τ ↦ by
      dsimp only [p]; rw [map_prod, Finset.prod_apply]; split_ifs with hτ
      · subst hτ; exact Finset.prod_eq_one fun δ hδ ↦ by
          simpa [Φ] using mul_inv_cancel₀ (sub_ne_zero.mpr (hα_ne (Finset.ne_of_mem_erase hδ)))
      · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hτ, Finset.mem_univ τ⟩) (by simp [Φ])
    intro f; refine ⟨∑ γ : Gal(L/K), ((1 : L) ⊗ₜ[K] f γ) * p γ, funext fun τ ↦ ?_⟩
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single τ
      (fun γ _ hγ ↦ by simp [hp, hγ.symm]) (fun hm ↦ absurd (Finset.mem_univ τ) hm)]; simp [Φ, hp]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ.toLinearMap) (by
    rw [Module.finrank_tensorProduct, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank K L])).mpr hsurj, hsurj⟩
private def galoisTensorSplitSelfEquiv [FiniteDimensional K L] [IsGalois K L] :
    (L ⊗[K] L) ≃ₐ[K] (Gal(L/K) → L) :=
  AlgEquiv.ofBijective _ (bijective_galoisTensorSplitHom_self K L)
/-- Orthogonal idempotent $e_\gamma \in L \otimes_K R$ for $\gamma \in \mathrm{Gal}(L/K)$. -/
def galoisTensorIdempotent [FiniteDimensional K L] [IsGalois K L] (j : L →ₐ[K] R)
    (γ : Gal(L/K)) : L ⊗[K] R := by
  classical
  exact Algebra.TensorProduct.map (AlgHom.id K L) j
    ((galoisTensorSplitSelfEquiv K L).symm (Pi.single γ 1))
private lemma galoisTensorSplitHom_comp_map (j : L →ₐ[K] R) (z : L ⊗[K] L) (δ : Gal(L/K)) :
    galoisTensorSplitHom K L R j (Algebra.TensorProduct.map (AlgHom.id K L) j z) δ =
      j (galoisTensorSplitHom K L L (AlgHom.id K L) z δ) :=
  TensorProduct.inductionOn z (fun _ _ ↦ by simp [Algebra.TensorProduct.map_tmul])
    (fun _ _ ih₁ ih₂ ↦ by simp [map_add, ih₁, ih₂])
/-- Coordinate, idempotence, orthogonality, completeness, and eigenvector laws for idempotents. -/
theorem galoisTensorIdempotent_properties [FiniteDimensional K L] [IsGalois K L]
    [Fintype Gal(L/K)] (j : L →ₐ[K] R) :
    (∀ γ, galoisTensorSplitHom K L R j (galoisTensorIdempotent K L R j γ) γ = 1 ∧
        ∀ δ, δ ≠ γ → galoisTensorSplitHom K L R j (galoisTensorIdempotent K L R j γ) δ = 0) ∧
      (∀ γ, galoisTensorIdempotent K L R j γ * galoisTensorIdempotent K L R j γ =
          galoisTensorIdempotent K L R j γ) ∧
      (∀ γ δ, γ ≠ δ → galoisTensorIdempotent K L R j γ * galoisTensorIdempotent K L R j δ = 0) ∧
      (∑ γ : Gal(L/K), galoisTensorIdempotent K L R j γ = 1) ∧
      (∀ (γ : Gal(L/K)) (x : L), (x ⊗ₜ[K] (1 : R)) * galoisTensorIdempotent K L R j γ =
          ((1 : L) ⊗ₜ[K] j (γ x)) * galoisTensorIdempotent K L R j γ) := by
  classical
  let m := Algebra.TensorProduct.map (AlgHom.id K L) j
  let eL := fun γ : Gal(L/K) ↦ (galoisTensorSplitSelfEquiv K L).symm (Pi.single γ (1 : L))
  have heval : ∀ γ δ, galoisTensorSplitHom K L R j (m (eL γ)) δ =
      j (Pi.single (M := fun _ : Gal(L/K) ↦ L) γ (1 : L) δ) := fun γ δ ↦ by
    rw [galoisTensorSplitHom_comp_map]; change j ((galoisTensorSplitSelfEquiv K L) (eL γ) δ) = _
    rw [AlgEquiv.apply_symm_apply]
  refine ⟨fun γ ↦ ⟨by simpa [galoisTensorIdempotent] using heval γ γ,
      fun δ h ↦ by simpa [galoisTensorIdempotent, h] using heval γ δ⟩,
    fun γ ↦ ?_, fun γ δ h ↦ ?_, ?_, fun γ x ↦ ?_⟩
  · change m (eL γ) * m (eL γ) = m (eL γ); rw [← map_mul]; congr 1
    apply (galoisTensorSplitSelfEquiv K L).injective; ext τ
    rw [map_mul, Pi.mul_apply, AlgEquiv.apply_symm_apply, Pi.single_apply]; split_ifs <;> simp
  · change m (eL γ) * m (eL δ) = 0; rw [← map_mul, show eL γ * eL δ = 0 by
      apply (galoisTensorSplitSelfEquiv K L).injective; ext τ
      simp only [eL, map_mul, Pi.mul_apply, AlgEquiv.apply_symm_apply, map_zero, Pi.zero_apply,
        Pi.single_apply]; split_ifs with h1 h2
      · exact (h (h1.symm.trans h2)).elim
      all_goals simp, map_zero]
  · change ∑ γ : Gal(L/K), m (eL γ) = 1; rw [← map_sum, show ∑ γ : Gal(L/K), eL γ = 1 by
      apply (galoisTensorSplitSelfEquiv K L).injective; ext τ
      rw [map_sum, Finset.sum_apply, map_one, Pi.one_apply, Finset.sum_eq_single τ
        (fun _ _ hγ ↦ by rw [AlgEquiv.apply_symm_apply, Pi.single_eq_of_ne hγ.symm])
        (fun hm ↦ absurd (Finset.mem_univ τ) hm), AlgEquiv.apply_symm_apply, Pi.single_eq_same],
      map_one]
  · have hself : (x ⊗ₜ[K] (1 : L)) * eL γ = ((1 : L) ⊗ₜ[K] γ x) * eL γ := by
      apply (galoisTensorSplitSelfEquiv K L).injective; ext τ
      simp only [eL, map_mul, Pi.mul_apply, AlgEquiv.apply_symm_apply, galoisTensorSplitSelfEquiv,
        AlgEquiv.ofBijective_apply, galoisTensorSplitHom_tmul, AlgHom.id_apply, map_one, mul_one,
        one_mul, Pi.single_apply]; split_ifs with hτ <;> simp_all
    simpa only [m, map_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
      galoisTensorIdempotent] using congrArg m hself
/-- **General Galois Tensor Splitting Isomorphism**: $L \otimes_K R \simeq \prod_\gamma R$. -/
def galoisTensorSplitEquiv [FiniteDimensional K L] [IsGalois K L] (j : L →ₐ[K] R) :
    (L ⊗[K] R) ≃ₐ[K] (Gal(L/K) → R) := by
  classical
  let _ : Fintype Gal(L/K) := AlgEquiv.fintype K L
  have hprop := galoisTensorIdempotent_properties K L R j
  refine AlgEquiv.ofBijective (galoisTensorSplitHom K L R j) (Function.bijective_iff_has_inverse.mpr
    ⟨fun f ↦ ∑ γ : Gal(L/K), ((1 : L) ⊗ₜ[K] f γ) * galoisTensorIdempotent K L R j γ,
     fun z ↦ TensorProduct.inductionOn z (fun x r ↦ by
      simp_rw [show ∀ γ, ((1 : L) ⊗ₜ[K] galoisTensorSplitHom K L R j (x ⊗ₜ[K] r) γ) *
          galoisTensorIdempotent K L R j γ = (x ⊗ₜ[K] r) * galoisTensorIdempotent K L R j γ from
        fun γ ↦ by
          rw [galoisTensorSplitHom_tmul, mul_comm (j (γ x)) r,
            show ((1 : L) ⊗ₜ[K] (r * j (γ x))) = ((1 : L) ⊗ₜ[K] r) * ((1 : L) ⊗ₜ[K] j (γ x)) by
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul], mul_assoc, ← hprop.2.2.2.2 γ x,
            ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]]
      rw [← Finset.mul_sum, hprop.2.2.2.1, mul_one])
      (fun _ _ iha ihb ↦ by simp_rw [map_add, Pi.add_apply, TensorProduct.tmul_add, add_mul,
        Finset.sum_add_distrib, iha, ihb]),
     fun f ↦ funext fun δ ↦ by
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single δ
        (fun γ _ hγ ↦ by rw [map_mul, Pi.mul_apply, (hprop.1 γ).2 δ hγ.symm, mul_zero])
        (fun hm ↦ absurd (Finset.mem_univ δ) hm)]; simp [(hprop.1 δ).1]⟩)
/-- **General Galois-Shift Equivariance** and inverse formula for `galoisTensorSplitEquiv`. -/
theorem galoisTensorSplitEquiv_galAct [FiniteDimensional K L] [IsGalois K L]
    [Fintype Gal(L/K)] (j : L →ₐ[K] R) (σ : R ≃ₐ[K] R) (gBar : Gal(L/K))
    (hinter : ∀ x : L, σ (j x) = j (gBar x)) :
    (∀ z γ, galoisTensorSplitEquiv K L R j
          (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[K] L) σ z) γ =
        σ (galoisTensorSplitEquiv K L R j z (gBar⁻¹ * γ))) ∧
      (∀ γ, Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[K] L) σ
            (galoisTensorIdempotent K L R j γ) = galoisTensorIdempotent K L R j (gBar * γ)) ∧
      (∀ f : Gal(L/K) → R, (galoisTensorSplitEquiv K L R j).symm f =
        ∑ γ : Gal(L/K), ((1 : L) ⊗ₜ[K] f γ) * galoisTensorIdempotent K L R j γ) := by
  have hid := (galoisTensorIdempotent_properties K L R j).1
  have hshift : ∀ z γ, galoisTensorSplitEquiv K L R j
        (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[K] L) σ z) γ =
      σ (galoisTensorSplitEquiv K L R j z (gBar⁻¹ * γ)) := fun z γ ↦
    TensorProduct.inductionOn z (fun x r ↦ by
      change galoisTensorSplitHom K L R j (x ⊗ₜ[K] σ r) γ =
        σ (galoisTensorSplitHom K L R j (x ⊗ₜ[K] r) (gBar⁻¹ * γ))
      rw [galoisTensorSplitHom_tmul, galoisTensorSplitHom_tmul, map_mul, hinter]; congr 2
      change γ x = (gBar * (gBar⁻¹ * γ)) x; rw [mul_inv_cancel_left])
      (fun _ _ ih₁ ih₂ ↦ by rw [map_add, map_add, Pi.add_apply, ih₁, ih₂, map_add, Pi.add_apply,
        map_add])
  refine ⟨hshift, fun γ ↦ (galoisTensorSplitEquiv K L R j).injective <| funext fun δ ↦ ?_,
    fun f ↦ (galoisTensorSplitEquiv K L R j).injective ?_⟩
  · rw [hshift]; by_cases h : δ = gBar * γ
    · subst h; rw [inv_mul_cancel_left]
      exact (congrArg σ (hid γ).1).trans (map_one σ |>.trans (hid _).1.symm)
    · exact (congrArg σ ((hid γ).2 _ fun heq ↦ h (inv_mul_eq_iff_eq_mul.mp heq))).trans
        (map_zero σ |>.trans ((hid _).2 _ h).symm)
  · rw [AlgEquiv.apply_symm_apply]; ext δ
    change f δ = galoisTensorSplitHom K L R j (∑ γ, ((1 : L) ⊗ₜ[K] f γ) * _) δ
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single δ
      (fun γ _ hγ ↦ by rw [map_mul, Pi.mul_apply, (hid γ).2 δ hγ.symm, mul_zero])
      (fun hm ↦ absurd (Finset.mem_univ δ) hm)]; simp [(hid δ).1]
end GaloisTensorSplitting

section DeRhamTensorSplitting
variable (ℓ : ℕ) [Fact ℓ.Prime] (L : PadicIF(ℓ))
/-- Canonical $\mathbb{Q}_\ell$-algebra embedding $L \to_{\mathrm{alg}} B_{\mathrm{dR}}^+$. -/
@[expose] def coeffToBDeRhamPlus : L →ₐ[ℚ_[ℓ]] BdrP(ℓ) := (padicAlgClToBDeRhamPlus ℓ).comp L.val
/-- Canonical $\mathbb{Q}_\ell$-algebra embedding $L \to_{\mathrm{alg}} B_{\mathrm{dR}}$. -/
@[expose] def coeffToBDeRham : L →ₐ[ℚ_[ℓ]] Bdr(ℓ) := (padicAlgClToBDeRham ℓ).comp L.val
/-- Canonical $\mathbb{Q}_\ell$-algebra embedding $L \to_{\mathrm{alg}} \mathbb{C}_\ell$. -/
@[expose] def coeffToPadicComplex : L →ₐ[ℚ_[ℓ]] ℂ_[ℓ] :=
  (IsScalarTower.toAlgHom ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]).comp L.val
/-- Compatibility of `fontaineThetaDeRhamField` with `coeffToBDeRhamPlus`. -/
@[simp, grind =] theorem fontaineThetaDeRhamField_coeffToBDeRhamPlus (x : L) :
    θdR(ℓ) (coeffToBDeRhamPlus ℓ L x) = coeffToPadicComplex ℓ L x :=
  fontaineThetaDeRhamField_padicAlgClToBDeRhamPlus ℓ x.1
/-- Semilinear action $\mathrm{id}_L \otimes g$ on $L \otimes B_{\mathrm{dR}}^+$. -/
@[expose] def tensorBDeRhamPlusGalAct (g : absoluteGaloisGroup ℚ_[ℓ]) :
    (L ⊗[ℚ_[ℓ]] BdrP(ℓ)) ≃ₐ[ℚ_[ℓ]] (L ⊗[ℚ_[ℓ]] BdrP(ℓ)) :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[ℚ_[ℓ]] L)
    { GaloisRepresentation.bDeRhamPlusGalEquiv ℓ g with
      commutes' := bDeRhamPlusGalEquiv_padicToBDeRhamPlus ℓ g }
/-- Semilinear action $\mathrm{id}_L \otimes g$ on $L \otimes B_{\mathrm{dR}}$. -/
@[expose] def tensorBDeRhamGalAct (g : absoluteGaloisGroup ℚ_[ℓ]) :
    (L ⊗[ℚ_[ℓ]] Bdr(ℓ)) ≃ₐ[ℚ_[ℓ]] (L ⊗[ℚ_[ℓ]] Bdr(ℓ)) :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[ℚ_[ℓ]] L)
    { GaloisRepresentation.bDeRhamGalEquiv ℓ g with
      commutes' := GaloisRepresentation.bDeRhamGalEquiv_padicToBDeRham ℓ g }
/-- Splitting $L \otimes B_{\mathrm{dR}}^+ \simeq \prod_\gamma B_{\mathrm{dR}}^+$. -/
def bDeRhamPlusTensorSplitEquiv [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L] :
    (L ⊗[ℚ_[ℓ]] BdrP(ℓ)) ≃ₐ[ℚ_[ℓ]] (Gal(L/ℚ_[ℓ]) → BdrP(ℓ)) :=
  galoisTensorSplitEquiv ℚ_[ℓ] L _ (coeffToBDeRhamPlus ℓ L)
/-- Splitting $L \otimes B_{\mathrm{dR}} \simeq \prod_\gamma B_{\mathrm{dR}}$. -/
def bDeRhamTensorSplitEquiv [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L] :
    (L ⊗[ℚ_[ℓ]] Bdr(ℓ)) ≃ₐ[ℚ_[ℓ]] (Gal(L/ℚ_[ℓ]) → Bdr(ℓ)) :=
  galoisTensorSplitEquiv ℚ_[ℓ] L _ (coeffToBDeRham ℓ L)
/-- Orthogonal idempotent $e_\gamma^+ \in L \otimes_{\mathbb{Q}_\ell} B_{\mathrm{dR}}^+$. -/
def bDeRhamPlusIdempotent [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L] (γ : Gal(L/ℚ_[ℓ])) :
    L ⊗[ℚ_[ℓ]] BdrP(ℓ) := galoisTensorIdempotent ℚ_[ℓ] L _ (coeffToBDeRhamPlus ℓ L) γ
/-- Orthogonal idempotent $e_\gamma \in L \otimes_{\mathbb{Q}_\ell} B_{\mathrm{dR}}$. -/
def bDeRhamIdempotent [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L] (γ : Gal(L/ℚ_[ℓ])) :
    L ⊗[ℚ_[ℓ]] Bdr(ℓ) := galoisTensorIdempotent ℚ_[ℓ] L _ (coeffToBDeRham ℓ L) γ
/-- Full $G_{\mathbb{Q}_\ell}$-shift and idempotent translation for `bDeRhamTensorSplitEquiv`. -/
theorem bDeRhamTensorSplitEquiv_galAct [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L]
    (g : absoluteGaloisGroup ℚ_[ℓ]) :
    (∀ z γ, bDeRhamPlusTensorSplitEquiv ℓ L (tensorBDeRhamPlusGalAct ℓ L g z) γ =
        GaloisRepresentation.bDeRhamPlusGalEquiv ℓ g
          (bDeRhamPlusTensorSplitEquiv ℓ L z (((galEquiv g).restrictNormal L)⁻¹ * γ))) ∧
      (∀ γ, tensorBDeRhamPlusGalAct ℓ L g (bDeRhamPlusIdempotent ℓ L γ) =
        bDeRhamPlusIdempotent ℓ L ((galEquiv g).restrictNormal L * γ)) ∧
      (∀ z γ, bDeRhamTensorSplitEquiv ℓ L (tensorBDeRhamGalAct ℓ L g z) γ =
        GaloisRepresentation.bDeRhamGalEquiv ℓ g
          (bDeRhamTensorSplitEquiv ℓ L z (((galEquiv g).restrictNormal L)⁻¹ * γ))) ∧
      (∀ γ, tensorBDeRhamGalAct ℓ L g (bDeRhamIdempotent ℓ L γ) =
        bDeRhamIdempotent ℓ L ((galEquiv g).restrictNormal L * γ)) := by
  classical
  let _ : Fintype Gal(L/ℚ_[ℓ]) := AlgEquiv.fintype ℚ_[ℓ] L; let r := (galEquiv g).restrictNormal L
  have hp := galoisTensorSplitEquiv_galAct ℚ_[ℓ] L _ (coeffToBDeRhamPlus ℓ L)
    { GaloisRepresentation.bDeRhamPlusGalEquiv ℓ g with
      commutes' := bDeRhamPlusGalEquiv_padicToBDeRhamPlus ℓ g } r
    fun x ↦ (bDeRhamPlusGalEquiv_padicAlgClToBDeRhamPlus ℓ g x.1).trans
      (congrArg _ ((galEquiv g).restrictNormal_commutes L x).symm)
  have hb := galoisTensorSplitEquiv_galAct ℚ_[ℓ] L _ (coeffToBDeRham ℓ L)
    { GaloisRepresentation.bDeRhamGalEquiv ℓ g with
      commutes' := GaloisRepresentation.bDeRhamGalEquiv_padicToBDeRham ℓ g } r
    fun x ↦ (bDeRhamGalEquiv_padicAlgClToBDeRham ℓ g x.1).trans
      (congrArg _ ((galEquiv g).restrictNormal_commutes L x).symm)
  exact ⟨hp.1, hp.2.1, hb.1, hb.2.1⟩
/-- Componentwise $G_L$-equivariance and idempotent invariance on period-ring splittings. -/
theorem bDeRhamTensorSplitEquiv_galAct_of_fixing [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L]
    {g : absoluteGaloisGroup ℚ_[ℓ]} (hg : galEquiv g ∈ L.fixingSubgroup) :
    (∀ z γ, bDeRhamPlusTensorSplitEquiv ℓ L (tensorBDeRhamPlusGalAct ℓ L g z) γ =
        GaloisRepresentation.bDeRhamPlusGalEquiv ℓ g (bDeRhamPlusTensorSplitEquiv ℓ L z γ)) ∧
      (∀ γ, tensorBDeRhamPlusGalAct ℓ L g (bDeRhamPlusIdempotent ℓ L γ) =
        bDeRhamPlusIdempotent ℓ L γ) ∧
      (∀ z γ, bDeRhamTensorSplitEquiv ℓ L (tensorBDeRhamGalAct ℓ L g z) γ =
        GaloisRepresentation.bDeRhamGalEquiv ℓ g (bDeRhamTensorSplitEquiv ℓ L z γ)) ∧
      (∀ γ, tensorBDeRhamGalAct ℓ L g (bDeRhamIdempotent ℓ L γ) = bDeRhamIdempotent ℓ L γ) := by
  have h1 : (galEquiv g).restrictNormal L = 1 := AlgEquiv.ext fun x ↦ L.val.injective <| by
    change algebraMap L (PadicAlgCl ℓ) (((galEquiv g).restrictNormal L) x) = (x : PadicAlgCl ℓ)
    rw [(galEquiv g).restrictNormal_commutes L x]
    exact (mem_fixingSubgroup_iff L (galEquiv g)).mp hg x.1 x.2
  have h := bDeRhamTensorSplitEquiv_galAct ℓ L g
  exact ⟨fun z γ ↦ by simpa [h1] using h.1 z γ, fun γ ↦ by simpa [h1] using h.2.1 γ,
    fun z γ ↦ by simpa [h1] using h.2.2.1 z γ, fun γ ↦ by simpa [h1] using h.2.2.2 γ⟩
/-- Twisted $\theta$-map $\theta_\gamma : L \otimes B_{\mathrm{dR}}^+ \to \mathbb{C}_\ell$. -/
@[expose] def twistedThetaHom (γ : Gal(L/ℚ_[ℓ])) : (L ⊗[ℚ_[ℓ]] BdrP(ℓ)) →ₐ[ℚ_[ℓ]] ℂ_[ℓ] :=
  Algebra.TensorProduct.lift ((coeffToPadicComplex ℓ L).comp γ.toAlgHom)
    { θdR(ℓ) with commutes' := fontaineThetaDeRhamField_padicToBDeRhamPlus ℓ }
    fun _ _ ↦ mul_comm _ _
/-- Pure-tensor formula for `twistedThetaHom`. -/
@[simp, grind =] theorem twistedThetaHom_tmul (γ : Gal(L/ℚ_[ℓ])) (x : L) (b : BdrP(ℓ)) :
    twistedThetaHom ℓ L γ (x ⊗ₜ[ℚ_[ℓ]] b) = coeffToPadicComplex ℓ L (γ x) * θdR(ℓ) b := rfl
/-- Factorization, idempotent evaluation, kernel characterization, and diagonal-kernel splitting. -/
theorem twistedThetaHom_properties [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L]
    (γ : Gal(L/ℚ_[ℓ])) :
    (∀ z, twistedThetaHom ℓ L γ z = θdR(ℓ) (bDeRhamPlusTensorSplitEquiv ℓ L z γ)) ∧
      (twistedThetaHom ℓ L γ (bDeRhamPlusIdempotent ℓ L γ) = 1 ∧
        ∀ δ, γ ≠ δ → twistedThetaHom ℓ L γ (bDeRhamPlusIdempotent ℓ L δ) = 0) ∧
      (∀ z, z ∈ RingHom.ker (twistedThetaHom ℓ L γ).toRingHom ↔
        bDeRhamPlusTensorSplitEquiv ℓ L z γ ∈ IsLocalRing.maximalIdeal BdrP(ℓ)) ∧
      (∀ x : L, let δ_x : L ⊗[ℚ_[ℓ]] BdrP(ℓ) := x ⊗ₜ[ℚ_[ℓ]] 1 - 1 ⊗ₜ[ℚ_[ℓ]] coeffToBDeRhamPlus ℓ L x
        twistedThetaHom ℓ L γ δ_x = coeffToPadicComplex ℓ L (γ x - x) ∧
          twistedThetaHom ℓ L 1 δ_x = 0 ∧ bDeRhamPlusTensorSplitEquiv ℓ L δ_x 1 = 0 ∧
          (γ x ≠ x → IsUnit (bDeRhamPlusTensorSplitEquiv ℓ L δ_x γ))) := by
  classical
  let _ : Fintype Gal(L/ℚ_[ℓ]) := AlgEquiv.fintype ℚ_[ℓ] L
  have hid := (galoisTensorIdempotent_properties ℚ_[ℓ] L _ (coeffToBDeRhamPlus ℓ L)).1
  have hfac : ∀ z, twistedThetaHom ℓ L γ z = θdR(ℓ) (bDeRhamPlusTensorSplitEquiv ℓ L z γ) :=
    fun z ↦ TensorProduct.inductionOn z (fun x b ↦ by
      rw [twistedThetaHom_tmul]; change _ = θdR(ℓ) (coeffToBDeRhamPlus ℓ L (γ x) * b)
      rw [map_mul, fontaineThetaDeRhamField_coeffToBDeRhamPlus])
      (fun _ _ ih₁ ih₂ ↦ by simp [map_add, ih₁, ih₂])
  have hker : ∀ z, z ∈ RingHom.ker (twistedThetaHom ℓ L γ).toRingHom ↔
      bDeRhamPlusTensorSplitEquiv ℓ L z γ ∈ IsLocalRing.maximalIdeal BdrP(ℓ) := fun z ↦ by
    rw [RingHom.mem_ker, ← ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := ℓ) (K := ℂ_[ℓ]),
      RingHom.mem_ker]; exact hfac z ▸ Iff.rfl
  refine ⟨hfac, ⟨by rw [hfac]; exact (congrArg θdR(ℓ) (hid γ).1).trans (map_one _),
    fun δ h ↦ by rw [hfac]; exact (congrArg θdR(ℓ) ((hid δ).2 γ h)).trans (map_zero _)⟩,
    hker, fun x ↦ ?_⟩
  have hθ : ∀ τ : Gal(L/ℚ_[ℓ]),
      twistedThetaHom ℓ L τ (x ⊗ₜ[ℚ_[ℓ]] 1 - 1 ⊗ₜ[ℚ_[ℓ]] coeffToBDeRhamPlus ℓ L x) =
        coeffToPadicComplex ℓ L (τ x - x) := fun τ ↦ by
    simp [map_sub, twistedThetaHom_tmul, fontaineThetaDeRhamField_coeffToBDeRhamPlus]
  refine ⟨hθ γ, by simp [hθ 1], by
    rw [map_sub, Pi.sub_apply]
    change coeffToBDeRhamPlus ℓ L ((1 : Gal(L/ℚ_[ℓ])) x) * 1 -
      coeffToBDeRhamPlus ℓ L ((1 : Gal(L/ℚ_[ℓ])) 1) * coeffToBDeRhamPlus ℓ L x = 0; simp,
    fun hγx ↦ ?_⟩
  rw [← IsLocalRing.notMem_maximalIdeal, ← hker, RingHom.mem_ker]
  change twistedThetaHom ℓ L γ _ ≠ 0; rw [hθ γ]
  exact (map_ne_zero_iff _ (coeffToPadicComplex ℓ L).injective).mpr (sub_ne_zero.mpr hγx)
end DeRhamTensorSplitting

/-! ### 2. Serre–Fontaine–Colmez Local Algebraic Period Systems -/
section LocalAlgebraicPeriods
/-- Subgroup of `absoluteGaloisGroup ℚ_[ℓ]` fixing $F \subseteq \overline{\mathbb{Q}}_\ell$. -/
@[expose] def absFixingSubgroup (ℓ : ℕ) [Fact ℓ.Prime] (F : PadicIF(ℓ)) :
    Subgroup (absoluteGaloisGroup ℚ_[ℓ]) :=
  ⟨F.fixingSubgroup.toSubmonoid, F.fixingSubgroup.inv_mem'⟩
/-- Antitonicity of `absFixingSubgroup` along subfield inclusions. -/
theorem absFixingSubgroup_antitone (ℓ : ℕ) [Fact ℓ.Prime] {K L : PadicIF(ℓ)} (hKL : K ≤ L) :
    absFixingSubgroup ℓ L ≤ absFixingSubgroup ℓ K := IntermediateField.fixingSubgroup_antitone hKL
private lemma bDeRhamGalEquiv_coeff_fix (ℓ : ℕ) [Fact ℓ.Prime] (L : PadicIF(ℓ))
    (g : absFixingSubgroup ℓ L) (x : L) : g • coeffToBDeRham ℓ L x = coeffToBDeRham ℓ L x := by
  change GaloisRepresentation.bDeRhamGalEquiv ℓ g.1 (padicAlgClToBDeRham ℓ x.1) =
    padicAlgClToBDeRham ℓ x.1
  rw [bDeRhamGalEquiv_padicAlgClToBDeRham]
  exact congrArg (padicAlgClToBDeRham ℓ) ((mem_fixingSubgroup_iff L (galEquiv g.1)).mp g.2 x.1 x.2)
/-- **Serre–Fontaine–Colmez Local Algebraic Period System**: continuous Lubin–Tate character
$\chi_{\mathrm{LT}} : G_L \to L^\times$ normalized by local Artin reciprocity on
$\mathcal{O}_L^\times$ and periods $(t_\gamma^+) \subset B_{\mathrm{dR}}^+$ with
$v_{B_{\mathrm{dR}}}(t_1) = 1$ and $v_{B_{\mathrm{dR}}}(t_\gamma) = 0$ for $\gamma \neq 1$. -/
structure LocalAlgebraicPeriodBundle (ℓ : ℕ) [Fact ℓ.Prime] (L : PadicIF(ℓ))
    [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L] where
  /-- Lubin–Tate character $\chi_{\mathrm{LT}} : G_L \to L^\times$. -/
  chiLT : absFixingSubgroup ℓ L →* Lˣ
  /-- Continuity of $\chi_{\mathrm{LT}}$. -/
  continuous_chiLT : Continuous (fun g : absFixingSubgroup ℓ L ↦ ((chiLT g : L) : PadicAlgCl ℓ))
  /-- Local Artin reciprocity normalization $\chi_{\mathrm{LT}}(\mathrm{Art}_L(u)) = u^{-1}$. -/
  chiLT_artinMap :
    let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
    let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
    let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
    ∀ (e_L : AlgebraicClosure L ≃ₐ[L] PadicAlgCl ℓ) (u : Lˣ), u ∈ unitFiltration L 0 →
      ∀ (τ_L : absoluteGaloisGroup L), (τ_L : absoluteGaloisGroupAbelianization L) = artinMap L u →
      ∀ (g : absFixingSubgroup ℓ L),
        (∀ z : AlgebraicClosure L, e_L (galEquiv τ_L z) = galEquiv g.1 (e_L z)) → chiLT g = u⁻¹
  /-- Integral period family $(t_\gamma^+)$ in $B_{\mathrm{dR}}^+$. -/
  periodPlus : Gal(L/ℚ_[ℓ]) → BdrP(ℓ)
  /-- Exact valuation $v_{B_{\mathrm{dR}}}(t_1) = 1$. -/
  irreducible_periodPlus_one : Irreducible (periodPlus 1)
  /-- Exact valuation $v_{B_{\mathrm{dR}}}(t_\gamma) = 0$ for $\gamma \neq 1$. -/
  isUnit_periodPlus_of_ne_one : ∀ γ : Gal(L/ℚ_[ℓ]), γ ≠ 1 → IsUnit (periodPlus γ)
  /-- Galois law $g(t_\gamma^+) = \iota^+(\gamma(\chi_{\mathrm{LT}}(g))) t_\gamma^+$. -/
  galois_periodPlus : ∀ (γ : Gal(L/ℚ_[ℓ])) (g : absFixingSubgroup ℓ L),
    GaloisRepresentation.bDeRhamPlusGalEquiv ℓ g.1 (periodPlus γ) =
      coeffToBDeRhamPlus ℓ L (γ (chiLT g : L)) * periodPlus γ
/-- Textbook alias for `LocalAlgebraicPeriodBundle`. -/
abbrev LocalAlgebraicPeriodSystem (ℓ : ℕ) [Fact ℓ.Prime] (L : PadicIF(ℓ))
    [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L] := LocalAlgebraicPeriodBundle ℓ L
namespace LocalAlgebraicPeriodBundle
variable {ℓ : ℕ} [Fact ℓ.Prime] {L : PadicIF(ℓ)} [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L]
  (S : LocalAlgebraicPeriodBundle ℓ L)
/-- Every integral period $t_\gamma^+$ is nonzero in $B_{\mathrm{dR}}^+$. -/
theorem periodPlus_ne_zero (γ : Gal(L/ℚ_[ℓ])) : S.periodPlus γ ≠ 0 :=
  (Classical.em (γ = 1)).elim (fun h ↦ h ▸ S.irreducible_periodPlus_one.ne_zero)
    fun h ↦ (S.isUnit_periodPlus_of_ne_one γ h).ne_zero
/-- The period unit $t_\gamma \in B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})^\times$. -/
@[expose] def periodUnit (γ : Gal(L/ℚ_[ℓ])) :
    let _ : Field Bdr(ℓ) := IsFractionRing.toField BdrP(ℓ); (Bdr(ℓ))ˣ :=
  let _ : Field Bdr(ℓ) := IsFractionRing.toField BdrP(ℓ)
  Units.mk0 (algebraMap BdrP(ℓ) Bdr(ℓ) (S.periodPlus γ))
    ((map_ne_zero_iff _ (IsFractionRing.injective BdrP(ℓ) Bdr(ℓ))).mpr (S.periodPlus_ne_zero γ))
/-- Galois transformation law for $t_\gamma^m \in B_{\mathrm{dR}}^\times$ ($m \in \mathbb{Z}$). -/
theorem galois_periodUnit_zpow (γ : Gal(L/ℚ_[ℓ])) (m : ℤ) (g : absFixingSubgroup ℓ L) :
    let _ : Field Bdr(ℓ) := IsFractionRing.toField BdrP(ℓ)
    GaloisRepresentation.bDeRhamGalEquiv ℓ g.1 ((S.periodUnit γ ^ m : (Bdr(ℓ))ˣ) : Bdr(ℓ)) =
      coeffToBDeRham ℓ L (((Units.map (γ : L →+* L).toMonoidHom (S.chiLT g)) ^ m : Lˣ) : L) *
        ((S.periodUnit γ ^ m : (Bdr(ℓ))ˣ) : Bdr(ℓ)) := by
  intro _
  have hbase : GaloisRepresentation.bDeRhamGalEquiv ℓ g.1 (S.periodUnit γ : Bdr(ℓ)) =
      coeffToBDeRham ℓ L (γ (S.chiLT g : L)) * (S.periodUnit γ : Bdr(ℓ)) := by
    change GaloisRepresentation.bDeRhamGalEquiv ℓ g.1
      (algebraMap BdrP(ℓ) Bdr(ℓ) (S.periodPlus γ)) = _
    rw [GaloisRepresentation.bDeRhamGalEquiv_algebraMap, S.galois_periodPlus γ g, map_mul]; rfl
  let c := Units.map ((coeffToBDeRham ℓ L).toRingHom.comp (γ : L →+* L)).toMonoidHom (S.chiLT g)
  have hpow := congrArg (fun u : (Bdr(ℓ))ˣ ↦ ((u ^ m : (Bdr(ℓ))ˣ) : Bdr(ℓ)))
    (Units.ext hbase : Units.map
      (GaloisRepresentation.bDeRhamGalEquiv ℓ g.1).toRingHom.toMonoidHom (S.periodUnit γ) =
      c * S.periodUnit γ)
  rw [← map_zpow, mul_zpow] at hpow
  simpa [c, Units.val_mul, Units.val_zpow_eq_zpow_val, map_zpow₀] using hpow
/-- Exact canonical DVR filtration valuations: $v(t_1)=1$ and $v(t_\gamma)=0$ ($\gamma \neq 1$). -/
theorem periodUnit_filtration_valuation :
    let _ : Field Bdr(ℓ) := IsFractionRing.toField BdrP(ℓ)
    let Fil := FontaineTheory.DeRhamValuation.canonicalDvrFiltration BdrP(ℓ) Bdr(ℓ)
    ((S.periodUnit 1 : Bdr(ℓ)) ∈ Fil 1 ∧ (S.periodUnit 1 : Bdr(ℓ)) ∉ Fil 2) ∧
      ∀ γ : Gal(L/ℚ_[ℓ]), γ ≠ 1 →
        (S.periodUnit γ : Bdr(ℓ)) ∈ Fil 0 ∧ (S.periodUnit γ : Bdr(ℓ)) ∉ Fil 1 := by
  intro _ Fil; dsimp only [Fil]
  simp_rw [FontaineTheory.DeRhamValuation.canonicalDvrFiltration_eq_dvrFiltration
    S.irreducible_periodPlus_one, PadicHodge.mem_dvrFiltration_iff]
  refine ⟨⟨⟨1, by rw [one_smul, zpow_one]; rfl⟩, ?_⟩,
    fun γ hγ ↦ ⟨⟨S.periodPlus γ, by rw [zpow_zero, Algebra.smul_def, mul_one]; rfl⟩, ?_⟩⟩
  · rintro ⟨a, ha⟩
    have h1 : algebraMap BdrP(ℓ) Bdr(ℓ) (a * S.periodPlus 1) = algebraMap BdrP(ℓ) Bdr(ℓ) 1 :=
      mul_right_cancel₀ (S.periodUnit 1).ne_zero (by
        rw [map_mul, map_one, one_mul, mul_assoc]
        rw [Algebra.smul_def, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq] at ha; exact ha)
    exact S.irreducible_periodPlus_one.not_isUnit
      (IsUnit.of_mul_eq_one a (by rw [mul_comm]; exact IsFractionRing.injective _ _ h1))
  · rintro ⟨a, ha⟩
    have heq : a * S.periodPlus 1 = S.periodPlus γ := IsFractionRing.injective _ _ <| by
      rw [Algebra.smul_def, zpow_one, ← map_mul] at ha; exact ha
    exact IsLocalRing.notMem_maximalIdeal.mpr (S.isUnit_periodPlus_of_ne_one γ hγ)
      (S.irreducible_periodPlus_one.maximalIdeal_eq ▸
        Ideal.mem_span_singleton.mpr ⟨a, by rw [mul_comm, heq]⟩)
/-- $\theta_{\mathrm{dR}}(t_1^+) = 0$. -/
@[simp, grind =] theorem theta_periodPlus_one : θdR(ℓ) (S.periodPlus 1) = 0 := by
  rw [← RingHom.mem_ker, ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := ℓ) (K := ℂ_[ℓ]),
    S.irreducible_periodPlus_one.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self _
/-- For $\gamma \neq 1$, $c_\gamma := \theta(t_\gamma^+) \in \mathbb{C}_\ell^\times$. -/
@[expose] def thetaUnit (γ : Gal(L/ℚ_[ℓ])) (hγ : γ ≠ 1) : ℂ_[ℓ]ˣ :=
  Units.map (θdR(ℓ)).toMonoidHom (S.isUnit_periodPlus_of_ne_one γ hγ).unit
/-- Galois transformation law for $c_\gamma = \theta_{\mathrm{dR}}(t_\gamma^+)$. -/
theorem galois_thetaUnit (γ : Gal(L/ℚ_[ℓ])) (hγ : γ ≠ 1) (g : absFixingSubgroup ℓ L) :
    GaloisRepresentation.padicComplexGalEquiv ℓ g.1 (S.thetaUnit γ hγ : ℂ_[ℓ]) =
      coeffToPadicComplex ℓ L (γ (S.chiLT g : L)) * (S.thetaUnit γ hγ : ℂ_[ℓ]) := by
  change GaloisRepresentation.padicComplexGalEquiv ℓ g.1 (θdR(ℓ) (S.periodPlus γ)) = _
  rw [← fontaineThetaDeRhamField_bDeRhamPlusGalEquiv, S.galois_periodPlus γ g, map_mul,
    fontaineThetaDeRhamField_coeffToBDeRhamPlus]; rfl
/-- **Cyclotomic Ratio Unit**: $u_1 = t_1^+ / t_{\mathrm{cyc}} \in (B_{\mathrm{dR}}^+)^\times$ has
$\theta$-image $c_1 \in \mathbb{C}_\ell^\times$ transforming by $\chi_{\mathrm{LT}} \cdot
\chi_{\mathrm{cyc}}^{-1}$. -/
theorem exists_ratio_cyclotomic_unit :
    ∃ (t_cyc : BdrP(ℓ)) (u₁ : (BdrP(ℓ))ˣ) (c₁ : ℂ_[ℓ]ˣ),
      Irreducible t_cyc ∧ (u₁ : BdrP(ℓ)) * t_cyc = S.periodPlus 1 ∧
      (c₁ : ℂ_[ℓ]) = θdR(ℓ) (u₁ : BdrP(ℓ)) ∧
      (∀ g : absFixingSubgroup ℓ L, GaloisRepresentation.bDeRhamPlusGalEquiv ℓ g.1 (u₁ : BdrP(ℓ)) =
        coeffToBDeRhamPlus ℓ L (S.chiLT g : L) *
          padicToBDeRhamPlus ℓ (((χcyc(ℓ, 1) g.1)⁻¹ : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) * (u₁ : BdrP(ℓ))) ∧
      (∀ g : absFixingSubgroup ℓ L, GaloisRepresentation.padicComplexGalEquiv ℓ g.1 (c₁ : ℂ_[ℓ]) =
        coeffToPadicComplex ℓ L (S.chiLT g : L) *
          algebraMap ℚ_[ℓ] ℂ_[ℓ] (((χcyc(ℓ, 1) g.1)⁻¹ : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) * (c₁ : ℂ_[ℓ])) := by
  let BP := BdrP(ℓ); let B := Bdr(ℓ); let _ : Field B := IsFractionRing.toField BP
  obtain ⟨t_cyc, u_cyc, ht_irr, -, hu_cyc, hu_gal⟩ := exists_padicBDeRham_cyclotomic_unit ℓ
  obtain ⟨u₁, hu₁⟩ :=
    IsDiscreteValuationRing.associated_of_irreducible BP ht_irr S.irreducible_periodPlus_one
  have hu₁_mul : (u₁ : BP) * t_cyc = S.periodPlus 1 := by rw [mul_comm, hu₁]
  let c₁ := Units.map (θdR(ℓ)).toMonoidHom u₁
  have hu₁_gal : ∀ g : absFixingSubgroup ℓ L,
      GaloisRepresentation.bDeRhamPlusGalEquiv ℓ g.1 (u₁ : BP) =
      coeffToBDeRhamPlus ℓ L (S.chiLT g : L) *
        padicToBDeRhamPlus ℓ (((χcyc(ℓ, 1) g.1)⁻¹ : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) * (u₁ : BP) := fun g ↦ by
    apply IsFractionRing.injective BP B
    let act := Units.map (GaloisRepresentation.bDeRhamGalEquiv ℓ g.1).toRingHom.toMonoidHom
    let u₁B := Units.map (algebraMap BP B).toMonoidHom u₁
    let chiB := Units.map (coeffToBDeRham ℓ L).toRingHom.toMonoidHom (S.chiLT g)
    let cycB := Units.map (GaloisRepresentation.padicToBDeRham ℓ).toMonoidHom (χcyc(ℓ, 1) g.1)
    have hprod : u₁B * u_cyc = S.periodUnit 1 := Units.ext <| by
      rw [Units.val_mul, hu_cyc]; exact (map_mul _ _ _).symm.trans (congrArg _ hu₁_mul)
    have hcyc_act : act u_cyc = cycB * u_cyc := Units.ext <| by
      have hg1 := hu_gal g.1 1; rwa [zpow_one] at hg1
    have hp_act : act (S.periodUnit 1) = chiB * S.periodUnit 1 := Units.ext <| by
      have h := S.galois_periodUnit_zpow 1 1 g; rwa [zpow_one, zpow_one] at h
    have hu₁B_act : act u₁B = chiB * cycB⁻¹ * u₁B := mul_right_cancel (b := cycB) <| by
      have hmul : act u₁B * cycB * u_cyc = chiB * u₁B * u_cyc := by
        rw [mul_assoc (act u₁B), ← hcyc_act, ← map_mul, hprod, hp_act, ← hprod, mul_assoc]
      rw [mul_right_cancel hmul, mul_right_comm, mul_assoc chiB, inv_mul_cancel, mul_one]
    have hval := congrArg Units.val hu₁B_act
    rw [← GaloisRepresentation.bDeRhamGalEquiv_algebraMap, map_mul, map_mul,
      algebraMap_padicToBDeRhamPlus,
      show algebraMap BP B (coeffToBDeRhamPlus ℓ L (S.chiLT g : L)) =
        coeffToBDeRham ℓ L (S.chiLT g : L) from (padicAlgClToBDeRham_apply ℓ _).symm]
    simp only [act, u₁B, chiB, cycB, Units.coe_map, Units.val_mul, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass] at hval; exact hval
  refine ⟨t_cyc, u₁, c₁, ht_irr, hu₁_mul, rfl, hu₁_gal, fun g ↦ ?_⟩
  change GaloisRepresentation.padicComplexGalEquiv ℓ g.1 (θdR(ℓ) (u₁ : BP)) = _
  rw [← fontaineThetaDeRhamField_bDeRhamPlusGalEquiv, hu₁_gal g, map_mul, map_mul,
    fontaineThetaDeRhamField_coeffToBDeRhamPlus, fontaineThetaDeRhamField_padicToBDeRhamPlus]; rfl
/-- Assembled integral tensor period $t_L^+ \in L \otimes_{\mathbb{Q}_\ell} B_{\mathrm{dR}}^+$. -/
def tensorPeriodPlus : L ⊗[ℚ_[ℓ]] BdrP(ℓ) := (bDeRhamPlusTensorSplitEquiv ℓ L).symm S.periodPlus
/-- $G_L$-transformation and twisted $\theta$-behavior of $t_L^+$. -/
theorem tensorPeriodPlus_galois_and_theta :
    (∀ g : absFixingSubgroup ℓ L, tensorBDeRhamPlusGalAct ℓ L g.1 S.tensorPeriodPlus =
        ((S.chiLT g : L) ⊗ₜ[ℚ_[ℓ]] (1 : BdrP(ℓ))) * S.tensorPeriodPlus) ∧
      twistedThetaHom ℓ L 1 S.tensorPeriodPlus = 0 ∧
      ∀ γ : Gal(L/ℚ_[ℓ]), γ ≠ 1 → IsUnit (twistedThetaHom ℓ L γ S.tensorPeriodPlus) :=
  ⟨fun g ↦ (bDeRhamPlusTensorSplitEquiv ℓ L).injective <| funext fun γ ↦ by
      rw [(bDeRhamTensorSplitEquiv_galAct_of_fixing ℓ L g.2).1, map_mul, Pi.mul_apply]
      dsimp only [tensorPeriodPlus]; rw [AlgEquiv.apply_symm_apply, S.galois_periodPlus γ g]
      change _ = coeffToBDeRhamPlus ℓ L (γ (S.chiLT g : L)) * 1 * S.periodPlus γ; rw [mul_one],
   by rw [(twistedThetaHom_properties ℓ L 1).1, tensorPeriodPlus, AlgEquiv.apply_symm_apply]
      exact S.theta_periodPlus_one,
   fun γ hγ ↦ by rw [(twistedThetaHom_properties ℓ L γ).1, tensorPeriodPlus,
      AlgEquiv.apply_symm_apply]; exact (S.isUnit_periodPlus_of_ne_one γ hγ).map _⟩
end LocalAlgebraicPeriodBundle
private def algClosureEquivPadicLocal (ℓ : ℕ) [Fact ℓ.Prime] (L : PadicIF(ℓ)) :
    AlgebraicClosure L ≃ₐ[L] PadicAlgCl ℓ := by
  have : Algebra.IsIntegral L (PadicAlgCl ℓ) := Algebra.IsIntegral.tower_top ℚ_[ℓ]
  have : Module.IsTorsionFree L (AlgebraicClosure L) :=
    Module.IsTorsionFree.of_smul_eq_zero fun r x h ↦ by
      rw [Algebra.smul_def, mul_eq_zero, map_eq_zero] at h; exact h
  let f : AlgebraicClosure L →ₐ[L] PadicAlgCl ℓ := IsAlgClosed.lift
  exact AlgEquiv.ofBijective f <| by
    let _ : Algebra (AlgebraicClosure L) (PadicAlgCl ℓ) := f.toRingHom.toAlgebra
    have _ : Algebra.IsIntegral (AlgebraicClosure L) (PadicAlgCl ℓ) :=
      Algebra.IsIntegral.tower_top L
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral
private lemma continuous_cyclotomicCharacterPow_padicAlgCl (ℓ : ℕ) [Fact ℓ.Prime] (m : ℤ) :
    Continuous (fun g : absoluteGaloisGroup ℚ_[ℓ] ↦
      algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (χcyc(ℓ, m) g : ℚ_[ℓ])) := by
  have h1 := (AddMonoidHomClass.isometry_of_norm (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
    (PadicAlgCl.norm_extends ℓ)).continuous
  have h2 := (AddMonoidHomClass.isometry_of_norm (algebraMap ℤ_[ℓ] ℚ_[ℓ]) fun _ ↦ rfl).continuous
  have h3 := (Units.continuous_val (M := ℤ_[ℓ])).comp (localCyclotomicCharacter_continuous ℓ ℚ_[ℓ])
  rw [show (fun g : absoluteGaloisGroup ℚ_[ℓ] ↦ algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
        (χcyc(ℓ, m) g : ℚ_[ℓ])) = fun g ↦ (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
        ((localCyclotomicCharacter ℓ ℚ_[ℓ] g : ℤ_[ℓ]) : ℚ_[ℓ])) ^ m from funext fun g ↦ by
    rw [cyclotomicCharacterPow_apply, map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map,
      map_zpow₀]; rfl]
  exact (h1.comp (h2.comp h3)).zpow₀ m fun _ ↦ Or.inl <|
    (map_ne_zero_iff _ (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ])).mpr (Units.ne_zero _))
private lemma localCyclotomicCharacter_intertwine (ℓ : ℕ) [hp : Fact ℓ.Prime] (L : PadicIF(ℓ))
    (e_L : AlgebraicClosure L ≃ₐ[L] PadicAlgCl ℓ) (τ_L : absoluteGaloisGroup L)
    (g : absFixingSubgroup ℓ L)
    (hcomm : ∀ z : AlgebraicClosure L, e_L (galEquiv τ_L z) = galEquiv g.1 (e_L z)) :
    localCyclotomicCharacter ℓ L τ_L = localCyclotomicCharacter ℓ ℚ_[ℓ] g.1 := by
  apply Units.ext; refine PadicInt.ext_of_toZModPow.mp fun r ↦ ?_
  have : NeZero (ℓ ^ r) := ⟨(pow_pos hp.out.pos r).ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure L) (ℓ ^ r)
  have hζ_ℓ : IsPrimitiveRoot (e_L ζ) (ℓ ^ r) := hζ.map_of_injective e_L.injective
  refine ZMod.val_injective (ℓ ^ r) (hζ_ℓ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_)
  rw [localCyclotomicCharacter_apply, localCyclotomicCharacter_apply]
  exact ((map_pow e_L ζ _).symm.trans (congrArg e_L
    (cyclotomicCharacter.spec ℓ (galEquiv τ_L).toRingEquiv ζ hζ.pow_eq_one).symm)).trans
    ((hcomm ζ).trans
      (cyclotomicCharacter.spec ℓ (galEquiv g.1).toRingEquiv (e_L ζ) hζ_ℓ.pow_eq_one))
private lemma gal_bot_eq_one (ℓ : ℕ) [Fact ℓ.Prime] (γ : Gal((⊥ : PadicIF(ℓ))/ℚ_[ℓ])) : γ = 1 :=
  AlgEquiv.ext fun x ↦ by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp x.2
    rw [show x = algebraMap ℚ_[ℓ] (⊥ : PadicIF(ℓ)) c from Subtype.ext hc.symm, γ.commutes]; rfl
/-- Concrete realization of `LocalAlgebraicPeriodSystem` over $L = \mathbb{Q}_\ell$. -/
def cyclotomicLocalAlgebraicPeriodBundle (ℓ : ℕ) [Fact ℓ.Prime] :
    LocalAlgebraicPeriodSystem ℓ (⊥ : PadicIF(ℓ)) := by
  let BP := BdrP(ℓ); let B := Bdr(ℓ); let _ : Field B := IsFractionRing.toField BP
  let hcyc := exists_padicBDeRham_cyclotomic_unit ℓ; let bot := (⊥ : PadicIF(ℓ))
  let t_plus := hcyc.choose; let u_t := hcyc.choose_spec.choose
  have hu_t_eq : (u_t : B) = algebraMap BP B t_plus := hcyc.choose_spec.choose_spec.2.2.1
  exact
    { chiLT := (Units.map (algebraMap ℚ_[ℓ] bot).toMonoidHom).comp
        (χcyc(ℓ, 1).comp (absFixingSubgroup ℓ bot).subtype)
      continuous_chiLT := (continuous_cyclotomicCharacterPow_padicAlgCl ℓ 1).comp
        continuous_subtype_val
      chiLT_artinMap := by
        dsimp only; let _ := algebraicExtensionValuativeRel ℚ_[ℓ] bot
        let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] bot
        have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] bot
        have _ := algebraicExtension_valuativeExtension ℚ_[ℓ] bot
        intro e_bot u hu τ_bot hτ_bot g hcomm
        have h1 := cyclotomicCharacterPow_artinMap_unit ℓ bot u ((mem_unitFiltration_zero u).mp hu)
          1 τ_bot hτ_bot
        rw [show cyclotomicCharacterPow ℓ bot ℚ_[ℓ] 1 τ_bot = χcyc(ℓ, 1) g.1 by
          simp only [cyclotomicCharacterPow_apply,
            localCyclotomicCharacter_intertwine ℓ bot e_bot τ_bot g hcomm]] at h1
        apply Units.ext; change algebraMap ℚ_[ℓ] bot (χcyc(ℓ, 1) g.1 : ℚ_[ℓ]) = ((u⁻¹ : botˣ) : bot)
        rw [h1, Units.val_zpow_eq_zpow_val, _root_.zpow_neg_one, Algebra.coe_normUnits, map_inv₀,
          Units.val_inv_eq_inv_val]; congr 1
        let e0 := IntermediateField.botEquiv ℚ_[ℓ] (PadicAlgCl ℓ)
        rw [← Algebra.norm_eq_of_algEquiv e0 (u : bot), Algebra.norm_self]
        exact e0.symm_apply_apply (u : bot)
      periodPlus := fun _ ↦ t_plus
      irreducible_periodPlus_one := hcyc.choose_spec.choose_spec.1
      isUnit_periodPlus_of_ne_one := fun γ hγ ↦ (hγ (gal_bot_eq_one ℓ γ)).elim
      galois_periodPlus := fun γ g ↦ IsFractionRing.injective BP B <| by
        have hg1 := hcyc.choose_spec.choose_spec.2.2.2 g.1 1; rw [zpow_one] at hg1
        rw [← GaloisRepresentation.bDeRhamGalEquiv_algebraMap, ← hu_t_eq, map_mul]
        change g.1 • (u_t : B) = _
        rw [hg1]; congr 1
        change algebraMap ℚ_[ℓ] B _ = coeffToBDeRham ℓ bot (γ (algebraMap ℚ_[ℓ] bot _))
        rw [γ.commutes, (coeffToBDeRham ℓ bot).commutes]; rfl }
end LocalAlgebraicPeriods

/-! ### 3. Serre–Fontaine Local Algebraic Character $B_{\mathrm{dR}}$-Admissibility -/
section SerreFontaineAdmissibility
variable (ℓ : ℕ) [Fact ℓ.Prime]
/-- $\mathbb{Q}_\ell$-linear rank-$1$ representation on `Fin 1 → L` attached to $\chi$. -/
@[expose] def rankOneQellRep {H : Type*} [Group H] (L : PadicIF(ℓ)) (χ : H →* Lˣ) :
    Representation ℚ_[ℓ] H (Fin 1 → L) where
  toFun g := (Matrix.toLin' (rankOneGLHom χ g : Matrix (Fin 1) (Fin 1) L)).restrictScalars ℚ_[ℓ]
  map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Matrix.toLin'_mul]
/-- Evaluation formula for `rankOneQellRep`. -/
@[simp, grind =] theorem rankOneQellRep_apply {H : Type*} [Group H] (L : PadicIF(ℓ)) (χ : H →* Lˣ)
    (g : H) (v : Fin 1 → L) (i : Fin 1) : rankOneQellRep ℓ L χ g v i = (χ g : L) * v 0 := by
  change ((rankOneGLHom χ g : Matrix (Fin 1) (Fin 1) L).mulVec v) i = _
  simp [Matrix.mulVec, dotProduct, rankOneGLHom_apply]
/-- Local algebraicity of $\chi : G_L \to L^\times$ on $\mathcal{O}_L^\times$ with weights $m :
\mathrm{Gal}(L / \mathbb{Q}_\ell) \to \mathbb{Z}$ via local Artin reciprocity. -/
abbrev IsLocallyAlgebraicOnUnits (L : PadicIF(ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    [Fintype Gal(L/ℚ_[ℓ])]
    (χ : absFixingSubgroup ℓ L →* Lˣ) (m : Gal(L/ℚ_[ℓ]) → ℤ) : Prop :=
  let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
  let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
  let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  ∃ e_L : AlgebraicClosure L ≃ₐ[L] PadicAlgCl ℓ, ∀ (u : Lˣ), u ∈ unitFiltration L 0 →
    ∀ (τ_L : absoluteGaloisGroup L), (τ_L : absoluteGaloisGroupAbelianization L) = artinMap L u →
    ∀ (g : absFixingSubgroup ℓ L),
      (∀ z : AlgebraicClosure L, e_L (galEquiv τ_L z) = galEquiv g.1 (e_L z)) →
      χ g = ∏ γ : Gal(L/ℚ_[ℓ]), (Units.map (γ : L →+* L).toMonoidHom u) ^ (-m γ)
/-- Explicit $\mathbb{C}_\ell$-Hodge–Tate basis of labeled weight $m_0 \in \mathbb{Z}$. -/
abbrev HasHodgeTateBasisOfWeight (L : PadicIF(ℓ)) (χ : absFixingSubgroup ℓ L →* Lˣ) (m₀ : ℤ) :
    Prop :=
  ∃ P : GL (Fin 1) ℂ_[ℓ], ∀ g : absFixingSubgroup ℓ L,
    GeneralLinearGroup.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])
        (GeneralLinearGroup.map L.val.toRingHom (rankOneGLHom χ g)) *
      GeneralLinearGroup.map (GaloisRepresentation.padicComplexGalEquiv ℓ g.1).toRingHom P =
    P * diagonalGL (fun _ : Fin 1 ↦
      Units.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]).toMonoidHom (χcyc(ℓ, m₀) g.1))
/-- Local algebraic character $\chi_{\mathrm{alg}}(g) := \prod_{\gamma \in
\mathrm{Gal}(L/\mathbb{Q}_\ell)} \gamma(\chi_{\mathrm{LT}}(g))^{m_\gamma}$. -/
@[expose] def localAlgebraicChar (L : PadicIF(ℓ)) [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L]
    [Fintype Gal(L/ℚ_[ℓ])] (S : LocalAlgebraicPeriodSystem ℓ L) (m : Gal(L/ℚ_[ℓ]) → ℤ) :
    absFixingSubgroup ℓ L →* Lˣ where
  toFun g := ∏ γ : Gal(L/ℚ_[ℓ]), (Units.map (γ : L →+* L).toMonoidHom (S.chiLT g)) ^ (m γ)
  map_one' := by simp
  map_mul' _ _ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [map_mul, map_mul, mul_zpow]
private def liftAbsFixingToLocal (L : PadicIF(ℓ)) (e_L : AlgebraicClosure L ≃ₐ[L] PadicAlgCl ℓ)
    (g : absFixingSubgroup ℓ L) : absoluteGaloisGroup L :=
  e_L.trans (({ galEquiv g.1 with
    commutes' := fun y ↦ (mem_fixingSubgroup_iff L (galEquiv g.1)).mp g.2 y.1 y.2 } :
      PadicAlgCl ℓ ≃ₐ[L] PadicAlgCl ℓ).trans e_L.symm)
private lemma mem_inertiaSubgroup_tower (L : PadicIF(ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (e_L : AlgebraicClosure L ≃ₐ[L] PadicAlgCl ℓ) (g : absFixingSubgroup ℓ L)
    (hg : g.1 ∈ inertiaSubgroup ℚ_[ℓ]) :
    let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
    let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
    let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
    liftAbsFixingToLocal ℓ L e_L g ∈ inertiaSubgroup L := by
  dsimp only; let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
  let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  have _ := algebraicExtension_valuativeExtension ℚ_[ℓ] L
  rw [mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self]; intro x f hf hx; apply e_L.injective
  change e_L (e_L.symm (galEquiv g.1 (e_L x))) = e_L x; rw [e_L.apply_symm_apply]
  exact (mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.mp hg) (e_L x) (inertiaDegree ℚ_[ℓ] L * f)
    (mul_ne_zero (inertiaDegree_pos (K := ℚ_[ℓ]) (L := L)).ne' hf)
    (by rw [pow_mul, ← natCard_residueField ℚ_[ℓ] L, ← map_pow, hx])
private lemma continuous_galois_comp_char {X : Type*} [TopologicalSpace X] (L : PadicIF(ℓ))
    (γ : Gal(L/ℚ_[ℓ])) (f : X → L) (hf : Continuous (fun x ↦ (f x : PadicAlgCl ℓ))) :
    Continuous (fun x ↦ ((γ (f x) : L) : PadicAlgCl ℓ)) := by
  obtain ⟨g_aut, hg_aut⟩ := MulAction.exists_smul_eq
    (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) L.val (L.val.comp γ.toAlgHom)
  rw [show (fun x ↦ ((γ (f x) : L) : PadicAlgCl ℓ)) = fun x ↦ g_aut (f x : PadicAlgCl ℓ) from
    funext fun x ↦ (DFunLike.congr_fun hg_aut (f x)).symm]
  exact (AddMonoidHomClass.isometry_of_norm g_aut.toRingHom
    (AlgEquiv.norm_apply g_aut)).continuous.comp hf
private lemma exists_conjugate_unramified_period_units (L : PadicIF(ℓ))
    [FiniteDimensional ℚ_[ℓ] L] (η : absFixingSubgroup ℓ L →* Lˣ)
    (hcont_η : Continuous (fun g : absFixingSubgroup ℓ L ↦ ((η g : L) : PadicAlgCl ℓ)))
    (hunr_η : ∀ g : absFixingSubgroup ℓ L, g.1 ∈ inertiaSubgroup ℚ_[ℓ] → η g = 1)
    (γ₀ : Gal(L/ℚ_[ℓ])) :
    let _ : Field Bdr(ℓ) := IsFractionRing.toField BdrP(ℓ)
    ∃ (c_γ : ℂ_[ℓ]ˣ) (v_γ : (Bdr(ℓ))ˣ),
      (∀ g : absFixingSubgroup ℓ L, GaloisRepresentation.padicComplexGalEquiv ℓ g.1 (c_γ : ℂ_[ℓ]) =
        coeffToPadicComplex ℓ L (γ₀ (((η g)⁻¹ : Lˣ) : L)) * (c_γ : ℂ_[ℓ])) ∧
      (∀ g : absFixingSubgroup ℓ L, GaloisRepresentation.bDeRhamGalEquiv ℓ g.1 (v_γ : Bdr(ℓ)) =
        coeffToBDeRham ℓ L (γ₀ (((η g)⁻¹ : Lˣ) : L)) * (v_γ : Bdr(ℓ))) := by
  intro _
  let toAbs : L.fixingSubgroup →* absFixingSubgroup ℓ L :=
    ⟨⟨fun g ↦ ⟨g.1, g.2⟩, rfl⟩, fun _ _ ↦ rfl⟩
  obtain ⟨c_γ, v_γ, hc_γ, hv_γ⟩ := exists_unramified_char_period_units ℓ L L
    (((Units.map (γ₀ : L →+* L).toMonoidHom).comp η).comp toAbs)
    ((continuous_galois_comp_char ℓ L γ₀ (fun g ↦ (η g : L)) hcont_η).comp
      (continuous_induced_rng.mpr continuous_subtype_val))
    (fun g hg ↦ by change Units.map (γ₀ : L →+* L).toMonoidHom (η ⟨g.1, g.2⟩) = 1
                   rw [hunr_η ⟨g.1, g.2⟩ hg, map_one])
  have hmem : ∀ g : absFixingSubgroup ℓ L, galEquiv g.1 ∈ (L ⊔ L).fixingSubgroup := fun g ↦ by
    have hgL : galEquiv g.1 ∈ L.fixingSubgroup := g.2; simpa only [sup_idem] using hgL
  exact ⟨c_γ, v_γ, fun g ↦ hc_γ ⟨galEquiv g.1, hmem g⟩, fun g ↦ hv_γ ⟨galEquiv g.1, hmem g⟩⟩
private lemma hodgeTate_of_unit (L : PadicIF(ℓ)) (χ : absFixingSubgroup ℓ L →* Lˣ) (m₀ : ℤ)
    (c : ℂ_[ℓ]ˣ) (hc : ∀ g : absFixingSubgroup ℓ L,
      GaloisRepresentation.padicComplexGalEquiv ℓ g.1 (c : ℂ_[ℓ]) =
      coeffToPadicComplex ℓ L (((χ g)⁻¹ : Lˣ) : L) *
        algebraMap ℚ_[ℓ] ℂ_[ℓ] (χcyc(ℓ, m₀) g.1 : ℚ_[ℓ]) * (c : ℂ_[ℓ])) :
    HasHodgeTateBasisOfWeight ℓ L χ m₀ := by
  refine ⟨diagonalGL (fun _ : Fin 1 ↦ c), fun g ↦ Units.ext <| Matrix.ext fun i j ↦ ?_⟩
  fin_cases i; fin_cases j
  simp only [Units.val_mul, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, GeneralLinearGroup.val_map_apply, Matrix.map_apply, coe_diagonalGL,
    rankOneGLHom_apply]
  change coeffToPadicComplex ℓ L (χ g : L) *
    GaloisRepresentation.padicComplexGalEquiv ℓ g.1 (c : ℂ_[ℓ]) =
    (c : ℂ_[ℓ]) * algebraMap ℚ_[ℓ] ℂ_[ℓ] (χcyc(ℓ, m₀) g.1 : ℚ_[ℓ])
  rw [hc g, ← mul_assoc, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul, mul_comm]
/-- **Unramified Norm-One Quotient Theorem for Local Algebraic Characters**: $\eta = \chi \cdot
\chi_{\mathrm{alg}}^{-1}$ is continuous, unramified, and everywhere of norm $1$. -/
theorem localAlgebraic_quotient_unramified_norm_one (L : PadicIF(ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    [IsGalois ℚ_[ℓ] L] [Fintype Gal(L/ℚ_[ℓ])] (S : LocalAlgebraicPeriodSystem ℓ L)
    (m : Gal(L/ℚ_[ℓ]) → ℤ) (χ : absFixingSubgroup ℓ L →* Lˣ)
    (hcont : Continuous (fun g : absFixingSubgroup ℓ L ↦ ((χ g : L) : PadicAlgCl ℓ)))
    (h_alg : IsLocallyAlgebraicOnUnits ℓ L χ m) :
    let η : absFixingSubgroup ℓ L →* Lˣ :=
      { toFun := fun g ↦ χ g * (localAlgebraicChar ℓ L S m g)⁻¹, map_one' := by simp
        map_mul' := fun _ _ ↦ by rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm] }
    Continuous (fun g : absFixingSubgroup ℓ L ↦ ((η g : L) : PadicAlgCl ℓ)) ∧
      (∀ g : absFixingSubgroup ℓ L, g.1 ∈ inertiaSubgroup ℚ_[ℓ] → η g = 1) ∧
      (∀ g : absFixingSubgroup ℓ L, ‖((η g : L) : PadicAlgCl ℓ)‖ = 1) := by
  intro η; let G_L := absFixingSubgroup ℓ L
  have hcont_alg :
      Continuous (fun g : G_L ↦ ((localAlgebraicChar ℓ L S m g : L) : PadicAlgCl ℓ)) := by
    let fac : Gal(L/ℚ_[ℓ]) → G_L → PadicAlgCl ℓ := fun γ g ↦ (((γ (S.chiLT g : L) : L) : _) ^ m γ)
    rw [show (fun g : G_L ↦ ((localAlgebraicChar ℓ L S m g : L) : PadicAlgCl ℓ)) =
        fun g ↦ ∏ γ : Gal(L/ℚ_[ℓ]), fac γ g from funext fun g ↦ by
      change L.val (Units.coeHom L (∏ γ : Gal(L/ℚ_[ℓ]), _)) = _; rw [map_prod, map_prod]
      exact Finset.prod_congr rfl fun _ _ ↦ by
        rw [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, map_zpow₀]; rfl]
    have hfac : ∀ γ, Continuous (fac γ) := fun γ ↦
      (continuous_galois_comp_char ℓ L γ (fun g ↦ (S.chiLT g : L)) S.continuous_chiLT).zpow₀ (m γ)
        fun g ↦ Or.inl <| (map_ne_zero_iff L.val L.val.injective).mpr
          ((map_ne_zero_iff (γ : L →+* L) γ.injective).mpr (S.chiLT g).ne_zero)
    classical
    refine Finset.induction_on (Finset.univ : Finset _) (by simpa using continuous_const)
      fun a s ha ih ↦ ?_
    rw [show (fun g : G_L ↦ ∏ γ ∈ insert a s, fac γ g) = fun g ↦ fac a g * ∏ γ ∈ s, fac γ g
      from funext fun _ ↦ Finset.prod_insert ha]; exact (hfac a).mul ih
  have hcont_η : Continuous (fun g : G_L ↦ ((η g : L) : PadicAlgCl ℓ)) := by
    rw [show (fun g : G_L ↦ ((η g : L) : PadicAlgCl ℓ)) = fun g ↦
        ((χ g : L) : PadicAlgCl ℓ) * (((localAlgebraicChar ℓ L S m g : L) : PadicAlgCl ℓ))⁻¹ from
      funext fun _ ↦ by simp [η]]
    exact hcont.mul (hcont_alg.inv₀ fun g ↦
      (map_ne_zero_iff L.val L.val.injective).mpr (localAlgebraicChar ℓ L S m g).ne_zero)
  have hunr : ∀ g : G_L, g.1 ∈ inertiaSubgroup ℚ_[ℓ] → η g = 1 := by
    let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
    let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
    have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
    obtain ⟨e_L, he_L⟩ := h_alg; intro g hg; let τ_L := liftAbsFixingToLocal ℓ L e_L g
    obtain ⟨u, hu0, hu_art⟩ : (τ_L : absoluteGaloisGroupAbelianization L) ∈
        (unitFiltration L 0).map (artinMap L) := by
      rw [map_artinMap_unitFiltration_zero]
      exact ⟨τ_L, mem_inertiaSubgroup_tower ℓ L e_L g hg, rfl⟩
    have halg_eq : localAlgebraicChar ℓ L S m g = χ g := by
      dsimp only [localAlgebraicChar, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [he_L u hu0 τ_L hu_art.symm g (fun z ↦ e_L.apply_symm_apply _),
        S.chiLT_artinMap e_L u hu0 τ_L hu_art.symm g (fun z ↦ e_L.apply_symm_apply _)]
      exact Finset.prod_congr rfl fun _ _ ↦ by rw [map_inv, _root_.inv_zpow']
    change χ g * (localAlgebraicChar ℓ L S m g)⁻¹ = 1; rw [halg_eq, mul_inv_cancel]
  refine ⟨hcont_η, hunr, fun g ↦ ?_⟩
  have _ : CompactSpace G_L := isCompact_iff_compactSpace.mp (IsCompact.of_isClosed_subset
    isCompact_univ (InfiniteGalois.fixingSubgroup_isClosed L) (Set.subset_univ _))
  have hle : ∀ h : G_L, ‖((η h : L) : PadicAlgCl ℓ)‖ ≤ 1 := fun h ↦ by
    by_contra! hgt
    obtain ⟨B, hB⟩ := (isCompact_range (continuous_norm.comp hcont_η)).bddAbove
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max B 1) hgt
    have hpow : ‖((η (h ^ k) : L) : PadicAlgCl ℓ)‖ = ‖((η h : L) : PadicAlgCl ℓ)‖ ^ k := by
      simp [map_pow]
    linarith [hB (⟨h ^ k, rfl⟩ : ‖((η (h ^ k) : L) : PadicAlgCl ℓ)‖ ∈ Set.range _), le_max_left B 1]
  have hpos : 0 < ‖((η g : L) : PadicAlgCl ℓ)‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff L.val L.val.injective).mpr (η g).ne_zero)
  have hmul : ‖((η g : L) : PadicAlgCl ℓ)‖ * ‖((η g⁻¹ : L) : PadicAlgCl ℓ)‖ = 1 := by
    rw [← norm_mul, ← IntermediateField.coe_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel]; simp
  nlinarith [hle g, hle g⁻¹]
/-- **Rank-One Period Admissibility from Conjugate Period Units** (general period field $B$). -/
theorem isPeriodAdmissible_rankOne_of_conjugate_periodUnits
    {G B : Type*} [Group G] [Field B] [Algebra ℚ_[ℓ] B] [MulSemiringAction G B]
    [SMulCommClass G ℚ_[ℓ] B] (L : PadicIF(ℓ)) [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L]
    (j : L →ₐ[ℚ_[ℓ]] B) (hj_fix : ∀ (g : G) (x : L), g • j x = j x)
    (χ : G →* Lˣ) (w : Gal(L/ℚ_[ℓ]) → Bˣ)
    (hw : ∀ (γ₀ : Gal(L/ℚ_[ℓ])) (g : G),
      g • (w γ₀ : B) = j (γ₀ (((χ g)⁻¹ : Lˣ) : L)) * (w γ₀ : B)) :
    IsPeriodAdmissible B (rankOneQellRep ℓ L χ) := by
  classical
  let _ : Fintype Gal(L/ℚ_[ℓ]) := AlgEquiv.fintype ℚ_[ℓ] L
  let ρ := rankOneQellRep ℓ L χ; let Φ := galoisTensorSplitEquiv ℚ_[ℓ] L B j
  rw [isPeriodAdmissible_iff_bijective_comparisonMap B ρ]
  refine ⟨injective_fontaineComparisonMap B ρ, ?_⟩
  let swapEquiv : (L ⊗[ℚ_[ℓ]] B) ≃ₗ[ℚ_[ℓ]] (B ⊗[ℚ_[ℓ]] (Fin 1 → L)) :=
    (TensorProduct.comm ℚ_[ℓ] L B).trans (TensorProduct.congr (LinearEquiv.refl ℚ_[ℓ] B)
      (LinearEquiv.funUnique (Fin 1) ℚ_[ℓ] L).symm)
  let actB : G → (B ≃ₐ[ℚ_[ℓ]] B) := fun g ↦
    { MulSemiringAction.toRingAut G B g with
      commutes' := fun c ↦ by
        change g • algebraMap ℚ_[ℓ] B c = algebraMap ℚ_[ℓ] B c
        rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one] }
  have hact_split : ∀ g z γ,
      Φ (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[ℚ_[ℓ]] L) (actB g) z) γ = g • Φ z γ :=
    fun g z γ ↦ by
      have h := (galoisTensorSplitEquiv_galAct ℚ_[ℓ] L B j (actB g) 1 (hj_fix g)).1 z γ
      rwa [inv_one, one_mul] at h
  have hswap_smul : ∀ (b₀ : B) z, swapEquiv (((1 : L) ⊗ₜ[ℚ_[ℓ]] b₀) * z) = b₀ • swapEquiv z :=
    fun b₀ z ↦ TensorProduct.inductionOn z (fun x b ↦ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact (TensorProduct.smul_tmul' b₀ b (fun _ : Fin 1 ↦ x)).symm)
      (fun _ _ ih₁ ih₂ ↦ by rw [mul_add, map_add, map_add, smul_add, ih₁, ih₂])
  have hswap_diag : ∀ g z, periodDiagLin B ρ g (swapEquiv z) =
      swapEquiv (((χ g : L) ⊗ₜ[ℚ_[ℓ]] (1 : B)) *
        Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[ℚ_[ℓ]] L) (actB g) z) := fun g z ↦
    TensorProduct.inductionOn z (fun x b ↦ by
      change periodDiagLin B ρ g (b ⊗ₜ[ℚ_[ℓ]] fun _ ↦ x) =
        swapEquiv (((χ g : L) ⊗ₜ[ℚ_[ℓ]] (1 : B)) * (x ⊗ₜ[ℚ_[ℓ]] (g • b)))
      rw [PadicHodge.periodDiagLin_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      change (g • b) ⊗ₜ[ℚ_[ℓ]] (ρ g (fun _ ↦ x)) = (g • b) ⊗ₜ[ℚ_[ℓ]] fun _ ↦ (χ g : L) * x
      congr 1; funext i; exact rankOneQellRep_apply ℓ L χ g (fun _ ↦ x) i)
      (fun _ _ ih₁ ih₂ ↦ by rw [map_add, map_add, map_add, mul_add, map_add, ih₁, ih₂])
  let z₀ : Gal(L/ℚ_[ℓ]) → L ⊗[ℚ_[ℓ]] B := fun γ₀ ↦ Φ.symm (Pi.single γ₀ (w γ₀ : B))
  let d : Gal(L/ℚ_[ℓ]) → fontaineDieudonne B ρ := fun γ₀ ↦ ⟨swapEquiv (z₀ γ₀), fun g ↦ by
    rw [hswap_diag]; congr 1; apply Φ.injective; ext γ
    rw [map_mul, Pi.mul_apply, hact_split]; dsimp only [z₀]
    rw [AlgEquiv.apply_symm_apply, show Φ ((χ g : L) ⊗ₜ[ℚ_[ℓ]] 1) γ = j (γ (χ g : L)) from
      mul_one _, Pi.single_apply]
    split_ifs with hγ
    · subst hγ
      rw [hw γ g, ← mul_assoc, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, one_mul]
    · rw [smul_zero, mul_zero]⟩
  intro t; let y := swapEquiv.symm t; let coeff := fun γ₀ ↦ Φ y γ₀ * (((w γ₀)⁻¹ : Bˣ) : B)
  refine ⟨∑ γ₀ : Gal(L/ℚ_[ℓ]), coeff γ₀ ⊗ₜ[PadicHodge.periodFixedField G ℚ_[ℓ] B] d γ₀, ?_⟩
  have hy : y = ∑ γ₀ : Gal(L/ℚ_[ℓ]), ((1 : L) ⊗ₜ[ℚ_[ℓ]] coeff γ₀) * z₀ γ₀ := Φ.injective <| by
    ext γ; rw [map_sum, Finset.sum_apply, Finset.sum_eq_single γ
      (fun γ₀ _ hγ₀ ↦ by rw [map_mul, Pi.mul_apply]; dsimp only [z₀]
                         rw [AlgEquiv.apply_symm_apply, Pi.single_eq_of_ne hγ₀.symm, mul_zero])
      (fun hm ↦ absurd (Finset.mem_univ γ) hm), map_mul, Pi.mul_apply]
    dsimp only [z₀, coeff]; rw [AlgEquiv.apply_symm_apply, Pi.single_eq_same]
    change Φ y γ = (j (γ 1) * (Φ y γ * (((w γ)⁻¹ : Bˣ) : B))) * (w γ : B)
    rw [map_one, map_one, one_mul, mul_assoc, Units.inv_mul, mul_one]
  rw [map_sum, Finset.sum_congr rfl fun γ₀ _ ↦ by
      rw [PadicHodge.fontaineComparisonMap_tmul, ← hswap_smul]]
  exact (map_sum swapEquiv.toLinearMap _ _).symm.trans (by
    change swapEquiv _ = t; rw [← hy]; exact swapEquiv.apply_symm_apply t)
/-- **Potential $B_{\mathrm{dR}}$-Admissibility Descent Between Subfields**: for $K \le M$ with
$M / \mathbb{Q}_\ell$ finite Galois, $\rho$ on $G_K$ is $B_{\mathrm{dR}}$-admissible iff
$\rho|_{G_M}$ is. -/
theorem isPeriodAdmissible_descent_to_subfield (K M : PadicIF(ℓ)) [FiniteDimensional ℚ_[ℓ] M]
    [IsGalois ℚ_[ℓ] M] (hKM : K ≤ M) {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]
    [FiniteDimensional ℚ_[ℓ] V] (ρ : Representation ℚ_[ℓ] (absFixingSubgroup ℓ K) V) :
    let _ : Field Bdr(ℓ) := IsFractionRing.toField BdrP(ℓ)
    IsPeriodAdmissible Bdr(ℓ) ρ ↔ IsPeriodAdmissible Bdr(ℓ)
      (ρ.comp (Subgroup.inclusion (absFixingSubgroup_antitone ℓ hKM))) := by
  intro _; let B := Bdr(ℓ); let GK := absFixingSubgroup ℓ K; let GM := absFixingSubgroup ℓ M
  have _ : GM.Normal := ⟨fun _ hn g ↦ M.fixingSubgroup_normal.conj_mem _ hn g⟩
  let N := GM.subgroupOf GK
  have _ : N.Normal := ⟨fun n hn g ↦ M.fixingSubgroup_normal.conj_mem n.1 hn g.1⟩
  have _ : Finite (GK ⧸ N) := by
    have _ : Finite (absoluteGaloisGroup ℚ_[ℓ] ⧸ GM) :=
      Subgroup.quotient_finite_of_isOpen GM M.fixingSubgroup_isOpen
    exact Finite.of_injective (QuotientGroup.lift N ((QuotientGroup.mk' GM).comp GK.subtype)
        fun n hn ↦ MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff n.1).mpr hn))
      fun q₁ q₂ hq ↦ by
        obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective q₂
        exact QuotientGroup.eq.mpr (QuotientGroup.eq (s := GM).mp hq)
  have _ : FaithfulSMul (GK ⧸ N) (PadicHodge.periodFixedField N ℚ_[ℓ] B) := ⟨fun {q₁ q₂} hq ↦ by
    obtain ⟨h₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨h₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    refine QuotientGroup.eq.mpr ((mem_fixingSubgroup_iff M _).mpr fun m hm ↦ ?_)
    have hact := congrArg Subtype.val (hq ⟨padicAlgClToBDeRham ℓ m,
      (PadicHodge.mem_periodFixedField_iff N ℚ_[ℓ] B).mpr fun n ↦ by
        change GaloisRepresentation.bDeRhamGalEquiv ℓ n.1.1 (padicAlgClToBDeRham ℓ m) =
          padicAlgClToBDeRham ℓ m
        rw [bDeRhamGalEquiv_padicAlgClToBDeRham]
        exact congrArg _ ((mem_fixingSubgroup_iff M (galEquiv n.1.1)).mp n.2 m hm)⟩)
    change GaloisRepresentation.bDeRhamGalEquiv ℓ h₁.1 (padicAlgClToBDeRham ℓ m) =
      GaloisRepresentation.bDeRhamGalEquiv ℓ h₂.1 (padicAlgClToBDeRham ℓ m) at hact
    rw [bDeRhamGalEquiv_padicAlgClToBDeRham, bDeRhamGalEquiv_padicAlgClToBDeRham] at hact
    have hact' : galEquiv h₁.1 m = galEquiv h₂.1 m := injective_padicAlgClToBDeRham ℓ hact
    change (galEquiv h₁.1⁻¹ * galEquiv h₂.1) m = m
    rw [AlgEquiv.mul_apply, ← hact', ← AlgEquiv.mul_apply,
      show galEquiv h₁.1⁻¹ = (galEquiv h₁.1)⁻¹ from rfl, inv_mul_cancel]; rfl⟩
  let ρM := ρ.comp (Subgroup.inclusion (absFixingSubgroup_antitone ℓ hKM))
  rw [isPeriodAdmissible_iff_of_normal_faithful_quotient N ρ,
    isPeriodAdmissible_iff_bijective_comparisonMap B (ρ.comp N.subtype),
    isPeriodAdmissible_iff_bijective_comparisonMap B ρM]
  have hinv_iff : ∀ z : B ⊗[ℚ_[ℓ]] V, (∀ n : N, periodDiagLin B (ρ.comp N.subtype) n z = z) ↔
      (∀ m : GM, periodDiagLin B ρM m z = z) :=
    fun _ ↦ ⟨fun h m ↦ h ⟨⟨m.1, absFixingSubgroup_antitone ℓ hKM m.2⟩, m.2⟩,
      fun h n ↦ h ⟨n.1.1, n.2⟩⟩
  refine ⟨fun ⟨_, hs⟩ ↦ ⟨injective_fontaineComparisonMap B _, fun z ↦ by
      obtain ⟨t, rfl⟩ := hs z; rw [← LinearMap.mem_range]
      exact TensorProduct.inductionOn t (fun b d ↦ ⟨b ⊗ₜ ⟨d.1, (hinv_iff d.1).mp d.2⟩, rfl⟩)
        (fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)⟩,
    fun ⟨_, hs⟩ ↦ ⟨injective_fontaineComparisonMap B _, fun z ↦ by
      obtain ⟨t, rfl⟩ := hs z; rw [← LinearMap.mem_range]
      exact TensorProduct.inductionOn t (fun b d ↦ ⟨b ⊗ₜ ⟨d.1, (hinv_iff d.1).mpr d.2⟩, rfl⟩)
        (fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)⟩⟩
/-- **Serre–Fontaine Local Algebraic Character Admissibility & Hodge–Tate Basis Theorem**: any
continuous locally algebraic $\chi_K : G_K \to L^\times$ of weights $m$ paired with a
`LocalAlgebraicPeriodSystem` is `BDeRham`-admissible with Hodge–Tate weight $m_1$. -/
theorem serreFontaine_localAlgebraic_admissible_and_hodgeTate (K L : PadicIF(ℓ))
    [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L] [Fintype Gal(L/ℚ_[ℓ])] (hKL : K ≤ L)
    (S : LocalAlgebraicPeriodSystem ℓ L) (m : Gal(L/ℚ_[ℓ]) → ℤ)
    (χ_K : absFixingSubgroup ℓ K →* Lˣ)
    (hcont : Continuous (fun g : absFixingSubgroup ℓ K ↦ ((χ_K g : L) : PadicAlgCl ℓ)))
    (h_alg : IsLocallyAlgebraicOnUnits ℓ L
      (χ_K.comp (Subgroup.inclusion (absFixingSubgroup_antitone ℓ hKL))) m) :
    let _ : Field Bdr(ℓ) := IsFractionRing.toField BdrP(ℓ)
    IsPeriodAdmissible Bdr(ℓ) (rankOneQellRep ℓ L χ_K) ∧ HasHodgeTateBasisOfWeight ℓ L
      (χ_K.comp (Subgroup.inclusion (absFixingSubgroup_antitone ℓ hKL))) (m 1) := by
  classical
  intro _; let B := Bdr(ℓ)
  let χ := χ_K.comp (Subgroup.inclusion (absFixingSubgroup_antitone ℓ hKL))
  obtain ⟨hcont_η, hunr_η, -⟩ := localAlgebraic_quotient_unramified_norm_one ℓ L S m χ
    (hcont.comp (continuous_inclusion (absFixingSubgroup_antitone ℓ hKL))) h_alg
  let χ_alg := localAlgebraicChar ℓ L S m
  let η : absFixingSubgroup ℓ L →* Lˣ := ⟨⟨fun g ↦ χ g * (χ_alg g)⁻¹, by simp⟩,
    fun _ _ ↦ by dsimp; rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm]⟩
  choose cOf vOf hcOf hvOf using exists_conjugate_unramified_period_units ℓ L η hcont_η hunr_η
  have hcancel : ∀ g : absFixingSubgroup ℓ L, (η g)⁻¹ * (χ_alg g)⁻¹ = (χ g)⁻¹ := fun g ↦ by
    change (χ g * (χ_alg g)⁻¹)⁻¹ * (χ_alg g)⁻¹ = (χ g)⁻¹
    rw [mul_inv, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
  let w : Gal(L/ℚ_[ℓ]) → Bˣ := fun γ₀ ↦
    vOf γ₀ * ∏ γ : Gal(L/ℚ_[ℓ]), (S.periodUnit (γ₀ * γ)) ^ (-m γ)
  have hw : ∀ (γ₀ : Gal(L/ℚ_[ℓ])) (g : absFixingSubgroup ℓ L),
      g • (w γ₀ : B) = coeffToBDeRham ℓ L (γ₀ (((χ g)⁻¹ : Lˣ) : L)) * (w γ₀ : B) := fun γ₀ g ↦ by
    let act := Units.map (GaloisRepresentation.bDeRhamGalEquiv ℓ g.1).toRingHom.toMonoidHom
    let ι_γ := Units.map ((coeffToBDeRham ℓ L).toRingHom.comp (γ₀ : L →+* L)).toMonoidHom
    have hterm : ∀ γ : Gal(L/ℚ_[ℓ]), act ((S.periodUnit (γ₀ * γ)) ^ (-m γ)) =
        ι_γ ((Units.map (γ : L →+* L).toMonoidHom (S.chiLT g)) ^ (-m γ)) *
          (S.periodUnit (γ₀ * γ)) ^ (-m γ) := fun γ ↦ Units.ext <| by
      change GaloisRepresentation.bDeRhamGalEquiv ℓ g.1
        ((S.periodUnit (γ₀ * γ) ^ (-m γ) : Bˣ) : B) = _
      rw [S.galois_periodUnit_zpow (γ₀ * γ) (-m γ) g]; congr 1
      simp only [ι_γ, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        RingHom.comp_apply, Units.val_zpow_eq_zpow_val, map_zpow₀]; rfl
    have hinv_alg : (∏ γ : Gal(L/ℚ_[ℓ]),
          (Units.map (γ : L →+* L).toMonoidHom (S.chiLT g)) ^ (-m γ)) = (χ_alg g)⁻¹ := by
      dsimp only [χ_alg, localAlgebraicChar, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ _root_.zpow_neg _ _
    exact congrArg Units.val (show act (w γ₀) = ι_γ ((χ g)⁻¹) * w γ₀ by
      dsimp only [w]; rw [map_mul, map_prod, (Units.ext (hvOf γ₀ g) : act (vOf γ₀) =
          ι_γ ((η g)⁻¹) * vOf γ₀), Finset.prod_congr rfl fun γ _ ↦ hterm γ,
        Finset.prod_mul_distrib, ← map_prod, mul_mul_mul_comm, ← map_mul, hinv_alg, hcancel g])
  obtain ⟨_, _, c₁, -, -, -, -, hc₁⟩ := S.exists_ratio_cyclotomic_unit
  let E1 := (Finset.univ.erase (1 : Gal(L/ℚ_[ℓ]))).attach
  let c_χ : ℂ_[ℓ]ˣ := cOf 1 * c₁ ^ (-m 1) *
    ∏ γ ∈ E1, (S.thetaUnit γ.1 (Finset.ne_of_mem_erase γ.2)) ^ (-m γ.1)
  refine ⟨(isPeriodAdmissible_descent_to_subfield ℓ K L hKL (rankOneQellRep ℓ L χ_K)).mpr
      (isPeriodAdmissible_rankOne_of_conjugate_periodUnits ℓ L (coeffToBDeRham ℓ L)
        (bDeRhamGalEquiv_coeff_fix ℓ L) χ w hw),
    hodgeTate_of_unit ℓ L χ (m 1) c_χ fun g ↦ ?_⟩
  let actC := Units.map (GaloisRepresentation.padicComplexGalEquiv ℓ g.1).toRingHom.toMonoidHom
  let ιC := Units.map (coeffToPadicComplex ℓ L).toRingHom.toMonoidHom
  let cycC := Units.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]).toMonoidHom (χcyc(ℓ, m 1) g.1)
  let fγ : Gal(L/ℚ_[ℓ]) → Lˣ := fun γ ↦ (Units.map (γ : L →+* L).toMonoidHom (S.chiLT g)) ^ (-m γ)
  have hact_c1 : actC (c₁ ^ (-m 1)) = ιC (S.chiLT g ^ (-m 1)) * cycC * c₁ ^ (-m 1) := by
    rw [map_zpow, (Units.ext (hc₁ g) : actC c₁ = ιC (S.chiLT g) *
        Units.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]).toMonoidHom ((χcyc(ℓ, 1) g.1)⁻¹) * c₁),
      mul_zpow, mul_zpow, ← map_zpow, ← map_zpow]; congr 2; dsimp only [cycC]
    rw [← map_zpow, _root_.inv_zpow', neg_neg]; congr 1
    rw [cyclotomicCharacterPow_apply, cyclotomicCharacterPow_apply, zpow_one,
      ← map_zpow (Units.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]).toMonoidHom)]
  have hact_ne : ∀ γ ∈ E1, actC ((S.thetaUnit γ.1 (Finset.ne_of_mem_erase γ.2)) ^ (-m γ.1)) =
      ιC (fγ γ.1) * (S.thetaUnit γ.1 (Finset.ne_of_mem_erase γ.2)) ^ (-m γ.1) := fun γ _ ↦ by
    rw [map_zpow, (Units.ext (S.galois_thetaUnit γ.1 (Finset.ne_of_mem_erase γ.2) g) :
        actC _ = ιC (Units.map (γ.1 : L →+* L).toMonoidHom (S.chiLT g)) * _), mul_zpow, ← map_zpow]
  have hprod_all : S.chiLT g ^ (-m 1) * ∏ γ ∈ E1, fγ γ.1 = (χ_alg g)⁻¹ := by
    rw [Finset.prod_attach _ fγ, show S.chiLT g ^ (-m 1) = fγ 1 from rfl,
      Finset.mul_prod_erase Finset.univ fγ (Finset.mem_univ (1 : Gal(L/ℚ_[ℓ])))]
    dsimp only [χ_alg, localAlgebraicChar, MonoidHom.coe_mk, OneHom.coe_mk, fγ]
    rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ _root_.zpow_neg _ _
  have hc1_eq : actC (cOf 1) = ιC ((η g)⁻¹) * cOf 1 := Units.ext <| by
    change GaloisRepresentation.padicComplexGalEquiv ℓ g.1 _ = coeffToPadicComplex ℓ L _ * _
    simpa only [AlgEquiv.one_apply] using hcOf 1 g
  exact congrArg Units.val (show actC c_χ = ιC ((χ g)⁻¹) * cycC * c_χ by
    dsimp only [c_χ]; rw [map_mul, map_mul, map_prod, hc1_eq, hact_c1,
      Finset.prod_congr rfl hact_ne, Finset.prod_mul_distrib, ← map_prod, ← hcancel g,
      ← hprod_all, map_mul, map_mul]; ac_rfl)
end SerreFontaineAdmissibility
/-! ### 4. Parallel-Weight Unconditional Theorem and Conjugate-Self-Dual Sharpness -/
section ParallelWeightAndSharpness
/-- For finite Galois $L / \mathbb{Q}_\ell$, $\prod_\gamma \gamma(u)^{-k} = N(u)^{-k}$. -/
theorem prod_galois_zpow_eq_normUnits (ℓ : ℕ) [Fact ℓ.Prime] (L : PadicIF(ℓ))
    [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L] [Fintype Gal(L/ℚ_[ℓ])] (u : Lˣ) (k : ℤ) :
    (∏ γ : Gal(L/ℚ_[ℓ]), (Units.map (γ : L →+* L).toMonoidHom u) ^ (-k)) =
      Units.map (algebraMap ℚ_[ℓ] L).toMonoidHom ((Algebra.normUnits ℚ_[ℓ] u) ^ (-k)) := by
  apply Units.ext; apply L.val.injective
  have _ : Algebra.IsIntegral ℚ_[ℓ] L := Algebra.IsIntegral.of_finite ℚ_[ℓ] L
  have _ : Algebra.IsSeparable ℚ_[ℓ] L := Algebra.IsSeparable.of_integral ℚ_[ℓ] L
  change L.val (Units.coeHom L (∏ γ : Gal(L/ℚ_[ℓ]), _)) =
    algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (((Algebra.normUnits ℚ_[ℓ] u) ^ (-k) : ℚ_[ℓ]ˣ) : ℚ_[ℓ])
  rw [map_prod, map_prod, Units.val_zpow_eq_zpow_val, Algebra.coe_normUnits, map_zpow₀,
    Algebra.norm_eq_prod_embeddings ℚ_[ℓ] (PadicAlgCl ℓ) (u : L), ← Finset.prod_zpow]
  refine Finset.prod_bij (fun (γ : Gal(L/ℚ_[ℓ])) _ ↦ L.val.comp γ.toAlgHom)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ AlgEquiv.ext fun x ↦ L.val.injective (DFunLike.congr_fun h x)) (fun φ _ ↦ ?_)
    (fun _ _ ↦ by rw [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, map_zpow₀]; rfl)
  obtain ⟨g_aut, hg_aut⟩ := MulAction.exists_smul_eq (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) L.val φ
  refine ⟨g_aut.restrictNormal L, Finset.mem_univ _, AlgHom.ext fun x ↦ ?_⟩
  change algebraMap L (PadicAlgCl ℓ) (g_aut.restrictNormal L x) = φ x
  rw [g_aut.restrictNormal_commutes L x]; exact DFunLike.congr_fun hg_aut x
private def toFixLHom (ℓ : ℕ) [Fact ℓ.Prime] (L : PadicIF(ℓ))
    (e_L : AlgebraicClosure L ≃ₐ[L] PadicAlgCl ℓ) :
    absoluteGaloisGroup L →* absFixingSubgroup ℓ L where
  toFun τ := let τ' : PadicAlgCl ℓ ≃ₐ[L] PadicAlgCl ℓ := e_L.symm.trans ((galEquiv τ).trans e_L)
    ⟨τ'.restrictScalars ℚ_[ℓ], (mem_fixingSubgroup_iff L _).mpr fun y hy ↦ τ'.commutes ⟨y, hy⟩⟩
  map_one' := Subtype.ext (AlgEquiv.ext fun x ↦ by
    change e_L ((1 : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) (e_L.symm x)) = x; simp)
  map_mul' τ₁ τ₂ := Subtype.ext (AlgEquiv.ext fun x ↦ by
    change e_L ((galEquiv τ₁) ((galEquiv τ₂) (e_L.symm x))) =
      e_L ((galEquiv τ₁) (e_L.symm (e_L ((galEquiv τ₂) (e_L.symm x)))))
    rw [e_L.symm_apply_apply])
private lemma continuous_comp_toFixL (ℓ : ℕ) [Fact ℓ.Prime] (L : PadicIF(ℓ))
    (e_L : AlgebraicClosure L ≃ₐ[L] PadicAlgCl ℓ) (χ_L : absFixingSubgroup ℓ L →* Lˣ)
    (hcont_L : Continuous (fun g : absFixingSubgroup ℓ L ↦ ((χ_L g : L) : PadicAlgCl ℓ))) :
    @Continuous _ Lˣ _
      (@Units.instTopologicalSpaceUnits L (algebraicExtensionNormedFieldTopology ℚ_[ℓ] L) _)
      (χ_L.comp (toFixLHom ℓ L e_L)) := by
  have hcont_toFix : Continuous (toFixLHom ℓ L e_L) := continuous_induced_rng.mpr <|
    continuous_of_continuousAt_one ((absFixingSubgroup ℓ L).subtype.comp (toFixLHom ℓ L e_L))
      fun V hV ↦ by
    rw [map_one] at hV
    have _ : Algebra.IsSeparable ℚ_[ℓ] (PadicAlgCl ℓ) := Algebra.IsSeparable.of_integral _ _
    have _ : IsGalois ℚ_[ℓ] (PadicAlgCl ℓ) := ⟨⟩
    obtain ⟨F, hFV⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois V).mp hV
    let bF := Module.finBasis ℚ_[ℓ] F.1
    let M₀ := IntermediateField.adjoin L (Set.range fun j ↦ e_L.symm (bF j : PadicAlgCl ℓ))
    have _ : FiniteDimensional L M₀ :=
      IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
    refine Filter.mem_map.mpr (Filter.mem_of_superset
      (M₀.fixingSubgroup_isOpen.mem_nhds M₀.fixingSubgroup.one_mem)
      fun τ hτ ↦ hFV ((mem_fixingSubgroup_iff F.1 _).mpr fun y hy ↦ ?_))
    have hy_sum := congrArg Subtype.val (bF.sum_repr ⟨y, hy⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at hy_sum
    change e_L ((galEquiv τ) (e_L.symm y)) = y; rw [← hy_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, map_mul, map_mul, map_mul,
      show e_L ((galEquiv τ) (e_L.symm (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (bF.repr ⟨y, hy⟩ j)))) =
          algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (bF.repr ⟨y, hy⟩ j) by
        rw [IsScalarTower.algebraMap_apply ℚ_[ℓ] L (PadicAlgCl ℓ), ← e_L.commutes,
          e_L.symm_apply_apply, (galEquiv τ).commutes, e_L.commutes],
      (mem_fixingSubgroup_iff M₀ (galEquiv τ)).mp hτ _
        (IntermediateField.subset_adjoin L _ ⟨j, rfl⟩), e_L.apply_symm_apply]
  rw [algebraicExtensionTopology_eq_subtype ℓ L, Units.continuous_iff]
  exact ⟨(hcont_L.comp hcont_toFix).subtype_mk _, Continuous.subtype_mk (by
    rw [show (fun x ↦ ((((χ_L.comp (toFixLHom ℓ L e_L)) x).2 : L) : PadicAlgCl ℓ)) =
        fun x ↦ (((χ_L (toFixLHom ℓ L e_L x) : L) : PadicAlgCl ℓ))⁻¹ from funext fun _ ↦ by
      change (((χ_L _)⁻¹ : Lˣ) : L).1 = _; simp]
    exact (hcont_L.comp hcont_toFix).inv₀ fun _ ↦
      (map_ne_zero_iff L.val L.val.injective).mpr (χ_L _).ne_zero) _⟩
/-- **Unconditional Parallel-Weight Local Character Admissibility Theorem**: any continuous
parallel-weight-$k$ character $\chi_K : G_K \to L^\times$ is `BDeRham`-admissible with
Hodge–Tate weight $k$ (zero external Lubin–Tate period system). -/
theorem parallelWeight_localChar_admissible_and_hodgeTate (ℓ : ℕ) [Fact ℓ.Prime]
    (K L : PadicIF(ℓ)) [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L] [Fintype Gal(L/ℚ_[ℓ])]
    (hKL : K ≤ L) (k : ℤ) (χ_K : absFixingSubgroup ℓ K →* Lˣ)
    (hcont : Continuous (fun g : absFixingSubgroup ℓ K ↦ ((χ_K g : L) : PadicAlgCl ℓ)))
    (h_par : IsLocallyAlgebraicOnUnits ℓ L
      (χ_K.comp (Subgroup.inclusion (absFixingSubgroup_antitone ℓ hKL))) (fun _ ↦ k)) :
    let _ : Field Bdr(ℓ) := IsFractionRing.toField BdrP(ℓ)
    IsPeriodAdmissible Bdr(ℓ) (rankOneQellRep ℓ L χ_K) ∧ HasHodgeTateBasisOfWeight ℓ L
      (χ_K.comp (Subgroup.inclusion (absFixingSubgroup_antitone ℓ hKL))) k := by
  classical
  intro _; let B := Bdr(ℓ)
  let χ_L := χ_K.comp (Subgroup.inclusion (absFixingSubgroup_antitone ℓ hKL))
  let cyc_L : absFixingSubgroup ℓ L →* Lˣ := (Units.map (algebraMap ℚ_[ℓ] L).toMonoidHom).comp
    (χcyc(ℓ, -k).comp (absFixingSubgroup ℓ L).subtype)
  let η : absFixingSubgroup ℓ L →* Lˣ := ⟨⟨fun g ↦ χ_L g * cyc_L g, by simp⟩,
    fun _ _ ↦ by dsimp; rw [map_mul, map_mul, mul_mul_mul_comm]⟩
  have hcont_L := hcont.comp (continuous_inclusion (absFixingSubgroup_antitone ℓ hKL))
  have hcont_η : Continuous (fun g : absFixingSubgroup ℓ L ↦ ((η g : L) : PadicAlgCl ℓ)) :=
    hcont_L.mul ((continuous_cyclotomicCharacterPow_padicAlgCl ℓ (-k)).comp continuous_subtype_val)
  have hunr_η : ∀ g : absFixingSubgroup ℓ L, g.1 ∈ inertiaSubgroup ℚ_[ℓ] → η g = 1 := by
    let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
    let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
    have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
    have _ := algebraicExtension_valuativeExtension ℚ_[ℓ] L
    obtain ⟨e_L, he_L⟩ := h_par; let χ_GL := χ_L.comp (toFixLHom ℓ L e_L)
    have hcont_χGL : Continuous χ_GL := continuous_comp_toFixL ℓ L e_L χ_L hcont_L
    let χ_ab := (TopologicalAbelianization.lift ⟨χ_GL, hcont_χGL⟩).toMonoidHom
    have h_twist := unramified_twist_of_artinMap_norm_pow ℓ L χ_ab k fun u hu0 ↦ by
      obtain ⟨τ_L, hτ_L⟩ := QuotientGroup.mk_surjective (artinMap L u)
      rw [← hτ_L, show χ_ab (τ_L : absoluteGaloisGroupAbelianization L) =
        χ_L (toFixLHom ℓ L e_L τ_L) from TopologicalAbelianization.lift_mk ⟨χ_GL, hcont_χGL⟩ τ_L]
      change ((χ_L (toFixLHom ℓ L e_L τ_L) : Lˣ) : L) = _
      rw [he_L u hu0 τ_L hτ_L (toFixLHom ℓ L e_L τ_L) (fun z ↦ by
          change e_L ((galEquiv τ_L) z) = e_L ((galEquiv τ_L) (e_L.symm (e_L z)))
          rw [e_L.symm_apply_apply]), prod_galois_zpow_eq_normUnits ℓ L u k]; rfl
    intro g hg; let τ_L := liftAbsFixingToLocal ℓ L e_L g
    have htriv := h_twist τ_L (mem_inertiaSubgroup_tower ℓ L e_L g hg)
    have hχab_eq : χ_ab (τ_L : absoluteGaloisGroupAbelianization L) = χ_L g := by
      rw [show g = toFixLHom ℓ L e_L τ_L from Subtype.ext (AlgEquiv.ext fun x ↦ by
        change galEquiv g.1 x = e_L (e_L.symm (galEquiv g.1 (e_L (e_L.symm x))))
        rw [e_L.apply_symm_apply, e_L.apply_symm_apply])]
      exact TopologicalAbelianization.lift_mk ⟨χ_GL, hcont_χGL⟩ τ_L
    have hcyc_eq : cyclotomicCharacterPow ℓ L L (-k) τ_L = cyc_L g := Units.ext <| by
      rw [cyclotomicCharacterPow_apply,
        localCyclotomicCharacter_intertwine ℓ L e_L τ_L g (fun _ ↦ e_L.apply_symm_apply _)]
      change algebraMap ℤ_[ℓ] L _ = algebraMap ℚ_[ℓ] L ((χcyc(ℓ, -k) g.1 : ℚ_[ℓ]ˣ) : ℚ_[ℓ])
      rw [cyclotomicCharacterPow_apply, Units.coe_map]
      exact IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] L _
    change χ_L g * cyc_L g = 1; rwa [hχab_eq, hcyc_eq] at htriv
  choose cOf vOf hcOf hvOf using exists_conjugate_unramified_period_units ℓ L η hcont_η hunr_η
  obtain ⟨_, u_t, -, -, -, hu_t_gal⟩ := exists_padicBDeRham_cyclotomic_unit ℓ
  let w : Gal(L/ℚ_[ℓ]) → Bˣ := fun γ₀ ↦ vOf γ₀ * u_t ^ (-k)
  have hw : ∀ (γ₀ : Gal(L/ℚ_[ℓ])) (g : absFixingSubgroup ℓ L),
      g • (w γ₀ : B) = coeffToBDeRham ℓ L (γ₀ (((χ_L g)⁻¹ : Lˣ) : L)) * (w γ₀ : B) := fun γ₀ g ↦ by
    dsimp only [w]
    change GaloisRepresentation.bDeRhamGalEquiv ℓ g.1 ((vOf γ₀ : B) * ((u_t ^ (-k) : Bˣ) : B)) = _
    rw [map_mul, hvOf γ₀ g,
      show GaloisRepresentation.bDeRhamGalEquiv ℓ g.1 ((u_t ^ (-k) : Bˣ) : B) =
        coeffToBDeRham ℓ L (γ₀ (cyc_L g : L)) * ((u_t ^ (-k) : Bˣ) : B) by
      rw [show GaloisRepresentation.bDeRhamGalEquiv ℓ g.1 ((u_t ^ (-k) : Bˣ) : B) =
          GaloisRepresentation.padicToBDeRham ℓ (χcyc(ℓ, -k) g.1 : ℚ_[ℓ]) * ((u_t ^ (-k) : Bˣ) : B)
          from hu_t_gal g.1 (-k)]; congr 1
      change GaloisRepresentation.padicToBDeRham ℓ _ =
        coeffToBDeRham ℓ L (γ₀ (algebraMap ℚ_[ℓ] L _))
      rw [γ₀.commutes]; exact ((coeffToBDeRham ℓ L).commutes _).symm]
    have hη_mul : (((η g)⁻¹ : Lˣ) : L) * (cyc_L g : L) = (((χ_L g)⁻¹ : Lˣ) : L) := by
      change (((χ_L g * cyc_L g)⁻¹ * cyc_L g : Lˣ) : L) = _
      rw [mul_inv, mul_assoc, inv_mul_cancel, mul_one]
    rw [mul_mul_mul_comm, ← map_mul, ← map_mul, hη_mul]; rfl
  refine ⟨(isPeriodAdmissible_descent_to_subfield ℓ K L hKL (rankOneQellRep ℓ L χ_K)).mpr
      (isPeriodAdmissible_rankOne_of_conjugate_periodUnits ℓ L (coeffToBDeRham ℓ L)
        (bDeRhamGalEquiv_coeff_fix ℓ L) χ_L w hw),
    hodgeTate_of_unit ℓ L χ_L k (cOf 1) fun g ↦ ?_⟩
  have hc1 := hcOf 1 g; rw [AlgEquiv.one_apply] at hc1; refine hc1.trans ?_; congr 1
  have hu : (η g)⁻¹ = (χ_L g)⁻¹ * Units.map (algebraMap ℚ_[ℓ] L).toMonoidHom (χcyc(ℓ, k) g.1) := by
    change (χ_L g * cyc_L g)⁻¹ = _; rw [mul_inv]; congr 1
    rw [show cyc_L g = Units.map (algebraMap ℚ_[ℓ] L).toMonoidHom (χcyc(ℓ, -k) g.1) from rfl,
      ← map_inv]; congr 1
    rw [cyclotomicCharacterPow_apply, cyclotomicCharacterPow_apply, ← map_inv, _root_.zpow_neg,
      inv_inv]
  rw [hu, Units.val_mul, map_mul]; rfl
/-- **Parallel-Weight Unconditional Theorem for Global Reciprocity Characters**: any continuous
$\chi_L : G_E \to L^\times$ matching `AbelianReciprocityAttach` at constant weight $k$ is
`BDeRham`-admissible with explicit $\mathbb{C}_\ell$-Hodge–Tate basis of weight $k$. -/
theorem parallelWeight_reciprocity_admissible_and_hodgeTate
    {E : Type} [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ) (L : PadicIF(ℓ))
    [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L] (k : ℤ)
    (χ_L : absoluteGaloisGroup E →* Lˣ) (hχ_cont : Continuous χ_L)
    (τ₀ : E →+* AlgebraicClosure ℚ) (hτ_L : ∀ x : E, i_ℓ (τ₀ x) ∈ L)
    (ext_τ : let _ := (i_ℓ.comp τ₀).toAlgebra; AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (h_art :
      let τ_ℓ := i_ℓ.comp τ₀; let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
      let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
      let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
      ∃ e_L : AlgebraicClosure L ≃ₐ[L] PadicAlgCl ℓ,
        ∀ (u_L : Lˣ), u_L ∈ unitFiltration L 0 → ∀ (τ_L : absoluteGaloisGroup L),
          (τ_L : absoluteGaloisGroupAbelianization L) = artinMap L u_L →
          ∀ (g : absoluteGaloisGroup ℚ_[ℓ]) (hg : g ∈ embeddingDecompSubgroup ℓ τ_ℓ),
            (∀ z : AlgebraicClosure L, e_L (galEquiv τ_L z) = galEquiv g (e_L z)) →
            χ_L (embeddingDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩) =
              ∏ γ : Gal(L/ℚ_[ℓ]), (Units.map (γ : L →+* L).toMonoidHom u_L) ^ (-k)) :
    let _ : Field Bdr(ℓ) := IsFractionRing.toField BdrP(ℓ); let τ_ℓ := i_ℓ.comp τ₀
    IsPeriodAdmissible Bdr(ℓ) (localDecompQellRep ℓ τ_ℓ ext_τ L (rankOneGLHom χ_L)) ∧
      ∃ P : GL (Fin 1) ℂ_[ℓ], ∀ g : absoluteGaloisGroup ℚ_[ℓ],
        (∀ y ∈ L, AlgEquiv.toRingEquiv g y = y) → ∀ hg : g ∈ embeddingDecompSubgroup ℓ τ_ℓ,
          GeneralLinearGroup.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])
              (GeneralLinearGroup.map L.val.toRingHom
                (rankOneGLHom χ_L (embeddingDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩))) *
            GeneralLinearGroup.map (GaloisRepresentation.padicComplexGalEquiv ℓ g).toRingHom P =
          P * diagonalGL (fun _ : Fin 1 ↦
            Units.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]).toMonoidHom (χcyc(ℓ, k) g)) := by
  let τ_ℓ := i_ℓ.comp τ₀
  let K := IntermediateField.adjoin ℚ_[ℓ] (Set.range fun i ↦ τ_ℓ (Module.finBasis ℚ E i))
  have hKL : K ≤ L := IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hτ_L _
  let eK : absFixingSubgroup ℓ K →* embeddingDecompSubgroup ℓ τ_ℓ :=
    ⟨⟨fun g ↦ ⟨g.1, g.2⟩, rfl⟩, fun _ _ ↦ rfl⟩
  let χ_K := χ_L.comp ((embeddingDecompToGlobal ℓ τ_ℓ ext_τ).comp eK)
  have hcont_toGlobal : Continuous ((embeddingDecompToGlobal ℓ τ_ℓ ext_τ).comp eK) := by
    let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
    refine continuous_of_continuousAt_one _ fun V hV ↦ ?_; rw [map_one] at hV
    have _ : Algebra.IsSeparable E (AlgebraicClosure E) := Algebra.IsSeparable.of_integral _ _
    have _ : IsGalois E (AlgebraicClosure E) := ⟨⟩
    obtain ⟨F, hFV⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois V).mp hV
    let _ : FiniteDimensional ℚ F.1 := Module.Finite.trans E F.1; let bF := Module.finBasis ℚ F.1
    let M₀ := IntermediateField.adjoin ℚ_[ℓ] (Set.range fun j ↦ ext_τ (bF j : AlgebraicClosure E))
    have _ : FiniteDimensional ℚ_[ℓ] M₀ :=
      IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
    refine Filter.mem_map.mpr (Filter.mem_of_superset ((M₀.fixingSubgroup_isOpen.preimage
        (continuous_subtype_val (p := (· ∈ absFixingSubgroup ℓ K)))).mem_nhds
          M₀.fixingSubgroup.one_mem) fun g hg ↦ hFV <|
      (mem_fixingSubgroup_iff F.1 _).mpr fun y hy ↦ ext_τ.injective <| by
        change ext_τ (ext_τ.restrictNormalHom _ y) = ext_τ y; rw [ext_τ.restrictNormalHom_commutes]
        have hy_sum := congrArg Subtype.val (bF.sum_repr ⟨y, hy⟩)
        simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at hy_sum
        change (galEquiv g.1) (ext_τ y) = ext_τ y; rw [← hy_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast, map_mul, map_ratCast]; congr 1
        exact (mem_fixingSubgroup_iff M₀ (galEquiv g.1)).mp hg _
          (IntermediateField.subset_adjoin ℚ_[ℓ] _ ⟨j, rfl⟩))
  obtain ⟨e_L, he_L⟩ := h_art
  obtain ⟨hadm, P, hP⟩ := parallelWeight_localChar_admissible_and_hodgeTate ℓ K L hKL k χ_K
    (continuous_subtype_val.comp (Units.continuous_val.comp (hχ_cont.comp hcont_toGlobal)))
    ⟨e_L, fun u hu τ_L hτ_L g hcomm ↦
      he_L u hu τ_L hτ_L g.1 (absFixingSubgroup_antitone ℓ hKL g.2) hcomm⟩
  exact ⟨hadm, P, fun g hgL _ ↦ hP ⟨g, (mem_fixingSubgroup_iff L (galEquiv g)).mpr hgL⟩⟩
/-- **Archimedean Sharpness**: any constant regular $C$-algebraic rank-$1$ weight has $k = 0$. -/
theorem parallelWeight_eq_zero_of_isRegularCAlgebraicWeight
    {E : Type*} [Field E] [NumberField E] (k : ℤ)
    (hreg : IsRegularCAlgebraicWeight (fun (_ : E →+* ℂ) (_ : Fin 1) ↦ k)) : k = 0 := by
  obtain ⟨τ⟩ := (inferInstance : Nonempty (E →+* ℂ))
  have := ((isRegularCAlgebraicWeight_iff _).mp hreg).2 τ 0; omega
/-- **Satake-Parameter Sharpness Theorem**: for a CM field $E$, ideal character $\omega$ matching
conjugate-self-dual $\mathrm{GL}_1$ Satake parameters away from $S$ and evaluating on congruence
principals $(x)$ as $\prod_\tau \tau(x)^k$, $k = 0$. -/
theorem parallelWeight_eq_zero_of_conjSelfDual_satake
    {E : Type*} [Field E] [NumberField E] [IsCMField E] (k : ℤ)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (α : HeightOneSpectrum (𝓞 E) → Fin 1 → ℂˣ)
    (hcsd : ∀ w ∉ S, conjPrime E w ∉ S →
      unramifiedSatakeInvPoly (fun j ↦ (α (conjPrime E w) j : ℂ)) =
        unramifiedSatakeInvPoly (fun j ↦ (((α w j)⁻¹ : ℂˣ) : ℂ)))
    (𝔣 : Modulus E) (ω_ideal : idealsPrimeTo 𝔣 →* ℂˣ)
    (hsat : ∀ (w : HeightOneSpectrum (𝓞 E)), w ∉ S → ∀ hw : w ∉ 𝔣.support,
      α w 0 = ω_ideal ⟨FractionalIdeal.mk0 E ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩,
        NumberFieldArithmetic.mem_idealsAway_iff.mpr fun u hu ↦ by
          rw [coe_mk0,
            FractionalIdeal.count_maximal_coprime E u (show w ≠ u from fun h ↦ hw (h ▸ hu))]⟩)
    (hprinc : ∀ (x : Eˣ) (hx : IsCongrOne 𝔣 x),
      (ω_ideal ⟨toPrincipalIdeal (𝓞 E) E x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ : ℂ) =
        ∏ τ : E →+* ℂ, τ (x : E) ^ k) : k = 0 := by
  classical
  let cp := conjPrime E; let S_bad := S ∪ S.image cp ∪ 𝔣.support ∪ 𝔣.support.image cp
  let A := Ideal.absNorm 𝔣.finitePart * ∏ v ∈ S_bad, Ideal.absNorm v.asIdeal
  have hA_pos : 0 < A := Nat.mul_pos
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr 𝔣.finitePart_ne_bot))
    (Finset.prod_pos fun v _ ↦ Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot))
  let n := 1 + A; let n_u : Eˣ := Units.mk0 (n : E) (Nat.cast_ne_zero.mpr (by omega))
  have hn_congr : IsCongrOne 𝔣 n_u := isCongrOne_iff.mpr
    ⟨fun v _ ↦ by
      rw [show (n_u : E) - 1 = algebraMap (𝓞 E) E (A : 𝓞 E) by
          change ((1 + A : ℕ) : E) - 1 = _; simp [map_natCast],
        v.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]
      exact (Ideal.le_of_dvd (𝔣.pow_exponent_dvd_finitePart v)) <| by
        dsimp only [A]; rw [Nat.cast_mul]; exact 𝔣.finitePart.mul_mem_right _ (Ideal.absNorm_mem _),
     fun ⟨w, hw⟩ _ ↦
       (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w) hw).elim⟩
  have hnot : ∀ v, v ∉ S_bad → v ∉ S ∧ cp v ∉ S ∧ v ∉ 𝔣.support ∧ cp v ∉ 𝔣.support := fun v h ↦
    ⟨fun hv ↦ h (by simp [S_bad, hv]), fun hv ↦ h (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hv, conjPrime_conjPrime E v⟩)))),
     fun hv ↦ h (by simp [S_bad, hv]), fun hv ↦ h (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_, hv, conjPrime_conjPrime E v⟩))⟩
  let cConj := (IsCMField.ringOfIntegersComplexConj E).toRingEquiv
  let cI : Ideal (𝓞 E) → Ideal (𝓞 E) := fun I ↦ I.map cConj.toRingHom
  let mkF : ∀ (I : Ideal (𝓞 E)), I ≠ ⊥ → (FractionalIdeal (𝓞 E)⁰ E)ˣ := fun I hI ↦
    FractionalIdeal.mk0 E ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
  have hcI_ne : ∀ {I : Ideal (𝓞 E)}, I ≠ ⊥ → cI I ≠ ⊥ := fun hI h0 ↦
    hI ((Ideal.map_eq_bot_iff_of_injective cConj.injective).mp h0)
  have hconj_asIdeal : ∀ v : HeightOneSpectrum (𝓞 E), (cp v).asIdeal = cI v.asIdeal := fun v ↦ by
    have hinv : ∀ y : 𝓞 E, cConj (cConj y) = y := fun y ↦
      Subtype.ext (IsCMField.complexConj_apply_apply E (y : E))
    ext x; rw [mem_asIdeal_conjPrime_iff]
    rw [Ideal.mem_map_iff_of_surjective cConj.toRingHom cConj.surjective]
    exact ⟨fun hx ↦ ⟨cConj x, hx, hinv x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; change cConj (cConj y) ∈ v.asIdeal; rwa [hinv]⟩
  have hsat_csd : ∀ v, v ∉ S_bad → α (cp v) 0 = (α v 0)⁻¹ := fun v hv ↦ Units.ext <| by
    have hpoly := congrArg (fun p : ℂ[X] ↦ p.coeff 1) (hcsd v (hnot v hv).1 (hnot v hv).2.1)
    simpa [unramifiedSatakeInvPoly_def, sub_eq_add_neg] using hpoly
  have hprime_mem : ∀ (v : HeightOneSpectrum (𝓞 E)), v ∉ 𝔣.support →
      mkF v.asIdeal v.ne_bot ∈ idealsPrimeTo 𝔣 := fun v hv ↦
    NumberFieldArithmetic.mem_idealsAway_iff.mpr fun u hu ↦ by
      rw [coe_mk0, FractionalIdeal.count_maximal_coprime E u (show v ≠ u from fun h ↦ hv (h ▸ hu))]
  have hmk_mul : ∀ {I₁ I₂ I₃ : Ideal (𝓞 E)} (h1 : I₁ ≠ ⊥) (h2 : I₂ ≠ ⊥) (h3 : I₃ ≠ ⊥),
      I₃ = I₁ * I₂ → mkF I₃ h3 = mkF I₁ h1 * mkF I₂ h2 := fun {I₁ I₂ I₃} _ _ _ heq ↦ Units.ext <| by
    rw [Units.val_mul, coe_mk0, coe_mk0, coe_mk0]; exact (congrArg _ heq).trans (coeIdeal_mul I₁ I₂)
  have hind : ∀ (m : ℕ) (I : Ideal (𝓞 E)) (hI_ne : I ≠ ⊥), Ideal.absNorm I = m →
      (∀ v : HeightOneSpectrum (𝓞 E), v.asIdeal ∣ I → v ∉ S_bad) →
      ∃ (hI : mkF I hI_ne ∈ idealsPrimeTo 𝔣) (hcI : mkF (cI I) (hcI_ne hI_ne) ∈ idealsPrimeTo 𝔣),
        ω_ideal ⟨_, hI⟩ * ω_ideal ⟨_, hcI⟩ = 1 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro I hI_ne hm hI_bad; by_cases htop : I = ⊤
      · subst htop
        have htop1 : ∀ {K : Ideal (𝓞 E)} (hK : K ≠ ⊥), K = ⊤ → mkF K hK = 1 := fun hK hKT ↦
          Units.ext <| by rw [coe_mk0]; exact (congrArg _ hKT).trans (coeIdeal_top _)
        have h1 := htop1 hI_ne rfl; have hc1 := htop1 (hcI_ne hI_ne) (Ideal.map_top _)
        refine ⟨h1.symm ▸ (idealsPrimeTo 𝔣).one_mem, hc1.symm ▸ (idealsPrimeTo 𝔣).one_mem, ?_⟩
        rw [show (⟨_, _⟩ : idealsPrimeTo 𝔣) = 1 from Subtype.ext h1,
          show (⟨_, _⟩ : idealsPrimeTo 𝔣) = 1 from Subtype.ext hc1, map_one, one_mul]
      · obtain ⟨P, hP_max, hIP⟩ := Ideal.exists_le_maximal I htop
        let v : HeightOneSpectrum (𝓞 E) :=
          ⟨P, hP_max.isPrime, fun hbot ↦ hI_ne (le_bot_iff.mp (hbot ▸ hIP))⟩
        have hv_bad := hI_bad v (Ideal.dvd_iff_le.mpr hIP)
        obtain ⟨J, hIJ⟩ := Ideal.dvd_iff_le.mpr hIP
        have hJ_ne : J ≠ ⊥ := fun h0 ↦ hI_ne (by rw [hIJ, h0, mul_bot])
        have hlt : Ideal.absNorm J < m := by
          rw [← hm, hIJ, map_mul]
          refine lt_mul_of_one_lt_left
            (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ_ne))
            (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot,
              fun h1 ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (by
                have hm1 := Ideal.absNorm_mem v.asIdeal; rwa [h1, Nat.cast_one] at hm1)
                isUnit_one)⟩)
        obtain ⟨hJ, hcJ, hωJ⟩ := ih (Ideal.absNorm J) hlt J hJ_ne rfl fun u hu ↦
          hI_bad u (hu.trans (hIJ ▸ dvd_mul_left J v.asIdeal))
        have hv_m := hprime_mem v (hnot v hv_bad).2.2.1
        have hvc_m := hprime_mem (cp v) (hnot v hv_bad).2.2.2
        have hmkI := hmk_mul v.ne_bot hJ_ne hI_ne hIJ
        have hmkcI := hmk_mul (cp v).ne_bot (hcI_ne hJ_ne) (hcI_ne hI_ne)
          (by rw [hconj_asIdeal]; exact hIJ ▸ Ideal.map_mul _ _ _)
        refine ⟨hmkI.symm ▸ (idealsPrimeTo 𝔣).mul_mem hv_m hJ,
          hmkcI.symm ▸ (idealsPrimeTo 𝔣).mul_mem hvc_m hcJ, ?_⟩
        rw [show (⟨_, _⟩ : idealsPrimeTo 𝔣) = ⟨_, hv_m⟩ * ⟨_, hJ⟩ from Subtype.ext hmkI,
          show (⟨_, _⟩ : idealsPrimeTo 𝔣) = ⟨_, hvc_m⟩ * ⟨_, hcJ⟩ from Subtype.ext hmkcI,
          map_mul, map_mul, mul_mul_mul_comm, hωJ, mul_one,
          ← hsat v (hnot v hv_bad).1 (hnot v hv_bad).2.2.1,
          ← hsat (cp v) (hnot v hv_bad).2.1 (hnot v hv_bad).2.2.2,
          hsat_csd v hv_bad, mul_inv_cancel]
  let I_n : Ideal (𝓞 E) := Ideal.span {(n : 𝓞 E)}
  have hIn_ne : I_n ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hIn_bad : ∀ v : HeightOneSpectrum (𝓞 E), v.asIdeal ∣ I_n → v ∉ S_bad := fun v hv hbad ↦ by
    obtain ⟨q, hq⟩ := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hbad)
      (Ideal.absNorm 𝔣.finitePart)
    have hA_mem : (A : 𝓞 E) ∈ v.asIdeal := by
      rw [show A = Ideal.absNorm v.asIdeal * q from hq, Nat.cast_mul]
      exact v.asIdeal.mul_mem_right _ (Ideal.absNorm_mem v.asIdeal)
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (by
      rw [show (1 : 𝓞 E) = (n : 𝓞 E) - (A : 𝓞 E) by dsimp only [n]; push_cast; ring]
      exact v.asIdeal.sub_mem ((Ideal.dvd_iff_le.mp hv) (Ideal.mem_span_singleton_self _)) hA_mem)
      isUnit_one)
  obtain ⟨hIn_m, hcIn_m, hω_In⟩ := hind (Ideal.absNorm I_n) I_n hIn_ne rfl hIn_bad
  let P_n : idealsPrimeTo 𝔣 :=
    ⟨toPrincipalIdeal (𝓞 E) E n_u, hn_congr.toPrincipalIdeal_mem_idealsPrimeTo⟩
  have hPn_eq : P_n = ⟨mkF I_n hIn_ne, hIn_m⟩ := Subtype.ext <| Units.ext <| by
    dsimp only [P_n, mkF]; rw [coe_toPrincipalIdeal, coe_mk0,
      show (n_u : E) = algebraMap (𝓞 E) E (n : 𝓞 E) by change (n : E) = _; rw [map_natCast],
      ← FractionalIdeal.coeIdeal_span_singleton]
  have hcIn_eq : cI I_n = I_n := by
    rw [show cI I_n = Ideal.span {cConj (n : 𝓞 E)} by simp [cI, I_n, Ideal.map_span], map_natCast]
  have hsq1 : (ω_ideal P_n) ^ 2 = 1 := by
    have hEq : (⟨mkF I_n hIn_ne, hIn_m⟩ : idealsPrimeTo 𝔣) =
        ⟨mkF (cI I_n) (hcI_ne hIn_ne), hcIn_m⟩ := Subtype.ext <| Units.ext <| by
      rw [coe_mk0, coe_mk0]
      exact congrArg (fun K : Ideal (𝓞 E) ↦ (K : FractionalIdeal (𝓞 E)⁰ E)) hcIn_eq.symm
    rw [sq, hPn_eq]; exact (congrArg (ω_ideal _ * ·) (congrArg ω_ideal hEq)).trans hω_In
  have hval_Pn : (ω_ideal P_n : ℂ) = (n : ℂ) ^ ((Fintype.card (E →+* ℂ) : ℤ) * k) := by
    rw [hprinc n_u hn_congr]
    simp_rw [show ∀ τ : E →+* ℂ, τ (n_u : E) ^ k = (n : ℂ) ^ k from fun τ ↦ by
      change τ (n : E) ^ k = _; rw [map_natCast]]
    rw [Finset.prod_const, Finset.card_univ, ← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
  have hpow_one : (n : ℝ) ^ (2 * (Fintype.card (E →+* ℂ) : ℤ) * k) = 1 := by
    have hC : ((n : ℂ) ^ (2 * (Fintype.card (E →+* ℂ) : ℤ) * k)) = 1 := by
      have h2 := congrArg (fun u : ℂˣ ↦ (u : ℂ)) hsq1
      rw [Units.val_pow_eq_pow_val, Units.val_one, hval_Pn, ← zpow_natCast, ← _root_.zpow_mul] at h2
      simpa only [Nat.cast_ofNat, mul_comm _ (2 : ℤ), mul_assoc] using h2
    simpa only [norm_zpow, Complex.norm_natCast, norm_one] using congrArg norm hC
  have hgt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hexp0 : 2 * (Fintype.card (E →+* ℂ) : ℤ) * k = 0 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := one_lt_zpow₀ hgt1 (neg_pos.mpr hlt)
      rw [_root_.zpow_neg, hpow_one, inv_one] at h1; exact lt_irrefl 1 h1
    · linarith [one_lt_zpow₀ hgt1 hgt]
  exact (mul_eq_zero.mp hexp0).resolve_left (by positivity)
/-- **Unitary Cuspidal $\mathrm{GL}_1$ Parallel-Weight Sharpness**: regular algebraic unitary
cuspidal $\pi$ on $\mathrm{GL}_1(\mathbb{A}_E)$ of constant weight $k$ with conjugate-self-dual
Satake parameters satisfies $k = 0$. -/
theorem parallelWeight_eq_zero_of_unitaryCuspidal_conjSelfDual
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter E} {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 E) E)) H}
    (k : ℤ) (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    (hreg : IsRegularAlgebraicArchimedeanOfWeight (fun _ (_ : Fin 1) ↦ k) π)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (α : HeightOneSpectrum (𝓞 E) → Fin 1 → ℂˣ)
    (hα : ∀ w ∉ S, HasUnramifiedSatakeParameter π w (α w))
    (hcsd : ∀ w ∉ S, conjPrime E w ∉ S →
      unramifiedSatakeInvPoly (fun j ↦ (α (conjPrime E w) j : ℂ)) =
        unramifiedSatakeInvPoly (fun j ↦ (((α w j)⁻¹ : ℂˣ) : ℂ))) : k = 0 := by
  let i_inf : AlgebraicClosure ℚ →+* ℂ := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨_, _, _, ω_alg, hω_inf, -, hprinc_alg⟩ :=
    exists_algebraic_idealAvatar hπ hreg S α hα i_inf
  refine parallelWeight_eq_zero_of_conjSelfDual_satake k S α hcsd (finiteConductorModulus ω)
    ω.idealCharacter
    (fun w hwS _ ↦ (satake_eq_idealCharacter_of_hasUnramifiedSatake hπ (hα w hwS)).1) fun x hx ↦ ?_
  rw [← hω_inf, hprinc_alg x hx, map_prod,
    ← Equiv.prod_comp (algClosureEmbeddingEquiv E i_inf) (fun τ : E →+* ℂ ↦ τ (x : E) ^ k)]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [map_zpow₀]; rfl
/-- Concrete Serre–Fontaine realization over $L = \mathbb{Q}_\ell$: $\chi_{\mathrm{cyc}}^k$ on
$G_{\mathbb{Q}_\ell}$ is $B_{\mathrm{dR}}$-admissible with Hodge–Tate weight $k$. -/
theorem cyclotomicPow_localAlgebraic_admissible_over_padic (ℓ : ℕ) [Fact ℓ.Prime] (k : ℤ) :
    let _ : Field Bdr(ℓ) := IsFractionRing.toField BdrP(ℓ); let bot := (⊥ : PadicIF(ℓ))
    let χ : absFixingSubgroup ℓ bot →* botˣ := (Units.map (algebraMap ℚ_[ℓ] bot).toMonoidHom).comp
      (χcyc(ℓ, k).comp (absFixingSubgroup ℓ bot).subtype)
    IsPeriodAdmissible Bdr(ℓ) (rankOneQellRep ℓ bot χ) ∧ HasHodgeTateBasisOfWeight ℓ bot χ k := by
  let bot := (⊥ : PadicIF(ℓ)); let S := cyclotomicLocalAlgebraicPeriodBundle ℓ
  let χ : absFixingSubgroup ℓ bot →* botˣ := (Units.map (algebraMap ℚ_[ℓ] bot).toMonoidHom).comp
    (χcyc(ℓ, k).comp (absFixingSubgroup ℓ bot).subtype)
  refine serreFontaine_localAlgebraic_admissible_and_hodgeTate ℓ bot bot le_rfl S (fun _ ↦ k) χ
    ((continuous_cyclotomicCharacterPow_padicAlgCl ℓ k).comp continuous_subtype_val) ?_
  let _ := algebraicExtensionValuativeRel ℚ_[ℓ] bot
  let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] bot
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] bot
  refine ⟨algClosureEquivPadicLocal ℓ bot, fun u hu τ_L hτ_L g hcomm ↦ ?_⟩
  have hpow : χ g = (S.chiLT g) ^ k := by
    dsimp only [χ, S, cyclotomicLocalAlgebraicPeriodBundle, MonoidHom.comp_apply,
      Subgroup.coe_subtype]; rw [← map_zpow]; congr 1
    rw [cyclotomicCharacterPow_apply, cyclotomicCharacterPow_apply, zpow_one,
      ← map_zpow (Units.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]).toMonoidHom)]
  rw [show (χ.comp (Subgroup.inclusion (absFixingSubgroup_antitone ℓ (le_rfl : bot ≤ bot)))) g =
      χ g from rfl, hpow,
    S.chiLT_artinMap (algClosureEquivPadicLocal ℓ bot) u hu τ_L hτ_L g hcomm, _root_.inv_zpow']
  symm; rw [Finset.prod_eq_single (1 : Gal(bot / ℚ_[ℓ]))
    (fun γ _ hγ ↦ (hγ (gal_bot_eq_one ℓ γ)).elim)
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]; congr 1
/-- Concrete parallel-weight realization over any finite Galois $L / \mathbb{Q}_\ell$ and $k \in
\mathbb{Z}$: $\chi_{\mathrm{cyc}}^k$ on $G_L$ is $B_{\mathrm{dR}}$-admissible with weight $k$. -/
theorem cyclotomicPow_parallelWeight_admissible_and_hodgeTate (ℓ : ℕ) [Fact ℓ.Prime]
    (L : PadicIF(ℓ)) [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L] (k : ℤ) :
    let _ : Field Bdr(ℓ) := IsFractionRing.toField BdrP(ℓ)
    let χ : absFixingSubgroup ℓ L →* Lˣ := (Units.map (algebraMap ℚ_[ℓ] L).toMonoidHom).comp
      (χcyc(ℓ, k).comp (absFixingSubgroup ℓ L).subtype)
    IsPeriodAdmissible Bdr(ℓ) (rankOneQellRep ℓ L χ) ∧ HasHodgeTateBasisOfWeight ℓ L χ k := by
  classical
  let _ : Fintype Gal(L/ℚ_[ℓ]) := AlgEquiv.fintype ℚ_[ℓ] L
  let χ : absFixingSubgroup ℓ L →* Lˣ := (Units.map (algebraMap ℚ_[ℓ] L).toMonoidHom).comp
    (χcyc(ℓ, k).comp (absFixingSubgroup ℓ L).subtype)
  refine parallelWeight_localChar_admissible_and_hodgeTate ℓ L L le_rfl k χ
    ((continuous_cyclotomicCharacterPow_padicAlgCl ℓ k).comp continuous_subtype_val) ?_
  let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
  let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  have _ := algebraicExtension_valuativeExtension ℚ_[ℓ] L
  refine ⟨algClosureEquivPadicLocal ℓ L, fun u hu τ_L hτ_L g hcomm ↦ ?_⟩
  have h1 := cyclotomicCharacterPow_artinMap_unit ℓ L u ((mem_unitFiltration_zero u).mp hu) k _ hτ_L
  rw [show cyclotomicCharacterPow ℓ L ℚ_[ℓ] k τ_L = χcyc(ℓ, k) g.1 by
    simp only [cyclotomicCharacterPow_apply,
      localCyclotomicCharacter_intertwine ℓ L (algClosureEquivPadicLocal ℓ L) τ_L g hcomm]] at h1
  rw [prod_galois_zpow_eq_normUnits ℓ L u k]
  exact congrArg (Units.map (algebraMap ℚ_[ℓ] L).toMonoidHom) h1
end ParallelWeightAndSharpness

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
