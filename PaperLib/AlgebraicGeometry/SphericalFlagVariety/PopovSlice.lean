/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovShellEval

/-!
# Codimension-One Slice Obstruction and Calibrated Shell-Root Exponential Bridge

This module provides three reusable tools used across the exceptional Dynkin families
($F_4$, $E_6$, $E_7$, $E_8$) in the proof of Popov's classification of generically
$n$-transitive actions on maximal flag varieties $(G / P_J)^n$:

1. **Codimension-one slice obstruction**: if a $1$-parameter unipotent slice
   $s \mapsto (1, \dot{w}_0, u_0 x_{\gamma_1}(s))$ has surjective differential at $s = 0$
   (meaning $\pi_{\mathfrak{u}_J^-}(\mathrm{Ad}(u_0^{-1})(\mathfrak{q}_J))$ together with
   $K \cdot \pi_{\mathfrak{u}_J^-}(e_{\gamma_1})$ spans $\mathfrak{u}_J^-$), yet for every
   $s \in K$ the linear map
   $h \mapsto \pi_{\mathfrak{u}_J^-}(\mathrm{Ad}((u_0 x_{\gamma_1}(s))^{-1})(h))$ from
   $\mathfrak{q}_J$ to $\mathfrak{u}_J^-$ fails to be surjective, then $G_D(K)$ is not
   generically $3$-transitive on $G_D(K) / P_J(K)$.
2. **Calibrated shell-root exponential bridge**: lifts simply-laced norm-$2$ shell roots and
   finite sequences of integer-step root exponentials in `ShellSpec` to Chevalley group
   elements $u \in G_D(K)$ whose adjoint action matches `expAdRootSpec` in shell coordinates.
3. **Sparse integer preimage surjectivity helper**: certifies surjectivity of a $K$-linear map
   over a characteristic-zero field from nonzero integer multiples of a spanning family.

## Main declarations

- **Codimension-one slice obstruction**:
  - `not_isGenericallyTransitiveOnFlag_three_of_codimOne_slice`: obstruction theorem ruling out
    generic $3$-transitivity on $G_D(K) / P_J(K)$ from a dominant $1$-parameter slice whose
    infinitesimal differential fails to be surjective at every $s \in K$.
- **Calibrated shell-root exponential bridge**:
  - `exists_chevalleySystem_eq_smul_shellRoot`: calibrates each norm-$2$ shell root
    `a : B.normTwoShell` against a Chevalley root `γ : Fin t.numRoots` with matching simple-root
    coordinates and unit scalar `c : Kˣ`.
  - `shellLieEquiv_adjoint_rootSubgroup_eq`: truncated degree-$2$ exponential formula for the
    adjoint action of a calibrated root-subgroup point `x_γ(c⁻¹ * s)` in shell coordinates.
  - `shellLieEquiv_adjoint_mul_rootSubgroup_inv_eq`: shifted inverse variant computing the
    adjoint action of `(u₀ * x_γ(s))⁻¹` in shell coordinates with parameter `τ = -(c * s)`.
  - `exists_point_adjoint_eq_foldl_expAdRootSpec`: lifts any finite list of valid `E_n`
    integer-step root exponentials to a Chevalley group element `u : D.points K`.
  - `exists_point_inv_adjoint_eq_foldl_expAdRootSpec`: inverse-point variant producing
    `u₀ : D.points K` whose inverse `u₀⁻¹` acts by `steps.foldl expAdRootSpec`.
- **Scaled preimage surjectivity criterion**:
  - `surjective_of_shellPreimages`: proves `Function.Surjective f` from nonzero integer-scaled
    preimages of a spanning family `vs : Fin d → V` over any characteristic-zero field `K`.
-/

public section

open scoped TensorProduct _root_.Matrix
open TauCeti TauCeti.DynkinType WithConv
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic
open PaperLib.AlgebraicGeometry.SphericalFlagVariety

namespace TauCeti.PopovProof

universe u

/-! ### Section 1: Codimension-1 Slice Obstruction for Generic 3-Transitivity -/

section CodimOneSlice

variable {t : DynkinType} {ht : t.Valid} (D : DynkinType.ChevalleyDatum t ht)
variable (K : Type u) [Field K]

private noncomputable abbrev slGaHopf : _root_.CommHopfAlgCat.{u} K :=
  AdditiveGroup.coordinateHopfAlgebra K

private noncomputable abbrev sliceDomain (J : Set (Fin t.rank)) :
    _root_.CommHopfAlgCat.{u} K :=
  _root_.CommHopfAlgCat.of K (domainHopfAlgebra D K J 3 ⊗[K] slGaHopf K)

private noncomputable abbrev slInclDom (J : Set (Fin t.rank)) :
    domainHopfAlgebra D K J 3 →ₐc[K] sliceDomain D K J :=
  TauCeti.Bialgebra.TensorProduct.includeLeft (R := K)
    (H₁ := domainHopfAlgebra D K J 3) (H₂ := slGaHopf K)

private noncomputable abbrev slInclGA (J : Set (Fin t.rank)) :
    slGaHopf K →ₐc[K] sliceDomain D K J :=
  TauCeti.Bialgebra.TensorProduct.includeRight (R := K)
    (H₁ := domainHopfAlgebra D K J 3) (H₂ := slGaHopf K)

private noncomputable abbrev slInclG (J : Set (Fin t.rank)) :
    D.chevalleyHopfAlgebra K →ₐc[K] sliceDomain D K J :=
  (slInclDom D K J).comp
    (TauCeti.Bialgebra.TensorProduct.includeLeft (R := K)
      (H₁ := D.chevalleyHopfAlgebra K) (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) 3))

private noncomputable abbrev slInclP (J : Set (Fin t.rank)) (j : Fin 3) :
    D.parabolicHopfAlgebra K J →ₐc[K] sliceDomain D K J :=
  (slInclDom D K J).comp
    ((TauCeti.Bialgebra.TensorProduct.includeRight (R := K)
      (H₁ := D.chevalleyHopfAlgebra K) (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) 3)).comp
      (hopfPowIn K (D.parabolicHopfAlgebra K J) j))

private noncomputable abbrev slQuotHom (J : Set (Fin t.rank)) :
    D.chevalleyHopfAlgebra K →ₐc[K] D.parabolicHopfAlgebra K J :=
  (CommHopfAlgCat.mkQuotient (D.chevalleyHopfAlgebra K) (D.parabolicHopfIdeal K J)).hom

/-- Coordinate morphism dual to `(a, p₀, p₁, p₂, s) ↦ (a p₀, a w₀ p₁, a u₀ x_{γ₁}(s) p₂)`. -/
private noncomputable def sliceHom (J : Set (Fin t.rank))
    (u₀ : D.points K) (γ₁ : Fin t.numRoots) :
    hopfPow K (D.chevalleyHopfAlgebra K) 3 →ₐ[K] sliceDomain D K J :=
  let Q := D.chevalleyHopfAlgebra K
  let B := sliceDomain D K J
  let ptG : WithConv (Q →ₐ[K] B) := toConv (slInclG D K J).toAlgHom
  let ptP (j : Fin 3) : WithConv (Q →ₐ[K] B) :=
    toConv ((slInclP D K J j).comp (slQuotHom D K J)).toAlgHom
  let ptW0 : WithConv (Q →ₐ[K] B) :=
    AlgHom.mapValue (Algebra.ofId K B) ((D.chevalleyPointsMulEquiv K).symm (longestWeylPoint D K))
  let ptU0 : WithConv (Q →ₐ[K] B) :=
    AlgHom.mapValue (Algebra.ofId K B) ((D.chevalleyPointsMulEquiv K).symm u₀)
  let ptX1 : WithConv (Q →ₐ[K] B) :=
    toConv ((slInclGA D K J).comp (D.rootSubgroupBaseChangeMap K γ₁).hom).toAlgHom
  let slot : Fin 3 → (Q →ₐ[K] B) :=
    Fin.cons (ptG * ptP 0).ofConv
      (Fin.cons (ptG * ptW0 * ptP 1).ofConv
        (fun _ ↦ (ptG * ptU0 * ptX1 * ptP 2).ofConv))
  hopfPowLift slot

private theorem mapDomain_comp_sliceHom {J : Set (Fin t.rank)}
    (u₀ : D.points K) (γ₁ : Fin t.numRoots)
    (y : WithConv (sliceDomain D K J →ₐ[K] K)) :
    let a := D.chevalleyPointsMulEquiv K (BialgHom.mapDomain (slInclG D K J) y)
    let p (j : Fin 3) := D.chevalleyPointsMulEquiv K
      (BialgHom.mapDomain ((slInclP D K J j).comp (slQuotHom D K J)) y)
    let s : K := Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv
      (BialgHom.mapDomain (slInclGA D K J) y))
    pointsAEquiv D K 3 (toConv (y.ofConv.comp (sliceHom D K J u₀ γ₁))) =
      Fin.cons (a * p 0)
        (Fin.cons (a * longestWeylPoint D K * p 1)
          (fun _ ↦ a * (u₀ * D.rootSubgroupPoints γ₁ K (Multiplicative.ofAdd s)) * p 2)) := by
  let Q := D.chevalleyHopfAlgebra K
  let B := sliceDomain D K J
  have hslot (j : Fin 3) :
      pointsAEquiv D K 3 (toConv (y.ofConv.comp (sliceHom D K J u₀ γ₁))) j =
        D.chevalleyPointsMulEquiv K
          (toConv ((y.ofConv.comp (sliceHom D K J u₀ γ₁)).comp (hopfPowIn K Q j).toAlgHom)) := by
    rw [pointsAEquiv_apply]
    congr 1
    apply WithConv.ext; apply AlgHom.ext; intro x
    simp only [BialgHom.mapDomain_apply]
    rfl
  funext j
  rw [hslot j]
  have hcomp_in : (y.ofConv.comp (sliceHom D K J u₀ γ₁)).comp (hopfPowIn K Q j).toAlgHom =
      y.ofConv.comp ((sliceHom D K J u₀ γ₁).comp (hopfPowIn K Q j).toAlgHom) := by
    ext x; rfl
  rw [hcomp_in, sliceHom, hopfPowLift_comp_hopfPowIn]
  have hmv (f : WithConv (Q →ₐ[K] B)) :
      toConv (y.ofConv.comp f.ofConv) = AlgHom.mapValue (H := Q) y.ofConv f := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    simp [AlgHom.mapValue_apply]
  have hmv_bialg (f : Q →ₐc[K] B) :
      AlgHom.mapValue (H := Q) y.ofConv (toConv f.toAlgHom) = BialgHom.mapDomain f y := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    simp [AlgHom.mapValue_apply, BialgHom.mapDomain_apply]
  have hmv_const (pt : D.points K) :
      AlgHom.mapValue (H := Q) y.ofConv
        (AlgHom.mapValue (Algebra.ofId K B) ((D.chevalleyPointsMulEquiv K).symm pt)) =
        (D.chevalleyPointsMulEquiv K).symm pt := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, Algebra.ofId_apply]
    rw [AlgHom.commutes]
    rfl
  refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun _ ↦ ?_) j') j
  · simp only [Fin.cons_zero]
    rw [hmv, map_mul, map_mul, hmv_bialg, hmv_bialg]
  · simp only [Fin.cons_succ, Fin.cons_zero]
    rw [hmv]
    simp only [map_mul, hmv_bialg]
    congr 2
    rw [show y.ofConv.mapValue ((Algebra.ofId K _).mapValue
          ((D.chevalleyPointsMulEquiv K).symm (longestWeylPoint D K))) =
        (D.chevalleyPointsMulEquiv K).symm (longestWeylPoint D K) from
          hmv_const (longestWeylPoint D K),
      MulEquiv.apply_symm_apply]
  · simp only [Fin.cons_succ]
    rw [hmv]
    simp only [map_mul, hmv_bialg]
    congr 1
    rw [mul_assoc]
    congr 1
    congr 1
    · rw [show y.ofConv.mapValue ((Algebra.ofId K _).mapValue
            ((D.chevalleyPointsMulEquiv K).symm u₀)) =
          (D.chevalleyPointsMulEquiv K).symm u₀ from hmv_const u₀,
        MulEquiv.apply_symm_apply]
    · rw [mapDomain_comp]
      exact (D.chevalleyPointsMulEquiv_rootSubgroupBaseChangeMap K γ₁ _).trans
        (congrArg (D.rootSubgroupPoints γ₁ K) (ofAdd_toAdd _).symm)

private theorem sl_mapValue_one_bialg {H B : Type u} [CommRing H] [HopfAlgebra K H]
    [CommRing B] [HopfAlgebra K B] (f : H →ₐc[K] B) :
    AlgHom.mapValue (H := H) (1 : WithConv (B →ₐ[K] K)).ofConv (toConv f.toAlgHom) = 1 := by
  apply WithConv.ext; apply AlgHom.ext; intro x
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom,
    AlgHom.convOne_apply]
  exact CoalgHomClass.counit_comp_apply f x

private theorem sl_mapValue_dualPoint_bialg {H B : Type u} [CommRing H] [HopfAlgebra K H]
    [CommRing B] [HopfAlgebra K B] (f : H →ₐc[K] B)
    (dB : Derivation K B (Bialgebra.CounitAlgebra K B K)) :
    AlgHom.mapValue (H := H) (dualPoint dB).ofConv (toConv f.toAlgHom) =
      dualPoint (derivationComp (B := K) f dB) := by
  rw [← mapDomain_dualPoint]
  apply WithConv.ext; apply AlgHom.ext; intro x
  simp [AlgHom.mapValue_apply, BialgHom.mapDomain_apply]

private theorem sl_dualPoint_conj_mul {H : Type u} [CommRing H] [HopfAlgebra K H]
    (w : WithConv (H →ₐ[K] K))
    (d₁ d₂ : Derivation K H (Bialgebra.CounitAlgebra K H K)) :
    AlgHom.mapValue (Algebra.ofId K (DualNumber K)) w⁻¹ *
        (dualPoint d₁ * AlgHom.mapValue (Algebra.ofId K (DualNumber K)) w * dualPoint d₂) =
      dualPoint (Derivation.adDerivation K (toCounitPoint w⁻¹) d₁ + d₂) := by
  have hinv : AlgHom.mapValue (Algebra.ofId K (DualNumber K)) w =
      (AlgHom.mapValue (Algebra.ofId K (DualNumber K)) w⁻¹)⁻¹ := by
    rw [map_inv, inv_inv]
  rw [← mul_assoc, ← mul_assoc, hinv, constDual_mul_dualPoint_mul_inv, dualPoint_mul_dualPoint]

private theorem sl_dualPoint_conj_mul_mul {H : Type u} [CommRing H] [HopfAlgebra K H]
    (w : WithConv (H →ₐ[K] K))
    (d₁ d₂ d₃ : Derivation K H (Bialgebra.CounitAlgebra K H K)) :
    AlgHom.mapValue (Algebra.ofId K (DualNumber K)) w⁻¹ *
        (dualPoint d₁ * AlgHom.mapValue (Algebra.ofId K (DualNumber K)) w *
          dualPoint d₂ * dualPoint d₃) =
      dualPoint (Derivation.adDerivation K (toCounitPoint w⁻¹) d₁ + d₂ + d₃) := by
  rw [mul_assoc (dualPoint d₁ * AlgHom.mapValue (Algebra.ofId K (DualNumber K)) w),
    dualPoint_mul_dualPoint, sl_dualPoint_conj_mul K w d₁ (d₂ + d₃), add_assoc]

private theorem dualPoint_derivationComp_sliceHom_slot {J : Set (Fin t.rank)}
    (u₀ : D.points K) (γ₁ : Fin t.numRoots)
    (dB : Derivation K (sliceDomain D K J) (Bialgebra.CounitAlgebra K (sliceDomain D K J) K))
    (j : Fin 3) :
    dualPoint (derivationComp (B := K) (hopfPowIn K (D.chevalleyHopfAlgebra K) j)
      (derivationPrecomp (translatedAlgHom (sliceHom D K J u₀ γ₁) 1)
        (counitAlgHom_comp_translatedAlgHom (sliceHom D K J u₀ γ₁) 1) dB)) =
      AlgHom.mapValue (Algebra.ofId K (DualNumber K))
        (AlgHom.mapValue (H := D.chevalleyHopfAlgebra K)
          (1 : WithConv (sliceDomain D K J →ₐ[K] K)).ofConv
          (toConv ((sliceHom D K J u₀ γ₁).comp
            (hopfPowIn K (D.chevalleyHopfAlgebra K) j).toAlgHom)))⁻¹ *
      AlgHom.mapValue (H := D.chevalleyHopfAlgebra K) (dualPoint dB).ofConv
        (toConv ((sliceHom D K J u₀ γ₁).comp
          (hopfPowIn K (D.chevalleyHopfAlgebra K) j).toAlgHom)) := by
  let Q := D.chevalleyHopfAlgebra K
  let B := sliceDomain D K J
  let φ := sliceHom D K J u₀ γ₁
  let φ_tr := translatedAlgHom φ 1
  let hφ_tr := counitAlgHom_comp_translatedAlgHom φ 1
  let pt0 : WithConv (hopfPow K Q 3 →ₐ[K] K) :=
    toConv ((1 : WithConv (B →ₐ[K] K)).ofConv.comp φ)
  rw [← mapDomain_dualPoint, ← comp_dualPoint φ_tr hφ_tr dB]
  have htr_eq : toConv ((dualPoint dB).ofConv.comp φ_tr) =
      AlgHom.mapValue (Algebra.ofId K (DualNumber K)) pt0⁻¹ *
        toConv ((dualPoint dB).ofConv.comp φ) := by
    have hL1 := HopfAlgebra.toConv_comp_leftTranslationAlgEquiv (1 : WithConv (B →ₐ[K] K))
      (dualPoint dB)
    rw [map_one, one_mul] at hL1
    have hL1' : (dualPoint dB).ofConv.comp
        (HopfAlgebra.leftTranslationAlgEquiv (1 : WithConv (B →ₐ[K] K))).toAlgHom =
        (dualPoint dB).ofConv := congrArg WithConv.ofConv hL1
    have hL2 := HopfAlgebra.toConv_comp_leftTranslationAlgEquiv pt0⁻¹
      (toConv ((dualPoint dB).ofConv.comp φ))
    rw [ofConv_toConv] at hL2
    dsimp only [φ_tr]
    rw [translatedAlgHom_eq φ 1, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hL1', hL2]
  rw [htr_eq, map_mul]
  congr 1
  · rw [map_inv, map_inv, map_inv]
    congr 1
    apply WithConv.ext; apply AlgHom.ext; intro x
    simp [pt0, φ, BialgHom.mapDomain_apply, AlgHom.mapValue_apply]
  · apply WithConv.ext; apply AlgHom.ext; intro x
    simp [φ, BialgHom.mapDomain_apply, AlgHom.mapValue_apply]

private theorem sl_mapValue_const_one {H B : Type u} [CommRing H] [HopfAlgebra K H]
    [CommRing B] [HopfAlgebra K B] (w : WithConv (H →ₐ[K] K)) :
    AlgHom.mapValue (H := H) (1 : WithConv (B →ₐ[K] K)).ofConv
      (AlgHom.mapValue (Algebra.ofId K B) w) = w := by
  apply WithConv.ext; apply AlgHom.ext; intro x
  simp [AlgHom.mapValue_apply]

private theorem sl_mapValue_const_dual {H B : Type u} [CommRing H] [HopfAlgebra K H]
    [CommRing B] [HopfAlgebra K B] (w : WithConv (H →ₐ[K] K))
    (dB : Derivation K B (Bialgebra.CounitAlgebra K B K)) :
    AlgHom.mapValue (H := H) (dualPoint dB).ofConv
      (AlgHom.mapValue (Algebra.ofId K B) w) =
      AlgHom.mapValue (Algebra.ofId K (DualNumber K)) w := by
  apply WithConv.ext; apply AlgHom.ext; intro x
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, Algebra.ofId_apply]
  rw [AlgHom.commutes]

private theorem derivationComp_sliceHom_slots {J : Set (Fin t.rank)}
    (u₀ : D.points K) (γ₁ : Fin t.numRoots)
    (dB : Derivation K (sliceDomain D K J) (Bialgebra.CounitAlgebra K (sliceDomain D K J) K)) :
    (derivationComp (B := K) (hopfPowIn K (D.chevalleyHopfAlgebra K) 0)
        (derivationPrecomp (translatedAlgHom (sliceHom D K J u₀ γ₁) 1)
          (counitAlgHom_comp_translatedAlgHom (sliceHom D K J u₀ γ₁) 1) dB) =
      derivationComp (B := K) (slInclG D K J) dB +
        derivationComp (B := K) ((slInclP D K J 0).comp (slQuotHom D K J)) dB) ∧
    (derivationComp (B := K) (hopfPowIn K (D.chevalleyHopfAlgebra K) 1)
        (derivationPrecomp (translatedAlgHom (sliceHom D K J u₀ γ₁) 1)
          (counitAlgHom_comp_translatedAlgHom (sliceHom D K J u₀ γ₁) 1) dB) =
      Derivation.adDerivation K
        (toCounitPoint ((D.chevalleyPointsMulEquiv K).symm (longestWeylPoint D K))⁻¹)
        (derivationComp (B := K) (slInclG D K J) dB) +
        derivationComp (B := K) ((slInclP D K J 1).comp (slQuotHom D K J)) dB) ∧
    (derivationComp (B := K) (hopfPowIn K (D.chevalleyHopfAlgebra K) 2)
        (derivationPrecomp (translatedAlgHom (sliceHom D K J u₀ γ₁) 1)
          (counitAlgHom_comp_translatedAlgHom (sliceHom D K J u₀ γ₁) 1) dB) =
      Derivation.adDerivation K
        (toCounitPoint ((D.chevalleyPointsMulEquiv K).symm u₀)⁻¹)
        (derivationComp (B := K) (slInclG D K J) dB) +
        derivationComp (B := K) ((slInclGA D K J).comp (D.rootSubgroupBaseChangeMap K γ₁).hom) dB +
        derivationComp (B := K) ((slInclP D K J 2).comp (slQuotHom D K J)) dB) := by
  refine ⟨?_, ?_, ?_⟩
  · have hslot : toConv ((sliceHom D K J u₀ γ₁).comp
          (hopfPowIn K (D.chevalleyHopfAlgebra K) 0).toAlgHom) =
        toConv (slInclG D K J).toAlgHom *
          toConv ((slInclP D K J 0).comp (slQuotHom D K J)).toAlgHom := by
      rw [sliceHom, hopfPowLift_comp_hopfPowIn, Fin.cons_zero, toConv_ofConv]
    apply dualPoint_injective
    rw [dualPoint_derivationComp_sliceHom_slot D K u₀ γ₁ dB 0, hslot]
    simp only [map_mul, sl_mapValue_one_bialg, mul_one, inv_one, map_one, one_mul,
      sl_mapValue_dualPoint_bialg, dualPoint_mul_dualPoint]
  · have hslot : toConv ((sliceHom D K J u₀ γ₁).comp
          (hopfPowIn K (D.chevalleyHopfAlgebra K) 1).toAlgHom) =
        toConv (slInclG D K J).toAlgHom *
          AlgHom.mapValue (Algebra.ofId K (sliceDomain D K J))
            ((D.chevalleyPointsMulEquiv K).symm (longestWeylPoint D K)) *
          toConv ((slInclP D K J 1).comp (slQuotHom D K J)).toAlgHom := by
      have h1 : (1 : Fin 3) = Fin.succ 0 := rfl
      rw [sliceHom, hopfPowLift_comp_hopfPowIn, h1, Fin.cons_succ, Fin.cons_zero, toConv_ofConv]
    apply dualPoint_injective
    rw [dualPoint_derivationComp_sliceHom_slot D K u₀ γ₁ dB 1, hslot]
    simp only [map_mul, sl_mapValue_one_bialg, one_mul, mul_one, sl_mapValue_const_one,
      sl_mapValue_const_dual, sl_mapValue_dualPoint_bialg]
    exact sl_dualPoint_conj_mul K ((D.chevalleyPointsMulEquiv K).symm (longestWeylPoint D K)) _ _
  · have hslot : toConv ((sliceHom D K J u₀ γ₁).comp
          (hopfPowIn K (D.chevalleyHopfAlgebra K) 2).toAlgHom) =
        toConv (slInclG D K J).toAlgHom *
          AlgHom.mapValue (Algebra.ofId K (sliceDomain D K J))
            ((D.chevalleyPointsMulEquiv K).symm u₀) *
          toConv ((slInclGA D K J).comp (D.rootSubgroupBaseChangeMap K γ₁).hom).toAlgHom *
          toConv ((slInclP D K J 2).comp (slQuotHom D K J)).toAlgHom := by
      have h2 : (2 : Fin 3) = Fin.succ (Fin.succ 0) := rfl
      rw [sliceHom, hopfPowLift_comp_hopfPowIn, h2, Fin.cons_succ, Fin.cons_succ, toConv_ofConv]
    apply dualPoint_injective
    rw [dualPoint_derivationComp_sliceHom_slot D K u₀ γ₁ dB 2, hslot]
    simp only [map_mul, sl_mapValue_one_bialg, one_mul, mul_one, sl_mapValue_const_one,
      sl_mapValue_const_dual, sl_mapValue_dualPoint_bialg]
    exact sl_dualPoint_conj_mul_mul K ((D.chevalleyPointsMulEquiv K).symm u₀) _ _ _

private noncomputable def sliceDerivEquiv (J : Set (Fin t.rank)) :
    Derivation K (sliceDomain D K J) (Bialgebra.CounitAlgebra K (sliceDomain D K J) K) ≃ₗ[K]
      (Derivation K (D.chevalleyHopfAlgebra K)
          (Bialgebra.CounitAlgebra K (D.chevalleyHopfAlgebra K) K) ×
        (Fin 3 → Derivation K (D.parabolicHopfAlgebra K J)
          (Bialgebra.CounitAlgebra K (D.parabolicHopfAlgebra K J) K))) × K :=
  ((Derivation.tensorProductLieEquiv (R := K) (B := K)
    (H₁ := domainHopfAlgebra D K J 3) (H₂ := slGaHopf K)).toLinearEquiv).trans
    (LinearEquiv.prodCongr
      (((Derivation.tensorProductLieEquiv (R := K) (B := K)
          (H₁ := D.chevalleyHopfAlgebra K)
          (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) 3)).toLinearEquiv).trans
        (LinearEquiv.prodCongr (LinearEquiv.refl K _)
          (hopfPowDerivEquiv K (D.parabolicHopfAlgebra K J) 3)))
      (AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)))

private theorem sliceDerivEquiv_G {J : Set (Fin t.rank)}
    (d : Derivation K (sliceDomain D K J) (Bialgebra.CounitAlgebra K (sliceDomain D K J) K)) :
    (sliceDerivEquiv D K J d).1.1 = derivationComp (B := K) (slInclG D K J) d := by
  let d1 := (Derivation.tensorProductLieEquiv (R := K) (B := K)
    (H₁ := domainHopfAlgebra D K J 3) (H₂ := slGaHopf K) d).1
  have hd1 : d1 = derivationComp (B := K) (slInclDom D K J) d :=
    congrArg Prod.fst (Derivation.tensorProductLieEquiv_apply (R := K) (B := K)
      (H₁ := domainHopfAlgebra D K J 3) (H₂ := slGaHopf K) d)
  have hfst : (sliceDerivEquiv D K J d).1.1 =
      (Derivation.tensorProductLieEquiv (R := K) (B := K) (H₁ := D.chevalleyHopfAlgebra K)
        (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) 3) d1).1 := rfl
  rw [hfst, congrArg Prod.fst (Derivation.tensorProductLieEquiv_apply (R := K) (B := K)
    (H₁ := D.chevalleyHopfAlgebra K) (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) 3) d1), hd1]
  exact Derivation.ext fun a ↦ by simp only [derivationComp_apply, slInclG]; rfl

private theorem sliceDerivEquiv_P {J : Set (Fin t.rank)}
    (d : Derivation K (sliceDomain D K J) (Bialgebra.CounitAlgebra K (sliceDomain D K J) K))
    (j : Fin 3) :
    (sliceDerivEquiv D K J d).1.2 j = derivationComp (B := K) (slInclP D K J j) d := by
  let d1 := (Derivation.tensorProductLieEquiv (R := K) (B := K)
    (H₁ := domainHopfAlgebra D K J 3) (H₂ := slGaHopf K) d).1
  have hd1 : d1 = derivationComp (B := K) (slInclDom D K J) d :=
    congrArg Prod.fst (Derivation.tensorProductLieEquiv_apply (R := K) (B := K)
      (H₁ := domainHopfAlgebra D K J 3) (H₂ := slGaHopf K) d)
  have hsnd : (sliceDerivEquiv D K J d).1.2 j =
      hopfPowDerivEquiv K (D.parabolicHopfAlgebra K J) 3
        (Derivation.tensorProductLieEquiv (R := K) (B := K) (H₁ := D.chevalleyHopfAlgebra K)
          (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) 3) d1).2 j := rfl
  rw [hsnd, congrArg Prod.snd (Derivation.tensorProductLieEquiv_apply (R := K) (B := K)
    (H₁ := D.chevalleyHopfAlgebra K) (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) 3) d1),
    hopfPowDerivEquiv_apply, hd1]
  exact Derivation.ext fun a ↦ by simp only [derivationComp_apply, slInclP]; rfl

private theorem sliceDerivEquiv_GA {J : Set (Fin t.rank)}
    (d : Derivation K (sliceDomain D K J) (Bialgebra.CounitAlgebra K (sliceDomain D K J) K)) :
    (sliceDerivEquiv D K J d).2 = AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)
      (derivationComp (B := K) (slInclGA D K J) d) := by
  have hga : (sliceDerivEquiv D K J d).2 =
      AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)
        (Derivation.tensorProductLieEquiv (R := K) (B := K)
          (H₁ := domainHopfAlgebra D K J 3) (H₂ := slGaHopf K) d).2 := rfl
  rw [hga, congrArg Prod.snd (Derivation.tensorProductLieEquiv_apply (R := K) (B := K)
    (H₁ := domainHopfAlgebra D K J 3) (H₂ := slGaHopf K) d)]

variable [IsAlgClosed K] [CharZero K]

private instance sliceDomain_finiteType (J : Set (Fin t.rank)) :
    Algebra.FiniteType K (sliceDomain D K J) :=
  Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K (domainHopfAlgebra D K J 3))
    (inferInstance : Algebra.FiniteType (domainHopfAlgebra D K J 3)
      (domainHopfAlgebra D K J 3 ⊗[K] slGaHopf K))

private instance sliceDomain_connected (J : Set (Fin t.rank)) :
    ConnectedSpace (PrimeSpectrum (sliceDomain D K J)) := by
  have hgc1 := (TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K
    (domainHopfAlgebra D K J 3)).mpr inferInstance
  have hgc2 := AdditiveGroup.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra K
  exact (TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K _).mp
    (TauCeti.geometricallyConnectedCommHopfAlgProperty.tensorProduct _ _ hgc1 hgc2)

private instance sliceDomain_isDomain (J : Set (Fin t.rank)) :
    IsDomain (sliceDomain D K J) :=
  isDomain_of_connectedSpace_charZero (sliceDomain D K J)

private theorem sl_rootSubgroup_tangent (γ : Fin t.numRoots) (c : K) :
    (chevalleyTangentEquiv D K).symm
        (derivationComp (B := K) (D.rootSubgroupBaseChangeMap K γ).hom
          ((AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)).symm c)) =
      c • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) := by
  let instLie : LieRing (_root_.Matrix (Fin D.dim) (Fin D.dim) K) := LieRing.ofAssociativeRing
  apply (chevalleyTangentEquiv D K).injective
  rw [LinearEquiv.apply_symm_apply]
  apply HopfIdeal.quotientLieHom_injective (B := K) (D.chevalleyHopfIdeal K)
  apply (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).injective
  change GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim _ =
    GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim _
  rw [GeneralLinear.tangentLieEquivMatrix_apply, GeneralLinear.tangentLieEquivMatrix_apply,
    tangentMatrix_quotientLieHom_chevalleyTangentEquiv, map_smul]
  have hsc : (AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)).symm c =
      c • (AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)).symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hsc, map_smul, map_smul, map_smul, tangentMatrix_quotientLieHom_rootSubgroupBaseChangeMap]

private theorem symm_chevalleyTangentEquiv_adDerivation (pt : D.points K)
    (X : K ⊗[ℚ] t.lieAlgebra ht) :
    (chevalleyTangentEquiv D K).symm
        (Derivation.adDerivation K
          (toCounitPoint ((D.chevalleyPointsMulEquiv K).symm pt)⁻¹)
          (chevalleyTangentEquiv D K X)) =
      adjointLieEquiv D K pt⁻¹ X := by
  apply (chevalleyTangentEquiv D K).injective
  rw [LinearEquiv.apply_symm_apply]
  have hpt : D.chevalleyPointsMulEquiv K ((D.chevalleyPointsMulEquiv K).symm pt)⁻¹ = pt⁻¹ := by
    rw [map_inv, MulEquiv.apply_symm_apply]
  rw [← hpt, chevalleyTangentEquiv_adjointLieEquiv]

private theorem sliceHom_eval_slots {J : Set (Fin t.rank)}
    (u₀ : D.points K) (γ₁ : Fin t.numRoots)
    (dB : Derivation K (sliceDomain D K J) (Bialgebra.CounitAlgebra K (sliceDomain D K J) K))
    (X : K ⊗[ℚ] t.lieAlgebra ht) (Ys : Fin 3 → K ⊗[ℚ] t.lieAlgebra ht) (c : K)
    (hdG : derivationComp (B := K) (slInclG D K J) dB = chevalleyTangentEquiv D K X)
    (hdP : ∀ j : Fin 3, (chevalleyTangentEquiv D K).symm
      (derivationComp (B := K) ((slInclP D K J j).comp (slQuotHom D K J)) dB) = Ys j)
    (hdX1 : derivationComp (B := K)
        ((slInclGA D K J).comp (D.rootSubgroupBaseChangeMap K γ₁).hom) dB =
      derivationComp (B := K) (D.rootSubgroupBaseChangeMap K γ₁).hom
        ((AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)).symm c)) :
    let φ_tr := translatedAlgHom (sliceHom D K J u₀ γ₁) 1
    let hφ_tr := counitAlgHom_comp_translatedAlgHom (sliceHom D K J u₀ γ₁) 1
    ((chevalleyTangentEquiv D K).symm
        (derivationComp (B := K) (hopfPowIn K (D.chevalleyHopfAlgebra K) 0)
          (derivationPrecomp φ_tr hφ_tr dB)) = X + Ys 0) ∧
    ((chevalleyTangentEquiv D K).symm
        (derivationComp (B := K) (hopfPowIn K (D.chevalleyHopfAlgebra K) 1)
          (derivationPrecomp φ_tr hφ_tr dB)) =
      adjointLieEquiv D K (longestWeylPoint D K)⁻¹ X + Ys 1) ∧
    ((chevalleyTangentEquiv D K).symm
        (derivationComp (B := K) (hopfPowIn K (D.chevalleyHopfAlgebra K) 2)
          (derivationPrecomp φ_tr hφ_tr dB)) =
      adjointLieEquiv D K u₀⁻¹ X + c • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ₁) + Ys 2) := by
  intro φ_tr hφ_tr
  obtain ⟨hs0, hs1, hs2⟩ := derivationComp_sliceHom_slots D K u₀ γ₁ dB
  refine ⟨?_, ?_, ?_⟩
  · rw [hs0, map_add, hdG, (chevalleyTangentEquiv D K).symm_apply_apply X, hdP 0]
  · rw [hs1, map_add, hdG, symm_chevalleyTangentEquiv_adDerivation, hdP 1]
  · rw [hs2, map_add, map_add, hdG, symm_chevalleyTangentEquiv_adDerivation, hdX1,
      sl_rootSubgroup_tangent, hdP 2]

private theorem exists_sliceDomain_deriv {J : Set (Fin t.rank)}
    (u₀ : D.points K) (γ₁ : Fin t.numRoots)
    (X : K ⊗[ℚ] t.lieAlgebra ht) (Ys : Fin 3 → K ⊗[ℚ] t.lieAlgebra ht)
    (hYs : ∀ j : Fin 3, Ys j ∈ parabolicLieSubalgebra t ht J K) (c : K) :
    let φ_tr := translatedAlgHom (sliceHom D K J u₀ γ₁) 1
    let hφ_tr := counitAlgHom_comp_translatedAlgHom (sliceHom D K J u₀ γ₁) 1
    ∃ dB : Derivation K (sliceDomain D K J) (Bialgebra.CounitAlgebra K (sliceDomain D K J) K),
      ((chevalleyTangentEquiv D K).symm
          (derivationComp (B := K) (hopfPowIn K (D.chevalleyHopfAlgebra K) 0)
            (derivationPrecomp φ_tr hφ_tr dB)) = X + Ys 0) ∧
      ((chevalleyTangentEquiv D K).symm
          (derivationComp (B := K) (hopfPowIn K (D.chevalleyHopfAlgebra K) 1)
            (derivationPrecomp φ_tr hφ_tr dB)) =
        adjointLieEquiv D K (longestWeylPoint D K)⁻¹ X + Ys 1) ∧
      ((chevalleyTangentEquiv D K).symm
          (derivationComp (B := K) (hopfPowIn K (D.chevalleyHopfAlgebra K) 2)
            (derivationPrecomp φ_tr hφ_tr dB)) =
        adjointLieEquiv D K u₀⁻¹ X + c • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ₁) + Ys 2) := by
  have hY_mem (j : Fin 3) :
      ∃ dPj : Derivation K (D.parabolicHopfAlgebra K J)
          (Bialgebra.CounitAlgebra K (D.parabolicHopfAlgebra K J) K),
        (chevalleyTangentEquiv D K).symm
          (derivationComp (B := K) (slQuotHom D K J) dPj) = Ys j := by
    have hmem : Ys j ∈ LinearMap.range ((chevalleyTangentEquiv D K).symm.toLinearMap.comp
        (derivationComp (B := K) (slQuotHom D K J))) := by
      rw [range_derivationComp_parabolic_eq D K J]
      exact hYs j
    exact hmem
  choose dP hdP using hY_mem
  let eB := sliceDerivEquiv D K J
  let dB := eB.symm ((chevalleyTangentEquiv D K X, dP), c)
  have hdG : derivationComp (B := K) (slInclG D K J) dB = chevalleyTangentEquiv D K X :=
    (sliceDerivEquiv_G D K dB).symm.trans
      (congrArg (fun p ↦ p.1.1) (eB.apply_symm_apply ((chevalleyTangentEquiv D K X, dP), c)))
  have hdP_eval (j : Fin 3) : derivationComp (B := K) (slInclP D K J j) dB = dP j :=
    (sliceDerivEquiv_P D K dB j).symm.trans
      (congrFun (congrArg (fun p ↦ p.1.2)
        (eB.apply_symm_apply ((chevalleyTangentEquiv D K X, dP), c))) j)
  have hdGA : derivationComp (B := K) (slInclGA D K J) dB =
      (AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)).symm c := by
    apply (AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (sliceDerivEquiv_GA D K dB).symm.trans
      (congrArg Prod.snd (eB.apply_symm_apply ((chevalleyTangentEquiv D K X, dP), c)))
  have hdP_comp (j : Fin 3) : (chevalleyTangentEquiv D K).symm
      (derivationComp (B := K) ((slInclP D K J j).comp (slQuotHom D K J)) dB) = Ys j := by
    have h1 : derivationComp (B := K) ((slInclP D K J j).comp (slQuotHom D K J)) dB =
        derivationComp (B := K) (slQuotHom D K J) (dP j) := by
      rw [← hdP_eval j]
      exact Derivation.ext fun a ↦ by simp only [derivationComp_apply]; rfl
    rw [h1, hdP j]
  have hdX1 : derivationComp (B := K)
        ((slInclGA D K J).comp (D.rootSubgroupBaseChangeMap K γ₁).hom) dB =
      derivationComp (B := K) (D.rootSubgroupBaseChangeMap K γ₁).hom
        ((AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)).symm c) := by
    rw [← hdGA]
    exact Derivation.ext fun a ↦ by simp only [derivationComp_apply]; rfl
  exact ⟨dB, sliceHom_eval_slots D K u₀ γ₁ dB X Ys c hdG hdP_comp hdX1⟩

private theorem sliceHom_injective {J : Set (Fin t.rank)}
    (u₀ : D.points K) (γ₁ : Fin t.numRoots)
    (hslice : ∀ v : negUnipotentSubmodule t ht J K,
      ∃ (h : parabolicIntersectOpp D K J) (c : K),
        projNegUnipotent t ht J K (adjointLieEquiv D K u₀⁻¹ h.1) +
          c • projNegUnipotent t ht J K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ₁) = v) :
    Function.Injective (sliceHom D K J u₀ γ₁) := by
  classical
  let Q := D.chevalleyHopfAlgebra K
  let B := sliceDomain D K J
  let φ_tr := translatedAlgHom (sliceHom D K J u₀ γ₁) 1
  let hφ_tr := counitAlgHom_comp_translatedAlgHom (sliceHom D K J u₀ γ₁) 1
  rw [← injective_translatedAlgHom_iff (sliceHom D K J u₀ γ₁) 1]
  refine injective_of_injective_cotangent (hopfPow K Q 3) B φ_tr hφ_tr ?_
  rw [injective_cotangentMap_iff_surjective_derivationPrecomp]
  let eA : Derivation K (hopfPow K Q 3) (Bialgebra.CounitAlgebra K (hopfPow K Q 3) K)
      ≃ₗ[K] (Fin 3 → K ⊗[ℚ] t.lieAlgebra ht) :=
    (hopfPowDerivEquiv K Q 3).trans
      (LinearEquiv.piCongrRight fun _ ↦ (chevalleyTangentEquiv D K).symm)
  intro dA
  let Z := eA dA
  obtain ⟨y0, hy0, y1, hy1, h01⟩ :=
    exists_add_adjoint_longestWeylPoint_eq D K J
      (adjointLieEquiv D K (longestWeylPoint D K) (Z 1) - Z 0)
  let X0 := Z 0 + y0
  obtain ⟨h, c, hhc⟩ := hslice (projNegUnipotent t ht J K (Z 2 - adjointLieEquiv D K u₀⁻¹ X0))
  obtain ⟨hh_p, p1, hp1_p, hp1_eq⟩ := (mem_parabolicIntersectOpp_iff D K J h.1).mp h.2
  let X := X0 + h.1
  let Y0 := -y0 - h.1
  let Y1 := y1 - p1
  let Y2 := Z 2 - adjointLieEquiv D K u₀⁻¹ X - c • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ₁)
  have hY0 : Y0 ∈ parabolicLieSubalgebra t ht J K :=
    (parabolicLieSubalgebra t ht J K).sub_mem ((parabolicLieSubalgebra t ht J K).neg_mem hy0) hh_p
  have hY1 : Y1 ∈ parabolicLieSubalgebra t ht J K :=
    (parabolicLieSubalgebra t ht J K).sub_mem hy1 hp1_p
  have hY2 : Y2 ∈ parabolicLieSubalgebra t ht J K := by
    rw [← projNegUnipotent_eq_zero_iff K J]
    have hsplit : Y2 = (Z 2 - adjointLieEquiv D K u₀⁻¹ X0) -
        (adjointLieEquiv D K u₀⁻¹ h.1 + c • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ₁)) := by
      simp only [Y2, X, map_add]; abel
    rw [hsplit, map_sub, map_add (projNegUnipotent t ht J K),
      map_smul (projNegUnipotent t ht J K), hhc, sub_self]
  let Ys : Fin 3 → K ⊗[ℚ] t.lieAlgebra ht := Fin.cons Y0 (Fin.cons Y1 (fun _ ↦ Y2))
  have hYs : ∀ j : Fin 3, Ys j ∈ parabolicLieSubalgebra t ht J K := fun j ↦
    Fin.cases hY0 (fun j' ↦ Fin.cases hY1 (fun _ ↦ hY2) j') j
  obtain ⟨dB, hs0, hs1, hs2⟩ := exists_sliceDomain_deriv D K u₀ γ₁ X Ys hYs c
  refine ⟨dB, eA.injective (funext fun j ↦ ?_)⟩
  have heA_j : eA (derivationPrecomp φ_tr hφ_tr dB) j =
      (chevalleyTangentEquiv D K).symm (derivationComp (B := K) (hopfPowIn K Q j)
        (derivationPrecomp φ_tr hφ_tr dB)) := by
    simp only [eA, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
      hopfPowDerivEquiv_apply]
  rw [heA_j]
  dsimp only [Q, φ_tr, hφ_tr]
  have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj3 with rfl | rfl | rfl
  · rw [hs0]
    simp only [Ys, Fin.cons_zero, X, X0, Y0]
    abel
  · rw [hs1, show Ys 1 = Y1 from rfl]
    dsimp only [X, Y1]
    have hX0 : adjointLieEquiv D K (longestWeylPoint D K)⁻¹ X0 + y1 = Z 1 := by
      have h1 : X0 = adjointLieEquiv D K (longestWeylPoint D K) (Z 1 - y1) := by
        rw [map_sub]
        exact eq_sub_of_add_eq (by dsimp only [X0]; rw [add_assoc, h01]; abel)
      rw [h1, adjointLieEquiv_inv_apply, sub_add_cancel]
    have hh1 : adjointLieEquiv D K (longestWeylPoint D K)⁻¹ h.1 = p1 := by
      rw [← hp1_eq, adjointLieEquiv_inv_apply]
    rw [map_add, hh1]
    change _ = Z 1
    rw [← hX0]
    abel
  · rw [hs2, show Ys 2 = Y2 from rfl]
    dsimp only [Y2]
    change _ = Z 2
    abel

/-- **Codimension-one slice obstruction for generic 3-transitivity.**
For a Chevalley datum `D` of valid Dynkin type `t`, an algebraically closed field `K` of
characteristic zero, a simple-root subset `J : Set (Fin t.rank)`, a group element
`u₀ : D.points K`, and a root `γ₁ : Fin t.numRoots`, suppose:
1. every vector `v : negUnipotentSubmodule t ht J K` can be expressed as
   `projNegUnipotent t ht J K (adjointLieEquiv D K u₀⁻¹ h.1) +`
   `c • projNegUnipotent t ht J K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ₁)`
   for some `h : parabolicIntersectOpp D K J` and `c : K` (so the 1-parameter slice
   `s ↦ (1, w₀, u₀ * x_{γ₁}(s))` has surjective differential at `s = 0` and is dominant onto
   `(G / P_J)^3`); and
2. for every `s : K`, the map
   `h ↦ projNegUnipotent t ht J K (adjointLieEquiv D K (u₀ * x_{γ₁}(s))⁻¹ h.1)` from
   `parabolicIntersectOpp D K J` to `negUnipotentSubmodule t ht J K` is not surjective.

Then `D` is not generically 3-transitive on `G(K) / P_J(K)`
(`¬ IsGenericallyTransitiveOnFlag D K J 3`). -/
theorem not_isGenericallyTransitiveOnFlag_three_of_codimOne_slice {J : Set (Fin t.rank)}
    (u₀ : D.points K) (γ₁ : Fin t.numRoots)
    (hslice : ∀ v : negUnipotentSubmodule t ht J K,
      ∃ (h : parabolicIntersectOpp D K J) (c : K),
        projNegUnipotent t ht J K (adjointLieEquiv D K u₀⁻¹ h.1) +
          c • projNegUnipotent t ht J K ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ₁) = v)
    (hobst : ∀ s : K, ¬ Function.Surjective
      (fun h : parabolicIntersectOpp D K J ↦
        projNegUnipotent t ht J K
          (adjointLieEquiv D K
            (u₀ * D.rootSubgroupPoints γ₁ K (Multiplicative.ofAdd s))⁻¹ h.1))) :
    ¬ IsGenericallyTransitiveOnFlag D K J 3 := by
  intro hgen
  let A := hopfPow K (D.chevalleyHopfAlgebra K) 3
  let B0 := domainHopfAlgebra D K J 3
  let B := sliceDomain D K J
  obtain ⟨g, hinj⟩ :=
    (isGenericallyTransitiveOnFlag_iff_exists_injective_psiAlgHom D K J 3).mp hgen
  obtain ⟨y0, hcot⟩ := exists_point_injective_cotangent_of_injective A B0 (psiAlgHom D K J g) hinj
  have hsurj_g : IsSurjectiveAdjoint D K J g :=
    (injective_cotangent_translated_psiAlgHom_iff D K g y0).mp hcot
  obtain ⟨a, ha_ne, hcov⟩ :=
    (injective_iff_exists_nonempty_basicOpen_subset_range_points A B0 (psiAlgHom D K J g)).mp hinj
  have hba_ne : sliceHom D K J u₀ γ₁ a ≠ 0 := fun h0 ↦
    ha_ne ((sliceHom_injective D K u₀ γ₁ hslice) (h0.trans (map_zero _).symm))
  obtain ⟨y, hya⟩ := TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k := K) (K := K) hba_ne
  let yC : WithConv (B →ₐ[K] K) := toConv y
  let aPt := D.chevalleyPointsMulEquiv K (BialgHom.mapDomain (slInclG D K J) yC)
  let pPt (j : Fin 3) := D.chevalleyPointsMulEquiv K
    (BialgHom.mapDomain ((slInclP D K J j).comp (slQuotHom D K J)) yC)
  let s : K := Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv
    (BialgHom.mapDomain (slInclGA D K J) yC))
  have hp_mem (j : Fin 3) : pPt j ∈ D.standardParabolic K J := by
    rw [← D.map_quotientPointsSubgroup_parabolicHopfIdeal K J]
    exact ⟨BialgHom.mapDomain ((slInclP D K J j).comp (slQuotHom D K J)) yC,
      ⟨BialgHom.mapDomain (slInclP D K J j) yC, (mapDomain_comp (slQuotHom D K J) _ yC).symm⟩, rfl⟩
  let hPt : Fin 3 → D.points K := pointsAEquiv D K 3 (toConv (y.comp (sliceHom D K J u₀ γ₁)))
  have hz_cov :
      ∃ y' : B0 →ₐ[K] K, y'.comp (psiAlgHom D K J g) = y.comp (sliceHom D K J u₀ γ₁) :=
    hcov (y.comp (sliceHom D K J u₀ γ₁)) hya
  have horb : (fun j ↦ (hPt j : D.points K ⧸ D.standardParabolic K J)) ∈
      MulAction.orbit (D.points K) (fun j ↦ (g j : D.points K ⧸ D.standardParabolic K J)) := by
    rw [← exists_comp_psiAlgHom_iff D K g hPt]
    obtain ⟨y', hy'⟩ := hz_cov
    refine ⟨y', ?_⟩
    have hEq : ((pointsAEquiv D K 3).symm hPt).ofConv = y.comp (sliceHom D K J u₀ γ₁) := by
      simp [hPt]
    rwa [hEq]
  obtain ⟨cG, hcG⟩ := horb
  have hcoset (j : Fin 3) : ∃ qj ∈ D.standardParabolic K J, hPt j = cG * g j * qj := by
    have hj := congrFun hcG j
    change ((cG * g j : D.points K) : D.points K ⧸ D.standardParabolic K J) =
      (hPt j : D.points K ⧸ D.standardParabolic K J) at hj
    rw [QuotientGroup.eq] at hj
    refine ⟨(cG * g j)⁻¹ * hPt j, hj, ?_⟩
    group
  choose qPt hq_mem hq_eq using hcoset
  let u_s : D.points K := u₀ * D.rootSubgroupPoints γ₁ K (Multiplicative.ofAdd s)
  let tup : Fin 3 → D.points K :=
    Fin.cons (α := fun _ ↦ D.points K) 1
      (Fin.cons (α := fun _ ↦ D.points K) (longestWeylPoint D K) (fun _ ↦ u_s))
  have hPt_eq (j : Fin 3) : hPt j = aPt * tup j * pPt j := by
    have hmap := mapDomain_comp_sliceHom D K u₀ γ₁ yC
    have hj := congrFun hmap j
    change hPt j = _ at hj
    rw [hj]
    refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun k ↦ ?_) j') j
    · simp only [tup, Fin.cons_zero, mul_one]; rfl
    · simp only [tup, Fin.cons_succ, Fin.cons_zero]; rfl
    · fin_cases k; simp only [tup, Fin.cons_succ]; rfl
  have hsurj_tup : IsSurjectiveAdjoint D K J tup := by
    have hsurj_h : IsSurjectiveAdjoint D K J (fun j ↦ aPt * tup j * pPt j) := by
      have h1 : (fun j ↦ aPt * tup j * pPt j) = fun j ↦ (cG * g j) * qPt j :=
        funext fun j ↦ (hPt_eq j).symm.trans (hq_eq j)
      rw [h1, isSurjectiveAdjoint_right_mul D K _ qPt hq_mem, isSurjectiveAdjoint_left_mul]
      exact hsurj_g
    rwa [isSurjectiveAdjoint_right_mul D K _ pPt hp_mem, isSurjectiveAdjoint_left_mul] at hsurj_h
  have hsurj_s :=
    (isSurjectiveAdjoint_cons_one_longest_iff K D J (fun _ : Fin 1 ↦ u_s)).mp hsurj_tup
  apply hobst s
  intro v
  obtain ⟨h, hh⟩ := hsurj_s (fun _ : Fin 1 ↦ v)
  exact ⟨h, congrFun hh 0⟩

end CodimOneSlice

/-! ### Section 2: Calibrated Shell-Root Exponential Bridge -/

private theorem sl_rat_half_smul_eq_half_smul (K : Type u) [Field K] [CharZero K]
    {M : Type*} [AddCommGroup M] [Module K M] (hM : Module ℚ M) (v : M) :
    @HSMul.hSMul ℚ M M (@instHSMul ℚ M hM.toDistribMulAction.toSMul) (2⁻¹ : ℚ) v =
      (2⁻¹ : K) • v := by
  let instMod : Module ℚ M := hM
  apply smul_right_injective M (two_ne_zero : (2 : K) ≠ 0)
  dsimp only
  have h2K : (2 : K) • ((2⁻¹ : ℚ) • v) = (2 : ℕ) • ((2⁻¹ : ℚ) • v) := by
    rw [← Nat.cast_smul_eq_nsmul K 2]; norm_num
  have h2Q : (2 : ℕ) • ((2⁻¹ : ℚ) • v) = v := by
    rw [← Nat.cast_smul_eq_nsmul ℚ 2, smul_smul]; norm_num
  rw [h2K, h2Q, smul_smul]; norm_num

section CalibratedShellExp

variable {t : DynkinType} {ht : t.Valid}
variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

/-- For an algebraically closed field `K` of characteristic zero, a valid Dynkin type `t`, and a
positive-definite integer matrix `B : Matrix (Fin t.rank) (Fin t.rank) ℤ` with even diagonal,
`B i i = 2`, nonpositive off-diagonal entries `B i j ≤ 0` (`i ≠ j`), and `t.cartanMatrixᵀ = B`,
every norm-2 shell root `a : B.normTwoShell` admits a root `γ : Fin t.numRoots` with matching
simple-root coordinates `rootCoord t ht γ i = a.1 i` for all `i : Fin t.rank` and a nonzero
calibration scalar `c : Kˣ` such that
`shellLieEquivOfCartan K B hdiag hoff hCM ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) =`
`(c : K) • shellRoot B K a`. -/
theorem exists_chevalleySystem_eq_smul_shellRoot
    (B : _root_.Matrix (Fin t.rank) (Fin t.rank) ℤ)
    [hB : Fact B.PosDef] [hev : Fact (∀ i, Even (B i i))]
    (hdiag : ∀ i, B i i = 2) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hCM : t.cartanMatrixᵀ = B) (a : B.normTwoShell) :
    ∃ (γ : Fin t.numRoots) (c : Kˣ),
      (∀ i : Fin t.rank, rootCoord t ht γ i = a.1 i) ∧
      shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM
        ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) = (c : K) • shellRoot B K a := by
  let φ := shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM
  let b := (chevalleyLieBasis t ht).baseChange K
  let x : K ⊗[ℚ] t.lieAlgebra ht := φ.symm (shellRoot B K a)
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have h1 := congrArg φ h0
    rw [show φ x = shellRoot B K a from φ.apply_symm_apply _, map_zero, shellRoot_def,
      ← shellBasis_inr] at h1
    exact (shellBasis B K).ne_zero (.inr a) h1
  have hx_grade (i : Fin t.rank) : x ∈ gradeSubmodule t ht i (a.1 i) K := by
    rw [shell_mem_gradeSubmodule_iff K (ht := ht) B hdiag hoff hCM i (a.1 i) x]
    dsimp only [x]
    rw [LieEquiv.apply_symm_apply]
    refine ⟨fun _ j ↦ shellBasis_repr_shellRoot_inl B K a j, fun c hc ↦ ?_⟩
    rw [shellBasis_repr_shellRoot_inr]
    have hne : a ≠ c := fun heq ↦ hc (by rw [heq])
    simp [hne]
  have ha_ne0 : ∃ i₀ : Fin t.rank, a.1 i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact _root_.Matrix.ne_zero_of_mem_normTwoShell a.2 (funext hall)
  obtain ⟨i₀, hi₀⟩ := ha_ne0
  have hcart0 (j : Fin t.rank) : b.repr x (.inl j) = 0 :=
    ((mem_gradeSubmodule_iff K i₀ (a.1 i₀) x).mp (hx_grade i₀)).1 hi₀ j
  have hex : ∃ γ : Fin t.numRoots, b.repr x (.inr γ) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx_ne
    apply b.repr.injective
    ext (j | γ)
    · exact hcart0 j
    · exact hall γ
  obtain ⟨γ, hγ_ne⟩ := hex
  have hcoord (i : Fin t.rank) : rootCoord t ht γ i = a.1 i := by
    by_contra hne
    exact hγ_ne (((mem_gradeSubmodule_iff K i (a.1 i) x).mp (hx_grade i)).2 γ hne)
  have huniq (γ' : Fin t.numRoots) (hγ' : γ' ≠ γ) : b.repr x (.inr γ') = 0 := by
    by_contra hne0
    have hcoord' (i : Fin t.rank) : rootCoord t ht γ' i = a.1 i := by
      by_contra hne
      exact hne0 (((mem_gradeSubmodule_iff K i (a.1 i) x).mp (hx_grade i)).2 γ' hne)
    have hroot_eq : (t.rationalRootSystem ht).root γ' = (t.rationalRootSystem ht).root γ := by
      rw [root_eq_sum_rootCoord t ht γ', root_eq_sum_rootCoord t ht γ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoord' i, hcoord i]
    exact hγ' ((t.rationalRootSystem ht).root.injective hroot_eq)
  have hx_eq : x = b.repr x (.inr γ) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [Finset.sum_eq_single (.inr γ)]
    · simp [b, Module.Basis.baseChange_apply]
    · rintro (j | γ') _ hne
      · rw [hcart0 j, zero_smul]
      · rw [huniq γ' (fun h ↦ hne (congrArg Sum.inr h)), zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  let c : Kˣ := Units.mk0 (b.repr x (.inr γ))⁻¹ (inv_ne_zero hγ_ne)
  refine ⟨γ, c, hcoord, ?_⟩
  have h1 := congrArg (fun z ↦ (b.repr x (.inr γ))⁻¹ • φ z) hx_eq
  rw [show φ x = shellRoot B K a from φ.apply_symm_apply _, map_smul, smul_smul,
    inv_mul_cancel₀ hγ_ne, one_smul] at h1
  exact h1.symm

/-- Adjoint action of a calibrated root-subgroup element in shell coordinates.
Given an algebraically closed field `K` of characteristic zero, a Chevalley datum `D` of valid
Dynkin type `t`, a positive-definite even-diagonal integer matrix `B` with `B i i = 2`,
nonpositive off-diagonal entries, and `t.cartanMatrixᵀ = B`, let `φ := shellLieEquivOfCartan K B
hdiag hoff hCM`. If `a : B.normTwoShell`, `γ : Fin t.numRoots`, and `c : Kˣ` satisfy
`φ ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) = (c : K) • shellRoot B K a`, then for every `s : K`
and `x : K ⊗[ℚ] t.lieAlgebra ht`,
`φ (adjointLieEquiv D K (D.rootSubgroupPoints γ K (Multiplicative.ofAdd ((c⁻¹ : K) * s))) x)`
equals
`φ x + s • ⁅shellRoot B K a, φ x⁆ +`
`(2⁻¹ : K) • (s • ⁅shellRoot B K a, s • ⁅shellRoot B K a, φ x⁆⁆)`. -/
theorem shellLieEquiv_adjoint_rootSubgroup_eq (D : DynkinType.ChevalleyDatum t ht)
    (B : _root_.Matrix (Fin t.rank) (Fin t.rank) ℤ)
    [hB : Fact B.PosDef] [hev : Fact (∀ i, Even (B i i))]
    (hdiag : ∀ i, B i i = 2) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hCM : t.cartanMatrixᵀ = B) (a : B.normTwoShell)
    {γ : Fin t.numRoots} {c : Kˣ}
    (hφγ : shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM
      ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) = (c : K) • shellRoot B K a)
    (s : K) (x : K ⊗[ℚ] t.lieAlgebra ht) :
    let φ := shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM
    φ (adjointLieEquiv D K
        (D.rootSubgroupPoints γ K (Multiplicative.ofAdd ((c⁻¹ : K) * s))) x) =
      φ x + s • ⁅shellRoot B K a, φ x⁆ +
        (2⁻¹ : K) • (s • ⁅shellRoot B K a, s • ⁅shellRoot B K a, φ x⁆⁆) := by
  intro φ
  let hRL : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) := TauCeti.ratLieAlgebra K _
  let u : K := (c⁻¹ : K) * s
  let y : K ⊗[ℚ] t.lieAlgebra ht := u • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ)
  have hφy : φ y = s • shellRoot B K a := by
    rw [map_smul, hφγ, smul_smul]
    congr 1
    dsimp only [u]
    rw [mul_right_comm, inv_mul_cancel₀ c.ne_zero, one_mul]
  have h3 : ⁅y, ⁅y, ⁅y, x⁆⁆⁆ = 0 := by
    apply φ.injective
    change φ ⁅y, ⁅y, ⁅y, x⁆⁆⁆ = φ 0
    simp only [map_zero, LieEquiv.map_lie, hφy, smul_lie, lie_smul,
      shell_ad_root_cube_eq_zero B K a (φ x), smul_zero]
  have hnil : IsNilpotent (LieAlgebra.ad K (K ⊗[ℚ] t.lieAlgebra ht) y) :=
    isNilpotent_ad_smul_one_tmul_chevalleySystem t ht K γ u
  have hAd : adjointLieEquiv D K (D.rootSubgroupPoints γ K (Multiplicative.ofAdd u)) x =
      TauCeti.expAd (K := K) y hnil.exists_pow_apply_eq_zero x := by
    rw [← adjointAction_smul, adjointAction_rootSubgroupPoints]
    rfl
  rw [hAd, TauCeti.expAd_apply_of_lie_lie_lie_eq_zero _ h3,
    sl_rat_half_smul_eq_half_smul K hRL.toModule ⁅y, ⁅y, x⁆⁆]
  simp only [map_add, map_smul, LieEquiv.map_lie, hφy, smul_lie]

/-- Shifted inverse variant of `shellLieEquiv_adjoint_rootSubgroup_eq`.
Under the same hypotheses on `K`, `D`, `B`, `hdiag`, `hoff`, `hCM`, `a`, `γ`, `c`, and `hφγ`, for
any group element `u₀ : D.points K`, scalar `s : K`, and `x : K ⊗[ℚ] t.lieAlgebra ht`, setting
`φ := shellLieEquivOfCartan K B hdiag hoff hCM`, `τ := -((c : K) * s)`, and
`y := φ (adjointLieEquiv D K u₀⁻¹ x)`, we have
`φ (adjointLieEquiv D K (u₀ * D.rootSubgroupPoints γ K (Multiplicative.ofAdd s))⁻¹ x) =`
`y + τ • ⁅shellRoot B K a, y⁆ + (2⁻¹ : K) • (τ • ⁅shellRoot B K a, τ • ⁅shellRoot B K a, y⁆⁆)`. -/
theorem shellLieEquiv_adjoint_mul_rootSubgroup_inv_eq (D : DynkinType.ChevalleyDatum t ht)
    (B : _root_.Matrix (Fin t.rank) (Fin t.rank) ℤ)
    [hB : Fact B.PosDef] [hev : Fact (∀ i, Even (B i i))]
    (hdiag : ∀ i, B i i = 2) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hCM : t.cartanMatrixᵀ = B) (u₀ : D.points K) (a : B.normTwoShell)
    {γ : Fin t.numRoots} {c : Kˣ}
    (hφγ : shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM
      ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) = (c : K) • shellRoot B K a)
    (s : K) (x : K ⊗[ℚ] t.lieAlgebra ht) :
    let φ := shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM
    let τ : K := -((c : K) * s)
    let y := φ (adjointLieEquiv D K u₀⁻¹ x)
    φ (adjointLieEquiv D K
        (u₀ * D.rootSubgroupPoints γ K (Multiplicative.ofAdd s))⁻¹ x) =
      y + τ • ⁅shellRoot B K a, y⁆ +
        (2⁻¹ : K) • (τ • ⁅shellRoot B K a, τ • ⁅shellRoot B K a, y⁆⁆) := by
  intro φ τ y
  have hinv : (u₀ * D.rootSubgroupPoints γ K (Multiplicative.ofAdd s))⁻¹ =
      D.rootSubgroupPoints γ K (Multiplicative.ofAdd ((c⁻¹ : K) * τ)) * u₀⁻¹ := by
    rw [mul_inv_rev]
    congr 1
    rw [← map_inv, ← ofAdd_neg]
    congr 2
    simp [τ]
  rw [hinv, adjointLieEquiv_mul]
  exact shellLieEquiv_adjoint_rootSubgroup_eq K D B hdiag hoff hCM a hφγ τ _

/-- Lifting any finite sequence of integer-step root exponentials in `CartanMatrix.E t.rank` to a
Chevalley group element.
For an algebraically closed field `K` of characteristic zero, a Chevalley datum `D` of valid Dynkin
type `t`, a positive-definite even-diagonal integer matrix `B` with `B i i = 2`, nonpositive
off-diagonal entries, `t.cartanMatrixᵀ = B`, and `B = CartanMatrix.E t.rank`, given any list
`steps : List (List ℤ × ℤ)` whose root vectors satisfy `eIsRoot t.rank p.1 = true`, there exists
`u : D.points K` such that for every valid `x : ShellSpec` (`x.Valid t.rank = true`), letting
`φ := shellLieEquivOfCartan K B hdiag hoff hCM`,
`φ (adjointLieEquiv D K u (φ.symm (evalShellK K B x)))` equals
`evalShellK K B (steps.foldl (fun acc p ↦ expAdRootSpec t.rank p.1 p.2 acc) x)`. -/
theorem exists_point_adjoint_eq_foldl_expAdRootSpec (D : DynkinType.ChevalleyDatum t ht)
    (B : _root_.Matrix (Fin t.rank) (Fin t.rank) ℤ)
    [hB : Fact B.PosDef] [hev : Fact (∀ i, Even (B i i))]
    (hdiag : ∀ i, B i i = 2) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hCM : t.cartanMatrixᵀ = B) (hBE : B = CartanMatrix.E t.rank)
    (steps : List (List ℤ × ℤ))
    (hsteps : steps.all (fun p ↦ eIsRoot t.rank p.1) = true) :
    ∃ u : D.points K, ∀ x : ShellSpec, x.Valid t.rank = true →
      let φ := shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM
      φ (adjointLieEquiv D K u (φ.symm (evalShellK K B x))) =
        evalShellK K B (steps.foldl (fun acc p ↦ expAdRootSpec t.rank p.1 p.2 acc) x) := by
  subst hBE
  induction steps with
  | nil =>
    refine ⟨1, fun x _ ↦ ?_⟩
    dsimp only [List.foldl_nil]
    rw [adjointLieEquiv_one, LieEquiv.apply_symm_apply]
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hsteps
    obtain ⟨hp_root, hrest⟩ := hsteps
    obtain ⟨u_rest, hu_rest⟩ := ih hrest
    let ra : (CartanMatrix.E t.rank).normTwoShell :=
      ⟨vecOfList t.rank p.1, ((eIsRoot_eq_true_iff t.rank p.1).mp hp_root).2⟩
    obtain ⟨γ, c, _, hφγ⟩ := exists_chevalleySystem_eq_smul_shellRoot K (ht := ht)
      (CartanMatrix.E t.rank) hdiag hoff hCM ra
    let g : D.points K := D.rootSubgroupPoints γ K (Multiplicative.ofAdd ((c⁻¹ : K) * (p.2 : K)))
    refine ⟨u_rest * g, fun x hx ↦ ?_⟩
    dsimp only [List.foldl_cons]
    let φ := shellLieEquivOfCartan K (ht := ht) (CartanMatrix.E t.rank) hdiag hoff hCM
    have hg : adjointLieEquiv D K g (φ.symm (evalShellK K (CartanMatrix.E t.rank) x)) =
        φ.symm (evalShellK K (CartanMatrix.E t.rank) (expAdRootSpec t.rank p.1 p.2 x)) := by
      apply φ.injective
      change φ (adjointLieEquiv D K g (φ.symm (evalShellK K (CartanMatrix.E t.rank) x))) =
        φ (φ.symm (evalShellK K (CartanMatrix.E t.rank) (expAdRootSpec t.rank p.1 p.2 x)))
      rw [LieEquiv.apply_symm_apply,
        shellLieEquiv_adjoint_rootSubgroup_eq K D (CartanMatrix.E t.rank) hdiag hoff hCM ra hφγ
          (p.2 : K),
        LieEquiv.apply_symm_apply]
      exact (evalShellK_expAdRootSpec K hp_root p.2 hx).symm
    rw [adjointLieEquiv_mul, hg]
    exact hu_rest (expAdRootSpec t.rank p.1 p.2 x) (expAdRootSpec_valid hp_root p.2 hx)

/-- Inverse-point variant of `exists_point_adjoint_eq_foldl_expAdRootSpec`.
Under the same hypotheses on `K`, `D`, `B`, `hdiag`, `hoff`, `hCM`, `hBE`
(`B = CartanMatrix.E t.rank`), and `steps` (`steps.all (fun p ↦ eIsRoot t.rank p.1) = true`),
there exists `u₀ : D.points K` such that for every valid `x : ShellSpec`
(`x.Valid t.rank = true`), letting `φ := shellLieEquivOfCartan K B hdiag hoff hCM`,
`φ (adjointLieEquiv D K u₀⁻¹ (φ.symm (evalShellK K B x)))` equals
`evalShellK K B (steps.foldl (fun acc p ↦ expAdRootSpec t.rank p.1 p.2 acc) x)`. -/
theorem exists_point_inv_adjoint_eq_foldl_expAdRootSpec (D : DynkinType.ChevalleyDatum t ht)
    (B : _root_.Matrix (Fin t.rank) (Fin t.rank) ℤ)
    [hB : Fact B.PosDef] [hev : Fact (∀ i, Even (B i i))]
    (hdiag : ∀ i, B i i = 2) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hCM : t.cartanMatrixᵀ = B) (hBE : B = CartanMatrix.E t.rank)
    (steps : List (List ℤ × ℤ))
    (hsteps : steps.all (fun p ↦ eIsRoot t.rank p.1) = true) :
    ∃ u₀ : D.points K, ∀ x : ShellSpec, x.Valid t.rank = true →
      let φ := shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM
      φ (adjointLieEquiv D K u₀⁻¹ (φ.symm (evalShellK K B x))) =
        evalShellK K B (steps.foldl (fun acc p ↦ expAdRootSpec t.rank p.1 p.2 acc) x) := by
  obtain ⟨v, hv⟩ := exists_point_adjoint_eq_foldl_expAdRootSpec K D B hdiag hoff hCM hBE steps
    hsteps
  exact ⟨v⁻¹, fun x hx ↦ by simpa only [inv_inv] using hv x hx⟩

end CalibratedShellExp

/-! ### Section 3: Sparse Integer Preimage Surjectivity Helper -/

section SparsePreimages

/-- **Sparse integer preimage surjectivity criterion.**
Over a field `K` of characteristic zero (`[Field K] [CharZero K]`), let `f : M →ₗ[K] V` be a
`K`-linear map and `vs : Fin d → V` a family spanning `V` (`Submodule.span K (Set.range vs) = ⊤`).
If every `vs k` admits `x : M` and a nonzero integer `den : ℤ` (`den ≠ 0`) with
`f x = (den : K) • vs k`, then `f` is surjective. -/
theorem surjective_of_shellPreimages {K : Type u} [Field K] [CharZero K]
    {M V : Type*} [AddCommGroup M] [Module K M] [AddCommGroup V] [Module K V]
    {d : ℕ} (f : M →ₗ[K] V) (vs : Fin d → V)
    (hspan : Submodule.span K (Set.range vs) = ⊤)
    (hpre : ∀ k : Fin d, ∃ (x : M) (den : ℤ), den ≠ 0 ∧ f x = (den : K) • vs k) :
    Function.Surjective f := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  obtain ⟨x, den, hden, hx⟩ := hpre k
  refine ⟨(den : K)⁻¹ • x, ?_⟩
  have hdenK : (den : K) ≠ 0 := by exact_mod_cast hden
  rw [map_smul, hx, smul_smul, inv_mul_cancel₀ hdenK, one_smul]

end SparsePreimages

end TauCeti.PopovProof
