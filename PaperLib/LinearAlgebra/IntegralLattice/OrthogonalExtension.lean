/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Submodule.Saturation
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.OrthogonalGroup
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction

import PaperLib.LinearAlgebra.IntegralLattice.Divisibility
import PaperLib.LinearAlgebra.IntegralLattice.Gluing.Stabilizer
import TauCeti.LinearAlgebra.IntegralLattice.Index

/-!
# Orthogonal Extensions and Unimodular Algebraic-Lattice Index Formula

For a nondegenerate integral lattice `M` and a nondegenerate sublattice `S ≤ M` with orthogonal
complement `T := M.integralForm.orthogonal S`, every discriminant-kernel isometry
`g ∈ Isometry.discriminantKernel (M.restrict T)` lifts uniquely to a self-isometry of `M` fixing
`S` pointwise and acting as `g` on `T`, yielding the injective group homomorphism
`PaperLib.IntegralLattice.unimodularOrthogonalLiftHom`.

For any sublattice `N ≤ M` and submodule `Q ≤ M.restrict N`,
`PaperLib.IntegralLattice.embedRestrictSubmodule M N Q ≤ M` embeds `Q` back into `M` compatibly
with lattice operations, saturation, orthogonal complements, and nested restriction. Applied to a
unimodular lattice `M`, a non-isotropic vector `h : M`, and a primitive nondegenerate sublattice
`P ≤ L₀ := h^⊥_M` with orthogonal complement `K := P^⊥_{L₀}`, the embedded orthogonal complement
`A := P_M^⊥` equals `(Submodule.span ℤ {h} ⊔ K_M).saturation`, its index `[A : ⟨h⟩ ⊕ K_M]`
divides `|(h, h)|` and satisfies `[A : ⟨h⟩ ⊕ K_M]² * disc(P) = |(h, h)| * disc(K)`, and when
`[A : ⟨h⟩ ⊕ K_M] = 1`, `M.restrict A` splits isometrically as
`rankOne (M.integralNorm h) ⊥ ((M.restrict L₀).restrict K)`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.IntegralLattice.unimodularOrthogonalLiftHom`: injective extension homomorphism
  `Õ(M|_T) →* O(M)` fixing `S` pointwise and acting as `g` on `T`.
* `PaperLib.IntegralLattice.embedRestrictSubmodule`: embedded sublattice `Q_M ≤ M` of a submodule
  `Q ≤ M.restrict N`.
* `PaperLib.IntegralLattice.restrictEmbedRestrictSubmoduleIsometry`: canonical isometry
  `Isometry ((M.restrict N).restrict Q) (M.restrict (embedRestrictSubmodule M N Q))`.
* `PaperLib.IntegralLattice.restrictOrthogonalIsometryOfNatCardEqOne`: isometric splitting
  `M|_A ≃ rankOne (M.integralNorm h) ⊥ ((M.restrict L₀).restrict K)` when `[A : H_K] = 1`.

## Main results

* `PaperLib.IntegralLattice.unimodularOrthogonalLiftHom_apply_of_mem_left`,
  `PaperLib.IntegralLattice.unimodularOrthogonalLiftHom_apply_of_mem_right`,
  `PaperLib.IntegralLattice.unimodularOrthogonalLiftHom_injective`,
  `PaperLib.IntegralLattice.eq_unimodularOrthogonalLiftHom_of_apply`:
  action, injectivity, and uniqueness of discriminant-kernel orthogonal extensions.
* `PaperLib.IntegralLattice.mem_embedRestrictSubmodule_iff`,
  `PaperLib.IntegralLattice.coe_mem_embedRestrictSubmodule_iff`,
  `PaperLib.IntegralLattice.embedRestrictSubmodule_le`,
  `PaperLib.IntegralLattice.embedRestrictSubmodule_bot`,
  `PaperLib.IntegralLattice.embedRestrictSubmodule_top`,
  `PaperLib.IntegralLattice.embedRestrictSubmodule_mono`,
  `PaperLib.IntegralLattice.embedRestrictSubmodule_inf`,
  `PaperLib.IntegralLattice.embedRestrictSubmodule_sup`,
  `PaperLib.IntegralLattice.embedRestrictSubmodule_injective`,
  `PaperLib.IntegralLattice.embedRestrictSubmodule_orthogonal`,
  `PaperLib.IntegralLattice.isSaturated_embedRestrictSubmodule`,
  `PaperLib.IntegralLattice.restrictMap_restrictEmbedRestrictSubmoduleIsometry`:
  membership, order, lattice, primitivity, and orthogonal API for `embedRestrictSubmodule`.
* `PaperLib.IntegralLattice.orthogonal_map_eq_saturation_span_sup`,
  `PaperLib.IntegralLattice.natCard_quotient_span_sup_dvd_natAbs_integralNorm`,
  `PaperLib.IntegralLattice.natCard_quotient_span_sup_sq_mul_discriminant`,
  `PaperLib.IntegralLattice.natCard_quotient_span_sup_eq_one_or_natAbs`,
  `PaperLib.IntegralLattice.orthogonal_map_eq_span_sup_of_natCard_eq_one`:
  saturation identity, index divisibility, unimodular algebraic-lattice index formula, prime
  dichotomy, and splitting criterion.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, Math.
  USSR-Izv. 14 (1980), no. 1, 103–167, §§1.4–1.6.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, Ch. 4 & Ch. 15, ISBN 978-0-387-98585-5.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. III & Ch. XV, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

integral lattice, orthogonal extension, discriminant kernel, unimodular lattice, index formula
-/

public section

namespace PaperLib.IntegralLattice

open Module TensorProduct
open TauCeti.IntegralLattice

universe u

/-! ## Discriminant-kernel extension across orthogonal complements -/

section UnimodularOrthogonalLift

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

private theorem isometry_ofEq_trans_apply {W : Type*} [AddCommGroup W] [Module ℚ W]
    {L₁ L₂ : TauCeti.IntegralLattice W} {M : TauCeti.IntegralLattice V} (h : L₁ = L₂)
    (e₂ : TauCeti.IntegralLattice.Isometry L₂ M) (p : W) :
    ((TauCeti.IntegralLattice.Isometry.ofEq h).trans e₂) p = e₂ p := by
  subst h
  simp only [TauCeti.IntegralLattice.Isometry.ofEq_rfl, TauCeti.IntegralLattice.Isometry.refl_trans]

private theorem isometry_ofEq_trans_symm_apply {W : Type*} [AddCommGroup W] [Module ℚ W]
    {L₁ L₂ : TauCeti.IntegralLattice W} {M : TauCeti.IntegralLattice V} (h : L₁ = L₂)
    (e₂ : TauCeti.IntegralLattice.Isometry L₂ M) (x : V) :
    ((TauCeti.IntegralLattice.Isometry.ofEq h).trans e₂).symm x = e₂.symm x := by
  subst h
  simp only [TauCeti.IntegralLattice.Isometry.ofEq_rfl, TauCeti.IntegralLattice.Isometry.refl_trans]

/-- Given a nondegenerate lattice `M` and a nondegenerate sublattice `S ≤ M` with orthogonal
complement `T := M.integralForm.orthogonal S`, every self-isometry `g ∈ Õ(M|_T)` lifts uniquely to
a self-isometry of `M` fixing `S` pointwise and acting as `g` on `T`, defining a group homomorphism
`Õ(M|_T) →* O(M)`. -/
noncomputable def unimodularOrthogonalLiftHom (M : TauCeti.IntegralLattice V) [M.IsNondegenerate]
    (S : Submodule ℤ M) [(M.restrict S).IsNondegenerate] :
    Isometry.discriminantKernel (M.restrict (M.integralForm.orthogonal S)) →* Isometry M M := by
  -- Step 1: Realize `M` (transported) as an integral overlattice of `M|_S ⊥ M|_T`.
  let T := M.integralForm.orthogonal S
  let O := (M.restrict S).orthogonalSum (M.restrict T)
  let N := M.unimodularComplementOverlattice S
  have hform : N.form = O.form := M.unimodularComplementOverlattice_form S
  have hle : O.carrier ≤ N.carrier := M.orthogonalSum_carrier_le_unimodularComplementOverlattice S
  let P : O.IntermediateCarrier := N.toIntermediateCarrier hform hle
  have hPi : IntermediateCarrier.IsIntegral P := N.isIntegral_toIntermediateCarrier hform hle
  let H : AddSubgroup O.DiscriminantGroup := O.discriminantSubgroup P
  have hH : O.discriminantBilinearModule.IsIsotropic H :=
    (O.isIntegral_intermediateCarrierOfDiscriminantSubgroup_iff H).mp <| by
      simpa only [H, O.intermediateCarrierOfDiscriminantSubgroup_discriminantSubgroup] using hPi
  let hMH := (O.isIntegral_intermediateCarrierOfDiscriminantSubgroup_iff H).mpr hH
  have hMH_eq : hMH.toIntegralLattice =
      M.transport (M.restrictOrthogonalSumIsometry S :
        ((ℚ ⊗[ℤ] S) × (ℚ ⊗[ℤ] (M.integralForm.orthogonal S))) ≃ₗ[ℚ] V).symm :=
    (TauCeti.IntegralLattice.ext
      (by rw [IntermediateCarrier.IsIntegral.toIntegralLattice_carrier,
        O.intermediateCarrierOfDiscriminantSubgroup_discriminantSubgroup P,
        N.coe_toIntermediateCarrier hform hle])
      (by rw [IntermediateCarrier.IsIntegral.toIntegralLattice_form, hform])).trans
      (M.unimodularComplementOverlattice_def S)
  -- Step 2: Embed `Õ(M|_T)` via `id ⊥ g` into the stabilizer of `H` in `O(O)`.
  let homO : Isometry.discriminantKernel (M.restrict T) →* Isometry O O :=
    (Isometry.orthogonalSumHom (M.restrict S) (M.restrict T)).comp
      ((MonoidHom.inr (Isometry (M.restrict S) (M.restrict S))
        (Isometry (M.restrict T) (M.restrict T))).comp
        (Isometry.discriminantKernel (M.restrict T)).subtype)
  let liftO : Isometry.discriminantKernel (M.restrict T) →* O.overlatticeStabilizer H :=
    homO.codRestrict (O.overlatticeStabilizer H) fun g ↦
      O.discriminantKernel_le_overlatticeStabilizer H <|
        Isometry.mem_discriminantKernel_iff.mpr fun p hp ↦ by
          obtain ⟨_, hp2⟩ :=
            ((M.restrict S).mem_dualCarrier_orthogonalSum (M.restrict T) p).mp hp
          rw [orthogonalSum_carrier, Submodule.mem_prod]
          have happ : homO g p = (p.1, g.1 p.2) := by
            simp only [homO, MonoidHom.comp_apply, MonoidHom.inr_apply, Subgroup.coe_subtype,
              Isometry.orthogonalSumHom_apply]
            refine (Isometry.orthogonalSum_apply (L := M.restrict S) (L' := M.restrict S)
              (M := M.restrict T) (M' := M.restrict T) 1 g.1 p).trans ?_
            rw [Isometry.one_apply]
          have h1 : (homO g p - p).1 = 0 := by rw [Prod.fst_sub, happ, sub_self]
          have h2 : (homO g p - p).2 ∈ (M.restrict T).carrier := by
            rw [Prod.snd_sub, happ]
            exact (Isometry.mem_discriminantKernel_iff.mp g.2) p.2 hp2
          exact ⟨h1 ▸ zero_mem _, h2⟩
  -- Step 3: Lift along `O.overlatticeLiftHom hH` and conjugate back to `O(M)`.
  let e : Isometry hMH.toIntegralLattice M :=
    (Isometry.ofEq hMH_eq).trans
      (M.transportIsometry (M.restrictOrthogonalSumIsometry S :
        ((ℚ ⊗[ℤ] S) × (ℚ ⊗[ℤ] (M.integralForm.orthogonal S))) ≃ₗ[ℚ] V).symm).symm
  exact e.conjMulEquiv.toMonoidHom.comp ((O.overlatticeLiftHom hH).comp liftO)

private theorem unimodularOrthogonalLiftHom_apply_sum (M : TauCeti.IntegralLattice V)
    [M.IsNondegenerate] (S : Submodule ℤ M) [(M.restrict S).IsNondegenerate]
    (g : Isometry.discriminantKernel (M.restrict (M.integralForm.orthogonal S)))
    (u : ℚ ⊗[ℤ] S) (w : ℚ ⊗[ℤ] (M.integralForm.orthogonal S)) :
    unimodularOrthogonalLiftHom M S g
        (M.restrictMap S u + M.restrictMap (M.integralForm.orthogonal S) w) =
      M.restrictMap S u + M.restrictMap (M.integralForm.orthogonal S) (g.1 w) := by
  let e0 : ((ℚ ⊗[ℤ] S) × (ℚ ⊗[ℤ] (M.integralForm.orthogonal S))) ≃ₗ[ℚ] V :=
    (M.restrictOrthogonalSumIsometry S :
      ((ℚ ⊗[ℤ] S) × (ℚ ⊗[ℤ] (M.integralForm.orthogonal S))) ≃ₗ[ℚ] V)
  have he0 : e0 (u, w) =
      M.restrictMap S u + M.restrictMap (M.integralForm.orthogonal S) w := rfl
  have he0' : e0 (u, g.1 w) =
      M.restrictMap S u + M.restrictMap (M.integralForm.orthogonal S) (g.1 w) := rfl
  rw [← he0, ← he0']
  simp only [unimodularOrthogonalLiftHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Isometry.conjMulEquiv_apply, overlatticeLiftHom_apply, MonoidHom.codRestrict_apply,
    MonoidHom.inr_apply, Subgroup.coe_subtype, Isometry.orthogonalSumHom_apply]
  rw [isometry_ofEq_trans_apply, isometry_ofEq_trans_symm_apply, Isometry.symm_symm]
  have htr : M.transportIsometry e0.symm (e0 (u, w)) = (u, w) := by
    rw [transportIsometry_apply, e0.symm_apply_apply]
  have happ : ((1 : Isometry (M.restrict S) (M.restrict S)).orthogonalSum g.1) (u, w) =
      (u, g.1 w) := by
    refine (Isometry.orthogonalSum_apply (L := M.restrict S) (L' := M.restrict S)
      (M := M.restrict (M.integralForm.orthogonal S))
      (M' := M.restrict (M.integralForm.orthogonal S)) 1 g.1 (u, w)).trans ?_
    rw [Isometry.one_apply]
  rw [htr, happ, transportIsometry_symm_apply, e0.symm_symm]

/-- `PaperLib.IntegralLattice.unimodularOrthogonalLiftHom` fixes every vector of `S`
pointwise. -/
theorem unimodularOrthogonalLiftHom_apply_of_mem_left (M : TauCeti.IntegralLattice V)
    [M.IsNondegenerate] (S : Submodule ℤ M) [(M.restrict S).IsNondegenerate]
    (g : Isometry.discriminantKernel (M.restrict (M.integralForm.orthogonal S)))
    {x : M} (hx : x ∈ S) :
    unimodularOrthogonalLiftHom M S g (x : V) = (x : V) := by
  simpa only [restrictMap_tmul, one_smul, map_zero, add_zero] using
    unimodularOrthogonalLiftHom_apply_sum M S g (1 ⊗ₜ[ℤ] ⟨x, hx⟩) 0

/-- `PaperLib.IntegralLattice.unimodularOrthogonalLiftHom` acts on
`T := M.integralForm.orthogonal S` via `g`. -/
theorem unimodularOrthogonalLiftHom_apply_of_mem_right (M : TauCeti.IntegralLattice V)
    [M.IsNondegenerate] (S : Submodule ℤ M) [(M.restrict S).IsNondegenerate]
    (g : Isometry.discriminantKernel (M.restrict (M.integralForm.orthogonal S)))
    {y : M} (hy : y ∈ M.integralForm.orthogonal S) :
    unimodularOrthogonalLiftHom M S g (y : V) =
      M.restrictMap (M.integralForm.orthogonal S)
        (g.1 ((M.restrictCarrierEquiv (M.integralForm.orthogonal S)) ⟨y, hy⟩ :
          ℚ ⊗[ℤ] (M.integralForm.orthogonal S))) := by
  simpa only [map_zero, zero_add, restrictMap_tmul, one_smul, coe_restrictCarrierEquiv_apply] using
    unimodularOrthogonalLiftHom_apply_sum M S g 0 (1 ⊗ₜ[ℤ] ⟨y, hy⟩)

/-- The lifted homomorphism `PaperLib.IntegralLattice.unimodularOrthogonalLiftHom` is
injective. -/
theorem unimodularOrthogonalLiftHom_injective (M : TauCeti.IntegralLattice V) [M.IsNondegenerate]
    (S : Submodule ℤ M) [(M.restrict S).IsNondegenerate] :
    Function.Injective (unimodularOrthogonalLiftHom M S) := by
  intro g₁ g₂ h
  apply Subtype.ext; apply Isometry.carrierEquiv_injective; apply LinearEquiv.ext; intro z
  obtain ⟨y, rfl⟩ := (M.restrictCarrierEquiv (M.integralForm.orthogonal S)).surjective z
  have h1 := unimodularOrthogonalLiftHom_apply_of_mem_right M S g₁ y.2
  have h2 := unimodularOrthogonalLiftHom_apply_of_mem_right M S g₂ y.2
  rw [h] at h1
  exact Subtype.ext (by
    simpa only [Isometry.coe_carrierEquiv_apply] using
      M.restrictMap_injective (M.integralForm.orthogonal S) (h1.symm.trans h2))

/-- Uniqueness of the orthogonal extension: any self-isometry `f : Isometry M M` fixing `S`
pointwise and agreeing with `g` on `T` equals `unimodularOrthogonalLiftHom M S g`. -/
theorem eq_unimodularOrthogonalLiftHom_of_apply (M : TauCeti.IntegralLattice V)
    [M.IsNondegenerate] (S : Submodule ℤ M) [(M.restrict S).IsNondegenerate]
    (g : Isometry.discriminantKernel (M.restrict (M.integralForm.orthogonal S)))
    (f : Isometry M M)
    (hfS : ∀ x : M, x ∈ S → f (x : V) = (x : V))
    (hfT : ∀ y : M, ∀ hy : y ∈ M.integralForm.orthogonal S,
      f (y : V) = M.restrictMap (M.integralForm.orthogonal S)
        (g.1 ((M.restrictCarrierEquiv (M.integralForm.orthogonal S)) ⟨y, hy⟩ :
          ℚ ⊗[ℤ] (M.integralForm.orthogonal S)))) :
    f = unimodularOrthogonalLiftHom M S g := by
  apply Isometry.ext; intro v
  have hspan : v ∈ M.ambientSpan S ⊔ M.ambientSpan (M.integralForm.orthogonal S) := by
    rw [(M.isCompl_ambientSpan_orthogonal S).sup_eq_top]; trivial
  have hagree : ∀ (A : Submodule ℤ M),
      (∀ x : M, x ∈ A → f (x : V) = unimodularOrthogonalLiftHom M S g (x : V)) →
        ∀ z ∈ M.ambientSpan A, f z = unimodularOrthogonalLiftHom M S g z :=
    fun A hA z hz ↦ Submodule.span_induction
      (by rintro _ ⟨x, hx, rfl⟩; exact hA x hx)
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
      (fun r _ _ ha ↦ by rw [map_smul, map_smul, ha]) hz
  obtain ⟨vS, hvS, vT, hvT, rfl⟩ := Submodule.mem_sup.mp hspan
  rw [map_add, map_add]
  congr 1
  · exact hagree S (fun x hx ↦ by
      rw [hfS x hx, unimodularOrthogonalLiftHom_apply_of_mem_left M S g hx]) vS hvS
  · exact hagree (M.integralForm.orthogonal S) (fun y hy ↦ by
      rw [hfT y hy, unimodularOrthogonalLiftHom_apply_of_mem_right M S g hy]) vT hvT

end UnimodularOrthogonalLift

/-! ## Embedding submodules of restricted lattices and algebraic-lattice index formula -/

section UnimodularAlgebraicIndex

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

section EmbedRestrictSubmodule

/-- Embed a submodule `Q ≤ M.restrict N` back into `M` along `M.restrictCarrierEquiv N` and
`N.subtype`. -/
@[expose]
noncomputable def embedRestrictSubmodule (M : TauCeti.IntegralLattice V) (N : Submodule ℤ M)
    (Q : Submodule ℤ (M.restrict N)) : Submodule ℤ M :=
  (Q.comap (M.restrictCarrierEquiv N).toLinearMap).map N.subtype

/-- Definitional expansion of `PaperLib.IntegralLattice.embedRestrictSubmodule`. -/
theorem embedRestrictSubmodule_def (M : TauCeti.IntegralLattice V) (N : Submodule ℤ M)
    (Q : Submodule ℤ (M.restrict N)) :
    embedRestrictSubmodule M N Q =
      (Q.comap (M.restrictCarrierEquiv N).toLinearMap).map N.subtype := rfl

/-- Membership characterization for `PaperLib.IntegralLattice.embedRestrictSubmodule`. -/
theorem mem_embedRestrictSubmodule_iff (M : TauCeti.IntegralLattice V) (N : Submodule ℤ M)
    (Q : Submodule ℤ (M.restrict N)) (x : M) :
    x ∈ embedRestrictSubmodule M N Q ↔
      ∃ hx : x ∈ N, M.restrictCarrierEquiv N ⟨x, hx⟩ ∈ Q := by
  simp only [embedRestrictSubmodule_def, Submodule.mem_map, Submodule.mem_comap,
    LinearEquiv.coe_coe, Submodule.subtype_apply]
  exact ⟨fun ⟨⟨y, hy⟩, hQ, hyx⟩ ↦ ⟨hyx ▸ hy, by subst hyx; exact hQ⟩,
    fun ⟨hx, hQ⟩ ↦ ⟨⟨x, hx⟩, hQ, rfl⟩⟩

/-- Every embedded sublattice `embedRestrictSubmodule M N Q` is contained in `N`. -/
theorem embedRestrictSubmodule_le (M : TauCeti.IntegralLattice V) (N : Submodule ℤ M)
    (Q : Submodule ℤ (M.restrict N)) :
    embedRestrictSubmodule M N Q ≤ N := by
  intro x hx
  exact ((mem_embedRestrictSubmodule_iff M N Q x).mp hx).1

/-- Any vector in `embedRestrictSubmodule M N Q` belongs to `N`. -/
theorem mem_of_mem_embedRestrictSubmodule {M : TauCeti.IntegralLattice V} {N : Submodule ℤ M}
    {Q : Submodule ℤ (M.restrict N)} {x : M} (hx : x ∈ embedRestrictSubmodule M N Q) :
    x ∈ N :=
  embedRestrictSubmodule_le M N Q hx

/-- Introduction rule for `PaperLib.IntegralLattice.embedRestrictSubmodule`. -/
theorem mem_embedRestrictSubmodule_of_mem {M : TauCeti.IntegralLattice V} {N : Submodule ℤ M}
    {Q : Submodule ℤ (M.restrict N)} {x : M} (hx : x ∈ N)
    (hxQ : M.restrictCarrierEquiv N ⟨x, hx⟩ ∈ Q) :
    x ∈ embedRestrictSubmodule M N Q :=
  (mem_embedRestrictSubmodule_iff M N Q x).mpr ⟨hx, hxQ⟩

/-- Membership of an element of `N` in `embedRestrictSubmodule M N Q` reduces directly to
membership of its restriction image in `Q`. -/
@[simp]
theorem coe_mem_embedRestrictSubmodule_iff (M : TauCeti.IntegralLattice V) (N : Submodule ℤ M)
    (Q : Submodule ℤ (M.restrict N)) (x : N) :
    (x : M) ∈ embedRestrictSubmodule M N Q ↔ M.restrictCarrierEquiv N x ∈ Q := by
  rw [mem_embedRestrictSubmodule_iff]
  exact ⟨fun ⟨_, hQ⟩ ↦ hQ, fun hQ ↦ ⟨x.2, hQ⟩⟩

/-- Embedding the zero submodule `⊥ ≤ M.restrict N` yields `⊥ ≤ M`. -/
@[simp]
theorem embedRestrictSubmodule_bot (M : TauCeti.IntegralLattice V) (N : Submodule ℤ M) :
    embedRestrictSubmodule M N ⊥ = ⊥ := by
  ext x
  rw [mem_embedRestrictSubmodule_iff, Submodule.mem_bot]
  refine ⟨fun ⟨_, hQ⟩ ↦ ?_, fun hx ↦ ?_⟩
  · exact congrArg (Subtype.val : N → M)
      ((M.restrictCarrierEquiv N).map_eq_zero_iff.mp ((Submodule.mem_bot ℤ).mp hQ))
  · subst hx
    refine ⟨N.zero_mem, ?_⟩
    rw [Submodule.mem_bot]
    exact (M.restrictCarrierEquiv N).map_zero

/-- Embedding the full restricted lattice `⊤ ≤ M.restrict N` recovers `N ≤ M`. -/
@[simp]
theorem embedRestrictSubmodule_top (M : TauCeti.IntegralLattice V) (N : Submodule ℤ M) :
    embedRestrictSubmodule M N ⊤ = N := by
  ext x
  rw [mem_embedRestrictSubmodule_iff]
  exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, Submodule.mem_top⟩⟩

/-- `PaperLib.IntegralLattice.embedRestrictSubmodule` is monotone in `Q`. -/
@[gcongr]
theorem embedRestrictSubmodule_mono (M : TauCeti.IntegralLattice V) (N : Submodule ℤ M)
    {Q₁ Q₂ : Submodule ℤ (M.restrict N)} (hQ : Q₁ ≤ Q₂) :
    embedRestrictSubmodule M N Q₁ ≤ embedRestrictSubmodule M N Q₂ := by
  intro x hx
  obtain ⟨hxN, hxQ₁⟩ := (mem_embedRestrictSubmodule_iff M N Q₁ x).mp hx
  exact mem_embedRestrictSubmodule_of_mem hxN (hQ hxQ₁)

/-- `PaperLib.IntegralLattice.embedRestrictSubmodule` reflects and preserves submodule inclusion. -/
theorem embedRestrictSubmodule_le_iff (M : TauCeti.IntegralLattice V) (N : Submodule ℤ M)
    (Q₁ Q₂ : Submodule ℤ (M.restrict N)) :
    embedRestrictSubmodule M N Q₁ ≤ embedRestrictSubmodule M N Q₂ ↔ Q₁ ≤ Q₂ := by
  refine ⟨fun h q hq ↦ ?_, fun h ↦ embedRestrictSubmodule_mono M N h⟩
  obtain ⟨x, rfl⟩ := (M.restrictCarrierEquiv N).surjective q
  exact (coe_mem_embedRestrictSubmodule_iff M N Q₂ x).mp
    (h ((coe_mem_embedRestrictSubmodule_iff M N Q₁ x).mpr hq))

/-- Two submodules of `M.restrict N` have equal embeddings into `M` iff they are equal. -/
@[simp]
theorem embedRestrictSubmodule_inj (M : TauCeti.IntegralLattice V) (N : Submodule ℤ M)
    (Q₁ Q₂ : Submodule ℤ (M.restrict N)) :
    embedRestrictSubmodule M N Q₁ = embedRestrictSubmodule M N Q₂ ↔ Q₁ = Q₂ := by
  simp only [le_antisymm_iff, embedRestrictSubmodule_le_iff]

/-- `PaperLib.IntegralLattice.embedRestrictSubmodule M N` is injective. -/
theorem embedRestrictSubmodule_injective (M : TauCeti.IntegralLattice V) (N : Submodule ℤ M) :
    Function.Injective (embedRestrictSubmodule M N) :=
  fun _ _ h ↦ (embedRestrictSubmodule_inj M N _ _).mp h

/-- `PaperLib.IntegralLattice.embedRestrictSubmodule` commutes with binary infima. -/
theorem embedRestrictSubmodule_inf (M : TauCeti.IntegralLattice V) (N : Submodule ℤ M)
    (Q₁ Q₂ : Submodule ℤ (M.restrict N)) :
    embedRestrictSubmodule M N (Q₁ ⊓ Q₂) =
      embedRestrictSubmodule M N Q₁ ⊓ embedRestrictSubmodule M N Q₂ := by
  ext x
  simp only [mem_embedRestrictSubmodule_iff, Submodule.mem_inf]
  exact ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨⟨hx, h1⟩, ⟨hx, h2⟩⟩, fun ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hx, h1, h2⟩⟩

/-- `PaperLib.IntegralLattice.embedRestrictSubmodule` commutes with binary suprema. -/
theorem embedRestrictSubmodule_sup (M : TauCeti.IntegralLattice V) (N : Submodule ℤ M)
    (Q₁ Q₂ : Submodule ℤ (M.restrict N)) :
    embedRestrictSubmodule M N (Q₁ ⊔ Q₂) =
      embedRestrictSubmodule M N Q₁ ⊔ embedRestrictSubmodule M N Q₂ := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hxN, hxQ⟩ := (mem_embedRestrictSubmodule_iff M N (Q₁ ⊔ Q₂) x).mp hx
    obtain ⟨q₁, hq₁, q₂, hq₂, hq⟩ := Submodule.mem_sup.mp hxQ
    obtain ⟨x₁, rfl⟩ := (M.restrictCarrierEquiv N).surjective q₁
    obtain ⟨x₂, rfl⟩ := (M.restrictCarrierEquiv N).surjective q₂
    have hxeq : x = (x₁ : M) + (x₂ : M) := by
      have hsub : (⟨x, hxN⟩ : N) = x₁ + x₂ :=
        (M.restrictCarrierEquiv N).injective (by rw [map_add, hq])
      exact congrArg (Subtype.val : N → M) hsub
    exact hxeq ▸ Submodule.add_mem_sup
      ((coe_mem_embedRestrictSubmodule_iff M N Q₁ x₁).mpr hq₁)
      ((coe_mem_embedRestrictSubmodule_iff M N Q₂ x₂).mpr hq₂)
  · exact sup_le (embedRestrictSubmodule_mono M N le_sup_left)
      (embedRestrictSubmodule_mono M N le_sup_right)

/-- Embedding the orthogonal complement of `Q` inside `M.restrict L₀` yields
`L₀ ⊓ M.integralForm.orthogonal (embedRestrictSubmodule M L₀ Q)`. -/
theorem embedRestrictSubmodule_orthogonal (M : TauCeti.IntegralLattice V)
    (L₀ : Submodule ℤ M) (Q : Submodule ℤ (M.restrict L₀)) :
    embedRestrictSubmodule M L₀ ((M.restrict L₀).integralForm.orthogonal Q) =
      L₀ ⊓ M.integralForm.orthogonal (embedRestrictSubmodule M L₀ Q) := by
  ext x
  simp only [mem_embedRestrictSubmodule_iff, Submodule.mem_inf,
    LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · rintro ⟨hxL₀, hxK⟩
    refine ⟨hxL₀, fun y ⟨hyL₀, hyQ⟩ ↦ ?_⟩
    have h0 := hxK (M.restrictCarrierEquiv L₀ ⟨y, hyL₀⟩) hyQ
    rwa [M.integralForm_restrictCarrierEquiv] at h0
  · rintro ⟨hxL₀, hxP⟩
    refine ⟨hxL₀, fun u huQ ↦ ?_⟩
    obtain ⟨w, rfl⟩ := (M.restrictCarrierEquiv L₀).surjective u
    rw [M.integralForm_restrictCarrierEquiv]
    exact hxP w.1 ⟨w.2, huQ⟩

/-- If `L₀` is saturated in `M` and `P` is saturated in `M.restrict L₀`, then
`embedRestrictSubmodule M L₀ P` is saturated in `M`. -/
theorem isSaturated_embedRestrictSubmodule (M : TauCeti.IntegralLattice V)
    (L₀ : Submodule ℤ M) (hL₀ : L₀.IsSaturated)
    (P : Submodule ℤ (M.restrict L₀)) (hPsat : P.IsSaturated) :
    (embedRestrictSubmodule M L₀ P).IsSaturated :=
  Submodule.isSaturated_iff_forall_ne_zero.mpr fun c hc x hcx ↦ by
    obtain ⟨hcxL₀, hcxP⟩ := (mem_embedRestrictSubmodule_iff M L₀ P (c • x)).mp hcx
    have hxL₀ : x ∈ L₀ := Submodule.isSaturated_iff_forall_ne_zero.mp hL₀ hc hcxL₀
    have hmemP : c • (M.restrictCarrierEquiv L₀ ⟨x, hxL₀⟩) ∈ P := by
      rw [← map_smul]; exact hcxP
    exact mem_embedRestrictSubmodule_of_mem hxL₀
      (Submodule.isSaturated_iff_forall_ne_zero.mp hPsat hc hmemP)

private noncomputable def restrictRestrictEquiv (M : TauCeti.IntegralLattice V)
    (N : Submodule ℤ M) (Q : Submodule ℤ (M.restrict N)) :
    Q ≃ₗ[ℤ] embedRestrictSubmodule M N Q :=
  (((M.restrictCarrierEquiv N).symm.submoduleMap Q).trans
    (LinearEquiv.ofEq _ _
      (Submodule.map_equiv_eq_comap_symm (M.restrictCarrierEquiv N).symm Q |>.trans (by
        simp only [LinearEquiv.symm_symm])))).trans
    (Submodule.equivMapOfInjective N.subtype N.injective_subtype _)

private theorem restrictRestrictEquiv_coe (M : TauCeti.IntegralLattice V)
    (N : Submodule ℤ M) (Q : Submodule ℤ (M.restrict N)) (q : Q) :
    (restrictRestrictEquiv M N Q q : M) = ((M.restrictCarrierEquiv N).symm q.1 : M) := rfl

private theorem integralForm_restrictRestrictEquiv (M : TauCeti.IntegralLattice V)
    (N : Submodule ℤ M) (Q : Submodule ℤ (M.restrict N)) (q₁ q₂ : Q) :
    M.integralForm (restrictRestrictEquiv M N Q q₁ : M)
        (restrictRestrictEquiv M N Q q₂ : M) =
      (M.restrict N).integralForm q₁.1 q₂.1 := by
  rw [restrictRestrictEquiv_coe, restrictRestrictEquiv_coe]
  let n₁ : N := (M.restrictCarrierEquiv N).symm q₁.1
  let n₂ : N := (M.restrictCarrierEquiv N).symm q₂.1
  have h := (M.integralForm_restrictCarrierEquiv N n₁ n₂).symm
  rwa [(M.restrictCarrierEquiv N).apply_symm_apply q₁.1,
    (M.restrictCarrierEquiv N).apply_symm_apply q₂.1] at h

private noncomputable def restrictRestrictAmbientEquiv (M : TauCeti.IntegralLattice V)
    (N : Submodule ℤ M) (Q : Submodule ℤ (M.restrict N)) :
    ℚ ⊗[ℤ] Q ≃ₗ[ℚ] ℚ ⊗[ℤ] ↥(embedRestrictSubmodule M N Q) :=
  LinearEquiv.baseChange ℤ ℚ Q _ (restrictRestrictEquiv M N Q)

private theorem restrictRestrictAmbientEquiv_tmul (M : TauCeti.IntegralLattice V)
    (N : Submodule ℤ M) (Q : Submodule ℤ (M.restrict N)) (r : ℚ) (q : Q) :
    restrictRestrictAmbientEquiv M N Q (r ⊗ₜ[ℤ] q) =
      r ⊗ₜ[ℤ] restrictRestrictEquiv M N Q q :=
  rfl

private theorem form_comp_restrictRestrictAmbientEquiv (M : TauCeti.IntegralLattice V)
    (N : Submodule ℤ M) (Q : Submodule ℤ (M.restrict N)) :
    (M.restrict (embedRestrictSubmodule M N Q)).form.comp
        (restrictRestrictAmbientEquiv M N Q).toLinearMap
        (restrictRestrictAmbientEquiv M N Q).toLinearMap =
      ((M.restrict N).restrict Q).form := by
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro y
  refine TensorProduct.inductionOn x (fun r₁ q₁ ↦ TensorProduct.inductionOn y (fun r₂ q₂ ↦ ?_)
    (fun y₁ y₂ hy₁ hy₂ ↦ by simp only [map_add, hy₁, hy₂]))
    (fun x₁ x₂ hx₁ hx₂ ↦ by simp only [map_add, LinearMap.add_apply, hx₁, hx₂])
  simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe,
    restrictRestrictAmbientEquiv_tmul, restrict_form, LinearMap.BilinForm.baseChange_tmul,
    LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    integralForm_restrictRestrictEquiv M N Q q₁ q₂]

private theorem map_carrier_restrictRestrictAmbientEquiv (M : TauCeti.IntegralLattice V)
    (N : Submodule ℤ M) (Q : Submodule ℤ (M.restrict N)) :
    ((M.restrict N).restrict Q).carrier.map
        (((restrictRestrictAmbientEquiv M N Q).restrictScalars ℤ).toLinearMap) =
      (M.restrict (embedRestrictSubmodule M N Q)).carrier := by
  ext z
  simp only [Submodule.mem_map, mem_restrict_carrier_iff, LinearEquiv.coe_coe,
    LinearEquiv.restrictScalars_apply]
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨restrictRestrictEquiv M N Q q, (restrictRestrictAmbientEquiv_tmul M N Q 1 q).symm⟩
  · rintro ⟨q', rfl⟩
    refine ⟨1 ⊗ₜ[ℤ] (restrictRestrictEquiv M N Q).symm q', ⟨_, rfl⟩, ?_⟩
    rw [restrictRestrictAmbientEquiv_tmul, LinearEquiv.apply_symm_apply]

/-- Canonical lattice isometry identifying `(M.restrict N).restrict Q` with
`M.restrict (embedRestrictSubmodule M N Q)`. -/
noncomputable def restrictEmbedRestrictSubmoduleIsometry (M : TauCeti.IntegralLattice V)
    (N : Submodule ℤ M) (Q : Submodule ℤ (M.restrict N)) :
    Isometry ((M.restrict N).restrict Q) (M.restrict (embedRestrictSubmodule M N Q)) where
  toIsometryEquiv :=
    { toLinearEquiv := restrictRestrictAmbientEquiv M N Q
      map_app' := fun x y ↦ LinearMap.BilinForm.congr_fun
        (form_comp_restrictRestrictAmbientEquiv M N Q) x y }
  map_carrier := map_carrier_restrictRestrictAmbientEquiv M N Q

/-- Compatibility of `PaperLib.IntegralLattice.restrictEmbedRestrictSubmoduleIsometry` with
`TauCeti.IntegralLattice.restrictMap` into `V`. -/
@[simp]
theorem restrictMap_restrictEmbedRestrictSubmoduleIsometry (M : TauCeti.IntegralLattice V)
    (N : Submodule ℤ M) (Q : Submodule ℤ (M.restrict N)) (z : ℚ ⊗[ℤ] Q) :
    M.restrictMap (embedRestrictSubmodule M N Q)
        (restrictEmbedRestrictSubmoduleIsometry M N Q z) =
      M.restrictMap N ((M.restrict N).restrictMap Q z) := by
  refine TensorProduct.inductionOn z (fun r q ↦ ?_) (fun a b ha hb ↦ by
    simp only [map_add, ha, hb])
  change M.restrictMap (embedRestrictSubmodule M N Q)
      (r ⊗ₜ[ℤ] restrictRestrictEquiv M N Q q) =
    M.restrictMap N ((M.restrict N).restrictMap Q (r ⊗ₜ[ℤ] q))
  have h1 : (M.restrict N).restrictMap Q (r ⊗ₜ[ℤ] q) = r • (q.1 : ℚ ⊗[ℤ] N) := by
    rw [restrictMap_tmul]
  have h2 : M.restrictMap N (q.1 : ℚ ⊗[ℤ] N) =
      (((M.restrictCarrierEquiv N).symm q.1 : N) : V) := by
    obtain ⟨n, hn⟩ := (M.restrictCarrierEquiv N).surjective q.1
    rw [← hn, LinearEquiv.symm_apply_apply, coe_restrictCarrierEquiv_apply, restrictMap_tmul,
      one_smul]
  rw [restrictMap_tmul, restrictRestrictEquiv_coe, h1, map_smul, h2]

end EmbedRestrictSubmodule

private noncomputable def supLinearEquivProd (M : TauCeti.IntegralLattice V)
    (S K : Submodule ℤ M) (hdisj : Disjoint S K) :
    (S ⊔ K : Submodule ℤ M) ≃ₗ[ℤ] S × K := by
  let addMap : (S × K) →ₗ[ℤ] (S ⊔ K : Submodule ℤ M) :=
    (Submodule.inclusion (le_sup_left : S ≤ S ⊔ K)).coprod
      (Submodule.inclusion (le_sup_right : K ≤ S ⊔ K))
  have hbij : Function.Bijective addMap := by
    refine ⟨fun ⟨s₁, k₁⟩ ⟨s₂, k₂⟩ h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hval : (s₁ : M) + (k₁ : M) = (s₂ : M) + (k₂ : M) := congrArg Subtype.val h
      have hsub : (s₁ : M) - (s₂ : M) = (k₂ : M) - (k₁ : M) := by
        rw [sub_eq_sub_iff_add_eq_add, hval, add_comm]
      have h0 : (s₁ : M) - (s₂ : M) = 0 :=
        Submodule.disjoint_def.mp hdisj _ (Submodule.sub_mem S s₁.2 s₂.2)
          (hsub ▸ Submodule.sub_mem K k₂.2 k₁.2)
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0))
        (Subtype.ext (sub_eq_zero.mp (hsub.symm.trans h0)).symm)
    · obtain ⟨s, hs, k, hk, hsk⟩ := Submodule.mem_sup.mp hx
      refine ⟨(⟨s, hs⟩, ⟨k, hk⟩), Subtype.ext ?_⟩
      change s + k = x
      exact hsk
  exact (LinearEquiv.ofBijective addMap hbij).symm

private noncomputable def restrictSupAmbientEquiv (M : TauCeti.IntegralLattice V)
    (S K : Submodule ℤ M) (hdisj : Disjoint S K) :
    ((ℚ ⊗[ℤ] S) × (ℚ ⊗[ℤ] K)) ≃ₗ[ℚ] ℚ ⊗[ℤ] ↥(S ⊔ K) :=
  (TensorProduct.prodRight ℤ ℚ ℚ S K).symm.trans
    (LinearEquiv.baseChange ℤ ℚ (S × K) ↥(S ⊔ K) (supLinearEquivProd M S K hdisj).symm)

private theorem restrictSupAmbientEquiv_inl (M : TauCeti.IntegralLattice V)
    (S K : Submodule ℤ M) (hdisj : Disjoint S K) (r : ℚ) (s : S) :
    restrictSupAmbientEquiv M S K hdisj (r ⊗ₜ[ℤ] s, 0) =
      r ⊗ₜ[ℤ] ⟨s.1, Submodule.mem_sup_left s.2⟩ := by
  simp only [restrictSupAmbientEquiv, LinearEquiv.trans_apply]
  have h1 : (TensorProduct.prodRight ℤ ℚ ℚ S K).symm (r ⊗ₜ[ℤ] s, 0) = r ⊗ₜ[ℤ] (s, 0) := by
    apply (TensorProduct.prodRight ℤ ℚ ℚ S K).injective
    simp
  rw [h1]
  change r ⊗ₜ[ℤ] (supLinearEquivProd M S K hdisj).symm (s, 0) = _
  congr 1; apply Subtype.ext; change (s : M) + 0 = s; exact add_zero _

private theorem restrictSupAmbientEquiv_inr (M : TauCeti.IntegralLattice V)
    (S K : Submodule ℤ M) (hdisj : Disjoint S K) (r : ℚ) (k : K) :
    restrictSupAmbientEquiv M S K hdisj (0, r ⊗ₜ[ℤ] k) =
      r ⊗ₜ[ℤ] ⟨k.1, Submodule.mem_sup_right k.2⟩ := by
  simp only [restrictSupAmbientEquiv, LinearEquiv.trans_apply]
  have h1 : (TensorProduct.prodRight ℤ ℚ ℚ S K).symm (0, r ⊗ₜ[ℤ] k) = r ⊗ₜ[ℤ] (0, k) := by
    apply (TensorProduct.prodRight ℤ ℚ ℚ S K).injective
    simp
  rw [h1]
  change r ⊗ₜ[ℤ] (supLinearEquivProd M S K hdisj).symm (0, k) = _
  congr 1; apply Subtype.ext; change 0 + (k : M) = k; exact zero_add _

private theorem restrictSupAmbientEquiv_tmul_pair (M : TauCeti.IntegralLattice V)
    (S K : Submodule ℤ M) (hdisj : Disjoint S K) (r : ℚ) (s : S) (k : K) :
    restrictSupAmbientEquiv M S K hdisj (r ⊗ₜ[ℤ] s, r ⊗ₜ[ℤ] k) =
      r ⊗ₜ[ℤ] ⟨s.1 + k.1, Submodule.add_mem_sup s.2 k.2⟩ := by
  have hp : (r ⊗ₜ[ℤ] s, r ⊗ₜ[ℤ] k) = (r ⊗ₜ[ℤ] s, 0) + (0, r ⊗ₜ[ℤ] k) := by ext <;> simp
  rw [hp, map_add, restrictSupAmbientEquiv_inl, restrictSupAmbientEquiv_inr,
    ← TensorProduct.tmul_add]
  rfl

private theorem restrictMap_restrictSupAmbientEquiv (M : TauCeti.IntegralLattice V)
    (S K : Submodule ℤ M) (hdisj : Disjoint S K) (p : (ℚ ⊗[ℤ] S) × (ℚ ⊗[ℤ] K)) :
    M.restrictMap (S ⊔ K) (restrictSupAmbientEquiv M S K hdisj p) =
      M.restrictMap S p.1 + M.restrictMap K p.2 := by
  have hp : p = (p.1, 0) + (0, p.2) := by ext <;> simp
  conv_lhs => rw [hp, map_add, map_add]
  congr 1
  · refine TensorProduct.inductionOn p.1
      (fun r s ↦ by rw [restrictSupAmbientEquiv_inl, restrictMap_tmul, restrictMap_tmul])
      (fun a b ha hb ↦ ?_)
    have : (a + b, (0 : ℚ ⊗[ℤ] K)) = (a, 0) + (b, 0) := by ext <;> simp
    rw [this, map_add, map_add, map_add, ha, hb]
  · refine TensorProduct.inductionOn p.2
      (fun r k ↦ by rw [restrictSupAmbientEquiv_inr, restrictMap_tmul, restrictMap_tmul])
      (fun a b ha hb ↦ ?_)
    have : ((0 : ℚ ⊗[ℤ] S), a + b) = (0, a) + (0, b) := by ext <;> simp
    rw [this, map_add, map_add, map_add, ha, hb]

private noncomputable def restrictSupIsometryOrthogonalSum (M : TauCeti.IntegralLattice V)
    (S K : Submodule ℤ M) (hdisj : Disjoint S K) (horth : K ≤ M.integralForm.orthogonal S) :
    Isometry (M.restrict (S ⊔ K)) ((M.restrict S).orthogonalSum (M.restrict K)) :=
  Isometry.symm
    { toIsometryEquiv :=
        { toLinearEquiv := restrictSupAmbientEquiv M S K hdisj
          map_app' := fun p q ↦ by
            change (M.restrict (S ⊔ K)).form (restrictSupAmbientEquiv M S K hdisj p)
                (restrictSupAmbientEquiv M S K hdisj q) =
              ((M.restrict S).orthogonalSum (M.restrict K)).form p q
            rw [← M.form_restrictMap (S ⊔ K), restrictMap_restrictSupAmbientEquiv,
              restrictMap_restrictSupAmbientEquiv, orthogonalSum_form,
              LinearMap.BilinForm.prod_apply]
            have horthQ : ∀ (a : ℚ ⊗[ℤ] S) (b : ℚ ⊗[ℤ] K),
                M.form (M.restrictMap S a) (M.restrictMap K b) = 0 := fun a b ↦
              TensorProduct.inductionOn a
                (fun r₁ s ↦ TensorProduct.inductionOn b
                  (fun r₂ k ↦ by
                    have hsk : M.integralForm s.1 k.1 = 0 := horth k.2 s.1 s.2
                    rw [restrictMap_tmul, restrictMap_tmul, LinearMap.BilinForm.smul_left,
                      LinearMap.BilinForm.smul_right, ← M.integralForm_cast, hsk, Int.cast_zero,
                      mul_zero, mul_zero])
                  (fun b₁ b₂ hb₁ hb₂ ↦ by simp only [map_add, hb₁, hb₂, add_zero]))
                (fun a₁ a₂ ha₁ ha₂ ↦ by
                  simp only [map_add, LinearMap.add_apply, ha₁, ha₂, add_zero])
            have h12 := horthQ p.1 q.2
            have h21 : M.form (M.restrictMap K p.2) (M.restrictMap S q.1) = 0 :=
              M.isSymm.eq _ _ ▸ horthQ q.1 p.2
            simp only [map_add, LinearMap.add_apply, h12, h21, add_zero, zero_add,
              M.form_restrictMap] }
      map_carrier := by
        ext z
        simp only [Submodule.mem_map, orthogonalSum_carrier, Submodule.mem_prod,
          mem_restrict_carrier_iff]
        constructor
        · rintro ⟨⟨a, b⟩, ⟨⟨s, rfl⟩, ⟨k, rfl⟩⟩, rfl⟩
          exact ⟨⟨s.1 + k.1, Submodule.add_mem_sup s.2 k.2⟩,
            (restrictSupAmbientEquiv_tmul_pair M S K hdisj 1 s k).symm⟩
        · rintro ⟨u, rfl⟩
          obtain ⟨s, hs, k, hk, hsk⟩ := Submodule.mem_sup.mp u.2
          refine ⟨(1 ⊗ₜ[ℤ] ⟨s, hs⟩, 1 ⊗ₜ[ℤ] ⟨k, hk⟩), ⟨⟨⟨s, hs⟩, rfl⟩, ⟨⟨k, hk⟩, rfl⟩⟩, ?_⟩
          change (restrictSupAmbientEquiv M S K hdisj) (1 ⊗ₜ[ℤ] ⟨s, hs⟩, 1 ⊗ₜ[ℤ] ⟨k, hk⟩) =
            1 ⊗ₜ[ℤ] u
          rw [restrictSupAmbientEquiv_tmul_pair]
          congr 1; exact Subtype.ext hsk }

private noncomputable def restrictOfEqIsometry (M : TauCeti.IntegralLattice V)
    {A B : Submodule ℤ M} (hAB : A = B) :
    Isometry (M.restrict A) (M.restrict B) := by
  subst hAB
  exact Isometry.refl _

private theorem span_singleton_le_orthogonal_embed (M : TauCeti.IntegralLattice V) {h : M}
    (L₀ : Submodule ℤ M) (hL₀ : L₀ = M.integralForm.orthogonal (Submodule.span ℤ {h}))
    (Q : Submodule ℤ (M.restrict L₀)) :
    Submodule.span ℤ {h} ≤ M.integralForm.orthogonal (embedRestrictSubmodule M L₀ Q) := by
  rw [Submodule.span_singleton_le_iff_mem, LinearMap.BilinForm.mem_orthogonal_iff]
  intro y hy
  have hy' : y ∈ M.integralForm.orthogonal (Submodule.span ℤ {h}) :=
    hL₀ ▸ mem_of_mem_embedRestrictSubmodule hy
  exact M.isSymm_integralForm.eq y h ▸ hy' h (Submodule.mem_span_singleton_self h)

private theorem mem_sup_embed_orthogonal_of_mem_sup (M : TauCeti.IntegralLattice V) {h : M}
    (L₀ : Submodule ℤ M) (hL₀ : L₀ = M.integralForm.orthogonal (Submodule.span ℤ {h}))
    (P : Submodule ℤ (M.restrict L₀))
    {x : M} (hxA : x ∈ M.integralForm.orthogonal (embedRestrictSubmodule M L₀ P))
    (hx_sup : x ∈ Submodule.span ℤ {h} ⊔ L₀) :
    x ∈ Submodule.span ℤ {h} ⊔
      embedRestrictSubmodule M L₀ ((M.restrict L₀).integralForm.orthogonal P) := by
  have hKM : embedRestrictSubmodule M L₀ ((M.restrict L₀).integralForm.orthogonal P) =
      L₀ ⊓ M.integralForm.orthogonal (embedRestrictSubmodule M L₀ P) :=
    embedRestrictSubmodule_orthogonal M L₀ P
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp hx_sup
  have hsA : s ∈ M.integralForm.orthogonal (embedRestrictSubmodule M L₀ P) :=
    span_singleton_le_orthogonal_embed M L₀ hL₀ P hs
  have htA : t ∈ M.integralForm.orthogonal (embedRestrictSubmodule M L₀ P) :=
    (show t = x - s by rw [← hst, add_sub_cancel_left]) ▸ Submodule.sub_mem _ hxA hsA
  exact hst ▸ Submodule.add_mem_sup hs (hKM ▸ ⟨ht, htA⟩)

section AlgebraicIndexSetup

variable (M : TauCeti.IntegralLattice V)
variable {h : M}

/-- **Saturation identity for `P^⊥_M`**: for a non-isotropic vector `h : M` in a lattice `M` and a
sublattice `P ≤ L₀ := h^⊥_M` with `K := P^⊥_{L₀}`, the orthogonal complement `P_M^⊥` in `M` equals
the saturation `(ℤ ∙ h ⊔ K_M).saturation` inside `M`. -/
theorem orthogonal_map_eq_saturation_span_sup (hh : M.integralNorm h ≠ 0)
    (P : Submodule ℤ (M.restrict (M.integralForm.orthogonal (Submodule.span ℤ {h})))) :
    let L₀ := M.integralForm.orthogonal (Submodule.span ℤ {h})
    M.integralForm.orthogonal (embedRestrictSubmodule M L₀ P) =
      (Submodule.span ℤ {h} ⊔
        embedRestrictSubmodule M L₀ ((M.restrict L₀).integralForm.orthogonal P)).saturation := by
  intro L₀
  set P_M := embedRestrictSubmodule M L₀ P
  set K_M := embedRestrictSubmodule M L₀ ((M.restrict L₀).integralForm.orthogonal P)
  have hKM : K_M = L₀ ⊓ M.integralForm.orthogonal P_M :=
    embedRestrictSubmodule_orthogonal M L₀ P
  have hspan_le_A : Submodule.span ℤ {h} ≤ M.integralForm.orthogonal P_M :=
    span_singleton_le_orthogonal_embed M L₀ rfl P
  refine le_antisymm ?_
    ((Submodule.saturation_le_iff (M.isSaturated_orthogonal P_M)).mpr
      (sup_le hspan_le_A (hKM ▸ inf_le_right)))
  intro x hxA
  have : (M.restrict (Submodule.span ℤ {h})).IsNondegenerate :=
    M.isNondegenerate_restrict_span_singleton hh
  have : Finite (M ⧸ (Submodule.span ℤ {h} ⊔ L₀)) :=
    M.instFiniteQuotientSupOrthogonal (Submodule.span ℤ {h})
  set c : ℕ := addOrderOf (Submodule.Quotient.mk x : M ⧸ (Submodule.span ℤ {h} ⊔ L₀))
  have hcpos : 0 < c := addOrderOf_pos (Submodule.Quotient.mk x : M ⧸ (Submodule.span ℤ {h} ⊔ L₀))
  have hcx : (c : ℤ) • x ∈ Submodule.span ℤ {h} ⊔ L₀ := by
    have h0 : c • (Submodule.Quotient.mk x : M ⧸ (Submodule.span ℤ {h} ⊔ L₀)) = 0 :=
      addOrderOf_nsmul_eq_zero _
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
    rwa [Nat.cast_smul_eq_nsmul ℤ]
  exact Submodule.mem_saturation_iff.mpr
    ⟨(c : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hcpos.ne'),
      mem_sup_embed_orthogonal_of_mem_sup M L₀ rfl P (Submodule.smul_mem _ _ hxA) hcx⟩

/-- **Divisibility of the algebraic-lattice index**: `[P_M^⊥ : ℤ ∙ h ⊔ K_M]` divides `|(h, h)|`. -/
theorem natCard_quotient_span_sup_dvd_natAbs_integralNorm [M.IsNondegenerate]
    (hh : M.integralNorm h ≠ 0)
    (P : Submodule ℤ (M.restrict (M.integralForm.orthogonal (Submodule.span ℤ {h})))) :
    let L₀ := M.integralForm.orthogonal (Submodule.span ℤ {h})
    let A := M.integralForm.orthogonal (embedRestrictSubmodule M L₀ P)
    let K_M := embedRestrictSubmodule M L₀ ((M.restrict L₀).integralForm.orthogonal P)
    Nat.card (A ⧸ (Submodule.span ℤ {h} ⊔ K_M).submoduleOf A) ∣ (M.integralNorm h).natAbs := by
  intro L₀ A K_M
  let H_K := (Submodule.span ℤ {h} ⊔ K_M).submoduleOf A
  have hKM : K_M = L₀ ⊓ A := embedRestrictSubmodule_orthogonal M L₀ P
  let qMap : A →ₗ[ℤ] (M ⧸ (Submodule.span ℤ {h} ⊔ L₀)) :=
    (Submodule.span ℤ {h} ⊔ L₀).mkQ.comp A.subtype
  have hker : LinearMap.ker qMap = H_K := by
    ext ⟨x, hxA⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    change x ∈ Submodule.span ℤ {h} ⊔ L₀ ↔ x ∈ Submodule.span ℤ {h} ⊔ K_M
    have hsup_le : Submodule.span ℤ {h} ⊔ K_M ≤ Submodule.span ℤ {h} ⊔ L₀ :=
      sup_le_sup_left (hKM ▸ inf_le_left) _
    exact ⟨fun hx ↦ mem_sup_embed_orthogonal_of_mem_sup M L₀ rfl P hxA hx, fun hx ↦ hsup_le hx⟩
  let inj : (A ⧸ H_K) →ₗ[ℤ] (M ⧸ (Submodule.span ℤ {h} ⊔ L₀)) :=
    H_K.liftQ qMap (le_of_eq hker.symm)
  have hinj : Function.Injective inj := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using Submodule.Quotient.induction_on with
    | _ a =>
      rw [Submodule.liftQ_apply] at hz
      have ha : a ∈ H_K := hker ▸ LinearMap.mem_ker.mpr hz
      exact (Submodule.Quotient.mk_eq_zero H_K).mpr ha
  have hdvd_quot : Nat.card (A ⧸ H_K) ∣ Nat.card (M ⧸ (Submodule.span ℤ {h} ⊔ L₀)) :=
    AddSubgroup.card_dvd_of_injective inj.toAddMonoidHom hinj
  rw [M.natCard_quotient_sup_orthogonal_span_singleton hh] at hdvd_quot
  have hdm : M.divisibility h ∣ (M.integralNorm h).natAbs := Int.natCast_dvd_natCast.mp <|
    (M.divisibility_dvd_integralNorm h).trans (Int.dvd_natAbs.mpr dvd_rfl)
  exact hdvd_quot.trans (Nat.div_dvd_of_dvd hdm)

private theorem isLattice_restrict_submoduleOf_saturation
    {B A : Submodule ℤ M} (hle : B ≤ A) (hsat : A = B.saturation) :
    (((B.submoduleOf A).map (M.restrictCarrierEquiv A).toLinearMap).map
      (M.restrict A).carrier.subtype).IsFullLattice ℚ := by
  let eA : A ≃ₗ[ℤ] M.restrict A := M.restrictCarrierEquiv A
  let H : Submodule ℤ A := B.submoduleOf A
  let H' : Submodule ℤ (M.restrict A) := H.map eA.toLinearMap
  have : FiniteDimensional ℚ (ℚ ⊗[ℤ] A) := (M.restrict A).finiteDimensional
  have : Module.Finite ℤ A := Module.Finite.of_surjective eA.symm.toLinearMap eA.symm.surjective
  refine
    { toIsLattice := Submodule.IsLattice.mono ℚ ((M.restrict A).carrier.map_subtype_le H')
      span_eq_top := Submodule.eq_top_of_finrank_eq ?_ }
  have hspan_eq : Submodule.span ℚ ((H'.map (M.restrict A).carrier.subtype : Submodule ℤ _) :
      Set (ℚ ⊗[ℤ] A)) = (M.restrict A).ambientSpan H' := rfl
  have hfr1 : Module.finrank ℤ H' = Module.finrank ℤ H :=
    (Submodule.equivMapOfInjective (f := eA.toLinearMap) eA.injective H).symm.finrank_eq
  have hfr2 : Module.finrank ℤ H = Module.finrank ℤ B :=
    (Submodule.submoduleOfEquivOfLe hle).finrank_eq
  have hfrA : Module.finrank ℤ A = Module.finrank ℚ (ℚ ⊗[ℤ] A) := by
    rw [eA.finrank_eq, (M.restrict A).finrank_carrier]
  rw [hspan_eq, (M.restrict A).finrank_ambientSpan_eq_finrank, hfr1, hfr2,
    ← M.finrank_saturation B, ← hsat, hfrA]

private noncomputable def restrictSubmoduleOfIsometry
    {B A : Submodule ℤ M} (hle : B ≤ A) (hsat : A = B.saturation) :
    let H' := (B.submoduleOf A).map (M.restrictCarrierEquiv A).toLinearMap
    let H_carrier := H'.map (M.restrict A).carrier.subtype
    have : H_carrier.IsFullLattice ℚ := isLattice_restrict_submoduleOf_saturation M hle hsat
    Isometry (M.restrict B)
      ((M.restrict A).restrictFull H_carrier ((M.restrict A).carrier.map_subtype_le H')) := by
  intro H' H_carrier
  have : H_carrier.IsFullLattice ℚ := isLattice_restrict_submoduleOf_saturation M hle hsat
  let eA : A ≃ₗ[ℤ] M.restrict A := M.restrictCarrierEquiv A
  let M_H : TauCeti.IntegralLattice (ℚ ⊗[ℤ] A) :=
    (M.restrict A).restrictFull H_carrier ((M.restrict A).carrier.map_subtype_le H')
  let incl : B →ₗ[ℤ] M_H :=
    { toFun := fun z ↦ ⟨(eA ⟨z.1, hle z.2⟩ : ℚ ⊗[ℤ] A), by
        rw [(M.restrict A).restrictFull_carrier]
        exact ⟨eA ⟨z.1, hle z.2⟩, ⟨⟨z.1, hle z.2⟩, z.2, rfl⟩, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext <| by
        change (eA (⟨a.1, hle a.2⟩ + ⟨b.1, hle b.2⟩) : ℚ ⊗[ℤ] A) =
          (eA ⟨a.1, hle a.2⟩ : ℚ ⊗[ℤ] A) + (eA ⟨b.1, hle b.2⟩ : ℚ ⊗[ℤ] A)
        rw [map_add, Submodule.coe_add]
      map_smul' := fun r a ↦ Subtype.ext <| by
        change (eA (r • ⟨a.1, hle a.2⟩) : ℚ ⊗[ℤ] A) =
          r • (eA ⟨a.1, hle a.2⟩ : ℚ ⊗[ℤ] A)
        rw [map_smul]
        rfl }
  have hbij : Function.Bijective incl := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have hval : (eA ⟨a.1, hle a.2⟩ : ℚ ⊗[ℤ] A) = (eA ⟨b.1, hle b.2⟩ : ℚ ⊗[ℤ] A) :=
        congrArg (Subtype.val : M_H → ℚ ⊗[ℤ] A) hab
      have h1 : eA ⟨a.1, hle a.2⟩ = eA ⟨b.1, hle b.2⟩ := Subtype.ext hval
      have h2 : (⟨a.1, hle a.2⟩ : A) = ⟨b.1, hle b.2⟩ := eA.injective h1
      exact Subtype.ext (congrArg (Subtype.val : A → M) h2)
    · rw [(M.restrict A).restrictFull_carrier] at hy
      obtain ⟨_, ⟨a, ha, rfl⟩, huy⟩ := hy
      exact ⟨⟨a.1, ha⟩, Subtype.ext huy⟩
  let e : M.restrict B ≃ₗ[ℤ] M_H :=
    (M.restrictCarrierEquiv B).symm.trans (LinearEquiv.ofBijective incl hbij)
  refine Isometry.ofCarrierEquiv e fun x y ↦ ?_
  obtain ⟨u, rfl⟩ := (M.restrictCarrierEquiv B).surjective x
  obtain ⟨w, rfl⟩ := (M.restrictCarrierEquiv B).surjective y
  rw [M.integralForm_restrictCarrierEquiv]
  apply Int.cast_injective (α := ℚ)
  rw [M_H.integralForm_cast, (M.restrict A).restrictFull_form]
  have hcoe (z : B) : (e (M.restrictCarrierEquiv B z) : ℚ ⊗[ℤ] A) =
      (eA ⟨z.1, hle z.2⟩ : ℚ ⊗[ℤ] A) := by
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]; rfl
  rw [hcoe, hcoe, ← (M.restrict A).integralForm_cast, M.integralForm_restrictCarrierEquiv]

private theorem discriminant_restrict_le_eq_mul_natCard_sq
    {B A : Submodule ℤ M} (hle : B ≤ A) (hsat : A = B.saturation) :
    (M.restrict B).discriminant =
      (M.restrict A).discriminant * (Nat.card (A ⧸ B.submoduleOf A)) ^ 2 := by
  let H : Submodule ℤ A := B.submoduleOf A
  let H' : Submodule ℤ (M.restrict A) := H.map (M.restrictCarrierEquiv A).toLinearMap
  let H_carrier : Submodule ℤ (ℚ ⊗[ℤ] A) := H'.map (M.restrict A).carrier.subtype
  have : H_carrier.IsFullLattice ℚ := isLattice_restrict_submoduleOf_saturation M hle hsat
  let M_H : TauCeti.IntegralLattice (ℚ ⊗[ℤ] A) :=
    (M.restrict A).restrictFull H_carrier ((M.restrict A).carrier.map_subtype_le H')
  have hM_H_iso : Isometry (M.restrict B) M_H := restrictSubmoduleOfIsometry M hle hsat
  have hM_H_le : M_H.carrier ≤ (M.restrict A).carrier := by
    rw [show M_H.carrier = H_carrier from (M.restrict A).restrictFull_carrier _ _]
    exact (M.restrict A).carrier.map_subtype_le H'
  have hscale := M_H.discriminant_eq_mul_relIndex_sq (M.restrict A)
    ((M.restrict A).restrictFull_form _ _) hM_H_le
  have hrel_eq : M_H.carrier.toAddSubgroup.relIndex (M.restrict A).carrier.toAddSubgroup =
      Nat.card (A ⧸ H) := by
    rw [(M.restrict A).relIndex_restrictFull_eq_natCard_quotient H']
    exact (Nat.card_congr
      (Submodule.Quotient.equiv H H' (M.restrictCarrierEquiv A) rfl).toEquiv).symm
  rw [← hM_H_iso.discriminant_eq, hrel_eq] at hscale
  exact hscale

private theorem discriminant_restrict_embedRestrictSubmodule_eq_orthogonal [M.IsNondegenerate]
    (hM : M.IsUnimodular) (L₀ P_M : Submodule ℤ M) (hL₀ : L₀.IsSaturated)
    (P : Submodule ℤ (M.restrict L₀)) (hPM : P_M = embedRestrictSubmodule M L₀ P)
    (hPsat : P.IsSaturated) [((M.restrict L₀).restrict P).IsNondegenerate] :
    (M.restrict (M.integralForm.orthogonal P_M)).discriminant =
      ((M.restrict L₀).restrict P).discriminant := by
  have hP_iso : Isometry ((M.restrict L₀).restrict P) (M.restrict P_M) :=
    (restrictEmbedRestrictSubmoduleIsometry M L₀ P).trans (restrictOfEqIsometry M hPM.symm)
  have : (M.restrict P_M).IsNondegenerate := hP_iso.isNondegenerate_iff.mp inferInstance
  have hPsatM : P_M.IsSaturated :=
    hPM ▸ isSaturated_embedRestrictSubmodule M L₀ hL₀ P hPsat
  rw [← M.discriminant_restrict_eq_discriminant_orthogonal P_M hM hPsatM, hP_iso.discriminant_eq]

private theorem natCard_quotient_span_sup_sq_mul_discriminant_aux [M.IsNondegenerate]
    (hh : M.integralNorm h ≠ 0) (L₀ A K_M : Submodule ℤ M)
    (hL₀ : L₀ = M.integralForm.orthogonal (Submodule.span ℤ {h}))
    (P K : Submodule ℤ (M.restrict L₀))
    (hA : A = M.integralForm.orthogonal (embedRestrictSubmodule M L₀ P))
    (hK : K = (M.restrict L₀).integralForm.orthogonal P)
    (hKM_def : K_M = embedRestrictSubmodule M L₀ K)
    (hM : M.IsUnimodular) (hPsat : P.IsSaturated) [((M.restrict L₀).restrict P).IsNondegenerate] :
    (Nat.card (A ⧸ (Submodule.span ℤ {h} ⊔ K_M).submoduleOf A)) ^ 2 *
        ((M.restrict L₀).restrict P).discriminant =
      (M.integralNorm h).natAbs * ((M.restrict L₀).restrict K).discriminant := by
  -- Step 1: Decompose `M.restrict (ℤ ∙ h ⊔ K_M)` as `⟨q(h)⟩ ⊥ (M|_{L₀})|_K` to compute its
  -- discriminant.
  have hh0 : h ≠ 0 := fun h0 ↦ hh (by rw [h0, integralNorm_apply]; simp)
  have : (M.restrict (Submodule.span ℤ {h})).IsNondegenerate :=
    M.isNondegenerate_restrict_span_singleton hh
  have hK_iso : Isometry ((M.restrict L₀).restrict K) (M.restrict K_M) :=
    (restrictEmbedRestrictSubmoduleIsometry M L₀ K).trans (restrictOfEqIsometry M hKM_def.symm)
  have hKM : K_M = L₀ ⊓ A := by
    rw [hKM_def, hK, hA]; exact embedRestrictSubmodule_orthogonal M L₀ P
  have hKM_le_L₀ : K_M ≤ L₀ := hKM ▸ inf_le_left
  have hKM_orth : K_M ≤ M.integralForm.orthogonal (Submodule.span ℤ {h}) := hL₀ ▸ hKM_le_L₀
  have hdisj : Disjoint (Submodule.span ℤ {h}) K_M :=
    (M.disjoint_orthogonal_of_restrict_nondegenerate (Submodule.span ℤ {h})).mono_right hKM_orth
  have hle_A : Submodule.span ℤ {h} ⊔ K_M ≤ A :=
    sup_le (hA ▸ span_singleton_le_orthogonal_embed M L₀ hL₀ P) (hKM ▸ inf_le_right)
  have hdisc_sup : (M.restrict (Submodule.span ℤ {h} ⊔ K_M)).discriminant =
      (M.integralNorm h).natAbs * ((M.restrict L₀).restrict K).discriminant := by
    rw [(restrictSupIsometryOrthogonalSum M (Submodule.span ℤ {h}) K_M
        hdisj hKM_orth).discriminant_eq,
      discriminant_orthogonalSum, (M.restrictSpanSingletonIsometryRankOne hh0).discriminant_eq,
      rankOne_discriminant, hK_iso.discriminant_eq]
  -- Step 2: Scale `disc(M|_{H_K}) = disc(M|_A) * [A : H_K]^2` via the saturation identity
  -- `A = (ℤ ∙ h ⊔ K_M).saturation` and equate `disc(M|_A) = disc(P)` by unimodular duality.
  have hA_sat : A = (Submodule.span ℤ {h} ⊔ K_M).saturation := by
    subst hL₀ hA hK hKM_def; exact orthogonal_map_eq_saturation_span_sup M hh P
  have hscale := discriminant_restrict_le_eq_mul_natCard_sq M hle_A hA_sat
  have hdiscA : (M.restrict A).discriminant = ((M.restrict L₀).restrict P).discriminant := by
    rw [hA]
    exact discriminant_restrict_embedRestrictSubmodule_eq_orthogonal M hM L₀ _
      (hL₀ ▸ M.isSaturated_orthogonal _) P rfl hPsat
  rw [hdisc_sup, hdiscA] at hscale
  simpa only [mul_comm] using hscale.symm

/-- **Unimodular algebraic-lattice index formula**:
`[A : H_K]² · disc(P) = |(h, h)| · disc(K)`. -/
theorem natCard_quotient_span_sup_sq_mul_discriminant [M.IsNondegenerate]
    (hh : M.integralNorm h ≠ 0)
    (P : Submodule ℤ (M.restrict (M.integralForm.orthogonal (Submodule.span ℤ {h}))))
    (hM : M.IsUnimodular) (hPsat : P.IsSaturated)
    [((M.restrict (M.integralForm.orthogonal (Submodule.span ℤ {h}))).restrict P).IsNondegenerate] :
    let L₀ := M.integralForm.orthogonal (Submodule.span ℤ {h})
    let A := M.integralForm.orthogonal (embedRestrictSubmodule M L₀ P)
    let K := (M.restrict L₀).integralForm.orthogonal P
    let K_M := embedRestrictSubmodule M L₀ K
    (Nat.card (A ⧸ (Submodule.span ℤ {h} ⊔ K_M).submoduleOf A)) ^ 2 *
        ((M.restrict L₀).restrict P).discriminant =
      (M.integralNorm h).natAbs * ((M.restrict L₀).restrict K).discriminant :=
  natCard_quotient_span_sup_sq_mul_discriminant_aux M hh _ _ _ rfl P _ rfl rfl rfl hM hPsat

/-- **Prime dichotomy for the algebraic-lattice index**: when `|(h, h)|` is prime, the index
`[A : H_K]` is either `1` or `|(h, h)|`. -/
theorem natCard_quotient_span_sup_eq_one_or_natAbs [M.IsNondegenerate]
    (hh : M.integralNorm h ≠ 0)
    (P : Submodule ℤ (M.restrict (M.integralForm.orthogonal (Submodule.span ℤ {h}))))
    (hp : (M.integralNorm h).natAbs.Prime) :
    let L₀ := M.integralForm.orthogonal (Submodule.span ℤ {h})
    let A := M.integralForm.orthogonal (embedRestrictSubmodule M L₀ P)
    let K_M := embedRestrictSubmodule M L₀ ((M.restrict L₀).integralForm.orthogonal P)
    Nat.card (A ⧸ (Submodule.span ℤ {h} ⊔ K_M).submoduleOf A) = 1 ∨
      Nat.card (A ⧸ (Submodule.span ℤ {h} ⊔ K_M).submoduleOf A) = (M.integralNorm h).natAbs :=
  (Nat.dvd_prime hp).mp (natCard_quotient_span_sup_dvd_natAbs_integralNorm M hh P)

/-- When the algebraic-lattice index `[A : H_K]` equals `1`, the orthogonal complement `A = P_M^⊥`
equals `Submodule.span ℤ {h} ⊔ K_M`. -/
theorem orthogonal_map_eq_span_sup_of_natCard_eq_one (hh : M.integralNorm h ≠ 0)
    (P : Submodule ℤ (M.restrict (M.integralForm.orthogonal (Submodule.span ℤ {h}))))
    (h1 :
      let L₀ := M.integralForm.orthogonal (Submodule.span ℤ {h})
      let A := M.integralForm.orthogonal (embedRestrictSubmodule M L₀ P)
      let K_M := embedRestrictSubmodule M L₀ ((M.restrict L₀).integralForm.orthogonal P)
      Nat.card (A ⧸ (Submodule.span ℤ {h} ⊔ K_M).submoduleOf A) = 1) :
    let L₀ := M.integralForm.orthogonal (Submodule.span ℤ {h})
    M.integralForm.orthogonal (embedRestrictSubmodule M L₀ P) =
      Submodule.span ℤ {h} ⊔
        embedRestrictSubmodule M L₀ ((M.restrict L₀).integralForm.orthogonal P) := by
  intro L₀
  set A := M.integralForm.orthogonal (embedRestrictSubmodule M L₀ P)
  set K_M := embedRestrictSubmodule M L₀ ((M.restrict L₀).integralForm.orthogonal P)
  let H_K := (Submodule.span ℤ {h} ⊔ K_M).submoduleOf A
  have hA_sat : A = (Submodule.span ℤ {h} ⊔ K_M).saturation :=
    orthogonal_map_eq_saturation_span_sup M hh P
  have : Subsingleton (A ⧸ H_K) := (Nat.card_eq_one_iff_unique.mp h1).1
  have hle : Submodule.span ℤ {h} ⊔ K_M ≤ A := hA_sat ▸ Submodule.le_saturation _
  refine le_antisymm (fun x hxA ↦ ?_) hle
  exact (Submodule.Quotient.mk_eq_zero H_K).mp
    (Subsingleton.elim (Submodule.Quotient.mk ⟨x, hxA⟩) 0)

/-- When `[A : H_K] = 1`, `M.restrict A` is isometric to
`(rankOne (M.integralNorm h)).orthogonalSum ((M.restrict L₀).restrict K)`. -/
noncomputable def restrictOrthogonalIsometryOfNatCardEqOne (hh : M.integralNorm h ≠ 0)
    (P : Submodule ℤ (M.restrict (M.integralForm.orthogonal (Submodule.span ℤ {h}))))
    (h1 :
      let L₀ := M.integralForm.orthogonal (Submodule.span ℤ {h})
      let A := M.integralForm.orthogonal (embedRestrictSubmodule M L₀ P)
      let K_M := embedRestrictSubmodule M L₀ ((M.restrict L₀).integralForm.orthogonal P)
      Nat.card (A ⧸ (Submodule.span ℤ {h} ⊔ K_M).submoduleOf A) = 1) :
    let L₀ := M.integralForm.orthogonal (Submodule.span ℤ {h})
    Isometry (M.restrict (M.integralForm.orthogonal (embedRestrictSubmodule M L₀ P)))
      ((rankOne (M.integralNorm h)).orthogonalSum
        ((M.restrict L₀).restrict ((M.restrict L₀).integralForm.orthogonal P))) := by
  intro L₀
  let K := (M.restrict L₀).integralForm.orthogonal P
  let K_M := embedRestrictSubmodule M L₀ K
  have hh0 : h ≠ 0 := fun h0 ↦ hh (by rw [h0, integralNorm_apply]; simp)
  have : (M.restrict (Submodule.span ℤ {h})).IsNondegenerate :=
    M.isNondegenerate_restrict_span_singleton hh
  have hA_eq : M.integralForm.orthogonal (embedRestrictSubmodule M L₀ P) =
      Submodule.span ℤ {h} ⊔ K_M :=
    orthogonal_map_eq_span_sup_of_natCard_eq_one M hh P h1
  have hKM : K_M = L₀ ⊓ M.integralForm.orthogonal (embedRestrictSubmodule M L₀ P) :=
    embedRestrictSubmodule_orthogonal M L₀ P
  have hKM_le_L₀ : K_M ≤ L₀ := hKM ▸ inf_le_left
  have hdisj : Disjoint (Submodule.span ℤ {h}) K_M :=
    (M.disjoint_orthogonal_of_restrict_nondegenerate (Submodule.span ℤ {h})).mono_right hKM_le_L₀
  exact ((restrictOfEqIsometry M hA_eq).trans
    (restrictSupIsometryOrthogonalSum M (Submodule.span ℤ {h}) K_M hdisj hKM_le_L₀)).trans
    ((M.restrictSpanSingletonIsometryRankOne hh0).orthogonalSum
      (restrictEmbedRestrictSubmoduleIsometry M L₀ K).symm)

end AlgebraicIndexSetup

end UnimodularAlgebraicIndex

/-! ## Concrete non-vacuity and prime-dichotomy witnesses on `unitLattice (Fin 2)` -/

section Witnesses

private theorem orthogonal_top_eq_bot {W : Type*} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) [L.IsNondegenerate] :
    L.integralForm.orthogonal ⊤ = ⊥ := by
  ext x
  rw [Submodule.mem_bot, LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun hx ↦ ?_, fun hx y _ ↦ by rw [hx, map_zero]⟩
  exact (L.nondegenerate_integralForm_iff.mpr L.form_nondegenerate).1 x fun y ↦
    L.isSymm_integralForm.eq y x ▸ hx y Submodule.mem_top

private noncomputable def restrictTopIsometry {W : Type*} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) :
    Isometry (L.restrict (⊤ : Submodule ℤ L)) L := by
  let e : L.restrict (⊤ : Submodule ℤ L) ≃ₗ[ℤ] L :=
    (L.restrictCarrierEquiv ⊤).symm.trans Submodule.topEquiv
  refine Isometry.ofCarrierEquiv e fun x y ↦ ?_
  obtain ⟨u, hu⟩ := (L.restrictCarrierEquiv ⊤).surjective x
  obtain ⟨w, hw⟩ := (L.restrictCarrierEquiv ⊤).surjective y
  have he (z : (⊤ : Submodule ℤ L)) : e (L.restrictCarrierEquiv ⊤ z) = z.1 := by
    change Submodule.topEquiv ((L.restrictCarrierEquiv ⊤).symm (L.restrictCarrierEquiv ⊤ z)) = z.1
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [← hu, ← hw, he u, he w, L.integralForm_restrictCarrierEquiv]

private theorem discriminant_restrict_bot {W : Type*} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) :
    (L.restrict (⊥ : Submodule ℤ L)).discriminant = 1 := by
  have hsub : Subsingleton (L.restrict (⊥ : Submodule ℤ L)) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨⟨x, hx⟩, hxa⟩ := (L.restrictCarrierEquiv ⊥).surjective a
    obtain ⟨⟨y, hy⟩, hyb⟩ := (L.restrictCarrierEquiv ⊥).surjective b
    rw [Submodule.mem_bot] at hx hy
    subst hx hy
    rw [← hxa, ← hyb]
  let b : Basis (Fin 0) ℤ (L.restrict (⊥ : Submodule ℤ L)) := Module.Basis.empty _
  rw [(L.restrict ⊥).discriminant_eq_natAbs_gramDet b, gramDet_def, Matrix.det_isEmpty,
    Int.natAbs_one]

-- Non-vacuity and non-triviality of `unimodularOrthogonalLiftHom` on `ℤ²`.
example :
    let M := unitLattice (Fin 2)
    let e₀ := unitLatticeBasis (Fin 2) 0
    let e₁ := unitLatticeBasis (Fin 2) 1
    let S := Submodule.span ℤ {e₀}
    have : (M.restrict S).IsNondegenerate :=
      M.isNondegenerate_restrict_span_singleton (by
        have hnorm : M.integralNorm e₀ = 1 := by
          rw [integralNorm_apply, ← gramMatrix_apply (L := M) (unitLatticeBasis (Fin 2)),
            gramMatrix_unitLatticeBasis, Matrix.one_apply_eq]
        omega)
    ∃ g : Isometry.discriminantKernel (M.restrict (M.integralForm.orthogonal S)),
      unimodularOrthogonalLiftHom M S g (e₀ : Fin 2 → ℚ) = (e₀ : Fin 2 → ℚ) ∧
      unimodularOrthogonalLiftHom M S g (e₁ : Fin 2 → ℚ) = -(e₁ : Fin 2 → ℚ) ∧
      unimodularOrthogonalLiftHom M S g ≠ 1 := by
  intro M e₀ e₁ S _
  let T := M.integralForm.orthogonal S
  have hnorm : M.integralNorm e₀ = 1 := by
    rw [integralNorm_apply, ← gramMatrix_apply (L := M) (unitLatticeBasis (Fin 2)),
      gramMatrix_unitLatticeBasis, Matrix.one_apply_eq]
  have hne : M.integralNorm e₀ ≠ 0 := by rw [hnorm]; exact one_ne_zero
  have hdiv_dvd : M.divisibility e₀ ∣ (M.integralNorm e₀).natAbs :=
    Int.natCast_dvd_natCast.mp <|
      (M.divisibility_dvd_integralNorm e₀).trans (Int.dvd_natAbs.mpr dvd_rfl)
  have hdiv_one : M.divisibility e₀ = 1 := by
    rw [hnorm, Int.natAbs_one] at hdiv_dvd
    exact Nat.dvd_one.mp hdiv_dvd
  have hdiscT : (M.restrict T).discriminant = 1 := by
    have hsq := M.divisibility_sq_mul_discriminant_orthogonal hne
    rw [hdiv_one, one_pow, one_mul, hnorm, Int.natAbs_one, unitLattice_discriminant, mul_one] at hsq
    exact hsq
  have hTunim : (M.restrict T).IsUnimodular :=
    (M.restrict T).isUnimodular_iff_discriminant_eq_one.mpr hdiscT
  let g : Isometry.discriminantKernel (M.restrict T) :=
    ⟨Isometry.neg (M.restrict T), by rw [hTunim.discriminantKernel_eq_top]; trivial⟩
  have he₁T : e₁ ∈ T := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro s hs
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
    have h01 : M.integralForm e₀ e₁ = 0 := by
      rw [← gramMatrix_apply (L := M) (unitLatticeBasis (Fin 2)), gramMatrix_unitLatticeBasis,
        Matrix.one_apply_ne Fin.zero_ne_one]
    rw [LinearMap.BilinForm.smul_left, h01, mul_zero]
  have hfix : unimodularOrthogonalLiftHom M S g (e₀ : Fin 2 → ℚ) = (e₀ : Fin 2 → ℚ) :=
    unimodularOrthogonalLiftHom_apply_of_mem_left M S g (Submodule.mem_span_singleton_self e₀)
  have hneg : unimodularOrthogonalLiftHom M S g (e₁ : Fin 2 → ℚ) = -(e₁ : Fin 2 → ℚ) := by
    rw [unimodularOrthogonalLiftHom_apply_of_mem_right M S g he₁T]
    change M.restrictMap T ((Isometry.neg (M.restrict T))
      ((M.restrictCarrierEquiv T ⟨e₁, he₁T⟩ : M.restrict T) : ℚ ⊗[ℤ] T)) = -(e₁ : Fin 2 → ℚ)
    rw [Isometry.neg_apply, map_neg, coe_restrictCarrierEquiv_apply, restrictMap_tmul, one_smul]
  refine ⟨g, hfix, hneg, fun h1 ↦ ?_⟩
  have h1e : unimodularOrthogonalLiftHom M S g (e₁ : Fin 2 → ℚ) = (e₁ : Fin 2 → ℚ) := by
    rw [h1, Isometry.one_apply]
  have hval : (e₁ : Fin 2 → ℚ) 1 = -(e₁ : Fin 2 → ℚ) 1 := congrFun (h1e.symm.trans hneg) 1
  have hcoord : (e₁ : Fin 2 → ℚ) 1 = 1 := by
    change ((unitLatticeBasis (Fin 2) 1 : M) : Fin 2 → ℚ) 1 = 1
    rw [coe_unitLatticeBasis_apply, Pi.basisFun_apply]
    simp only [Pi.single_eq_same]
  linarith

private theorem witness_branch_index_one {W : Type*} [AddCommGroup W] [Module ℚ W]
    (M : TauCeti.IntegralLattice W) [M.IsNondegenerate] (hM : M.IsUnimodular)
    {h : M} (hh : M.integralNorm h ≠ 0) (hdiv : M.divisibility h = 1)
    (hnorm_abs : (M.integralNorm h).natAbs = 2) (hdiscM : M.discriminant = 1) :
    let L₀ := M.integralForm.orthogonal (Submodule.span ℤ {h})
    let A₁ := M.integralForm.orthogonal (embedRestrictSubmodule M L₀ ⊤)
    let K_M₁ := embedRestrictSubmodule M L₀ ((M.restrict L₀).integralForm.orthogonal ⊤)
    Nat.card (A₁ ⧸ (Submodule.span ℤ {h} ⊔ K_M₁).submoduleOf A₁) = 1 := by
  intro L₀ A₁ K_M₁
  have : (M.restrict (Submodule.span ℤ {h})).IsNondegenerate :=
    M.isNondegenerate_restrict_span_singleton hh
  have : ((M.restrict L₀).restrict (⊤ : Submodule ℤ (M.restrict L₀))).IsNondegenerate :=
    (restrictTopIsometry (M.restrict L₀)).isNondegenerate_iff.mpr inferInstance
  have hdiscL₀ : (M.restrict L₀).discriminant = 2 := by
    have hsq := M.divisibility_sq_mul_discriminant_orthogonal hh
    rw [hdiv, one_pow, one_mul, hnorm_abs, hdiscM, mul_one] at hsq
    exact hsq
  have hdisc_top :
      ((M.restrict L₀).restrict (⊤ : Submodule ℤ (M.restrict L₀))).discriminant = 2 := by
    rw [(restrictTopIsometry (M.restrict L₀)).discriminant_eq, hdiscL₀]
  have hdisc_Ktop :
      ((M.restrict L₀).restrict ((M.restrict L₀).integralForm.orthogonal ⊤)).discriminant = 1 := by
    rw [orthogonal_top_eq_bot (M.restrict L₀), discriminant_restrict_bot]
  have hformula := natCard_quotient_span_sup_sq_mul_discriminant M hh
    (⊤ : Submodule ℤ (M.restrict L₀)) hM Submodule.isSaturated_top
  have hsq : Nat.card (A₁ ⧸ (Submodule.span ℤ {h} ⊔ K_M₁).submoduleOf A₁) ^ 2 * 2 = 2 * 1 := by
    calc Nat.card (A₁ ⧸ (Submodule.span ℤ {h} ⊔ K_M₁).submoduleOf A₁) ^ 2 * 2
        = Nat.card (A₁ ⧸ (Submodule.span ℤ {h} ⊔ K_M₁).submoduleOf A₁) ^ 2 *
            ((M.restrict L₀).restrict (⊤ : Submodule ℤ (M.restrict L₀))).discriminant := by
          rw [hdisc_top]
      _ = (M.integralNorm h).natAbs *
            ((M.restrict L₀).restrict ((M.restrict L₀).integralForm.orthogonal ⊤)).discriminant :=
          hformula
      _ = 2 * 1 := by rw [hnorm_abs, hdisc_Ktop]
  have hsq1 : Nat.card (A₁ ⧸ (Submodule.span ℤ {h} ⊔ K_M₁).submoduleOf A₁) ^ 2 = 1 := by omega
  exact (Nat.pow_eq_one.mp hsq1).resolve_right (Nat.succ_ne_zero 1)

private theorem witness_branch_index_two {W : Type*} [AddCommGroup W] [Module ℚ W]
    (M : TauCeti.IntegralLattice W) [M.IsNondegenerate]
    {h : M} (hh : M.integralNorm h ≠ 0) (hdiv : M.divisibility h = 1)
    (hnorm_abs : (M.integralNorm h).natAbs = 2) :
    let L₀ := M.integralForm.orthogonal (Submodule.span ℤ {h})
    let A₂ := M.integralForm.orthogonal (embedRestrictSubmodule M L₀ ⊥)
    let K_M₂ := embedRestrictSubmodule M L₀ ((M.restrict L₀).integralForm.orthogonal ⊥)
    Nat.card (A₂ ⧸ (Submodule.span ℤ {h} ⊔ K_M₂).submoduleOf A₂) = 2 := by
  intro L₀ A₂ K_M₂
  have hA₂ : A₂ = ⊤ := by
    ext x
    simp only [A₂, embedRestrictSubmodule_bot, Submodule.mem_top, iff_true,
      LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_bot]
    rintro y hy
    rw [hy, map_zero, LinearMap.zero_apply]
  have hKM₂ : K_M₂ = L₀ := by
    have horth_bot : (M.restrict L₀).integralForm.orthogonal ⊥ = ⊤ := by
      ext x
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      simp only [Submodule.mem_bot, forall_eq, map_zero, LinearMap.zero_apply, Submodule.mem_top]
    dsimp only [K_M₂]
    rw [horth_bot, embedRestrictSubmodule_top]
  let H₂ := (Submodule.span ℤ {h} ⊔ K_M₂).submoduleOf A₂
  let eTop : A₂ ≃ₗ[ℤ] M := (LinearEquiv.ofEq A₂ ⊤ hA₂).trans Submodule.topEquiv
  have heq : (A₂ ⧸ H₂) ≃ₗ[ℤ] (M ⧸ (Submodule.span ℤ {h} ⊔ L₀)) :=
    Submodule.Quotient.equiv H₂ (Submodule.span ℤ {h} ⊔ L₀) eTop (by
      ext x
      rw [Submodule.mem_map]
      simp only [H₂, Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
        LinearEquiv.coe_coe, hKM₂]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, hA₂ ▸ trivial⟩, hx, rfl⟩⟩)
  rw [Nat.card_congr heq.toEquiv, M.natCard_quotient_sup_orthogonal_span_singleton hh,
    hnorm_abs, hdiv]

-- Realization of both prime-dichotomy index branches (`1` and `2`) on `unitLattice (Fin 2)`
-- with `h := e₀ + e₁` (`q(h) = 2`).
example :
    let M := unitLattice (Fin 2)
    let h := unitLatticeBasis (Fin 2) 0 + unitLatticeBasis (Fin 2) 1
    let L₀ := M.integralForm.orthogonal (Submodule.span ℤ {h})
    let A₁ := M.integralForm.orthogonal (embedRestrictSubmodule M L₀ ⊤)
    let K_M₁ := embedRestrictSubmodule M L₀ ((M.restrict L₀).integralForm.orthogonal ⊤)
    let A₂ := M.integralForm.orthogonal (embedRestrictSubmodule M L₀ ⊥)
    let K_M₂ := embedRestrictSubmodule M L₀ ((M.restrict L₀).integralForm.orthogonal ⊥)
    M.integralNorm h = 2 ∧
      Nat.card (A₁ ⧸ (Submodule.span ℤ {h} ⊔ K_M₁).submoduleOf A₁) = 1 ∧
      Nat.card (A₂ ⧸ (Submodule.span ℤ {h} ⊔ K_M₂).submoduleOf A₂) = 2 ∧
      Nonempty (Isometry (M.restrict A₁)
        ((rankOne (M.integralNorm h)).orthogonalSum
          ((M.restrict L₀).restrict ((M.restrict L₀).integralForm.orthogonal ⊤)))) := by
  intro M h L₀ A₁ K_M₁ A₂ K_M₂
  have h00 : M.integralForm (unitLatticeBasis (Fin 2) 0) (unitLatticeBasis (Fin 2) 0) = 1 := by
    rw [← gramMatrix_apply (L := M) (unitLatticeBasis (Fin 2)), gramMatrix_unitLatticeBasis,
      Matrix.one_apply_eq]
  have h11 : M.integralForm (unitLatticeBasis (Fin 2) 1) (unitLatticeBasis (Fin 2) 1) = 1 := by
    rw [← gramMatrix_apply (L := M) (unitLatticeBasis (Fin 2)), gramMatrix_unitLatticeBasis,
      Matrix.one_apply_eq]
  have h01 : M.integralForm (unitLatticeBasis (Fin 2) 0) (unitLatticeBasis (Fin 2) 1) = 0 := by
    rw [← gramMatrix_apply (L := M) (unitLatticeBasis (Fin 2)), gramMatrix_unitLatticeBasis,
      Matrix.one_apply_ne Fin.zero_ne_one]
  have hnorm : M.integralNorm h = 2 := by
    dsimp only [h]
    rw [integralNorm_add, integralNorm_apply, integralNorm_apply, h00, h11, h01]
    norm_num
  have hh : M.integralNorm h ≠ 0 := by rw [hnorm]; norm_num
  have hnorm_abs : (M.integralNorm h).natAbs = 2 := by rw [hnorm]; rfl
  have hdiv_one : M.divisibility h = 1 := by
    have hdiv_dvd := M.divisibility_dvd_integralForm h (unitLatticeBasis (Fin 2) 0)
    have hval : M.integralForm h (unitLatticeBasis (Fin 2) 0) = 1 := by
      dsimp only [h]
      rw [map_add, LinearMap.add_apply, h00, M.isSymm_integralForm.eq, h01, add_zero]
    rw [hval] at hdiv_dvd
    exact Nat.dvd_one.mp
      (Int.natCast_dvd_natCast.mp (by simpa only [Int.natCast_one] using hdiv_dvd))
  have hidx1 : Nat.card (A₁ ⧸ (Submodule.span ℤ {h} ⊔ K_M₁).submoduleOf A₁) = 1 :=
    witness_branch_index_one M (isUnimodular_unitLattice (Fin 2)) hh hdiv_one hnorm_abs
      (unitLattice_discriminant (Fin 2))
  have hidx2 : Nat.card (A₂ ⧸ (Submodule.span ℤ {h} ⊔ K_M₂).submoduleOf A₂) = 2 :=
    witness_branch_index_two M hh hdiv_one hnorm_abs
  exact ⟨hnorm, hidx1, hidx2, ⟨restrictOrthogonalIsometryOfNatCardEqOne M hh ⊤ hidx1⟩⟩

end Witnesses

end PaperLib.IntegralLattice
