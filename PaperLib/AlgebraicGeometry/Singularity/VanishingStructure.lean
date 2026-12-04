/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.OppositeFiltration
public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.SteenbrinkSignature
public import PaperLib.AlgebraicGeometry.SingularityTheory.GrothendieckResidue
public import PaperLib.AlgebraicGeometry.SurfaceSingularity.MonodromicHodge
public import PaperLib.Geometry.Hodge.DelignePolynomial

/-!
# Steenbrink–Hertling Vanishing Cohomology Structures and Isomorphisms

Develops the mixed Hodge-theoretic carrier attached to an isolated complex hypersurface
singularity germ `f : TauCeti.analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))` under standard
Lean axioms:
1. **Deligne bigrading lifts and parity involution**: `liftDeligneSplitting` and
   `deligneParityInvolution` (`C̃` acting as `(-1)^p` on `I^{p, q}`).
2. **Steenbrink–Hertling vanishing cohomology (`VanishingCohomology`)**: decomposition into the
   non-unipotent (`λ ≠ 1`, central weight `n`) and unipotent (`λ = 1`, central weight `n + 1`)
   polarized limiting mixed Hodge structures, total monodromic MHS `monodromicMHS`, spectrum
   additivity (`monodromicMHS_hodgeSpectrum_eq`), Hertling polarization `S` and complexification
   `complexS`, unconditional symmetry and nondegeneracy of `(u, v) ↦ S_ℂ(u, C̃ v)`, and the
   `(-1)^n`-symmetric topological intersection form `intersectionForm`.
3. **Vanishing cohomology isomorphisms (`VanishingCohomology.Iso`)**: integral-rational-complex
   isomorphisms preserving weight and Hodge filtrations, semisimple and nilpotent monodromy,
   polarizations `Q_ne`/`Q_one`, Deligne bigradings `I^{p, q}`, parity involution `C̃`, `S_ℂ`, and
   `intersectionForm`.
4. **Explicit Morse quadric witness**: `morseQuadricVanishingCohomology`, its exact Hodge spectrum
   `t^{(n + 1)/2}`, and a non-degenerate `Iso.refl` witness under standard Lean axioms.

## Main definitions

- `PaperLib.SingularityTheory.liftDeligneSplitting`,
  `PaperLib.SingularityTheory.deligneParityInvolution`.
- `PaperLib.SingularityTheory.VanishingCohomology`,
  `PaperLib.SingularityTheory.VanishingCohomology.mhs`,
  `PaperLib.SingularityTheory.VanishingCohomology.monodromicMHS`,
  `PaperLib.SingularityTheory.VanishingCohomology.monodromyEigenspace`,
  `PaperLib.SingularityTheory.VanishingCohomology.S`,
  `PaperLib.SingularityTheory.VanishingCohomology.complexS`,
  `PaperLib.SingularityTheory.VanishingCohomology.intersectionForm`.
- `PaperLib.SingularityTheory.VanishingCohomology.Iso`,
  `PaperLib.SingularityTheory.VanishingCohomology.Iso.refl`,
  `PaperLib.SingularityTheory.VanishingCohomology.Iso.toComplexEquiv`.
- `PaperLib.SingularityTheory.morseQuadricVanishingCohomology`.

## Main results

- `PaperLib.SingularityTheory.liftDeligneSplitting_of_mem`,
  `PaperLib.SingularityTheory.deligneParityInvolution_of_mem`.
- `PaperLib.SingularityTheory.VanishingCohomology.monodromicMHS_hodgeSpectrum_eq`,
  `PaperLib.SingularityTheory.VanishingCohomology.complexS_deligneParity_symm`,
  `PaperLib.SingularityTheory.VanishingCohomology.nondegenerate_complexS_deligneParity`,
  `PaperLib.SingularityTheory.VanishingCohomology.intersectionForm_symm_weight`.
- `PaperLib.SingularityTheory.VanishingCohomology.Iso.map_deligneSplitting`,
  `PaperLib.SingularityTheory.VanishingCohomology.Iso.map_deligneParityInvolution`,
  `PaperLib.SingularityTheory.VanishingCohomology.Iso.map_complexS`,
  `PaperLib.SingularityTheory.VanishingCohomology.Iso.map_intersectionForm`.
- `PaperLib.SingularityTheory.morseQuadricVanishingCohomology_hodgeSpectrum`,
  `PaperLib.SingularityTheory.morseQuadricVanishingCohomology_iso_scaling_fails`.

## References

- J. H. M. Steenbrink, *Mixed Hodge structure on the vanishing cohomology*, in *Real and Complex
  Singularities (Oslo 1976)*, Sijthoff & Noordhoff, 1977, pp. 525–563.
- J. Scherk & J. H. M. Steenbrink, *On the mixed Hodge structure on the cohomology of the Milnor
  fibre*, Math. Ann. 271 (1985), pp. 641–665.
- M. Saito, *On the structure of Brieskorn lattice*, Ann. Inst. Fourier 39 (1989), pp. 27–72.
- C. Hertling, *Classifying spaces for polarized mixed Hodge structures and for Brieskorn
  lattices*, Compositio Math. 116 (1999), pp. 1–37.
-/

public section

open Function Set
open scoped BigOperators DirectSum Pointwise TensorProduct

namespace PaperLib.SingularityTheory

open TauCeti TauCeti.analyticGerms _root_.SingularityTheory

/-! ### 1. Deligne Bigrading Lifts and Hodge-Parity Involution -/

section DeligneOperators

universe u₁ u₂ u₃ u₄

variable {Vℤ : Type u₁} {Vℚ : Type u₂} {Vℂ : Type u₃}
  [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ} {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

/-- Canonical `ℂ`-linear lift `Vℂ →ₗ[ℂ] W` assembled across `mhs.deligneSupportBox` from a family
of linear maps `φ p q : mhs.deligneSplitting p q →ₗ[ℂ] W`. -/
noncomputable def liftDeligneSplitting (mhs : Hodge.MixedHodgeStructure hℚ hℂ)
    {W : Type u₄} [AddCommGroup W] [Module ℂ W]
    (φ : ∀ p q : ℤ, mhs.deligneSplitting p q →ₗ[ℂ] W) : Vℂ →ₗ[ℂ] W :=
  ∑ pq ∈ mhs.deligneSupportBox, (φ pq.1 pq.2).comp ((mhs.deligneProj pq.1 pq.2).codRestrict
    (mhs.deligneSplitting pq.1 pq.2) (mhs.deligneProj_mem pq.1 pq.2))

/-- Evaluation of `liftDeligneSplitting` on `x ∈ mhs.deligneSplitting p q`. -/
theorem liftDeligneSplitting_of_mem (mhs : Hodge.MixedHodgeStructure hℚ hℂ)
    {W : Type u₄} [AddCommGroup W] [Module ℂ W]
    (φ : ∀ p q : ℤ, mhs.deligneSplitting p q →ₗ[ℂ] W)
    {p q : ℤ} {x : Vℂ} (hx : x ∈ mhs.deligneSplitting p q) :
    liftDeligneSplitting mhs φ x = φ p q ⟨x, hx⟩ := by
  rw [liftDeligneSplitting, LinearMap.sum_apply]
  by_cases hpq : (p, q) ∈ mhs.deligneSupportBox
  · rw [Finset.sum_eq_single (p, q) (fun rs _ hrs ↦ ?_) (fun h ↦ absurd hpq h)]
    · simp only [LinearMap.comp_apply]; congr 1; ext; exact mhs.deligneProj_of_mem hx
    · simp only [LinearMap.comp_apply]
      have h0 : (mhs.deligneProj rs.1 rs.2).codRestrict (mhs.deligneSplitting rs.1 rs.2)
          (mhs.deligneProj_mem rs.1 rs.2) x = 0 :=
        Subtype.ext (mhs.deligneProj_of_mem_ne (Ne.symm hrs) hx)
      rw [h0, map_zero]
  · have hx0 : x = 0 :=
      (Submodule.mem_bot ℂ).mp (mhs.deligneSplitting_eq_bot_of_notMem_box hpq ▸ hx)
    subst hx0; rw [show (⟨0, hx⟩ : mhs.deligneSplitting p q) = 0 from rfl, map_zero]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp

private noncomputable def deligneParityEnd (mhs : Hodge.MixedHodgeStructure hℚ hℂ) :
    Module.End ℂ Vℂ :=
  ∑ pq ∈ mhs.deligneSupportBox, (pq.1.negOnePow : ℂ) • mhs.deligneProj pq.1 pq.2

private lemma deligneParityEnd_of_mem (mhs : Hodge.MixedHodgeStructure hℚ hℂ)
    {p q : ℤ} {x : Vℂ} (hx : x ∈ mhs.deligneSplitting p q) :
    deligneParityEnd mhs x = (p.negOnePow : ℂ) • x := by
  rw [deligneParityEnd, LinearMap.sum_apply]
  by_cases hpq : (p, q) ∈ mhs.deligneSupportBox
  · rw [Finset.sum_eq_single (p, q)
      (fun rs _ hrs ↦ by simp [mhs.deligneProj_of_mem_ne (Ne.symm hrs) hx])
      (fun h ↦ absurd hpq h)]
    simp [mhs.deligneProj_of_mem hx]
  · have hx0 : x = 0 :=
      (Submodule.mem_bot ℂ).mp (mhs.deligneSplitting_eq_bot_of_notMem_box hpq ▸ hx)
    subst hx0; simp

/-- **Deligne Hodge-parity involution** `C̃ : Vℂ ≃ₗ[ℂ] Vℂ` acting as `(-1)^p` (`p.negOnePow`) on
each Deligne bigrading piece `I^{p, q}`. -/
noncomputable def deligneParityInvolution (mhs : Hodge.MixedHodgeStructure hℚ hℂ) : Vℂ ≃ₗ[ℂ] Vℂ :=
  have hc_sq : (deligneParityEnd mhs).comp (deligneParityEnd mhs) = LinearMap.id := by
    suffices htop : (⊤ : Submodule ℂ Vℂ) ≤
        LinearMap.ker ((deligneParityEnd mhs).comp (deligneParityEnd mhs) - LinearMap.id) from
      sub_eq_zero.mp (LinearMap.ext fun x ↦ htop Submodule.mem_top)
    rw [← mhs.iSup_deligneSplittingFamily_eq_top]; refine iSup_le fun pq x hx ↦ ?_
    rw [Hodge.MixedHodgeStructure.deligneSplittingFamily_apply] at hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      deligneParityEnd_of_mem mhs hx, map_smul, deligneParityEnd_of_mem mhs hx, smul_smul]
    have h1 : ((pq.1.negOnePow : ℤ) : ℂ) * ((pq.1.negOnePow : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    rw [h1, one_smul, sub_self]
  LinearEquiv.ofLinearMap (deligneParityEnd mhs) (deligneParityEnd mhs) hc_sq hc_sq

/-- Action of `deligneParityInvolution` on `x ∈ mhs.deligneSplitting p q`. -/
theorem deligneParityInvolution_of_mem (mhs : Hodge.MixedHodgeStructure hℚ hℂ)
    {p q : ℤ} {x : Vℂ} (hx : x ∈ mhs.deligneSplitting p q) :
    deligneParityInvolution mhs x = (p.negOnePow : ℂ) • x :=
  deligneParityEnd_of_mem mhs hx

@[simp] theorem deligneParityInvolution_symm (mhs : Hodge.MixedHodgeStructure hℚ hℂ) :
    (deligneParityInvolution mhs).symm = deligneParityInvolution mhs := by ext x; rfl

end DeligneOperators

/-! ### 2. Steenbrink–Hertling Vanishing Cohomology Structure -/

section VanishingCohomology

universe u

/-- **Steenbrink–Hertling vanishing cohomology** of an analytic hypersurface germ
`f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))`, decomposed into its non-unipotent
summand (`λ ≠ 1`, central weight `n`, equipped with finite-order semisimple monodromy `M_s` having
`(M_s - id)` injective) and its unipotent summand (`λ = 1`, central weight `n + 1`). -/
structure VanishingCohomology {n : ℕ}
    (f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) : Type (u + 1) where
  /-- Integral lattice of the non-unipotent summand (`λ ≠ 1`). -/
  VZNe : Type u
  /-- Rational vector space of the non-unipotent summand (`λ ≠ 1`). -/
  VQNe : Type u
  /-- Complex vector space of the non-unipotent summand (`λ ≠ 1`). -/
  VCNe : Type u
  [addCommGroupVZNe : AddCommGroup VZNe] [moduleFreeVZNe : Module.Free ℤ VZNe]
  [moduleFiniteVZNe : Module.Finite ℤ VZNe] [addCommGroupVQNe : AddCommGroup VQNe]
  [moduleVQNe : Module ℚ VQNe] [finiteDimensionalVQNe : FiniteDimensional ℚ VQNe]
  [addCommGroupVCNe : AddCommGroup VCNe] [moduleVCNe : Module ℂ VCNe]
  /-- Integral-to-rational map on `VZNe`. -/
  iQNe : VZNe →ₗ[ℤ] VQNe
  /-- Integral-to-complex map on `VZNe`. -/
  iCNe : VZNe →ₗ[ℤ] VCNe
  /-- Rational base-change witness on `V_ne`. -/
  hQNe : IsBaseChange ℚ iQNe
  /-- Complex base-change witness on `V_ne`. -/
  hCNe : IsBaseChange ℂ iCNe
  /-- Polarized limiting mixed Hodge structure of central weight `n` on `V_ne`. -/
  limitingNe : Hodge.PolarizedLimitingMHS (ιℚ := iQNe) (ιℂ := iCNe) hQNe hCNe (n : ℤ)
  /-- Semisimple monodromic mixed Hodge structure on `V_ne`. -/
  monodromyNe : Hodge.MonodromicMHS (ιℚ := iQNe) (ιℂ := iCNe) hQNe hCNe
  /-- Underlying MHS agreement on `V_ne`. -/
  monodromyNe_mhs : monodromyNe.mhs = limitingNe.mhs
  /-- Commutation of semisimple and nilpotent monodromy on `VQNe`. -/
  monodromyNe_comm_N : monodromyNe.monodromy.toRatLinearMap ∘ₗ limitingNe.N =
    limitingNe.N ∘ₗ monodromyNe.monodromy.toRatLinearMap
  /-- Isometric invariance of `limitingNe.Q` under `monodromyNe`. -/
  monodromyNe_isometry_Q : ∀ x y : VQNe,
    limitingNe.Q (monodromyNe.monodromy.toRatLinearMap x)
      (monodromyNe.monodromy.toRatLinearMap y) = limitingNe.Q x y
  /-- Absence of eigenvalue `1` on `VQNe`: `ker(M_s - id) = ⊥`. -/
  ker_monodromyNe_sub_id : LinearMap.ker (monodromyNe.monodromy.toRatLinearMap - LinearMap.id) = ⊥
  /-- Integral lattice of the unipotent summand (`λ = 1`). -/
  VZOne : Type u
  /-- Rational vector space of the unipotent summand (`λ = 1`). -/
  VQOne : Type u
  /-- Complex vector space of the unipotent summand (`λ = 1`). -/
  VCOne : Type u
  [addCommGroupVZOne : AddCommGroup VZOne] [moduleFreeVZOne : Module.Free ℤ VZOne]
  [moduleFiniteVZOne : Module.Finite ℤ VZOne] [addCommGroupVQOne : AddCommGroup VQOne]
  [moduleVQOne : Module ℚ VQOne] [finiteDimensionalVQOne : FiniteDimensional ℚ VQOne]
  [addCommGroupVCOne : AddCommGroup VCOne] [moduleVCOne : Module ℂ VCOne]
  /-- Integral-to-rational map on `VZOne`. -/
  iQOne : VZOne →ₗ[ℤ] VQOne
  /-- Integral-to-complex map on `VZOne`. -/
  iCOne : VZOne →ₗ[ℤ] VCOne
  /-- Rational base-change witness on `V_one`. -/
  hQOne : IsBaseChange ℚ iQOne
  /-- Complex base-change witness on `V_one`. -/
  hCOne : IsBaseChange ℂ iCOne
  /-- Polarized limiting mixed Hodge structure of central weight `n + 1` on `V_one`. -/
  limitingOne : Hodge.PolarizedLimitingMHS (ιℚ := iQOne) (ιℂ := iCOne) hQOne hCOne ((n : ℤ) + 1)
  /-- Total Hodge rank across the non-unipotent and unipotent summands equals `μ(f)`. -/
  totalHodgeRank_sum_eq : limitingNe.mhs.totalHodgeRank + limitingOne.mhs.totalHodgeRank =
    (RingTheory.milnorNumber (partialDeriv 0) f).toNat

attribute [instance] VanishingCohomology.addCommGroupVZNe VanishingCohomology.moduleFreeVZNe
  VanishingCohomology.moduleFiniteVZNe VanishingCohomology.addCommGroupVQNe
  VanishingCohomology.moduleVQNe VanishingCohomology.finiteDimensionalVQNe
  VanishingCohomology.addCommGroupVCNe VanishingCohomology.moduleVCNe
  VanishingCohomology.addCommGroupVZOne VanishingCohomology.moduleFreeVZOne
  VanishingCohomology.moduleFiniteVZOne VanishingCohomology.addCommGroupVQOne
  VanishingCohomology.moduleVQOne VanishingCohomology.finiteDimensionalVQOne
  VanishingCohomology.addCommGroupVCOne VanishingCohomology.moduleVCOne

namespace VanishingCohomology

variable {n : ℕ} {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
  (H : VanishingCohomology.{u} f)

/-- Total integral vanishing cohomology lattice `VZNe × VZOne`. -/
abbrev VZ : Type u := H.VZNe × H.VZOne

/-- Total rational vanishing cohomology `VQNe × VQOne`. -/
abbrev VQ : Type u := H.VQNe × H.VQOne

/-- Total complex vanishing cohomology `VCNe × VCOne`. -/
abbrev VC : Type u := H.VCNe × H.VCOne

/-- Coordinatewise integral-to-rational map on `H.VZ`. -/
@[expose] noncomputable def iQ : H.VZ →ₗ[ℤ] H.VQ := H.iQNe.prodMap H.iQOne

/-- Coordinatewise integral-to-complex map on `H.VZ`. -/
@[expose] noncomputable def iC : H.VZ →ₗ[ℤ] H.VC := H.iCNe.prodMap H.iCOne

/-- Rational base-change witness on `H.VQ`. -/
theorem hQ : IsBaseChange ℚ H.iQ := IsBaseChange.prodMap H.iQNe H.iQOne H.hQNe H.hQOne

/-- Complex base-change witness on `H.VC`. -/
theorem hC : IsBaseChange ℂ H.iC := IsBaseChange.prodMap H.iCNe H.iCOne H.hCNe H.hCOne

/-- Total rational dimension across `H.VQNe` and `H.VQOne` equals the Milnor number `μ(f)`. -/
theorem finrank_sum_eq :
    Module.finrank ℚ H.VQNe + Module.finrank ℚ H.VQOne =
      (RingTheory.milnorNumber (partialDeriv 0) f).toNat := by
  rw [← H.limitingNe.mhs.totalHodgeRank_eq_finrank_rat,
    ← H.limitingOne.mhs.totalHodgeRank_eq_finrank_rat, H.totalHodgeRank_sum_eq]

theorem finrank_Vℚ :
    Module.finrank ℚ H.VQ = (RingTheory.milnorNumber (partialDeriv 0) f).toNat := by
  rw [Module.finrank_prod, H.finrank_sum_eq]

/-- Total Steenbrink mixed Hodge structure `limitingNe.mhs.prod limitingOne.mhs`. -/
@[expose] noncomputable def mhs : Hodge.MixedHodgeStructure H.hQ H.hC :=
  H.limitingNe.mhs.prod H.limitingOne.mhs

theorem mhs_WQ (k : ℤ) : H.mhs.WQ k = (H.limitingNe.mhs.WQ k).prod (H.limitingOne.mhs.WQ k) :=
  H.limitingNe.mhs.prod_WQ H.limitingOne.mhs k

theorem mhs_F (p : ℤ) : H.mhs.F p = (H.limitingNe.mhs.F p).prod (H.limitingOne.mhs.F p) :=
  H.limitingNe.mhs.prod_F H.limitingOne.mhs p

private lemma rationalMapToComplex_prodMap (g₁ : Module.End ℚ H.VQNe) (g₂ : Module.End ℚ H.VQOne) :
    Hodge.rationalMapToComplex H.hQ H.hC H.hQ H.hC (g₁.prodMap g₂) =
      (Hodge.rationalMapToComplex H.hQNe H.hCNe H.hQNe H.hCNe g₁).prodMap
        (Hodge.rationalMapToComplex H.hQOne H.hCOne H.hQOne H.hCOne g₂) := by
  have hprod : g₁.prodMap g₂ =
      (LinearMap.inl ℚ H.VQNe H.VQOne ∘ₗ g₁ ∘ₗ LinearMap.fst ℚ H.VQNe H.VQOne) +
        (LinearMap.inr ℚ H.VQNe H.VQOne ∘ₗ g₂ ∘ₗ LinearMap.snd ℚ H.VQNe H.VQOne) := by
    ext x <;> simp
  let hQ := IsBaseChange.prodMap H.iQNe H.iQOne H.hQNe H.hQOne
  let hC := IsBaseChange.prodMap H.iCNe H.iCOne H.hCNe H.hCOne
  change Hodge.rationalMapToComplex hQ hC hQ hC (g₁.prodMap g₂) = _
  rw [hprod, Hodge.rationalMapToComplex_add,
    Hodge.rationalMapToComplex_comp hQ hC H.hQNe H.hCNe hQ hC,
    Hodge.rationalMapToComplex_comp hQ hC H.hQNe H.hCNe H.hQNe H.hCNe,
    Hodge.rationalMapToComplex_comp hQ hC H.hQOne H.hCOne hQ hC,
    Hodge.rationalMapToComplex_comp hQ hC H.hQOne H.hCOne H.hQOne H.hCOne,
    Hodge.rationalMapToComplex_fst (hℚ := H.hQNe) (hℂ := H.hCNe) (h'ℚ := H.hQOne) (h'ℂ := H.hCOne),
    Hodge.rationalMapToComplex_snd (hℚ := H.hQNe) (hℂ := H.hCNe) (h'ℚ := H.hQOne) (h'ℂ := H.hCOne),
    Hodge.rationalMapToComplex_inl (hℚ := H.hQNe) (hℂ := H.hCNe) (h'ℚ := H.hQOne) (h'ℂ := H.hCOne),
    Hodge.rationalMapToComplex_inr (hℚ := H.hQNe) (hℂ := H.hCNe) (h'ℚ := H.hQOne) (h'ℂ := H.hCOne)]
  ext z <;> simp

private lemma prodMap_pow (g₁ : Module.End ℚ H.VQNe) (g₂ : Module.End ℚ H.VQOne) (d : ℕ) :
    (g₁.prodMap g₂ : Module.End ℚ H.VQ) ^ d = (g₁ ^ d).prodMap (g₂ ^ d) := by
  induction d with
  | zero => ext x <;> simp
  | succ d ih => rw [pow_succ', ih, pow_succ', pow_succ']; ext x <;> rfl

/-- Total semisimple monodromic mixed Hodge structure acting as `(monodromyNe, id)` on
`H.VQNe × H.VQOne`. -/
@[expose] noncomputable def monodromicMHS : Hodge.MonodromicMHS H.hQ H.hC where
  mhs := H.mhs
  monodromy :=
    { toRatLinearMap := H.monodromyNe.monodromy.toRatLinearMap.prodMap LinearMap.id
      map_mem_WQ := fun k x hx ↦ by
        rw [H.mhs_WQ] at hx ⊢; refine ⟨?_, hx.2⟩; rw [← H.monodromyNe_mhs]
        exact H.monodromyNe.monodromy.map_mem_WQ k x.1 (H.monodromyNe_mhs ▸ hx.1)
      map_mem_F := fun p z hz ↦ by
        rw [H.mhs_F] at hz ⊢; rw [H.rationalMapToComplex_prodMap, Hodge.rationalMapToComplex_id]
        refine ⟨?_, hz.2⟩; rw [← H.monodromyNe_mhs]
        exact H.monodromyNe.monodromy.map_mem_F p z.1 (H.monodromyNe_mhs ▸ hz.1) }
  order := H.monodromyNe.order; order_pos := H.monodromyNe.order_pos
  monodromy_pow_eq_one := by
    change (H.monodromyNe.monodromy.toRatLinearMap.prodMap LinearMap.id : Module.End ℚ H.VQ) ^
      H.monodromyNe.order = 1
    rw [H.prodMap_pow, H.monodromyNe.monodromy_pow_eq_one,
      show (LinearMap.id : Module.End ℚ H.VQOne) ^ H.monodromyNe.order = 1 from one_pow _]
    ext x <;> simp

/-- The `e^{-2πiα}`-eigenspace of the semisimple monodromy `M_s` on `H.VC`. -/
noncomputable abbrev monodromyEigenspace (α : ℚ) : Submodule ℂ H.VC :=
  Module.End.eigenspace H.monodromicMHS.monodromy.toLinearMap (Hodge.spectralEigenvalue (-α))

private lemma finrank_eigenspace_prodEquiv {V₀ V₁ V₂ : Type*}
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    (e : V₀ ≃ₗ[ℂ] V₁ × V₂) (T₀ : Module.End ℂ V₀) (T₁ : Module.End ℂ V₁) (T₂ : Module.End ℂ V₂)
    (hcomm : ∀ w : V₀, e (T₀ w) = (T₁ (e w).1, T₂ (e w).2)) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace T₀ μ) =
      Module.finrank ℂ (Module.End.eigenspace T₁ μ) +
        Module.finrank ℂ (Module.End.eigenspace T₂ μ) := by
  let E₀ := Module.End.eigenspace T₀ μ; let E₁ := Module.End.eigenspace T₁ μ
  let E₂ := Module.End.eigenspace T₂ μ
  let E_prod : Submodule ℂ (V₁ × V₂) :=
    { carrier := {y | y.1 ∈ E₁ ∧ y.2 ∈ E₂}, zero_mem' := ⟨zero_mem _, zero_mem _⟩
      add_mem' := fun ha hb ↦ ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
      smul_mem' := fun c _ ha ↦ ⟨Submodule.smul_mem _ c ha.1, Submodule.smul_mem _ c ha.2⟩ }
  have hmap : E₀.map e.toLinearMap = E_prod := by
    ext y; rw [Submodule.mem_map]; change (∃ w ∈ E₀, e w = y) ↔ y.1 ∈ E₁ ∧ y.2 ∈ E₂
    simp only [Module.End.mem_eigenspace_iff, E₀, E₁, E₂]
    refine ⟨fun ⟨w, hw, hy⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · have hc := hcomm w; rw [hw, map_smul, hy] at hc
      exact ⟨(Prod.mk.inj hc).1.symm, (Prod.mk.inj hc).2.symm⟩
    · apply e.injective; rw [hcomm, map_smul, e.apply_symm_apply]; exact Prod.ext h1 h2
  let eProd : ↥E_prod ≃ₗ[ℂ] ↥E₁ × ↥E₂ :=
    { toFun := fun z ↦ (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      invFun := fun z ↦ ⟨(z.1.1, z.2.1), ⟨z.1.2, z.2.2⟩⟩, left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional ℂ ↥E₁ := inferInstance; have : FiniteDimensional ℂ ↥E₂ := inferInstance
  rw [← Module.finrank_prod]
  exact ((e.submoduleMap E₀).trans ((LinearEquiv.ofEq _ _ hmap).trans eProd)).finrank_eq

/-- Additivity of Steenbrink's Hodge spectrum across the non-unipotent and unipotent summands. -/
theorem monodromicMHS_hodgeSpectrum_eq :
    H.monodromicMHS.hodgeSpectrum =
      H.monodromyNe.hodgeSpectrum +
        (Hodge.MonodromicMHS.trivial H.limitingOne.mhs).hodgeSpectrum := by
  set M₁ := Hodge.MonodromicMHS.trivial H.limitingOne.mhs
  have hspec (p : ℤ) (μ : ℂ) :
      Module.finrank ℂ (Module.End.eigenspace (H.monodromicMHS.hodgeGradedAut p).toLinearMap μ) =
        Module.finrank ℂ (Module.End.eigenspace (H.monodromyNe.hodgeGradedAut p).toLinearMap μ) +
          Module.finrank ℂ (Module.End.eigenspace (M₁.hodgeGradedAut p).toLinearMap μ) := by
    have : FiniteDimensional ℂ H.VCNe :=
      Module.Finite.equiv (Hodge.rationalToComplexLinearEquiv H.hQNe H.hCNe)
    have : FiniteDimensional ℂ H.VCOne :=
      Module.Finite.equiv (Hodge.rationalToComplexLinearEquiv H.hQOne H.hCOne)
    let F_tot := H.monodromicMHS.mhs.F; let F_ne := H.monodromyNe.mhs.F; let F_one := M₁.mhs.F
    have hF (k : ℤ) {z : H.VC} (hz : z ∈ F_tot k) : z.1 ∈ F_ne k ∧ z.2 ∈ F_one k := by
      change z ∈ H.mhs.F k at hz; rw [H.mhs_F] at hz
      exact ⟨by dsimp only [F_ne]; rw [H.monodromyNe_mhs]; exact hz.1, hz.2⟩
    let π₁ : F_tot p →ₗ[ℂ] F_ne p ⧸ (F_ne (p + 1)).submoduleOf (F_ne p) :=
      ((F_ne (p + 1)).submoduleOf (F_ne p)).mkQ.comp
        ({ toFun := fun x ↦ ⟨x.1.1, (hF p x.2).1⟩,
           map_add' := fun _ _ ↦ Subtype.ext rfl, map_smul' := fun _ _ ↦ Subtype.ext rfl } :
          F_tot p →ₗ[ℂ] F_ne p)
    let π₂ : F_tot p →ₗ[ℂ] F_one p ⧸ (F_one (p + 1)).submoduleOf (F_one p) :=
      ((F_one (p + 1)).submoduleOf (F_one p)).mkQ.comp
        ({ toFun := fun x ↦ ⟨x.1.2, (hF p x.2).2⟩,
           map_add' := fun _ _ ↦ Subtype.ext rfl, map_smul' := fun _ _ ↦ Subtype.ext rfl } :
          F_tot p →ₗ[ℂ] F_one p)
    let fwd := Submodule.liftQ ((F_tot (p + 1)).submoduleOf (F_tot p)) (π₁.prod π₂)
      fun x hx ↦ Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr (hF (p + 1) hx).1)
        ((Submodule.Quotient.mk_eq_zero _).mpr (hF (p + 1) hx).2)
    have hbij : Function.Bijective fwd :=
      ⟨(LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun w hw ↦ Submodule.Quotient.induction_on _ w
        (fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr <| by
          change x.1 ∈ H.mhs.F (p + 1); rw [H.mhs_F]
          have h1 : (Submodule.Quotient.mk ⟨x.1.1, (hF p x.2).1⟩ :
              F_ne p ⧸ (F_ne (p + 1)).submoduleOf (F_ne p)) = 0 := congrArg Prod.fst hx
          have h2 : (Submodule.Quotient.mk ⟨x.1.2, (hF p x.2).2⟩ :
              F_one p ⧸ (F_one (p + 1)).submoduleOf (F_one p)) = 0 := congrArg Prod.snd hx
          rw [Submodule.Quotient.mk_eq_zero] at h1 h2; refine ⟨?_, h2⟩
          dsimp only [F_ne] at h1; rwa [← H.monodromyNe_mhs]) hw),
       fun ⟨u, v⟩ ↦ Submodule.Quotient.induction_on _ u fun a ↦
         Submodule.Quotient.induction_on _ v fun b ↦ ⟨Submodule.Quotient.mk ⟨(a.1, b.1), by
           change (a.1, b.1) ∈ H.mhs.F p; rw [H.mhs_F]; refine ⟨?_, b.2⟩
           have ha := a.2; dsimp only [F_ne] at ha; rwa [← H.monodromyNe_mhs]⟩, rfl⟩⟩
    let eGr := LinearEquiv.ofBijective fwd hbij
    have hcomm : ∀ w, eGr ((H.monodromicMHS.hodgeGradedAut p).toLinearMap w) =
        ((H.monodromyNe.hodgeGradedAut p).toLinearMap (eGr w).1,
          (M₁.hodgeGradedAut p).toLinearMap (eGr w).2) :=
      fun w ↦ Submodule.Quotient.induction_on _ w fun x ↦ by
        have hlin : H.monodromicMHS.monodromy.toLinearMap x.1 =
            (H.monodromyNe.monodromy.toLinearMap x.1.1, x.1.2) := by
          rw [Hodge.MixedHodgeStructure.Hom.toLinearMap_def]
          change Hodge.rationalMapToComplex H.hQ H.hC H.hQ H.hC
            (H.monodromyNe.monodromy.toRatLinearMap.prodMap LinearMap.id) x.1 = _
          rw [H.rationalMapToComplex_prodMap, Hodge.rationalMapToComplex_id,
            LinearMap.prodMap_apply, LinearMap.id_apply,
            Hodge.MixedHodgeStructure.Hom.toLinearMap_def]
        have hone : M₁.monodromy.toLinearMap x.1.2 = x.1.2 :=
          Hodge.MixedHodgeStructure.Hom.id_apply x.1.2
        change fwd (H.monodromicMHS.hodgeGradedAut p (Submodule.Quotient.mk x)) =
          (H.monodromyNe.hodgeGradedAut p (π₁ x), M₁.hodgeGradedAut p (π₂ x))
        rw [Hodge.MonodromicMHS.hodgeGradedAut_mk]
        change (π₁ ⟨H.monodromicMHS.monodromy.toLinearMap x.1, _⟩,
            π₂ ⟨H.monodromicMHS.monodromy.toLinearMap x.1, _⟩) =
          (H.monodromyNe.hodgeGradedAut p (Submodule.Quotient.mk ⟨x.1.1, (hF p x.2).1⟩),
            M₁.hodgeGradedAut p (Submodule.Quotient.mk ⟨x.1.2, (hF p x.2).2⟩))
        rw [Hodge.MonodromicMHS.hodgeGradedAut_mk, Hodge.MonodromicMHS.hodgeGradedAut_mk]
        ext <;> dsimp only [π₁, π₂, LinearMap.comp_apply, Submodule.mkQ_apply]
        · congr 1; exact Subtype.ext (congrArg Prod.fst hlin)
        · congr 1; exact Subtype.ext ((congrArg Prod.snd hlin).trans hone.symm)
    exact finrank_eigenspace_prodEquiv eGr _ _ _ hcomm μ
  ext α; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    Hodge.MonodromicMHS.hodgeSpectrum_coeff, Hodge.MonodromicMHS.hodgeSpectrum_coeff,
    Hodge.MonodromicMHS.hodgeSpectrum_coeff]; norm_cast
  rw [H.monodromicMHS.spectralMult_eq_finsum_bidegreeSpectralMult α,
    ← H.monodromicMHS.finrank_eigenspace_hodgeGradedAut_eq_finsum ⌊α⌋ (Hodge.spectralEigenvalue α),
    H.monodromyNe.spectralMult_eq_finsum_bidegreeSpectralMult α,
    ← H.monodromyNe.finrank_eigenspace_hodgeGradedAut_eq_finsum ⌊α⌋ (Hodge.spectralEigenvalue α),
    M₁.spectralMult_eq_finsum_bidegreeSpectralMult α,
    ← M₁.finrank_eigenspace_hodgeGradedAut_eq_finsum ⌊α⌋ (Hodge.spectralEigenvalue α)]
  exact hspec ⌊α⌋ (Hodge.spectralEigenvalue α)

/-- Total rational nilpotent monodromy logarithm `N = limitingNe.N.prodMap limitingOne.N`. -/
noncomputable def N : Module.End ℚ H.VQ := H.limitingNe.N.prodMap H.limitingOne.N

theorem N_def : H.N = H.limitingNe.N.prodMap H.limitingOne.N := by rfl

/-- Complexification `N_ℂ` of `H.N` on `H.VC`. -/
noncomputable def NComplex : Module.End ℂ H.VC :=
  Hodge.rationalMapToComplex H.hQ H.hC H.hQ H.hC H.N

theorem map_F_NComplex_le (p : ℤ) : (H.mhs.F p).map H.NComplex ≤ H.mhs.F (p - 1) := by
  rw [NComplex, N, H.rationalMapToComplex_prodMap, mhs, Hodge.MixedHodgeStructure.prod_F,
    Hodge.MixedHodgeStructure.prod_F]; rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
  exact ⟨H.limitingNe.isPolarizedLimitingMHS.map_F_le p ⟨z.1, hz1, rfl⟩,
    H.limitingOne.isPolarizedLimitingMHS.map_F_le p ⟨z.2, hz2, rfl⟩⟩

/-- Induced nilpotent monodromy shift `Gr_F^p(N_ℂ) : Gr_F^p H.VC →ₗ[ℂ] Gr_F^{p - 1} H.VC`. -/
noncomputable def hodgeGradedNilpotentMap (p : ℤ) :
    (H.mhs.F p ⧸ (H.mhs.F (p + 1)).submoduleOf (H.mhs.F p)) →ₗ[ℂ]
      (H.mhs.F (p - 1) ⧸ (H.mhs.F (p - 1 + 1)).submoduleOf (H.mhs.F (p - 1))) :=
  Submodule.mapQ ((H.mhs.F (p + 1)).submoduleOf (H.mhs.F p))
    ((H.mhs.F (p - 1 + 1)).submoduleOf (H.mhs.F (p - 1)))
    (H.NComplex.restrict fun x hx ↦ H.map_F_NComplex_le p ⟨x, hx, rfl⟩)
    fun ⟨x, _⟩ hx_succ ↦ by
      change x ∈ H.mhs.F (p + 1) at hx_succ; change H.NComplex x ∈ H.mhs.F (p - 1 + 1)
      rw [sub_add_cancel]; simpa [add_sub_cancel_right] using
        H.map_F_NComplex_le (p + 1) ⟨x, hx_succ, rfl⟩

/-- **Hertling polarization** `S = Q_ne ⊕ Q_one` on `H.VQ`. -/
noncomputable def S : LinearMap.BilinForm ℚ H.VQ :=
  H.limitingNe.Q.comp (LinearMap.fst ℚ H.VQNe H.VQOne) (LinearMap.fst ℚ H.VQNe H.VQOne) +
    H.limitingOne.Q.comp (LinearMap.snd ℚ H.VQNe H.VQOne) (LinearMap.snd ℚ H.VQNe H.VQOne)

@[simp, grind =] theorem S_apply (x y : H.VQ) :
    H.S x y = H.limitingNe.Q x.1 y.1 + H.limitingOne.Q x.2 y.2 := by rfl

/-- `H.S` is nondegenerate over `ℚ`. -/
theorem nondegenerate_S : H.S.Nondegenerate :=
  ⟨fun x hx ↦ Prod.ext
      (H.limitingNe.isPolarizedLimitingMHS.nondegenerate.1 x.1 fun u ↦ by simpa using hx (u, 0))
      (H.limitingOne.isPolarizedLimitingMHS.nondegenerate.1 x.2 fun v ↦ by simpa using hx (0, v)),
    fun y hy ↦ Prod.ext
      (H.limitingNe.isPolarizedLimitingMHS.nondegenerate.2 y.1 fun u ↦ by simpa using hy (u, 0))
      (H.limitingOne.isPolarizedLimitingMHS.nondegenerate.2 y.2 fun v ↦ by simpa using hy (0, v))⟩

private lemma ratBilinFormToComplex_add (A B : LinearMap.BilinForm ℚ H.VQ) :
    Hodge.ratBilinFormToComplex H.hQ H.hC (A + B) =
      Hodge.ratBilinFormToComplex H.hQ H.hC A + Hodge.ratBilinFormToComplex H.hQ H.hC B :=
  (Hodge.ratBilinFormToComplex_unique H.hQ H.hC (A + B) _ fun _ _ ↦ by simp).symm

/-- Complexified Hertling polarization `S_ℂ` on `H.VC`. -/
noncomputable def complexS : LinearMap.BilinForm ℂ H.VC :=
  Hodge.ratBilinFormToComplex H.hQ H.hC H.S

@[simp, grind =] theorem complexS_apply (u v : H.VC) : H.complexS u v =
    Hodge.ratBilinFormToComplex H.hQNe H.hCNe H.limitingNe.Q u.1 v.1 +
      Hodge.ratBilinFormToComplex H.hQOne H.hCOne H.limitingOne.Q u.2 v.2 := by
  let hQ := IsBaseChange.prodMap H.iQNe H.iQOne H.hQNe H.hQOne
  let hC := IsBaseChange.prodMap H.iCNe H.iCOne H.hCNe H.hCOne
  have hadd : H.complexS = (Hodge.ratBilinFormToComplex H.hQNe H.hCNe H.limitingNe.Q).comp
      (LinearMap.fst ℂ H.VCNe H.VCOne) (LinearMap.fst ℂ H.VCNe H.VCOne) +
      (Hodge.ratBilinFormToComplex H.hQOne H.hCOne H.limitingOne.Q).comp
      (LinearMap.snd ℂ H.VCNe H.VCOne) (LinearMap.snd ℂ H.VCNe H.VCOne) := by
    rw [complexS, S, H.ratBilinFormToComplex_add]
    change Hodge.ratBilinFormToComplex hQ hC _ + Hodge.ratBilinFormToComplex hQ hC _ = _
    rw [Hodge.ratBilinFormToComplex_comp hQ hC H.hQNe H.hCNe, Hodge.ratBilinFormToComplex_comp
        hQ hC H.hQOne H.hCOne, Hodge.rationalMapToComplex_fst (hℚ := H.hQNe) (hℂ := H.hCNe)
        (h'ℚ := H.hQOne) (h'ℂ := H.hCOne), Hodge.rationalMapToComplex_snd (hℚ := H.hQNe)
        (hℂ := H.hCNe) (h'ℚ := H.hQOne) (h'ℂ := H.hCOne)]
  rw [hadd]; rfl

private lemma polarizedLimiting_deligneParity_symm {Wℤ Wℚ Wℂ : Type u} [AddCommGroup Wℤ]
    [AddCommGroup Wℚ] [Module ℚ Wℚ] [AddCommGroup Wℂ] [Module ℂ Wℂ] {jℚ : Wℤ →ₗ[ℤ] Wℚ}
    {jℂ : Wℤ →ₗ[ℤ] Wℂ} {hQ : IsBaseChange ℚ jℚ} {hC : IsBaseChange ℂ jℂ} {w p q r s : ℤ}
    (L : Hodge.PolarizedLimitingMHS hQ hC w) {x y : Wℂ} (hx : x ∈ L.mhs.deligneSplitting p q)
    (hy : y ∈ L.mhs.deligneSplitting r s) :
    (r.negOnePow : ℂ) * Hodge.ratBilinFormToComplex hQ hC L.Q x y =
      (p.negOnePow : ℂ) * Hodge.ratBilinFormToComplex hQ hC L.Q y x := by
  by_cases hpr : (r, s) = (w - p, w - q)
  · have hr : r = w - p := (Prod.mk.inj hpr).1
    rw [Hodge.ratBilinFormToComplex_symm_weight (hℚ := hQ) (hℂ := hC) L.Q
      L.isPolarizedLimitingMHS.symm_weight x y, ← mul_assoc]; congr 1
    have hadd : (p + r).negOnePow = w.negOnePow := by rw [hr]; ring_nf
    rw [Int.negOnePow_add] at hadd; have hpow : r.negOnePow = p.negOnePow * w.negOnePow := by
      rw [← hadd, ← mul_assoc, Int.units_mul_self, one_mul]
    have hval := congrArg (Units.val : ℤˣ → ℤ) hpow; rw [Units.val_mul] at hval; exact_mod_cast hval
  · have h0_xy := L.isPolarizedLimitingMHS.deligneSplitting_orthogonal_of_ne p q r s hpr hx hy
    have h0_yx := L.isPolarizedLimitingMHS.deligneSplitting_orthogonal_of_ne r s p q
      (fun h ↦ hpr (Prod.ext (by have := (Prod.mk.inj h).1; omega)
        (by have := (Prod.mk.inj h).2; omega))) hy hx
    rw [h0_xy, h0_yx, mul_zero, mul_zero]

/-- **Universal symmetry of `(u, v) ↦ S_ℂ(u, C̃ v)`**: twisting Hertling's polarization `S_ℂ`
by `deligneParityInvolution H.mhs` produces an unconditionally symmetric complex bilinear form on
all of `H.VC`. -/
theorem complexS_deligneParity_symm (u v : H.VC) : H.complexS u (deligneParityInvolution H.mhs v) =
    H.complexS v (deligneParityInvolution H.mhs u) := by
  have hpiece : ∀ {p q r s : ℤ} {x y : H.VC}, x ∈ H.mhs.deligneSplitting p q →
      y ∈ H.mhs.deligneSplitting r s → H.complexS x (deligneParityInvolution H.mhs y) =
        H.complexS y (deligneParityInvolution H.mhs x) := fun {p q r s x y} hx hy ↦ by
    rw [deligneParityInvolution_of_mem H.mhs hy, deligneParityInvolution_of_mem H.mhs hx,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, complexS_apply, complexS_apply, mul_add,
      mul_add]
    have hx' := (H.limitingNe.mhs.prod_deligneSplitting H.limitingOne.mhs p q) ▸ hx
    have hy' := (H.limitingNe.mhs.prod_deligneSplitting H.limitingOne.mhs r s) ▸ hy
    rw [polarizedLimiting_deligneParity_symm H.limitingNe hx'.1 hy'.1,
      polarizedLimiting_deligneParity_symm H.limitingOne hx'.2 hy'.2]
  let B := H.complexS.comp LinearMap.id (deligneParityInvolution H.mhs).toLinearMap
  change B u v = B v u; rw [← H.mhs.sum_deligneProj_apply u, ← H.mhs.sum_deligneProj_apply v]
  have hexpand (x y : H.VC) : B (∑ pq ∈ H.mhs.deligneSupportBox, H.mhs.deligneProj pq.1 pq.2 x)
      (∑ rs ∈ H.mhs.deligneSupportBox, H.mhs.deligneProj rs.1 rs.2 y) = ∑ pq ∈
      H.mhs.deligneSupportBox, ∑ rs ∈ H.mhs.deligneSupportBox, B (H.mhs.deligneProj pq.1 pq.2 x)
      (H.mhs.deligneProj rs.1 rs.2 y) := by
    rw [map_sum B, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun pq _ ↦ map_sum (B (H.mhs.deligneProj pq.1 pq.2 x)) _ _
  rw [hexpand u v, hexpand v u, Finset.sum_comm]
  exact Finset.sum_congr rfl fun rs _ ↦ Finset.sum_congr rfl fun pq _ ↦
    hpiece (H.mhs.deligneProj_mem pq.1 pq.2 u) (H.mhs.deligneProj_mem rs.1 rs.2 v)

/-- Nondegeneracy of `(u, v) ↦ S_ℂ(u, C̃ v)` on `H.VC`. -/
theorem nondegenerate_complexS_deligneParity :
    (H.complexS.comp LinearMap.id (deligneParityInvolution H.mhs).toLinearMap).Nondegenerate := by
  have hnd := Hodge.nondegenerate_ratBilinFormToComplex (hℚ := H.hQ) (hℂ := H.hC) H.nondegenerate_S
  refine ⟨fun u hu ↦ hnd.1 u fun w ↦ ?_, fun v hv ↦ (deligneParityInvolution H.mhs).injective
    ((hnd.2 (deligneParityInvolution H.mhs v) fun u ↦ hv u).trans (map_zero _).symm)⟩
  have hw := hu ((deligneParityInvolution H.mhs).symm w)
  rwa [LinearMap.BilinForm.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
    (deligneParityInvolution H.mhs).apply_symm_apply] at hw

/-- Rational topological **intersection form** on `H.VQ` (`Q_ne` on `VQNe` and
`(x, y) ↦ Q_one x (N_one y)` on `VQOne`, following Hertling 1999, §3). -/
@[expose] noncomputable def intersectionForm : LinearMap.BilinForm ℚ H.VQ :=
  H.limitingNe.Q.comp (LinearMap.fst ℚ H.VQNe H.VQOne) (LinearMap.fst ℚ H.VQNe H.VQOne) +
    (H.limitingOne.Q.comp LinearMap.id H.limitingOne.N).comp
      (LinearMap.snd ℚ H.VQNe H.VQOne) (LinearMap.snd ℚ H.VQNe H.VQOne)

/-- `H.intersectionForm` is `(-1)^n`-symmetric on all of `H.VQ`. -/
theorem intersectionForm_symm_weight (x y : H.VQ) :
    H.intersectionForm y x = ((n : ℤ).negOnePow : ℚ) * H.intersectionForm x y := by
  change H.limitingNe.Q y.1 x.1 + H.limitingOne.Q y.2 (H.limitingOne.N x.2) =
    ((n : ℤ).negOnePow : ℚ) * (H.limitingNe.Q x.1 y.1 + H.limitingOne.Q x.2 (H.limitingOne.N y.2))
  rw [H.limitingNe.isPolarizedLimitingMHS.symm_weight x.1 y.1, mul_add]; congr 1
  have h1 : H.limitingOne.Q y.2 (H.limitingOne.N x.2) =
      -H.limitingOne.Q (H.limitingOne.N y.2) x.2 := by
    rw [H.limitingOne.isPolarizedLimitingMHS.infinitesimal_isometry.apply_left y.2 x.2, neg_neg]
  rw [h1, H.limitingOne.isPolarizedLimitingMHS.symm_weight x.2 (H.limitingOne.N y.2), ← neg_mul]
  congr 1; exact_mod_cast show -(((n : ℤ) + 1).negOnePow : ℤ) = ((n : ℤ).negOnePow : ℤ) by
    rw [Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring

/-- Real topological intersection form on `Hodge.RatRealification H.VQ`. -/
@[expose] noncomputable def realIntersectionForm :
    LinearMap.BilinForm ℝ (Hodge.RatRealification H.VQ) :=
  Hodge.untwistedRealForm H.intersectionForm

theorem realIntersectionForm_symm_weight (x y : Hodge.RatRealification H.VQ) :
    H.realIntersectionForm y x = ((n : ℤ).negOnePow : ℝ) * H.realIntersectionForm x y :=
  Hodge.untwistedRealForm_symm_weight H.intersectionForm_symm_weight x y

/-! ### 3. Isomorphisms of Vanishing Cohomology Structures -/

/-- **Isomorphism of Steenbrink–Hertling vanishing cohomology structures**: an integral, rational,
and complex isomorphism preserving the non-unipotent/unipotent splitting, base-change maps, weight
and Hodge filtrations, semisimple and nilpotent monodromies `M_s` and `N`, and rational
polarizations `Q_ne` and `Q_one`. -/
structure Iso {n : ℕ} {f₁ f₂ : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (H₁ : VanishingCohomology.{u} f₁) (H₂ : VanishingCohomology.{u} f₂) : Type u where
  /-- Integral lattice isomorphism on `λ ≠ 1`. -/
  toIntNe : H₁.VZNe ≃ₗ[ℤ] H₂.VZNe
  /-- Rational vector-space isomorphism on `λ ≠ 1`. -/
  toRatNe : H₁.VQNe ≃ₗ[ℚ] H₂.VQNe
  /-- Complex vector-space isomorphism on `λ ≠ 1`. -/
  toComplexNe : H₁.VCNe ≃ₗ[ℂ] H₂.VCNe
  /-- Integral-to-rational compatibility on `λ ≠ 1`. -/
  comm_iQNe : ∀ x : H₁.VZNe, toRatNe (H₁.iQNe x) = H₂.iQNe (toIntNe x)
  /-- Integral-to-complex compatibility on `λ ≠ 1`. -/
  comm_iCNe : ∀ x : H₁.VZNe, toComplexNe (H₁.iCNe x) = H₂.iCNe (toIntNe x)
  /-- Exact weight-filtration preservation on `λ ≠ 1`. -/
  map_WQNe : ∀ k : ℤ, (H₁.limitingNe.mhs.WQ k).map toRatNe.toLinearMap = H₂.limitingNe.mhs.WQ k
  /-- Exact Hodge-filtration preservation on `λ ≠ 1`. -/
  map_FNe : ∀ p : ℤ, (H₁.limitingNe.mhs.F p).map toComplexNe.toLinearMap = H₂.limitingNe.mhs.F p
  /-- Semisimple monodromy equivariance on `λ ≠ 1`. -/
  comm_monodromyNe : ∀ x : H₁.VQNe,
    toRatNe (H₁.monodromyNe.monodromy.toRatLinearMap x) =
      H₂.monodromyNe.monodromy.toRatLinearMap (toRatNe x)
  /-- Nilpotent monodromy logarithm equivariance on `λ ≠ 1`. -/
  comm_NNe : ∀ x : H₁.VQNe, toRatNe (H₁.limitingNe.N x) = H₂.limitingNe.N (toRatNe x)
  /-- Rational polarization preservation on `λ ≠ 1`. -/
  map_QNe : ∀ x y : H₁.VQNe, H₂.limitingNe.Q (toRatNe x) (toRatNe y) = H₁.limitingNe.Q x y
  /-- Integral lattice isomorphism on `λ = 1`. -/
  toIntOne : H₁.VZOne ≃ₗ[ℤ] H₂.VZOne
  /-- Rational vector-space isomorphism on `λ = 1`. -/
  toRatOne : H₁.VQOne ≃ₗ[ℚ] H₂.VQOne
  /-- Complex vector-space isomorphism on `λ = 1`. -/
  toComplexOne : H₁.VCOne ≃ₗ[ℂ] H₂.VCOne
  /-- Integral-to-rational compatibility on `λ = 1`. -/
  comm_iQOne : ∀ x : H₁.VZOne, toRatOne (H₁.iQOne x) = H₂.iQOne (toIntOne x)
  /-- Integral-to-complex compatibility on `λ = 1`. -/
  comm_iCOne : ∀ x : H₁.VZOne, toComplexOne (H₁.iCOne x) = H₂.iCOne (toIntOne x)
  /-- Exact weight-filtration preservation on `λ = 1`. -/
  map_WQOne : ∀ k : ℤ, (H₁.limitingOne.mhs.WQ k).map toRatOne.toLinearMap = H₂.limitingOne.mhs.WQ k
  /-- Exact Hodge-filtration preservation on `λ = 1`. -/
  map_FOne : ∀ p : ℤ, (H₁.limitingOne.mhs.F p).map toComplexOne.toLinearMap = H₂.limitingOne.mhs.F p
  /-- Nilpotent monodromy logarithm equivariance on `λ = 1`. -/
  comm_NOne : ∀ x : H₁.VQOne, toRatOne (H₁.limitingOne.N x) = H₂.limitingOne.N (toRatOne x)
  /-- Rational polarization preservation on `λ = 1`. -/
  map_QOne : ∀ x y : H₁.VQOne, H₂.limitingOne.Q (toRatOne x) (toRatOne y) = H₁.limitingOne.Q x y
  /-- Total rational Seifert-form preservation coupling the `λ ≠ 1` and `λ = 1` summands. -/
  map_S_prod : ∀ x y : H₁.VQNe × H₁.VQOne,
    H₂.S (toRatNe x.1, toRatOne x.2) (toRatNe y.1, toRatOne y.2) = H₁.S x y

namespace Iso

variable {f₁ f₂ : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
  {H₁ : VanishingCohomology.{u} f₁} {H₂ : VanishingCohomology.{u} f₂}

/-- Identity isomorphism of a `VanishingCohomology` structure. -/
noncomputable def refl (H : VanishingCohomology.{u} f) : Iso H H where
  toIntNe := LinearEquiv.refl ℤ _
  toRatNe := LinearEquiv.refl ℚ _
  toComplexNe := LinearEquiv.refl ℂ _
  comm_iQNe _ := rfl
  comm_iCNe _ := rfl
  map_WQNe _ := Submodule.map_id _
  map_FNe _ := Submodule.map_id _
  comm_monodromyNe _ := rfl
  comm_NNe _ := rfl
  map_QNe _ _ := rfl
  toIntOne := LinearEquiv.refl ℤ _
  toRatOne := LinearEquiv.refl ℚ _
  toComplexOne := LinearEquiv.refl ℂ _
  comm_iQOne _ := rfl
  comm_iCOne _ := rfl
  map_WQOne _ := Submodule.map_id _
  map_FOne _ := Submodule.map_id _
  comm_NOne _ := rfl
  map_QOne _ _ := rfl
  map_S_prod _ _ := rfl

/-- Total integral lattice isomorphism `H₁.VZ ≃ₗ[ℤ] H₂.VZ`. -/
noncomputable def toIntEquiv (e : Iso H₁ H₂) : H₁.VZ ≃ₗ[ℤ] H₂.VZ :=
  e.toIntNe.prodCongr e.toIntOne

/-- Total rational vector-space isomorphism `H₁.VQ ≃ₗ[ℚ] H₂.VQ`. -/
noncomputable def toRatEquiv (e : Iso H₁ H₂) : H₁.VQ ≃ₗ[ℚ] H₂.VQ :=
  e.toRatNe.prodCongr e.toRatOne

/-- Total complex vector-space isomorphism `H₁.VC ≃ₗ[ℂ] H₂.VC`. -/
noncomputable def toComplexEquiv (e : Iso H₁ H₂) : H₁.VC ≃ₗ[ℂ] H₂.VC :=
  e.toComplexNe.prodCongr e.toComplexOne

@[simp] theorem toIntEquiv_refl (H : VanishingCohomology.{u} f) :
    (refl H).toIntEquiv = LinearEquiv.refl ℤ H.VZ := by ext x <;> rfl

@[simp] theorem toRatEquiv_refl (H : VanishingCohomology.{u} f) :
    (refl H).toRatEquiv = LinearEquiv.refl ℚ H.VQ := by ext x <;> rfl

@[simp] theorem toComplexEquiv_refl (H : VanishingCohomology.{u} f) :
    (refl H).toComplexEquiv = LinearEquiv.refl ℂ H.VC := by ext x <;> rfl

theorem comm_iQ (e : Iso H₁ H₂) (x : H₁.VZ) :
    e.toRatEquiv (H₁.iQ x) = H₂.iQ (e.toIntEquiv x) :=
  Prod.ext (e.comm_iQNe x.1) (e.comm_iQOne x.2)

theorem comm_iC (e : Iso H₁ H₂) (x : H₁.VZ) :
    e.toComplexEquiv (H₁.iC x) = H₂.iC (e.toIntEquiv x) :=
  Prod.ext (e.comm_iCNe x.1) (e.comm_iCOne x.2)

/-- `e.toComplexEquiv` agrees with the complexification of `e.toRatEquiv`. -/
theorem toComplexEquiv_eq_rationalMapToComplex (e : Iso H₁ H₂) :
    e.toComplexEquiv.toLinearMap =
      Hodge.rationalMapToComplex H₁.hQ H₁.hC H₂.hQ H₂.hC e.toRatEquiv.toLinearMap := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨t, rfl⟩ := H₁.hC.equiv.surjective z
  refine TensorProduct.inductionOn t (fun c x ↦ ?_) fun _ _ ha hb ↦ by
    rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) ha hb
  rw [H₁.hC.equiv_tmul, map_smul, map_smul]; congr 1
  change e.toComplexEquiv (H₁.iC x) =
    Hodge.rationalMapToComplex H₁.hQ H₁.hC H₂.hQ H₂.hC e.toRatEquiv.toLinearMap (H₁.iC x)
  rw [e.comm_iC x]
  conv_rhs => rw [← Hodge.rationalToComplexMap_apply_ι H₁.hQ H₁.iC x,
    Hodge.rationalMapToComplex_rationalToComplexMap]
  change H₂.iC (e.toIntEquiv x) =
    Hodge.rationalToComplexMap H₂.hQ H₂.iC (e.toRatEquiv (H₁.iQ x))
  rw [e.comm_iQ x, Hodge.rationalToComplexMap_apply_ι]

/-- Induced morphism of total mixed Hodge structures `H₁.mhs → H₂.mhs`. -/
noncomputable def toMHSHom (e : Iso H₁ H₂) : Hodge.MixedHodgeStructure.Hom H₁.mhs H₂.mhs where
  toRatLinearMap := e.toRatEquiv.toLinearMap
  map_mem_WQ := fun k x hx ↦ by
    rw [H₁.mhs_WQ] at hx; rw [H₂.mhs_WQ]
    exact ⟨e.map_WQNe k ▸ Submodule.mem_map_of_mem hx.1,
      e.map_WQOne k ▸ Submodule.mem_map_of_mem hx.2⟩
  map_mem_F := fun p z hz ↦ by
    rw [← e.toComplexEquiv_eq_rationalMapToComplex]
    rw [H₁.mhs_F] at hz; rw [H₂.mhs_F]
    exact ⟨e.map_FNe p ▸ Submodule.mem_map_of_mem hz.1,
      e.map_FOne p ▸ Submodule.mem_map_of_mem hz.2⟩

theorem toMHSHom_toLinearMap (e : Iso H₁ H₂) :
    e.toMHSHom.toLinearMap = e.toComplexEquiv.toLinearMap := by
  rw [Hodge.MixedHodgeStructure.Hom.toLinearMap_def]
  exact e.toComplexEquiv_eq_rationalMapToComplex.symm

/-- `e.toComplexEquiv` preserves every Deligne bigrading piece `I^{p, q}` exactly. -/
theorem map_deligneSplitting (e : Iso H₁ H₂) (p q : ℤ) :
    (H₁.mhs.deligneSplitting p q).map e.toComplexEquiv.toLinearMap =
      H₂.mhs.deligneSplitting p q := by
  have hstrict := e.toMHSHom.range_inf_deligneSplitting_eq_map p q
  rw [e.toMHSHom_toLinearMap, LinearEquiv.range, top_inf_eq] at hstrict
  exact hstrict.symm

/-- `e.toComplexEquiv` intertwines the Deligne Hodge-parity involutions `C̃`. -/
theorem map_deligneParityInvolution (e : Iso H₁ H₂) (u : H₁.VC) :
    e.toComplexEquiv (deligneParityInvolution H₁.mhs u) =
      deligneParityInvolution H₂.mhs (e.toComplexEquiv u) := by
  conv_lhs => rw [← H₁.mhs.sum_deligneProj_apply u]
  conv_rhs => rw [← H₁.mhs.sum_deligneProj_apply u]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  have hmem : H₁.mhs.deligneProj pq.1 pq.2 u ∈ H₁.mhs.deligneSplitting pq.1 pq.2 :=
    H₁.mhs.deligneProj_mem pq.1 pq.2 u
  have hmem2 : e.toComplexEquiv (H₁.mhs.deligneProj pq.1 pq.2 u) ∈
      H₂.mhs.deligneSplitting pq.1 pq.2 := by
    rw [← e.map_deligneSplitting pq.1 pq.2]
    exact Submodule.mem_map_of_mem hmem
  rw [deligneParityInvolution_of_mem H₁.mhs hmem, map_smul,
    deligneParityInvolution_of_mem H₂.mhs hmem2]

/-- `e.toRatEquiv` intertwines the total semisimple monodromy `M_s`. -/
theorem comm_monodromy (e : Iso H₁ H₂) (x : H₁.VQ) :
    e.toRatEquiv (H₁.monodromicMHS.monodromy.toRatLinearMap x) =
      H₂.monodromicMHS.monodromy.toRatLinearMap (e.toRatEquiv x) :=
  Prod.ext (e.comm_monodromyNe x.1) rfl

/-- `e.toRatEquiv` intertwines the total nilpotent monodromy logarithm `N`. -/
theorem comm_N (e : Iso H₁ H₂) (x : H₁.VQ) :
    e.toRatEquiv (H₁.N x) = H₂.N (e.toRatEquiv x) :=
  Prod.ext (e.comm_NNe x.1) (e.comm_NOne x.2)

/-- `e.toRatEquiv` preserves the rational Hertling polarization `S`. -/
theorem map_S (e : Iso H₁ H₂) (x y : H₁.VQ) :
    H₂.S (e.toRatEquiv x) (e.toRatEquiv y) = H₁.S x y :=
  e.map_S_prod x y

/-- `e.toComplexEquiv` preserves the complexified Hertling polarization `S_ℂ`. -/
theorem map_complexS (e : Iso H₁ H₂) (u v : H₁.VC) :
    H₂.complexS (e.toComplexEquiv u) (e.toComplexEquiv v) = H₁.complexS u v := by
  have hcomp : H₂.S.comp e.toRatEquiv.toLinearMap e.toRatEquiv.toLinearMap = H₁.S :=
    LinearMap.BilinForm.ext fun x y ↦ e.map_S x y
  have hCcomp := Hodge.ratBilinFormToComplex_comp H₁.hQ H₁.hC H₂.hQ H₂.hC H₂.S
    e.toRatEquiv.toLinearMap e.toRatEquiv.toLinearMap
  rw [hcomp, ← e.toComplexEquiv_eq_rationalMapToComplex] at hCcomp
  exact (LinearMap.BilinForm.ext_iff.mp hCcomp.symm u v)

/-- `e.toRatEquiv` preserves the rational topological intersection form `intersectionForm`. -/
theorem map_intersectionForm (e : Iso H₁ H₂) (x y : H₁.VQ) :
    H₂.intersectionForm (e.toRatEquiv x) (e.toRatEquiv y) = H₁.intersectionForm x y := by
  change H₂.limitingNe.Q (e.toRatNe x.1) (e.toRatNe y.1) +
      H₂.limitingOne.Q (e.toRatOne x.2) (H₂.limitingOne.N (e.toRatOne y.2)) =
    H₁.limitingNe.Q x.1 y.1 + H₁.limitingOne.Q x.2 (H₁.limitingOne.N y.2)
  rw [← e.comm_NOne y.2, e.map_QNe, e.map_QOne]

end Iso

end VanishingCohomology

end VanishingCohomology

/-! ### 4. Explicit Morse Quadric Vanishing Cohomology Witness Under Standard Lean Axioms -/

section MorseQuadricWitness

private lemma isBaseChange_finZero (R : Type*) [CommRing R] :
    IsBaseChange R (0 : (Fin 0 → ℤ) →ₗ[ℤ] (Fin 0 → R)) := by
  have hz : ∀ t : R ⊗[ℤ] (Fin 0 → ℤ), t = 0 := fun t ↦ TensorProduct.inductionOn t
    (fun _ m ↦ by rw [Subsingleton.elim m 0, TensorProduct.tmul_zero])
    fun _ _ ha hb ↦ by rw [ha, hb, add_zero]
  have : Subsingleton (R ⊗[ℤ] (Fin 0 → ℤ)) := ⟨fun x y ↦ by rw [hz x, hz y]⟩
  exact IsBaseChange.of_equiv (LinearEquiv.ofBijective (0 : (R ⊗[ℤ] (Fin 0 → ℤ)) →ₗ[R]
    (Fin 0 → R)) ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩)
    fun _ ↦ Subsingleton.elim _ _

private noncomputable def zeroPureHodgeStructure (w : ℤ) :
    Hodge.HodgeStructure (isBaseChange_finZero ℂ) w where
  F _ := ⊥; F_antitone _ _ _ := le_rfl
  F_top := ⟨0, Submodule.eq_top_iff'.mpr fun x ↦ by rw [Subsingleton.elim x 0]; exact zero_mem _⟩
  opposed _ := ⟨disjoint_bot_left, codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun x ↦ by
    rw [Subsingleton.elim x 0]; exact zero_mem _)⟩

private lemma isRatPolarization_zeroPure (w : ℤ) : Hodge.IsRatPolarization
    (isBaseChange_finZero ℚ) (isBaseChange_finZero ℂ) (zeroPureHodgeStructure w) 0 where
  symm_weight _ _ := by simp
  nondegenerate := ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  orthogonal _ x _ _ _ := by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  positive _ x _ hx0 := absurd (Subsingleton.elim x 0) hx0

private noncomputable def zeroPolarizedLimitingMHS (w : ℤ) :
    Hodge.PolarizedLimitingMHS (isBaseChange_finZero ℚ) (isBaseChange_finZero ℂ) w where
  mhs := Hodge.MixedHodgeStructure.ofPure (isBaseChange_finZero ℚ) (isBaseChange_finZero ℂ)
    (zeroPureHodgeStructure w); Q := 0; N := 0
  isPolarizedLimitingMHS := (isRatPolarization_zeroPure w).isPolarizedLimitingMHS_ofPure

private noncomputable def tateWeightPolarizedLimitingMHS (m w : ℤ) (hw : -2 * m - 2 * 0 = w) :
    Hodge.PolarizedLimitingMHS (IsBaseChange.linearMap ℤ ℚ) Hodge.isBaseChange_tateLatticeMap w
    where
  mhs := Hodge.tateMixed m; Q := LinearMap.mul ℚ ℚ; N := 0
  isPolarizedLimitingMHS := by
    have hpol := (Hodge.isRatPolarization_tate m).tateTwistOfEq 0 w hw
    have hmhs : Hodge.MixedHodgeStructure.ofPure (IsBaseChange.linearMap ℤ ℚ)
        Hodge.isBaseChange_tateLatticeMap ((Hodge.tate m).tateTwistOfEq 0 w hw) =
        Hodge.tateMixed m := by ext k <;> [rw [Hodge.MixedHodgeStructure.ofPure_WQ,
      Hodge.tateMixed_WQ, show w = -2 * m by omega]; simp [Hodge.tateMixed_F]]
    exact hmhs ▸ hpol.isPolarizedLimitingMHS_ofPure

private noncomputable def morseQuadricEven {n : ℕ} (hn : Even n) (hμ : (RingTheory.milnorNumber
    (partialDeriv 0) (brieskornPhamGerm (fun _ : Fin (n + 1) ↦ 2))).toNat = 1) :
    VanishingCohomology.{0} (brieskornPhamGerm (fun _ : Fin (n + 1) ↦ 2)) :=
  let k : ℕ := n / 2
  let Lne := tateWeightPolarizedLimitingMHS (-(k : ℤ)) (n : ℤ) (by obtain ⟨r, rfl⟩ := hn; omega)
  { VZNe := ℤ, VQNe := ℚ, VCNe := ℂ, iQNe := Algebra.linearMap ℤ ℚ, iCNe := Algebra.linearMap ℤ ℂ
    hQNe := IsBaseChange.linearMap ℤ ℚ, hCNe := Hodge.isBaseChange_tateLatticeMap, limitingNe := Lne
    monodromyNe := (Hodge.MonodromicMHS.trivial Lne.mhs).neg, monodromyNe_mhs := rfl
    monodromyNe_comm_N := by ext; simp [Lne, tateWeightPolarizedLimitingMHS]
    monodromyNe_isometry_Q := fun x y ↦ by
      change ((-Hodge.MixedHodgeStructure.Hom.id Lne.mhs).toRatLinearMap x) *
          ((-Hodge.MixedHodgeStructure.Hom.id Lne.mhs).toRatLinearMap y) = x * y
      rw [Hodge.MixedHodgeStructure.Hom.neg_toRatLinearMap,
        Hodge.MixedHodgeStructure.Hom.id_toRatLinearMap]; simp
    ker_monodromyNe_sub_id := eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℚ).mpr <| by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply] at hx
      change ((-Hodge.MixedHodgeStructure.Hom.id Lne.mhs).toRatLinearMap x) - x = 0 at hx
      rw [Hodge.MixedHodgeStructure.Hom.neg_toRatLinearMap,
        Hodge.MixedHodgeStructure.Hom.id_toRatLinearMap] at hx; simp at hx; linarith
    VZOne := Fin 0 → ℤ, VQOne := Fin 0 → ℚ, VCOne := Fin 0 → ℂ, iQOne := 0, iCOne := 0
    hQOne := isBaseChange_finZero ℚ, hCOne := isBaseChange_finZero ℂ
    limitingOne := zeroPolarizedLimitingMHS ((n : ℤ) + 1), totalHodgeRank_sum_eq := by simp [hμ] }

private noncomputable def morseQuadricOdd {n : ℕ} (hn : ¬ Even n) (hμ : (RingTheory.milnorNumber
    (partialDeriv 0) (brieskornPhamGerm (fun _ : Fin (n + 1) ↦ 2))).toNat = 1) :
    VanishingCohomology.{0} (brieskornPhamGerm (fun _ : Fin (n + 1) ↦ 2)) :=
  let k : ℕ := (n + 1) / 2
  let Lne := zeroPolarizedLimitingMHS (n : ℤ)
  { VZNe := Fin 0 → ℤ, VQNe := Fin 0 → ℚ, VCNe := Fin 0 → ℂ, iQNe := 0, iCNe := 0
    hQNe := isBaseChange_finZero ℚ, hCNe := isBaseChange_finZero ℂ, limitingNe := Lne
    monodromyNe := Hodge.MonodromicMHS.trivial Lne.mhs, monodromyNe_mhs := rfl
    monodromyNe_comm_N := LinearMap.ext fun _ ↦ Subsingleton.elim _ _
    monodromyNe_isometry_Q := fun _ _ ↦ rfl
    ker_monodromyNe_sub_id := eq_bot_iff.mpr fun x _ ↦ Subsingleton.elim x 0
    VZOne := ℤ, VQOne := ℚ, VCOne := ℂ, iQOne := Algebra.linearMap ℤ ℚ
    iCOne := Algebra.linearMap ℤ ℂ, hQOne := IsBaseChange.linearMap ℤ ℚ
    hCOne := Hodge.isBaseChange_tateLatticeMap, limitingOne := tateWeightPolarizedLimitingMHS
      (-(k : ℤ)) ((n : ℤ) + 1) (by obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hn; omega)
    totalHodgeRank_sum_eq := by simp [hμ] }

/-- **Base Case 2a (Explicit Morse Quadric `VanishingCohomology` under standard Lean axioms)**:
explicit Steenbrink–Hertling vanishing cohomology of the `A₁` quadric `∑_{i=0}^n z_i²` in every
dimension `n : ℕ`. -/
noncomputable def morseQuadricVanishingCohomology (n : ℕ) :
    VanishingCohomology.{0} (brieskornPhamGerm (fun _ : Fin (n + 1) ↦ 2)) :=
  have hμ : (RingTheory.milnorNumber (partialDeriv 0)
      (brieskornPhamGerm (fun _ : Fin (n + 1) ↦ 2))).toNat = 1 := by
    rw [milnorNumber_brieskornPhamGerm _ (fun _ ↦ by omega)]; simp
  if hn : Even n then morseQuadricEven hn hμ else morseQuadricOdd hn hμ

private lemma hodgeSpectrum_eq_zero_of_subsingleton {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [FiniteDimensional ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ] [Subsingleton Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ} {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    (M : Hodge.MonodromicMHS hℚ hℂ) : M.hodgeSpectrum = 0 := by
  ext α; rw [Hodge.MonodromicMHS.hodgeSpectrum_coeff, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply]; norm_cast; rw [M.spectralMult_eq_finsum_bidegreeSpectralMult α,
    ← M.finrank_eigenspace_hodgeGradedAut_eq_finsum ⌊α⌋ (Hodge.spectralEigenvalue α)]
  exact Module.finrank_zero_of_subsingleton

/-- **Base Case 2b (Morse Quadric Hodge Spectrum under standard Lean axioms)**: for every `n : ℕ`,
`(morseQuadricVanishingCohomology n).monodromicMHS.hodgeSpectrum = t^{(n + 1)/2}`. -/
theorem morseQuadricVanishingCohomology_hodgeSpectrum (n : ℕ) :
    (morseQuadricVanishingCohomology n).monodromicMHS.hodgeSpectrum =
      AddMonoidAlgebra.single (((n : ℚ) + 1) / 2) 1 := by
  rw [(morseQuadricVanishingCohomology n).monodromicMHS_hodgeSpectrum_eq]
  have hμ : (RingTheory.milnorNumber (partialDeriv 0)
      (brieskornPhamGerm (fun _ : Fin (n + 1) ↦ 2))).toNat = 1 := by
    rw [milnorNumber_brieskornPhamGerm _ (fun _ ↦ by omega)]; simp
  by_cases hn : Even n
  · rw [show morseQuadricVanishingCohomology n = morseQuadricEven hn hμ by
      simp only [morseQuadricVanishingCohomology, hn, ↓reduceDIte]]
    change (Hodge.MonodromicMHS.trivial (Hodge.tateMixed (-((n / 2 : ℕ) : ℤ)))).neg.hodgeSpectrum +
      (Hodge.MonodromicMHS.trivial (zeroPolarizedLimitingMHS ((n : ℤ) + 1)).mhs).hodgeSpectrum = _
    rw [hodgeSpectrum_eq_zero_of_subsingleton (Vℂ := Fin 0 → ℂ), add_zero,
      Hodge.MonodromicMHS.neg_trivial_tateMixed_hodgeSpectrum]; congr 1
    obtain ⟨r, rfl⟩ := hn; rw [show (r + r) / 2 = r by omega]; push_cast; ring
  · rw [show morseQuadricVanishingCohomology n = morseQuadricOdd hn hμ by
      simp only [morseQuadricVanishingCohomology, hn, ↓reduceDIte]]
    change (Hodge.MonodromicMHS.trivial (zeroPolarizedLimitingMHS (n : ℤ)).mhs).hodgeSpectrum +
      (Hodge.MonodromicMHS.trivial (Hodge.tateMixed (-(((n + 1) / 2 : ℕ) : ℤ)))).hodgeSpectrum = _
    rw [hodgeSpectrum_eq_zero_of_subsingleton (Vℂ := Fin 0 → ℂ), zero_add,
      Hodge.MonodromicMHS.trivial_tateMixed_hodgeSpectrum]; congr 1
    obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hn
    rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega]; push_cast; ring

/-- Non-degenerate witness exercising `VanishingCohomology.Iso` on `morseQuadricVanishingCohomology`
under standard Lean axioms: `finrank ℚ H.VQ = 1` and `Iso.refl H` preserves Deligne bigradings,
`S_ℂ`, and `intersectionForm`. -/
example (n : ℕ) :
    let H := morseQuadricVanishingCohomology n
    let e := VanishingCohomology.Iso.refl H
    Module.finrank ℚ H.VQ = 1 ∧
      (∀ p q : ℤ, (H.mhs.deligneSplitting p q).map e.toComplexEquiv.toLinearMap =
        H.mhs.deligneSplitting p q) ∧
      (∀ u v : H.VC, H.complexS (e.toComplexEquiv u) (e.toComplexEquiv v) = H.complexS u v) ∧
      (∀ x y : H.VQ, H.intersectionForm (e.toRatEquiv x) (e.toRatEquiv y) =
        H.intersectionForm x y) := by
  intro H e
  have hμ : (RingTheory.milnorNumber (partialDeriv 0)
      (brieskornPhamGerm (fun _ : Fin (n + 1) ↦ 2))).toNat = 1 := by
    rw [milnorNumber_brieskornPhamGerm _ (fun _ ↦ by omega)]; simp
  exact ⟨H.finrank_Vℚ.trans hμ, e.map_deligneSplitting, e.map_complexS, e.map_intersectionForm⟩

/-- Negative coupling witness under standard Lean axioms: scaling by `2` on the rational vanishing
cohomology of `morseQuadricVanishingCohomology n` cannot be realized by any
`VanishingCohomology.Iso`, since `map_S_prod` enforces quadratic preservation of the non-degenerate
Hertling polarization `S`. -/
theorem morseQuadricVanishingCohomology_iso_scaling_fails (n : ℕ) :
    let H := morseQuadricVanishingCohomology n
    ¬ ∃ e : VanishingCohomology.Iso H H, ∀ x : H.VQ, e.toRatEquiv x = (2 : ℚ) • x := by
  intro H ⟨e, he⟩
  have hμ : (RingTheory.milnorNumber (partialDeriv 0)
      (brieskornPhamGerm (fun _ : Fin (n + 1) ↦ 2))).toNat = 1 := by
    rw [milnorNumber_brieskornPhamGerm _ (fun _ ↦ by omega)]; simp
  have hex : ∃ v : H.VQ, H.S v v = 1 := by
    let P : VanishingCohomology.{0} (brieskornPhamGerm (fun _ : Fin (n + 1) ↦ 2)) → Prop :=
      fun M ↦ ∃ v : M.VQ, M.S v v = 1
    change P H
    by_cases hn : Even n
    · rw [show H = morseQuadricEven hn hμ by
        simp only [H, morseQuadricVanishingCohomology, hn, ↓reduceDIte]]
      exact ⟨((1 : ℚ), (0 : Fin 0 → ℚ)), by
        rw [VanishingCohomology.S_apply]
        change (1 : ℚ) * 1 + 0 = 1; norm_num⟩
    · rw [show H = morseQuadricOdd hn hμ by
        simp only [H, morseQuadricVanishingCohomology, hn, ↓reduceDIte]]
      exact ⟨((0 : Fin 0 → ℚ), (1 : ℚ)), by
        rw [VanishingCohomology.S_apply]
        change 0 + (1 : ℚ) * 1 = 1; norm_num⟩
  obtain ⟨v, hv⟩ := hex
  have hS := e.map_S v v
  rw [he v, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hv] at hS
  norm_num at hS

end MorseQuadricWitness

end PaperLib.SingularityTheory
