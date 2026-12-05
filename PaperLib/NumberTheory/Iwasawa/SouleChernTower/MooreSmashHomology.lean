/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.SmashProduct
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSpace
public import TauCeti.Topology.Homotopy.Extension.Basic

import Mathlib.Topology.Category.TopCat.Limits.Products
import TauCeti.AlgebraicTopology.Cellular.Comparison
import TauCeti.AlgebraicTopology.Cellular.Dimension
import TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.Coordinates
import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
import TauCeti.AlgebraicTopology.Singular.CrossProduct
import TauCeti.AlgebraicTopology.Singular.Kunneth.Sequence
import TauCeti.Topology.CWComplex.Classical.Product
import TauCeti.Topology.Homotopy.Extension.CWComplex

/-!
# Homology, Connectivity, and Swap Sign of the Moore Smash Square `P^2(d) ∧ P^2(d)`

This module develops the CW-complex, homology, and Künneth foundations for the product
`P^2(d) × P^2(d)` and smash square `Y = P^2(d) ∧ P^2(d)` of the `2`-dimensional Moore space
(`d ≥ 1`):

1. **Pole-conjugated CW model `moorePoleModel d ≃ₜ mooreSpace 2 d`**: Conjugates
   `sphereDegreeMap 0 d` by a linear isometry moving `sphereNorthPole 1` to the CW pole
   `TauCeti.spherePole`, giving a finite CW complex whose unique `0`-cell is the basepoint
   `moorePoleBase d`, with `H_1(M; ℤ) ≃ₗ[ℤ] ℤ / dℤ` and `H_k(M; ℤ) = 0` for `k ≥ 2`.
2. **Product CW complex, wedge subcomplexes, and `1`-connected smash square**: Equips `M × M` with
   the product CW structure (`TauCeti.cwComplexProd`), proves the homotopy extension property for
   `M × {p₀} ⊆ W ⊆ M × M`, constructs a finite CW structure on `Y = M ∧ M` with no `1`-cells, and
   deduces `1`-connectedness of `Y`.
3. **Künneth torsion and cross-product swap sign on `H_2(M × M; ℤ)`**: Uses the Künneth short
   exact sequence (`TopCat.singularHomologyKunnethUnitShortComplex_shortExact`), graded
   commutativity of the homology cross product
   (`TopCat.singularHomologyCross_comp_map_leftUnitor_comp_map_braiding`), and cyclicity of
   `H_1(M; ℤ)` to prove that `H_2(M × M; ℤ)` is `d`-torsion and that the factor swap
   `ContinuousMap.prodSwap` acts by negation (`-z`).

## Main definitions

- `moorePoleModel`, `moorePoleBase`, `mooreSpace2HomeoPoleModel`: pole-conjugated CW model of
  `mooreSpace 2 d`.
- `mooreWedgeSet`, `mooreWedgeLeft`, `mooreSmash`, `mooreSmashBase`: the wedge subspace
  `W ⊆ M × M`, its left summand `M × {p₀} ⊆ W`, and the smash square `M ∧ M`.

## Main results

- `hasHomotopyExtensionProperty_mooreWedgeSet`, `hasHomotopyExtensionProperty_mooreWedgeLeft`:
  `W ⊆ M × M` and `M × {p₀} ⊆ W` satisfy the homotopy extension property.
- `simplyConnected_mooreSmash`: `π_0(Y, y₀)` and `π_1(Y, y₀)` are subsingletons.
- `mooreProd_hom2_nsmul_eq_zero`, `mooreProd_hom2_swap_eq_neg`: for `d ≠ 0`, `H_2(M × M; ℤ)` is
  `d`-torsion and the factor swap acts by `-1`.

## References

- J. A. Neisendorfer, *Algebraic Methods in Unstable Homotopy Theory*, New Mathematical
  Monographs **12**, Cambridge University Press, 2010, Ch. 1–2.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §2.2, §3.B, §4.2.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Metric Set Topology
  Topology.Homotopy Topology.RelCWComplex AlgebraicTopology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SphereDegreeMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSpace
open scoped unitInterval Topology.Homotopy

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSmashHomology

/-! ### 1. Pole-Conjugated CW Model of `P^2(d)` and Its Integral Homology -/

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private abbrev S1 : Type := sphere (0 : E2) 1

private lemma card_fin2 : Fintype.card (Fin 2) = 0 + 1 + 1 := Fintype.card_fin 2

private def poleS1 : S1 := ⟨TauCeti.spherePole card_fin2, TauCeti.spherePole_mem_sphere card_fin2⟩

private def rotToPole : E2 ≃ₗᵢ[ℝ] E2 :=
  (MulAction.exists_smul_eq (E2 ≃ₗᵢ[ℝ] E2) (TauCeti.sphereNorthPole 1) poleS1).choose

private lemma rotToPole_northPole :
    rotToPole (TauCeti.sphereNorthPole 1).1 = poleS1.1 := by
  have h := (MulAction.exists_smul_eq (E2 ≃ₗᵢ[ℝ] E2) (TauCeti.sphereNorthPole 1) poleS1).choose_spec
  simpa [rotToPole, LinearIsometryEquiv.coe_unitSphereEquiv_apply] using congrArg Subtype.val h

private def rotToPoleSphereHomeo : S1 ≃ₜ S1 where
  toFun x := ⟨rotToPole x.1, mem_sphere_zero_iff_norm.2
    (by rw [rotToPole.norm_map]; exact norm_eq_of_mem_sphere x)⟩
  invFun x := ⟨rotToPole.symm x.1, mem_sphere_zero_iff_norm.2
    (by rw [rotToPole.symm.norm_map]; exact norm_eq_of_mem_sphere x)⟩
  left_inv x := Subtype.ext (rotToPole.symm_apply_apply _)
  right_inv x := Subtype.ext (rotToPole.apply_symm_apply _)
  continuous_toFun := (rotToPole.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (rotToPole.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Pole-conjugated degree-`d` self-map on `S¹` fixing the CW pole `TauCeti.spherePole`
(`\label{def:sct-msh-model}`). -/
def poleDegreeMap (d : ℕ) :
    C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨fun x ↦ rotToPoleSphereHomeo (sphereDegreeMap 0 d (rotToPoleSphereHomeo.symm x)),
    rotToPoleSphereHomeo.continuous.comp
      ((sphereDegreeMap 0 d).continuous.comp rotToPoleSphereHomeo.symm.continuous)⟩

private abbrev MSet (d : ℕ) : Set (E2 × E2) := TauCeti.sphereMappingCone (poleDegreeMap d)

/-- Pole-conjugated CW model of the `2`-dimensional Moore space `P^2(d)` whose unique `0`-cell is
its basepoint `moorePoleBase d` (`\label{def:sct-msh-model}`). -/
abbrev moorePoleModel (d : ℕ) : Type := TauCeti.sphereMappingCone (poleDegreeMap d)

/-- Canonical basepoint `(spherePole, 0)` of `moorePoleModel d`
(`\label{def:sct-msh-model}`). -/
def moorePoleBase (d : ℕ) : moorePoleModel d :=
  ⟨(poleS1.1, 0), (TauCeti.mem_sphereMappingCone _).2 (Or.inl ⟨poleS1.1, poleS1.2, rfl⟩)⟩

/-- `moorePoleModel d` is compact (`\label{def:sct-msh-model}`). -/
instance instCompactSpaceMoorePoleModel (d : ℕ) : CompactSpace (moorePoleModel d) := by
  refine isCompact_iff_compactSpace.1 ?_
  have hset : MSet d =
      (fun a ↦ (a, (0 : E2))) '' sphere (0 : E2) 1 ∪
      TauCeti.sphereMappingConeDiskMap (poleDegreeMap d) '' closedBall (0 : E2) 1 := by
    ext p; simp [MSet, TauCeti.mem_sphereMappingCone]
  change IsCompact (MSet d); rw [hset]
  exact ((isCompact_sphere _ 1).image (continuous_id.prodMk continuous_const)).union
    ((isCompact_closedBall _ 1).image (TauCeti.continuous_sphereMappingConeDiskMap _))

private lemma diskMap_eq_cases {f : C(S1, S1)} {x y : closedBall (0 : E2) 1}
    (h : TauCeti.sphereMappingConeDiskMap f x.1 = TauCeti.sphereMappingConeDiskMap f y.1) :
    x = y ∨ ∃ (hx : ‖x.1‖ = 1) (hy : ‖y.1‖ = 1),
      f ⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩ = f ⟨y.1, mem_sphere_zero_iff_norm.2 hy⟩ := by
  have hnorm : ‖x.1‖ = ‖y.1‖ := by
    simpa [TauCeti.norm_sphereMappingConeDiskMap_fst] using congrArg (fun p ↦ ‖p.1‖) h
  rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with hlt | heq
  · left
    have h2 : (1 - ‖x.1‖) • x.1 = (1 - ‖x.1‖) • y.1 := by
      simpa [TauCeti.sphereMappingConeDiskMap_snd, hnorm] using congrArg Prod.snd h
    exact Subtype.ext (smul_right_injective _ (sub_ne_zero.2 hlt.ne') h2)
  · right
    refine ⟨heq, hnorm.symm.trans heq, Subtype.ext ?_⟩
    have h1 := congrArg Prod.fst h
    rw [TauCeti.sphereMappingConeDiskMap_coe_sphere f ⟨x.1, mem_sphere_zero_iff_norm.2 heq⟩,
      TauCeti.sphereMappingConeDiskMap_coe_sphere f
        ⟨y.1, mem_sphere_zero_iff_norm.2 (hnorm.symm.trans heq)⟩] at h1
    exact h1

private def coneCover (f : C(S1, S1)) :
    C(S1 ⊕ closedBall (0 : E2) 1, TauCeti.sphereMappingCone f) :=
  ⟨Sum.elim
    (fun a ↦ ⟨(a.1, 0), (TauCeti.mem_sphereMappingCone f).2 (Or.inl ⟨a.1, a.2, rfl⟩)⟩)
    (fun x ↦ ⟨TauCeti.sphereMappingConeDiskMap f x.1,
      (TauCeti.mem_sphereMappingCone f).2 (Or.inr ⟨x.1, x.2, rfl⟩)⟩),
    Continuous.sumElim ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
      (((TauCeti.continuous_sphereMappingConeDiskMap f).comp continuous_subtype_val).subtype_mk _)⟩

private lemma isQuotientMap_coneCover (f : C(S1, S1)) : IsQuotientMap (coneCover f) := by
  refine (coneCover f).continuous.isClosedMap.isQuotientMap (coneCover f).continuous ?_
  rintro ⟨p, hp⟩
  rcases (TauCeti.mem_sphereMappingCone f).1 hp with ⟨a, ha, rfl⟩ | ⟨x, hx, rfl⟩
  · exact ⟨Sum.inl ⟨a, ha⟩, rfl⟩
  · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩

private lemma coneCover_eq_iff (f : C(S1, S1)) (p q : S1 ⊕ closedBall (0 : E2) 1) :
    coneCover f p = coneCover f q ↔
      match p, q with
      | Sum.inl a, Sum.inl b => a = b
      | Sum.inl a, Sum.inr x =>
        ∃ hx : ‖x.1‖ = 1, a = f ⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩
      | Sum.inr x, Sum.inl b =>
        ∃ hx : ‖x.1‖ = 1, f ⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩ = b
      | Sum.inr x, Sum.inr y =>
        x = y ∨ ∃ (hx : ‖x.1‖ = 1) (hy : ‖y.1‖ = 1),
          f ⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩ = f ⟨y.1, mem_sphere_zero_iff_norm.2 hy⟩ := by
  have hba (a : S1) (x : closedBall (0 : E2) 1) :
      coneCover f (Sum.inl a) = coneCover f (Sum.inr x) ↔
        ∃ hx : ‖x.1‖ = 1, a = f ⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩ := by
    constructor
    · intro h
      have hval : (a.1, (0 : E2)) = TauCeti.sphereMappingConeDiskMap f x.1 := congrArg Subtype.val h
      have hx1 : ‖x.1‖ = 1 := by
        simpa [TauCeti.norm_sphereMappingConeDiskMap_fst, norm_eq_of_mem_sphere] using
          (congrArg (fun r ↦ ‖r.1‖) hval).symm
      refine ⟨hx1, Subtype.ext ?_⟩
      have h1 : a.1 = (TauCeti.sphereMappingConeDiskMap f x.1).1 := congrArg Prod.fst hval
      rwa [TauCeti.sphereMappingConeDiskMap_coe_sphere f
        ⟨x.1, mem_sphere_zero_iff_norm.2 hx1⟩] at h1
    · rintro ⟨hx1, rfl⟩
      exact Subtype.ext (TauCeti.sphereMappingConeDiskMap_coe_sphere f
        ⟨x.1, mem_sphere_zero_iff_norm.2 hx1⟩).symm
  cases p with
  | inl a =>
    cases q with
    | inl b =>
      simp only [coneCover, ContinuousMap.coe_mk, Sum.elim_inl, Prod.mk.injEq, and_true,
        Subtype.ext_iff]
    | inr x => exact hba a x
  | inr x =>
    cases q with
    | inl b =>
      simpa only [eq_comm] using hba b x
    | inr y =>
      constructor
      · intro h; exact diskMap_eq_cases (congrArg Subtype.val h)
      · rintro (rfl | ⟨hx1, hy1, hf⟩)
        · rfl
        · apply Subtype.ext
          change TauCeti.sphereMappingConeDiskMap f x.1 = TauCeti.sphereMappingConeDiskMap f y.1
          rw [TauCeti.sphereMappingConeDiskMap_coe_sphere f ⟨x.1, mem_sphere_zero_iff_norm.2 hx1⟩,
            TauCeti.sphereMappingConeDiskMap_coe_sphere f ⟨y.1, mem_sphere_zero_iff_norm.2 hy1⟩, hf]

private def rotBallHomeo (L : E2 ≃ₗᵢ[ℝ] E2) : closedBall (0 : E2) 1 ≃ₜ closedBall (0 : E2) 1 where
  toFun x := ⟨L x.1, mem_closedBall_zero_iff.2
    (by rw [L.norm_map]; exact mem_closedBall_zero_iff.1 x.2)⟩
  invFun x := ⟨L.symm x.1, mem_closedBall_zero_iff.2
    (by rw [L.symm.norm_map]; exact mem_closedBall_zero_iff.1 x.2)⟩
  left_inv x := Subtype.ext (L.symm_apply_apply _)
  right_inv x := Subtype.ext (L.apply_symm_apply _)
  continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _

private lemma coneCover_factors_of_conj {f g : C(S1, S1)} (L : E2 ≃ₗᵢ[ℝ] E2)
    (eS : S1 ≃ₜ S1) (heS : ∀ u : S1, (eS u : E2) = L u.1)
    (hconj : ∀ u : S1, g (eS u) = eS (f u)) :
    let φ : S1 ⊕ closedBall (0 : E2) 1 ≃ₜ S1 ⊕ closedBall (0 : E2) 1 :=
      Homeomorph.sumCongr eS (rotBallHomeo L)
    Function.FactorsThrough ((coneCover g).comp ⟨φ, φ.continuous⟩) (coneCover f) := by
  intro φ p q hpq
  rw [coneCover_eq_iff] at hpq
  change coneCover g (φ p) = coneCover g (φ q)
  rw [coneCover_eq_iff]
  have hnorm (x : closedBall (0 : E2) 1) (hx : ‖x.1‖ = 1) :
      ‖((rotBallHomeo L).toEquiv x).1‖ = 1 := by
    change ‖L x.1‖ = 1; rw [L.norm_map, hx]
  have hpt (x : closedBall (0 : E2) 1) (hx : ‖x.1‖ = 1) :
      (⟨((rotBallHomeo L).toEquiv x).1, mem_sphere_zero_iff_norm.2 (hnorm x hx)⟩ : S1) =
        eS ⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩ :=
    Subtype.ext (heS ⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩).symm
  cases p with
  | inl a =>
    cases q with
    | inl b => exact congrArg eS hpq
    | inr x =>
      rcases hpq with ⟨hx1, rfl⟩
      refine ⟨hnorm x hx1, ?_⟩
      change eS (f _) = g ⟨_, _⟩; rw [hpt x hx1, hconj]
  | inr x =>
    cases q with
    | inl b =>
      rcases hpq with ⟨hx1, rfl⟩
      refine ⟨hnorm x hx1, ?_⟩
      change g ⟨_, _⟩ = eS (f _); rw [hpt x hx1, hconj]
    | inr y =>
      rcases hpq with rfl | ⟨hx1, hy1, hf⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨hnorm x hx1, hnorm y hy1, ?_⟩
        rw [hpt x hx1, hpt y hy1, hconj, hconj, hf]

private def poleCoverEquiv : S1 ⊕ closedBall (0 : E2) 1 ≃ₜ S1 ⊕ closedBall (0 : E2) 1 :=
  Homeomorph.sumCongr rotToPoleSphereHomeo (rotBallHomeo rotToPole)

private lemma poleModelToFun_factors (d : ℕ) :
    Function.FactorsThrough
      ((coneCover (poleDegreeMap d)).comp ⟨poleCoverEquiv, poleCoverEquiv.continuous⟩)
      (coneCover (sphereDegreeMap 0 d)) :=
  coneCover_factors_of_conj rotToPole rotToPoleSphereHomeo (fun _ ↦ rfl)
    (fun u ↦ by simp [poleDegreeMap])

private lemma poleModelInvFun_factors (d : ℕ) :
    Function.FactorsThrough
      ((coneCover (sphereDegreeMap 0 d)).comp
        ⟨poleCoverEquiv.symm, poleCoverEquiv.symm.continuous⟩)
      (coneCover (poleDegreeMap d)) :=
  coneCover_factors_of_conj rotToPole.symm rotToPoleSphereHomeo.symm (fun _ ↦ rfl)
    (fun u ↦ by simp [poleDegreeMap])

private def poleModelToFun (d : ℕ) :
    C(TauCeti.sphereMappingCone (sphereDegreeMap 0 d), moorePoleModel d) :=
  (isQuotientMap_coneCover (sphereDegreeMap 0 d)).lift _ (poleModelToFun_factors d)

private def poleModelInvFun (d : ℕ) :
    C(moorePoleModel d, TauCeti.sphereMappingCone (sphereDegreeMap 0 d)) :=
  (isQuotientMap_coneCover (poleDegreeMap d)).lift _ (poleModelInvFun_factors d)

private lemma poleModelToFun_cover (d : ℕ) (p : S1 ⊕ closedBall (0 : E2) 1) :
    poleModelToFun d (coneCover (sphereDegreeMap 0 d) p) =
      coneCover (poleDegreeMap d) (poleCoverEquiv p) :=
  DFunLike.congr_fun ((isQuotientMap_coneCover (sphereDegreeMap 0 d)).lift_comp _
    (poleModelToFun_factors d)) p

private lemma poleModelInvFun_cover (d : ℕ) (p : S1 ⊕ closedBall (0 : E2) 1) :
    poleModelInvFun d (coneCover (poleDegreeMap d) p) =
      coneCover (sphereDegreeMap 0 d) (poleCoverEquiv.symm p) :=
  DFunLike.congr_fun ((isQuotientMap_coneCover (poleDegreeMap d)).lift_comp _
    (poleModelInvFun_factors d)) p

/-- Pointed homeomorphism `mooreSpace 2 d ≃ₜ moorePoleModel d` induced by the linear isometry
moving `sphereNorthPole 1` to the CW pole (`\label{def:sct-msh-model}`). -/
def mooreSpace2HomeoPoleModel (d : ℕ) : mooreSpace 2 d ≃ₜ moorePoleModel d :=
  (mooreSpaceHomeoSphereMappingCone 2 d).trans {
    toFun := poleModelToFun d
    invFun := poleModelInvFun d
    left_inv x := by
      obtain ⟨p, rfl⟩ := (isQuotientMap_coneCover (sphereDegreeMap 0 d)).surjective x
      rw [poleModelToFun_cover, poleModelInvFun_cover, poleCoverEquiv.symm_apply_apply]
    right_inv y := by
      obtain ⟨p, rfl⟩ := (isQuotientMap_coneCover (poleDegreeMap d)).surjective y
      rw [poleModelInvFun_cover, poleModelToFun_cover, poleCoverEquiv.apply_symm_apply]
    continuous_toFun := (poleModelToFun d).continuous
    continuous_invFun := (poleModelInvFun d).continuous }

@[simp]
theorem mooreSpace2HomeoPoleModel_basepoint (d : ℕ) :
    mooreSpace2HomeoPoleModel d (mooreBasepoint 2 d) = moorePoleBase d := by
  have hbp : mooreSpaceHomeoSphereMappingCone 2 d (mooreBasepoint 2 d) =
      coneCover (sphereDegreeMap 0 d) (Sum.inl (TauCeti.sphereNorthPole 1)) :=
    Subtype.ext (mooreSpaceHomeoSphereMappingCone_basepoint 2 d)
  change poleModelToFun d (mooreSpaceHomeoSphereMappingCone 2 d (mooreBasepoint 2 d)) = _
  rw [hbp, poleModelToFun_cover]
  exact Subtype.ext (Prod.ext rotToPole_northPole rfl)

private lemma reducedSingularHomology_map_poleDegreeMap (d : ℕ) :
    (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).map
        (TopCat.ofHom (poleDegreeMap d)) = (d : ℤ) • 𝟙 _ := by
  let e : TopCat.of S1 ≅ TopCat.of S1 := TopCat.isoOfHomeo rotToPoleSphereHomeo
  have hfac : TopCat.ofHom (poleDegreeMap d) =
      e.inv ≫ TopCat.ofHom (sphereDegreeMap 0 d) ≫ e.hom := by ext x; rfl
  rw [hfac, Functor.map_comp, Functor.map_comp,
    reducedSingularHomology_map_sphereDegreeMap (ModuleCat.of ℤ ℤ) 0 d,
    Preadditive.zsmul_comp, Category.id_comp, Preadditive.comp_zsmul, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id]

private lemma reducedSingularHomologyTopCatSphereIso_inv_comp_poleDegreeMap (d : ℕ) :
    (TauCeti.reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) 1).inv ≫
        (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).map
          (TopCat.ofHom ((poleDegreeMap d).comp ⟨ULift.down, continuous_uliftDown⟩)) =
      (d : ℤ) • (TauCeti.reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ)
        (EuclideanSpace.basisFun (Fin 2) ℝ)).inv := by
  let u : TopCat.sphere.{0} 1 ⟶ TopCat.of S1 := TopCat.ofHom ⟨ULift.down, continuous_uliftDown⟩
  have hbase := reducedSingularHomologyTopCatSphereIso_inv_comp_sphereDegreeMap ℤ 0 1
  rw [sphereDegreeMap_one] at hbase
  have hbase' : (TauCeti.reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) 1).inv ≫
      (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).map u =
      (TauCeti.reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ)
        (EuclideanSpace.basisFun (Fin 2) ℝ)).inv := by simpa [u] using hbase
  change (TauCeti.reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) 1).inv ≫
      (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).map
        (u ≫ TopCat.ofHom (poleDegreeMap d)) = _
  rw [Functor.map_comp, ← Category.assoc, hbase',
    reducedSingularHomology_map_poleDegreeMap d, Preadditive.comp_zsmul, Category.comp_id]

private lemma isEmpty_cell_MSet (d : ℕ) {n : ℕ} (hn : 3 ≤ n) :
    let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
    IsEmpty (cell (MSet d) n) := by
  let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  have _ := TauCeti.finite_sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  have := RelCWComplex.FiniteType.finite_cell (C := MSet d) (D := ∅) n
  have hcard := TauCeti.nat_card_cell_sphereMappingConeCWComplex card_fin2 (poleDegreeMap d) n
  have h0 : Nat.card (cell (MSet d) n) = 0 := by
    simpa [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega] using hcard
  exact (Nat.card_eq_zero.1 h0).resolve_right (not_infinite_iff_finite.2 inferInstance)

private def sphere1Cell :
    let _ := TauCeti.sphereCWComplex card_fin2
    cell (sphere (0 : E2) 1) 1 := by
  intro _
  have _ := TauCeti.finite_sphereCWComplex card_fin2
  have := RelCWComplex.FiniteType.finite_cell (C := sphere (0 : E2) 1) (D := ∅) 1
  have hcard : Nat.card (cell (sphere (0 : E2) 1) 1) = 1 := by
    simpa using TauCeti.nat_card_cell_sphereCWComplex card_fin2 1
  exact Classical.choice (Nat.card_pos_iff.1 (by omega)).1

private def mZeroCell (d : ℕ) :
    let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
    cell (MSet d) 0 := by
  intro _
  have _ := TauCeti.finite_sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  have := RelCWComplex.FiniteType.finite_cell (C := MSet d) (D := ∅) 0
  have hcard : Nat.card (cell (MSet d) 0) = 1 := by
    simpa using TauCeti.nat_card_cell_sphereMappingConeCWComplex card_fin2 (poleDegreeMap d) 0
  exact Classical.choice (Nat.card_pos_iff.1 (by omega)).1

private lemma subsingleton_cell_MSet_zero (d : ℕ) :
    let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
    Subsingleton (cell (MSet d) 0) := by
  intro _
  have _ := TauCeti.finite_sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  have := RelCWComplex.FiniteType.finite_cell (C := MSet d) (D := ∅) 0
  have hcard : Nat.card (cell (MSet d) 0) = 1 := by
    simpa using TauCeti.nat_card_cell_sphereMappingConeCWComplex card_fin2 (poleDegreeMap d) 0
  exact (Nat.card_eq_one_iff_unique.1 hcard).1

private lemma cellularChain_d_3_2_eq_zero (d : ℕ) :
    let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
    (TauCeti.cellularChainComplex (MSet d) (ModuleCat.of ℤ ℤ)).d 3 2 = 0 := by
  intro _
  rw [TauCeti.cellularChainComplex_d,
    (TauCeti.cellularDifferential_eq_zero_iff _ ℤ 2).2 fun _ c' ↦
      (isEmpty_cell_MSet d (by omega)).elim c']
  simp

private lemma cellularChain_d_1_0_eq_zero {d : ℕ} (hd : d ≠ 0) :
    let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
    (TauCeti.cellularChainComplex (MSet d) (ModuleCat.of ℤ ℤ)).d 1 0 = 0 := by
  intro _
  let _ := subsingleton_cell_MSet_zero d
  let K := TauCeti.cellularChainComplex (MSet d) (ModuleCat.of ℤ ℤ)
  let e0 : K.X 0 ≃ₗ[ℤ] ℤ := TauCeti.cellularChainCoord (MSet d) ℤ (mZeroCell d)
  let e1 : K.X 1 ≃ₗ[ℤ] ℤ := TauCeti.sphereMappingConeSphereCoord card_fin2 ℤ
    (EuclideanSpace.basisFun (Fin 2) ℝ) sphere1Cell (poleDegreeMap d)
  let e2 : K.X 2 ≃ₗ[ℤ] ℤ := TauCeti.sphereMappingConeTopCoord card_fin2 ℤ (poleDegreeMap d)
  have hd21 : ∀ x : K.X 2, e1 (K.d 2 1 x) = e2 x * (d : ℤ) :=
    TauCeti.sphereMappingConeSphereCoord_d card_fin2 ℤ (EuclideanSpace.basisFun (Fin 2) ℝ)
      sphere1Cell (poleDegreeMap d) (d : ℤ)
      (reducedSingularHomologyTopCatSphereIso_inv_comp_poleDegreeMap d)
  have h1 : K.d 2 1 (e2.symm 1) = (d : ℤ) • e1.symm 1 := by
    apply e1.injective
    rw [hd21, LinearEquiv.apply_symm_apply, map_zsmul, LinearEquiv.apply_symm_apply, one_mul,
      smul_eq_mul, mul_one]
  have hcomp : K.d 1 0 (K.d 2 1 (e2.symm 1)) = 0 := by
    rw [← ModuleCat.comp_apply, K.d_comp_d]; rfl
  rw [h1, map_zsmul] at hcomp
  have h0_zero : K.d 1 0 (e1.symm 1) = 0 := by
    apply e0.injective
    have he := congrArg e0 hcomp
    rw [map_zsmul, map_zero, smul_eq_mul] at he
    rw [map_zero]
    exact (mul_eq_zero.1 he).resolve_left (Int.natCast_ne_zero.2 hd)
  ext x
  have hx : x = e1 x • e1.symm 1 := by
    apply e1.injective; rw [map_zsmul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  change K.d 1 0 x = 0
  rw [hx, map_zsmul, h0_zero, zsmul_zero]

private lemma isZero_singularHomology_M_of_ge_two {d : ℕ} (hd : d ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (moorePoleModel d))) := by
  let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  have _ := TauCeti.finite_sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  let K := TauCeti.cellularChainComplex (MSet d) (ModuleCat.of ℤ ℤ)
  have hIso := TauCeti.cellularSingularHomologyIsoOfCWComplex (MSet d) (ModuleCat.of ℤ ℤ) n
  rcases eq_or_lt_of_le hn with rfl | hgt
  · let e1 := TauCeti.sphereMappingConeSphereCoord card_fin2 ℤ
      (EuclideanSpace.basisFun (Fin 2) ℝ) sphere1Cell (poleDegreeMap d)
    let e2 := TauCeti.sphereMappingConeTopCoord card_fin2 ℤ (poleDegreeMap d)
    have hd21 : ∀ x : K.X 2, e1 (K.d 2 1 x) = e2 x * (d : ℤ) :=
      TauCeti.sphereMappingConeSphereCoord_d card_fin2 ℤ (EuclideanSpace.basisFun (Fin 2) ℝ)
        sphere1Cell (poleDegreeMap d) (d : ℤ)
        (reducedSingularHomologyTopCatSphereIso_inv_comp_poleDegreeMap d)
    have hinj : Function.Injective (K.d 2 1) := by
      intro x y hxy; apply e2.injective
      have h := congrArg e1 hxy; rw [hd21, hd21] at h
      exact mul_right_cancel₀ (Int.natCast_ne_zero.2 hd) h
    let eH := ((K.homologyIsoSc' 3 2 1 (by simp) (by simp) ≪≫
        ((K.sc' 3 2 1).asIsoHomologyπ (cellularChain_d_3_2_eq_zero d)).symm ≪≫
        (K.sc' 3 2 1).moduleCatCyclesIso)).toLinearEquiv
    have _ : Subsingleton (K.sc' 3 2 1).moduleCatLeftHomologyData.K :=
      ⟨fun a b ↦ Subtype.ext (hinj (a.2.trans b.2.symm))⟩
    have _ : Subsingleton (K.homology 2) := eH.injective.subsingleton
    exact IsZero.of_iso ((IsZero.iff_id_eq_zero _).2
      (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _))) hIso.symm
  · have : IsEmpty (cell (MSet d) n) := isEmpty_cell_MSet d hgt
    exact (TauCeti.isZero_singularHomology_complexBasePair_of_isEmpty_cell _ _ n).of_iso
      (hIso.symm ≪≫ TauCeti.cellularSingularHomologyIso _ _ n)

private def singularHomologyOneMLinearEquiv {d : ℕ} (hd : d ≠ 0) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (moorePoleModel d)) ≃ₗ[ℤ] ℤ ⧸ (ℤ ∙ (d : ℤ)) := by
  let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  have _ := TauCeti.finite_sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  let K := TauCeti.cellularChainComplex (MSet d) (ModuleCat.of ℤ ℤ)
  let e1 := TauCeti.sphereMappingConeSphereCoord card_fin2 ℤ
    (EuclideanSpace.basisFun (Fin 2) ℝ) sphere1Cell (poleDegreeMap d)
  let e2 := TauCeti.sphereMappingConeTopCoord card_fin2 ℤ (poleDegreeMap d)
  have hd21 : ∀ x : K.X 2, e1 (K.d 2 1 x) = e2 x * (d : ℤ) :=
    TauCeti.sphereMappingConeSphereCoord_d card_fin2 ℤ (EuclideanSpace.basisFun (Fin 2) ℝ)
      sphere1Cell (poleDegreeMap d) (d : ℤ)
      (reducedSingularHomologyTopCatSphereIso_inv_comp_poleDegreeMap d)
  have hrange : (LinearMap.range (K.d 2 1).hom).map (e1 : K.X 1 →ₗ[ℤ] ℤ) = ℤ ∙ (d : ℤ) := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_span_singleton, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨e2 x, (hd21 x).symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨_, ⟨e2.symm a, rfl⟩, (hd21 _).trans (by simp)⟩
  exact (TauCeti.cellularSingularHomologyIsoOfCWComplex (MSet d) (ModuleCat.of ℤ ℤ)
      1).symm.toLinearEquiv
    ≪≫ₗ ((K.homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫
      (K.sc' 2 1 0).asIsoHomologyι (cellularChain_d_1_0_eq_zero hd) ≪≫
      (K.sc' 2 1 0).moduleCatOpcyclesIso)).toLinearEquiv
    ≪≫ₗ Submodule.Quotient.equiv _ _ e1 hrange

private lemma singularHomology_M_nsmul_eq_zero {d : ℕ} (hd : d ≠ 0) (p : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (p + 1)).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of (moorePoleModel d))) : d • x = 0 := by
  cases p with
  | zero =>
    let e := singularHomologyOneMLinearEquiv hd
    apply e.injective
    rw [map_nsmul, map_zero]
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (ℤ ∙ (d : ℤ)) (e x)
    rw [← ha, ← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    exact ⟨a, by simp [mul_comm]⟩
  | succ p =>
    have h0 := isZero_singularHomology_M_of_ge_two hd (n := p + 2) (by omega)
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) (p + 2)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (moorePoleModel d))) :=
      ⟨fun a b ↦ by
        have := ConcreteCategory.congr_hom (IsZero.eq_of_src h0 (𝟙 _) 0) (a - b)
        simpa [sub_eq_zero] using this⟩
    exact Subsingleton.elim _ _

private lemma singularHomologyOneM_cyclic {d : ℕ} (hd : d ≠ 0) :
    ∃ g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of (moorePoleModel d)), ∀ x, ∃ a : ℤ, x = a • g := by
  let e := singularHomologyOneMLinearEquiv hd
  refine ⟨e.symm (Submodule.Quotient.mk 1), fun x ↦ ?_⟩
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (ℤ ∙ (d : ℤ)) (e x)
  refine ⟨a, ?_⟩
  apply e.injective
  rw [map_zsmul, LinearEquiv.apply_symm_apply, ← ha, ← Submodule.mkQ_apply,
    ← Submodule.mkQ_apply, ← map_zsmul, smul_eq_mul, mul_one]

/-! ### 2. Product CW Structure, Wedge Subcomplexes, and `1`-Connected Smash Square -/

private lemma openCell_zero_MSet_eq (d : ℕ)
    (i : let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d); cell (MSet d) 0) :
    let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
    openCell (C := MSet d) 0 i = {(moorePoleBase d).1} ∧
      closedCell (C := MSet d) 0 i = {(moorePoleBase d).1} := by
  let _ := TauCeti.sphereCWComplex card_fin2
  let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  obtain ⟨j, rfl⟩ := TauCeti.exists_sphereMappingConeSphereCell_eq card_fin2 (poleDegreeMap d)
    (m := 0) (by decide) i
  have hsk := TauCeti.skeletonLT_sphereCWComplex card_fin2 (k := 1) (by simp) (by simp)
  have hj_sub : closedCell (C := sphere (0 : E2) 1) 0 j ⊆ {TauCeti.spherePole card_fin2} := by
    rw [← hsk]
    intro x hx; rw [coe_skeletonLT]
    exact Or.inr (mem_iUnion₂.2 ⟨0, by norm_cast, mem_iUnion.2 ⟨j, hx⟩⟩)
  have hne : (openCell (C := sphere (0 : E2) 1) 0 j).Nonempty :=
    ⟨map 0 j 0, mem_image_of_mem _ (by simp)⟩
  have hopen_s : openCell (C := sphere (0 : E2) 1) 0 j = {TauCeti.spherePole card_fin2} :=
    (subset_singleton_iff_eq.1 ((openCell_subset_closedCell 0 j).trans hj_sub)).resolve_left
      hne.ne_empty
  have hclosed_s : closedCell (C := sphere (0 : E2) 1) 0 j = {TauCeti.spherePole card_fin2} :=
    subset_antisymm hj_sub (hopen_s ▸ openCell_subset_closedCell 0 j)
  have himg (s : Set (Fin 0 → ℝ)) :
      map (C := MSet d) 0 (TauCeti.sphereMappingConeSphereCell card_fin2 (poleDegreeMap d) j) '' s =
        (fun a ↦ (a, (0 : E2))) '' (map (C := sphere (0 : E2) 1) 0 j '' s) := by
    ext p; simp [TauCeti.map_sphereMappingConeSphereCell_apply]
  constructor
  · change map 0 _ '' ball 0 1 = _
    rw [himg, show map 0 j '' ball 0 1 = openCell 0 j from rfl, hopen_s, image_singleton]; rfl
  · change map 0 _ '' closedBall 0 1 = _
    rw [himg, show map 0 j '' closedBall 0 1 = closedCell 0 j from rfl, hclosed_s, image_singleton]
    rfl

private lemma mem_openCell_eq_mBase_iff (d : ℕ) {n : ℕ}
    (i : let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d); cell (MSet d) n)
    {p : E2 × E2} (hp : p ∈ let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d);
      openCell (C := MSet d) n i) :
    p = (moorePoleBase d).1 ↔ n = 0 := by
  let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  constructor
  · rintro rfl
    by_contra hn
    have h0 := (openCell_zero_MSet_eq d (mZeroCell d)).1
    have hdisj : Disjoint (openCell (C := MSet d) n i) (openCell (C := MSet d) 0 (mZeroCell d)) :=
      CWComplex.disjoint_openCell_of_ne (by simp [hn])
    exact hdisj.ne_of_mem hp (h0 ▸ mem_singleton _) rfl
  · rintro rfl
    exact mem_singleton_iff.1 ((openCell_zero_MSet_eq d i).1 ▸ hp)

private def subLeft (d : ℕ) :
    let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
    have _ := TauCeti.finite_sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
    let _ := TauCeti.cwComplexProd (C := MSet d) (D := MSet d)
    Subcomplex (MSet d ×ˢ MSet d) := by
  let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  have _ := TauCeti.finite_sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  let _ := TauCeti.cwComplexProd (C := MSet d) (D := MSet d)
  refine CWComplex.Subcomplex.mk' (MSet d ×ˢ MSet d) (MSet d ×ˢ {(moorePoleBase d).1})
    (fun n ↦ {c | (TauCeti.cellProdEquiv n c).1.1.2 = 0}) ?_ ?_
  · rintro n ⟨c, hc⟩
    change closedCell (C := MSet d ×ˢ MSet d) n c ⊆ MSet d ×ˢ {(moorePoleBase d).1}
    rw [← (TauCeti.cellProdEquiv n).symm_apply_apply c, TauCeti.closedCell_cellProdEquiv_symm]
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨closedCell_subset_complex _ _ hx, ?_⟩
    rcases hce : TauCeti.cellProdEquiv n c with ⟨⟨⟨p, q⟩, hpq⟩, i, j⟩
    have hq : q = 0 := by
      have hc' : (TauCeti.cellProdEquiv n c).1.1.2 = 0 := hc
      rwa [hce] at hc'
    subst hq; rw [hce] at hy
    exact mem_singleton_iff.1 ((openCell_zero_MSet_eq d j).2 ▸ hy)
  · ext ⟨x, y⟩
    simp only [mem_iUnion, mem_prod, mem_singleton_iff]
    constructor
    · rintro ⟨n, ⟨c, hc⟩, hxy⟩
      change (x, y) ∈ openCell (C := MSet d ×ˢ MSet d) n c at hxy
      rw [← (TauCeti.cellProdEquiv n).symm_apply_apply c,
        TauCeti.openCell_cellProdEquiv_symm] at hxy
      exact ⟨openCell_subset_complex _ _ hxy.1, (mem_openCell_eq_mBase_iff d _ hxy.2).2 hc⟩
    · rintro ⟨hx, rfl⟩
      rw [← CWComplex.iUnion_openCell_eq_complex (C := MSet d)] at hx
      obtain ⟨p, i, hi⟩ := mem_iUnion₂.1 hx
      let c := (TauCeti.cellProdEquiv (p + 0)).symm
        ⟨⟨(p, 0), Finset.mem_antidiagonal.2 rfl⟩, i, mZeroCell d⟩
      refine ⟨p + 0, ⟨c, by simp [c]⟩, ?_⟩
      change (x, (moorePoleBase d).1) ∈ openCell (C := MSet d ×ˢ MSet d) (p + 0) c
      rw [TauCeti.openCell_cellProdEquiv_symm]
      exact ⟨hi, (openCell_zero_MSet_eq d (mZeroCell d)).1 ▸ mem_singleton _⟩

private lemma coe_subLeft (d : ℕ) :
    let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
    have _ := TauCeti.finite_sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
    let _ := TauCeti.cwComplexProd (C := MSet d) (D := MSet d)
    ((subLeft d : Subcomplex (MSet d ×ˢ MSet d)) : Set ((E2 × E2) × (E2 × E2))) =
      MSet d ×ˢ {(moorePoleBase d).1} := rfl

private def subRight (d : ℕ) :
    let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
    have _ := TauCeti.finite_sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
    let _ := TauCeti.cwComplexProd (C := MSet d) (D := MSet d)
    Subcomplex (MSet d ×ˢ MSet d) := by
  let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  have _ := TauCeti.finite_sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  let _ := TauCeti.cwComplexProd (C := MSet d) (D := MSet d)
  refine CWComplex.Subcomplex.mk' (MSet d ×ˢ MSet d) ({(moorePoleBase d).1} ×ˢ MSet d)
    (fun n ↦ {c | (TauCeti.cellProdEquiv n c).1.1.1 = 0}) ?_ ?_
  · rintro n ⟨c, hc⟩
    change closedCell (C := MSet d ×ˢ MSet d) n c ⊆ {(moorePoleBase d).1} ×ˢ MSet d
    rw [← (TauCeti.cellProdEquiv n).symm_apply_apply c, TauCeti.closedCell_cellProdEquiv_symm]
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨?_, closedCell_subset_complex _ _ hy⟩
    rcases hce : TauCeti.cellProdEquiv n c with ⟨⟨⟨p, q⟩, hpq⟩, i, j⟩
    have hp : p = 0 := by
      have hc' : (TauCeti.cellProdEquiv n c).1.1.1 = 0 := hc
      rwa [hce] at hc'
    subst hp; rw [hce] at hx
    exact mem_singleton_iff.1 ((openCell_zero_MSet_eq d i).2 ▸ hx)
  · ext ⟨x, y⟩
    simp only [mem_iUnion, mem_prod, mem_singleton_iff]
    constructor
    · rintro ⟨n, ⟨c, hc⟩, hxy⟩
      change (x, y) ∈ openCell (C := MSet d ×ˢ MSet d) n c at hxy
      rw [← (TauCeti.cellProdEquiv n).symm_apply_apply c,
        TauCeti.openCell_cellProdEquiv_symm] at hxy
      exact ⟨(mem_openCell_eq_mBase_iff d _ hxy.1).2 hc, openCell_subset_complex _ _ hxy.2⟩
    · rintro ⟨rfl, hy⟩
      rw [← CWComplex.iUnion_openCell_eq_complex (C := MSet d)] at hy
      obtain ⟨q, j, hj⟩ := mem_iUnion₂.1 hy
      let c := (TauCeti.cellProdEquiv (0 + q)).symm
        ⟨⟨(0, q), Finset.mem_antidiagonal.2 rfl⟩, mZeroCell d, j⟩
      refine ⟨0 + q, ⟨c, by simp [c]⟩, ?_⟩
      change ((moorePoleBase d).1, y) ∈ openCell (C := MSet d ×ˢ MSet d) (0 + q) c
      rw [TauCeti.openCell_cellProdEquiv_symm]
      exact ⟨(openCell_zero_MSet_eq d (mZeroCell d)).1 ▸ mem_singleton _, hj⟩

private lemma coe_subRight (d : ℕ) :
    let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
    have _ := TauCeti.finite_sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
    let _ := TauCeti.cwComplexProd (C := MSet d) (D := MSet d)
    ((subRight d : Subcomplex (MSet d ×ˢ MSet d)) : Set ((E2 × E2) × (E2 × E2))) =
      {(moorePoleBase d).1} ×ˢ MSet d := rfl

/-- The wedge subset `({p₀} × M) ∪ (M × {p₀})` inside `moorePoleModel d × moorePoleModel d`
(`\label{def:sct-msh-model}`). -/
abbrev mooreWedgeSet (d : ℕ) : Set (moorePoleModel d × moorePoleModel d) :=
  {p | p.1 = moorePoleBase d ∨ p.2 = moorePoleBase d}

/-- The left summand `M × {p₀}` inside the wedge `mooreWedgeSet d` (`\label{def:sct-msh-model}`). -/
abbrev mooreWedgeLeft (d : ℕ) : Set (mooreWedgeSet d) :=
  {p | p.1.2 = moorePoleBase d}

/-- `mooreWedgeSet d` is a closed subset of `moorePoleModel d × moorePoleModel d`
(`\label{def:sct-msh-model}`). -/
theorem isClosed_mooreWedgeSet (d : ℕ) : IsClosed (mooreWedgeSet d) :=
  (isClosed_singleton.preimage continuous_fst).union (isClosed_singleton.preimage continuous_snd)

/-- The wedge `mooreWedgeSet d` has the homotopy extension property in `M × M`
(`\label{thm:sct-msh-cw-smash}`). -/
theorem hasHomotopyExtensionProperty_mooreWedgeSet (d : ℕ) :
    TauCeti.HasHomotopyExtensionProperty (mooreWedgeSet d) := by
  let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  have _ := TauCeti.finite_sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  let _ := TauCeti.cwComplexProd (C := MSet d) (D := MSet d)
  let E := subLeft d ⊔ subRight d
  have hE := E.hasHomotopyExtensionProperty
  let e : (MSet d ×ˢ MSet d) ≃ₜ (moorePoleModel d × moorePoleModel d) :=
    Homeomorph.Set.prod (MSet d) (MSet d)
  have himg : e '' (Subtype.val ⁻¹' (E : Set ((E2 × E2) × (E2 × E2)))) = mooreWedgeSet d := by
    have hcoe : (E : Set ((E2 × E2) × (E2 × E2))) =
        (MSet d ×ˢ {(moorePoleBase d).1}) ∪ ({(moorePoleBase d).1} ×ˢ MSet d) := by
      rw [Subcomplex.coe_sup, coe_subLeft, coe_subRight]
    rw [hcoe]
    ext ⟨x, y⟩
    simp only [mem_image, mem_preimage, mem_union, mem_prod, mem_singleton_iff,
      mooreWedgeSet, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨u, v⟩, huv⟩, hmem, hEq⟩
      have hx : x.1 = u := congrArg (fun p : moorePoleModel d × moorePoleModel d ↦ p.1.1) hEq.symm
      have hy : y.1 = v := congrArg (fun p : moorePoleModel d × moorePoleModel d ↦ p.2.1) hEq.symm
      rcases hmem with ⟨_, hv⟩ | ⟨hu, _⟩
      · right; exact Subtype.ext (hy.trans hv)
      · left; exact Subtype.ext (hx.trans hu)
    · rintro (rfl | rfl)
      · exact ⟨⟨((moorePoleBase d).1, y.1), ⟨(moorePoleBase d).2, y.2⟩⟩, Or.inr ⟨rfl, y.2⟩, rfl⟩
      · exact ⟨⟨(x.1, (moorePoleBase d).1), ⟨x.2, (moorePoleBase d).2⟩⟩, Or.inl ⟨x.2, rfl⟩, rfl⟩
  rw [← himg]
  exact hE.image e

/-- The left wedge summand `mooreWedgeLeft d` has the homotopy extension property in
`mooreWedgeSet d` (`\label{thm:sct-msh-cw-smash}`). -/
theorem hasHomotopyExtensionProperty_mooreWedgeLeft (d : ℕ) :
    TauCeti.HasHomotopyExtensionProperty (mooreWedgeLeft d) := by
  let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  have _ := TauCeti.finite_sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  let _ := TauCeti.cwComplexProd (C := MSet d) (D := MSet d)
  let E := subLeft d ⊔ subRight d
  let F := (subLeft d).ofLE (le_sup_left : subLeft d ≤ E)
  have hF := F.hasHomotopyExtensionProperty
  have hcoe : (E : Set ((E2 × E2) × (E2 × E2))) =
      (MSet d ×ˢ {(moorePoleBase d).1}) ∪ ({(moorePoleBase d).1} ×ˢ MSet d) := by
    rw [Subcomplex.coe_sup, coe_subLeft, coe_subRight]
  let e : (E : Set ((E2 × E2) × (E2 × E2))) ≃ₜ mooreWedgeSet d :=
    { toFun p := ⟨(⟨p.1.1, (E.subset_complex p.2).1⟩, ⟨p.1.2, (E.subset_complex p.2).2⟩), by
        have hp2 : p.1 ∈ (MSet d ×ˢ {(moorePoleBase d).1}) ∪ ({(moorePoleBase d).1} ×ˢ MSet d) :=
          hcoe ▸ p.2
        rcases hp2 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inr (Subtype.ext (mem_singleton_iff.1 h2))
        · exact Or.inl (Subtype.ext (mem_singleton_iff.1 h1))⟩
      invFun p := ⟨(p.1.1.1, p.1.2.1), hcoe ▸ p.2.elim
        (fun h ↦ Or.inr ⟨by simp [h], p.1.2.2⟩) (fun h ↦ Or.inl ⟨p.1.1.2, by simp [h]⟩)⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have himg : e '' (Subtype.val ⁻¹' (F : Set ((E2 × E2) × (E2 × E2)))) = mooreWedgeLeft d := by
    have hFcoe : (F : Set ((E2 × E2) × (E2 × E2))) = MSet d ×ˢ {(moorePoleBase d).1} := by
      rw [Subcomplex.coe_ofLE, coe_subLeft]
    rw [hFcoe]
    ext ⟨⟨x, y⟩, hxy⟩
    simp only [mem_image, mem_preimage, mem_prod, mem_singleton_iff, mooreWedgeLeft, mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, hEq⟩
      have hy : y.1 = p.1.2 := congrArg (fun q : mooreWedgeSet d ↦ q.1.2.1) hEq.symm
      exact Subtype.ext (hy.trans hp.2)
    · intro hy
      exact ⟨⟨(x.1, y.1), hcoe ▸ Or.inl ⟨x.2, by simp [hy]⟩⟩, ⟨x.2, by simp [hy]⟩, rfl⟩
  rw [← himg]
  exact hF.image e

/-- The smash square `P^2(d) ∧ P^2(d)` on the pole-conjugated CW model
(`\label{def:sct-msh-model}`). -/
abbrev mooreSmash (d : ℕ) : Type :=
  TauCeti.SmashProduct (moorePoleModel d) (moorePoleBase d) (moorePoleModel d) (moorePoleBase d)

/-- Basepoint of `mooreSmash d` (`\label{def:sct-msh-model}`). -/
abbrev mooreSmashBase (d : ℕ) : mooreSmash d :=
  TauCeti.SmashProduct.basepoint (moorePoleBase d) (moorePoleBase d)

private lemma isOpenEmbedding_smashMk_compl (d : ℕ) :
    IsOpenEmbedding (fun p : ((mooreWedgeSet d)ᶜ : Set (moorePoleModel d × moorePoleModel d)) ↦
      TauCeti.SmashProduct.mk (moorePoleBase d) (moorePoleBase d) p.1) := by
  let q := TauCeti.SmashProduct.mk (moorePoleBase d) (moorePoleBase d)
  let Wc : Set (moorePoleModel d × moorePoleModel d) := (mooreWedgeSet d)ᶜ
  have hcont : Continuous (fun p : Wc ↦ q p.1) :=
    q.continuous.comp continuous_subtype_val
  have hinj : Function.Injective (fun p : Wc ↦ q p.1) := by
    intro a b hab
    rcases TauCeti.SmashProduct.mk_eq_mk_iff.1 hab with hEq | ⟨ha, _⟩
    · exact Subtype.ext hEq
    · exact absurd ha a.2
  have hopen : IsOpenMap (fun p : Wc ↦ q p.1) := by
    intro U hU
    have hU' : IsOpen ((Subtype.val : Wc → moorePoleModel d × moorePoleModel d) '' U) :=
      (isClosed_mooreWedgeSet d).isOpen_compl.isOpenMap_subtype_val U hU
    have hqm := TauCeti.SmashProduct.isQuotientMap_mk (moorePoleBase d) (moorePoleBase d)
    rw [← hqm.isOpen_preimage]
    have hpre : q ⁻¹' ((fun p : Wc ↦ q p.1) '' U) = Subtype.val '' U := by
      ext r; simp only [mem_preimage, mem_image, Subtype.exists]
      constructor
      · rintro ⟨a, ha, haU, hqa⟩
        rcases TauCeti.SmashProduct.mk_eq_mk_iff.1 hqa with rfl | ⟨haW, _⟩
        · exact ⟨a, ha, haU, rfl⟩
        · exact absurd haW ha
      · rintro ⟨a, ha, haU, rfl⟩; exact ⟨a, ha, haU, rfl⟩
    rw [hpre]; exact hU'
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen

private def smashCellTy (d : ℕ) : ℕ → Type
  | 0 => PUnit
  | 1 => PEmpty
  | n + 2 =>
    let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
    have _ := TauCeti.finite_sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
    let _ := TauCeti.cwComplexProd (C := MSet d) (D := MSet d)
    {c : cell (MSet d ×ˢ MSet d) (n + 2) // c ∉ (subLeft d ⊔ subRight d).I (n + 2)}

/-- The smash square `mooreSmash d` is `1`-connected: `π_0` and `π_1` are trivial
(`\label{thm:sct-msh-cw-smash}`). -/
theorem simplyConnected_mooreSmash (d : ℕ) :
    ∀ k < 2, Subsingleton (HomotopyGroup (Fin k) (mooreSmash d) (mooreSmashBase d)) := by
  classical
  let _ := TauCeti.sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  have _ := TauCeti.finite_sphereMappingConeCWComplex card_fin2 (poleDegreeMap d)
  let _ := TauCeti.cwComplexProd (C := MSet d) (D := MSet d)
  let E := subLeft d ⊔ subRight d
  let eProd : (MSet d ×ˢ MSet d) ≃ₜ (moorePoleModel d × moorePoleModel d) :=
    Homeomorph.Set.prod (MSet d) (MSet d)
  let q := TauCeti.SmashProduct.mk (moorePoleBase d) (moorePoleBase d)
  let qSet : (MSet d ×ˢ MSet d) → mooreSmash d := fun p ↦ q (eProd p)
  have hmemE (p : MSet d ×ˢ MSet d) :
      p.1 ∈ (E : Set ((E2 × E2) × (E2 × E2))) ↔ eProd p ∈ mooreWedgeSet d := by
    have hcoe : (E : Set ((E2 × E2) × (E2 × E2))) =
        (MSet d ×ˢ {(moorePoleBase d).1}) ∪ ({(moorePoleBase d).1} ×ˢ MSet d) := by
      rw [Subcomplex.coe_sup, coe_subLeft, coe_subRight]
    rw [hcoe]
    simp only [mem_union, mem_prod, mem_singleton_iff, mooreWedgeSet, mem_ofPred_eq]
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · right; exact Subtype.ext h2
      · left; exact Subtype.ext h1
    · rintro (h1 | h2)
      · right; exact ⟨congrArg Subtype.val h1, p.2.2⟩
      · left; exact ⟨p.2.1, congrArg Subtype.val h2⟩
  have hqSet_eq_bp (p : MSet d ×ˢ MSet d) : qSet p = mooreSmashBase d ↔ p.1 ∈ (E : Set _) := by
    rw [hmemE]; exact TauCeti.SmashProduct.mk_eq_basepoint_iff
  let Wc : Set (moorePoleModel d × moorePoleModel d) := (mooreWedgeSet d)ᶜ
  have hoe := isOpenEmbedding_smashMk_compl d
  have hrange_hoe : range (fun p : Wc ↦ q p.1) = {mooreSmashBase d}ᶜ := by
    ext y; simp only [mem_range, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl⟩ h; exact p.2 (TauCeti.SmashProduct.mk_eq_basepoint_iff.1 h)
    · intro hy; obtain ⟨p, rfl⟩ := TauCeti.SmashProduct.mk_surjective _ _ y
      exact ⟨⟨p, fun hp ↦ hy (TauCeti.SmashProduct.mk_eq_basepoint_iff.2 hp)⟩, rfl⟩
  let smashPE : PartialEquiv ((E2 × E2) × (E2 × E2)) (mooreSmash d) :=
    { toFun p := if hp : p ∈ MSet d ×ˢ MSet d then qSet ⟨p, hp⟩ else mooreSmashBase d
      invFun y := if hy : y ∈ range (fun p : Wc ↦ q p.1) then
        (eProd.symm (hoe.toHomeomorph.symm ⟨y, hy⟩).1).1
        else ((moorePoleBase d).1, (moorePoleBase d).1)
      source := (MSet d ×ˢ MSet d) \ (E : Set _)
      target := range (fun p : Wc ↦ q p.1)
      map_source' := fun p hp ↦ by
        rw [dite_eq_left hp.1]
        exact ⟨⟨eProd ⟨p, hp.1⟩, fun hw ↦ hp.2 ((hmemE ⟨p, hp.1⟩).2 hw)⟩, rfl⟩
      map_target' := fun y hy ↦ by
        rw [dite_eq_left hy]
        refine ⟨(eProd.symm (hoe.toHomeomorph.symm ⟨y, hy⟩).1).2, fun hE ↦ ?_⟩
        exact (hoe.toHomeomorph.symm ⟨y, hy⟩).2 (by
          simpa [eProd] using (hmemE (eProd.symm (hoe.toHomeomorph.symm ⟨y, hy⟩).1)).1 hE)
      left_inv' := fun p hp ↦ by
        rw [dite_eq_left hp.1]
        let r : Wc := ⟨eProd ⟨p, hp.1⟩, fun hw ↦ hp.2 ((hmemE ⟨p, hp.1⟩).2 hw)⟩
        have hr : qSet ⟨p, hp.1⟩ ∈ range (fun u : Wc ↦ q u.1) := ⟨r, rfl⟩
        rw [dite_eq_left hr]
        have hsym : hoe.toHomeomorph.symm ⟨qSet ⟨p, hp.1⟩, hr⟩ = r :=
          hoe.toHomeomorph.symm_apply_apply r
        rw [hsym]; exact congrArg Subtype.val (eProd.symm_apply_apply ⟨p, hp.1⟩)
      right_inv' := fun y hy ↦ by
        rw [dite_eq_left hy]
        rw [dite_eq_left (eProd.symm (hoe.toHomeomorph.symm ⟨y, hy⟩).1).2]
        change q (eProd (eProd.symm (hoe.toHomeomorph.symm ⟨y, hy⟩).1)) = y
        rw [eProd.apply_symm_apply]
        exact congrArg Subtype.val (hoe.toHomeomorph.apply_symm_apply ⟨y, hy⟩) }
  have hsmashPE_cont_inv : ContinuousOn smashPE.invFun smashPE.target := by
    have hcont : Continuous (fun y : smashPE.target ↦
        (eProd.symm (hoe.toHomeomorph.symm y).1).1) :=
      continuous_subtype_val.comp (eProd.symm.continuous.comp
        (continuous_subtype_val.comp hoe.toHomeomorph.symm.continuous))
    rw [continuousOn_iff_continuous_domRestrict]
    refine hcont.congr fun y ↦ ?_
    change _ = if hy : y.1 ∈ smashPE.target then _ else _
    rw [dite_eq_left y.2]
  have hcell_fin : ∀ n, _root_.Finite (smashCellTy d n)
    | 0 => inferInstanceAs (_root_.Finite PUnit)
    | 1 => inferInstanceAs (_root_.Finite PEmpty)
    | n + 2 =>
      have := RelCWComplex.FiniteType.finite_cell (C := MSet d ×ˢ MSet d) (D := ∅) (n + 2)
      inferInstanceAs (_root_.Finite {c : cell (MSet d ×ˢ MSet d) (n + 2) // c ∉ E.I (n + 2)})
  have hcell_empty : ∀ᶠ n in Filter.atTop, IsEmpty (smashCellTy d n) := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := MSet d ×ˢ MSet d) (D := ∅))
    refine Filter.eventually_atTop.2 ⟨N + 2, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact ⟨fun c ↦ (hN (m + 2) (by omega)).elim c.1⟩
  let cellMap : ∀ n, smashCellTy d n → PartialEquiv (Fin n → ℝ) (mooreSmash d)
    | 0, _ =>
      { toFun := fun _ ↦ mooreSmashBase d, invFun := fun _ ↦ 0
        source := ball 0 1, target := {mooreSmashBase d}
        map_source' := fun _ _ ↦ rfl, map_target' := fun _ _ ↦ by simp
        left_inv' := fun _ _ ↦ Subsingleton.elim _ _
        right_inv' := fun _ hy ↦ (mem_singleton_iff.1 hy).symm }
    | 1, c => PEmpty.elim c
    | n + 2, c => (map (C := MSet d ×ˢ MSet d) (n + 2) c.1).trans smashPE
  have hsub_src : ∀ n (c : smashCellTy d (n + 2)),
      openCell (C := MSet d ×ˢ MSet d) (n + 2) c.1 ⊆ smashPE.source := fun n c p hp ↦
    ⟨openCell_subset_complex (n + 2) c.1 hp,
      fun hE ↦ (E.disjoint_openCell_subcomplex_of_notMem c.2).ne_of_mem hp hE rfl⟩
  have hge2_of_notMem : ∀ (m : ℕ) (j : cell (MSet d ×ˢ MSet d) m), j ∉ E.I m → 2 ≤ m := by
    intro m j hjE; by_contra hlt; apply hjE
    rcases hjeq : TauCeti.cellProdEquiv m j with ⟨⟨⟨p, r⟩, hpr⟩, a, b⟩
    rcases (show p = 0 ∨ r = 0 by rw [Finset.mem_antidiagonal] at hpr; omega) with hp0 | hr0
    · refine Subcomplex.le_iff_I_subset.1 (le_sup_right : subRight d ≤ E) m ?_
      change (TauCeti.cellProdEquiv m j).1.1.1 = 0; rw [hjeq]; exact hp0
    · refine Subcomplex.le_iff_I_subset.1 (le_sup_left : subLeft d ≤ E) m ?_
      change (TauCeti.cellProdEquiv m j).1.1.2 = 0; rw [hjeq]; exact hr0
  let cwY : CWComplex (univ : Set (mooreSmash d)) :=
    CWComplex.mkFinite (univ : Set (mooreSmash d)) (smashCellTy d) cellMap hcell_empty hcell_fin
      (fun
        | 0, _ => rfl
        | 1, c => PEmpty.elim c
        | n + 2, c => by
          change (map (n + 2) c.1).source ∩ map (n + 2) c.1 ⁻¹' smashPE.source = ball 0 1
          rw [source_eq]; exact inter_eq_left.2 fun x hx ↦ hsub_src n c ⟨x, hx, rfl⟩)
      (fun
        | 0, _ => continuousOn_const
        | 1, c => PEmpty.elim c
        | n + 2, c => by
          rw [continuousOn_iff_continuous_domRestrict]
          have hcont : Continuous (fun x : closedBall (0 : Fin (n + 2) → ℝ) 1 ↦
              qSet ⟨map (C := MSet d ×ˢ MSet d) (n + 2) c.1 x.1,
                closedCell_subset_complex (n + 2) c.1 ⟨x.1, x.2, rfl⟩⟩) :=
            (q.continuous.comp eProd.continuous).comp
              (((continuousOn_iff_continuous_domRestrict.1 (continuousOn (n + 2) c.1))).subtype_mk
                fun x ↦ closedCell_subset_complex (n + 2) c.1 ⟨x.1, x.2, rfl⟩)
          refine hcont.congr fun x ↦ ?_
          change _ = smashPE (map (n + 2) c.1 x.1); dsimp only [smashPE]
          rw [dite_eq_left (closedCell_subset_complex (n + 2) c.1 ⟨x.1, x.2, rfl⟩)])
      (fun
        | 0, _ => continuousOn_const
        | 1, c => PEmpty.elim c
        | n + 2, c => by
          change ContinuousOn ((map (n + 2) c.1).symm ∘ smashPE.invFun)
            (smashPE.target ∩ smashPE.invFun ⁻¹' (map (n + 2) c.1).target)
          exact (continuousOn_symm (n + 2) c.1).comp
            (hsmashPE_cont_inv.mono inter_subset_left) fun _ hy ↦ hy.2)
      (by
        rintro ⟨n, c⟩ - ⟨m, c'⟩ - hne
        match n, c, m, c' with
        | 0, c, 0, c' => exact absurd (by cases c; cases c'; rfl) hne
        | 0, _, 1, c' => exact PEmpty.elim c'
        | 1, c, _, _ => exact PEmpty.elim c
        | _ + 2, _, 1, c' => exact PEmpty.elim c'
        | 0, _, m + 2, c' =>
          refine disjoint_left.2 ?_; rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hEq⟩
          have htar := smashPE.map_source (hsub_src m c' ⟨x', hx', rfl⟩)
          dsimp only [smashPE] at htar; rw [hrange_hoe] at htar; exact htar hEq
        | n + 2, c, 0, _ =>
          refine disjoint_left.2 ?_; rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hEq⟩
          have htar := smashPE.map_source (hsub_src n c ⟨x, hx, rfl⟩)
          dsimp only [smashPE] at htar; rw [hrange_hoe] at htar; exact htar hEq.symm
        | n + 2, c, m + 2, c' =>
          refine disjoint_left.2 ?_; rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hEq⟩
          have hpt := smashPE.injOn (hsub_src n c ⟨x, hx, rfl⟩)
            (hsub_src m c' ⟨x', hx', rfl⟩) hEq.symm
          have hne' : (⟨n + 2, c.1⟩ : Σ k, cell (MSet d ×ˢ MSet d) k) ≠ ⟨m + 2, c'.1⟩ := by
            intro h; apply hne; rcases Sigma.mk.inj_iff.1 h with ⟨hnm, hheq⟩
            obtain rfl : n = m := by omega
            exact congrArg (Sigma.mk (n + 2)) (Subtype.ext (eq_of_heq hheq))
          exact (CWComplex.disjoint_openCell_of_ne hne').ne_of_mem ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩ hpt)
      (fun
        | 0, _, x, hx => by
          rw [mem_sphere_zero_iff_norm, Subsingleton.elim x 0, norm_zero] at hx
          exact (zero_ne_one hx).elim
        | 1, c, _, _ => PEmpty.elim c
        | n + 2, c, x, hx => by
          obtain ⟨J, hJ⟩ := CWComplex.cellFrontier_subset_finite_closedCell (n + 2) c.1
          obtain ⟨m, hm, j, _, hj⟩ : ∃ m < n + 2, ∃ j ∈ J m,
              map (n + 2) c.1 x ∈ closedCell m j := by simpa using hJ (mem_image_of_mem _ hx)
          have hval : cellMap (n + 2) c x =
              qSet ⟨map (n + 2) c.1 x, closedCell_subset_complex m j hj⟩ := by
            change smashPE (map (n + 2) c.1 x) = _; dsimp only [smashPE]
            exact dite_eq_left (closedCell_subset_complex m j hj)
          rw [hval]
          by_cases hjE : j ∈ E.I m
          · refine mem_iUnion₂.2 ⟨0, by omega, mem_iUnion.2 ⟨PUnit.unit, 0, by simp, ?_⟩⟩
            exact ((hqSet_eq_bp _).2 (E.closedCell_subset_of_mem hjE hj)).symm
          · have hm2 := hge2_of_notMem m j hjE
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
            obtain ⟨y, hy, hyEq⟩ := hj
            refine mem_iUnion₂.2 ⟨m' + 2, hm, mem_iUnion.2 ⟨⟨j, hjE⟩, y, hy, ?_⟩⟩
            change smashPE (map (m' + 2) j y) = _; dsimp only [smashPE]
            rw [dite_eq_left (closedCell_subset_complex (m' + 2) j ⟨y, hy, rfl⟩)]; simp [hyEq])
      (by
        refine subset_antisymm (subset_univ _) fun y _ ↦ ?_
        obtain ⟨p, rfl⟩ := TauCeti.SmashProduct.mk_surjective _ _ y
        let p' := eProd.symm p
        have hp' : p'.1 ∈ ⋃ (m : ℕ) (j : cell (MSet d ×ˢ MSet d) m), closedCell m j := by
          rw [CWComplex.union]; exact p'.2
        obtain ⟨m, j, hj⟩ := mem_iUnion₂.1 hp'
        by_cases hjE : j ∈ E.I m
        · refine mem_iUnion₂.2 ⟨0, PUnit.unit, 0, by simp, ?_⟩
          exact ((hqSet_eq_bp p').2 (E.closedCell_subset_of_mem hjE hj)).symm.trans
            (by simp [qSet, p', q])
        · have hm2 := hge2_of_notMem m j hjE
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
          obtain ⟨x, hx, hxEq⟩ := hj
          refine mem_iUnion₂.2 ⟨m' + 2, ⟨j, hjE⟩, x, hx, ?_⟩
          change smashPE (map (m' + 2) j x) = q p; dsimp only [smashPE]
          rw [dite_eq_left (closedCell_subset_complex (m' + 2) j ⟨x, hx, rfl⟩)]
          have : (⟨map (m' + 2) j x, closedCell_subset_complex (m' + 2) j ⟨x, hx, rfl⟩⟩ :
              MSet d ×ˢ MSet d) = p' := Subtype.ext hxEq
          rw [this]; simp [qSet, p', q])
  let _ := cwY
  have hsk1 : (skeletonLT (univ : Set (mooreSmash d)) ((1 + 1 : ℕ) : ℕ∞) : Set (mooreSmash d)) =
      {mooreSmashBase d} := by
    rw [coe_skeletonLT, empty_union]
    refine subset_antisymm (iUnion₂_subset fun m hm ↦ iUnion_subset fun c ↦ ?_)
      (subset_iUnion₂_of_subset 0 (by simp)
        (subset_iUnion_of_subset PUnit.unit (by rintro _ rfl; exact ⟨0, by simp, rfl⟩)))
    cases m with
    | zero => rintro _ ⟨_, _, rfl⟩; rfl
    | succ m =>
      cases m with
      | zero => exact PEmpty.elim c
      | succ m => exfalso; exact absurd (Nat.cast_lt.1 hm) (by omega)
  intro k hk
  have hsurj := TauCeti.surjective_homotopyGroupMap_skeletonLT (C := (univ : Set (mooreSmash d)))
    (N := Fin k) (n := 1) (by simpa using Nat.lt_succ_iff.1 hk) hsk1 (subset_univ _)
    ⟨mooreSmashBase d, mem_singleton _⟩
  have hsubU : Subsingleton (HomotopyGroup (Fin k) (univ : Set (mooreSmash d))
      ⟨mooreSmashBase d, trivial⟩) := hsurj.subsingleton
  refine ⟨fun a b ↦ ?_⟩
  let eU := Homeomorph.Set.univ (mooreSmash d)
  let fU : C((univ : Set (mooreSmash d)), mooreSmash d) := ⟨eU, eU.continuous⟩
  let gU : C(mooreSmash d, (univ : Set (mooreSmash d))) := ⟨eU.symm, eU.symm.continuous⟩
  have ha := HomotopyGroup.map_map_of_comp_eq_id fU gU rfl rfl (ContinuousMap.ext fun _ ↦ rfl) a
  have hb := HomotopyGroup.map_map_of_comp_eq_id fU gU rfl rfl (ContinuousMap.ext fun _ ↦ rfl) b
  rw [← ha, ← hb]
  exact congrArg (HomotopyGroup.map fU rfl) (@Subsingleton.elim _ hsubU _ _)

/-! ### 3. Künneth Torsion and Cross-Product Swap Sign on `H_2(M × M; ℤ)` -/

/-- For `d ≠ 0`, every class in `H_2(P^2(d) × P^2(d); ℤ)` is annihilated by `d`
(`\label{thm:sct-msh-kunneth-swap}`). -/
theorem mooreProd_hom2_nsmul_eq_zero {d : ℕ} (hd : d ≠ 0)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (moorePoleModel d × moorePoleModel d))) :
    d • z = 0 :=
  TopCat.nsmul_singularHomology_tensor_eq_zero ℤ (TopCat.of (moorePoleModel d))
    (TopCat.of (moorePoleModel d))
    (singularHomology_M_nsmul_eq_zero hd) (singularHomology_M_nsmul_eq_zero hd) 1 z

/-- For `d ≠ 0`, the factor swap `ContinuousMap.prodSwap` on `P^2(d) × P^2(d)` acts by negation
on `H_2(P^2(d) × P^2(d); ℤ)` (`\label{thm:sct-msh-kunneth-swap}`). -/
theorem mooreProd_hom2_swap_eq_neg {d : ℕ} (hd : d ≠ 0)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (moorePoleModel d × moorePoleModel d))) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom ContinuousMap.prodSwap)).hom z = -z := by
  let M := TopCat.of (moorePoleModel d)
  let S := TopCat.singularHomologyKunnethUnitShortComplex ℤ M M 1
  have hSE : S.ShortExact := TopCat.singularHomologyKunnethUnitShortComplex_shortExact ℤ M M 1
  have hX3 : IsZero S.X₃ := by
    refine (IsZero.iff_id_eq_zero _).2 ?_
    refine GradedObject.mapObj_ext _ _ _ _ fun ⟨p, q⟩ hpq ↦ ?_
    let H₀ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (𝟙_ (ModuleCat.{0} ℤ))).obj M
    have hproj : Projective H₀ := Projective.of_iso (M.singularHomology₀Iso _).symm inferInstance
    cases p with
    | zero =>
      let Hq := ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj M
      have : Module.Projective ℤ H₀ := (IsProjective.iff_projective H₀).2 hproj
      have : ((tensoringLeft (ModuleCat.{0} ℤ)).obj H₀).PreservesHomology :=
        Functor.preservesHomology_of_map_exact _ fun T hT ↦
          Module.Flat.lTensor_shortComplex_exact H₀ T hT
      have hz : IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj H₀).obj Hq) :=
        Functor.isZero_leftDerived_succ ((tensoringLeft (ModuleCat.{0} ℤ)).obj H₀) Hq 0
      exact hz.eq_of_src _ _
    | succ p' =>
      obtain rfl : q = 0 := by omega
      let Hp := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (p' + 1)).obj
        (𝟙_ (ModuleCat.{0} ℤ))).obj M
      have hz : IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj Hp).obj H₀) :=
        Functor.isZero_leftDerived_obj_projective_succ
          ((tensoringLeft (ModuleCat.{0} ℤ)).obj Hp) 0 H₀
      exact hz.eq_of_src _ _
  have hf_epi : Epi S.f := hSE.exact.epi_f (hX3.eq_of_tgt S.g 0)
  let H₁ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).obj M
  have hbraid_id : (β_ H₁ H₁).hom = 𝟙 (H₁ ⊗ H₁) := by
    obtain ⟨g, hg⟩ := singularHomologyOneM_cyclic hd
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    obtain ⟨a, rfl⟩ := hg x
    obtain ⟨b, rfl⟩ := hg y
    let fL (v : H₁) : H₁ →+ TensorProduct ℤ H₁ H₁ :=
      { toFun := fun u ↦ u ⊗ₜ[ℤ] v, map_zero' := by simp
        map_add' := fun u₁ u₂ ↦ TensorProduct.add_tmul u₁ u₂ v }
    let fR (u : H₁) : H₁ →+ TensorProduct ℤ H₁ H₁ :=
      { toFun := fun v ↦ u ⊗ₜ[ℤ] v, map_zero' := by simp
        map_add' := fun v₁ v₂ ↦ TensorProduct.tmul_add u v₁ v₂ }
    have h1 := (fL (a • g)).map_zsmul b g
    have h2 := (fR g).map_zsmul a g
    have h3 := (fL (b • g)).map_zsmul a g
    have h4 := (fR g).map_zsmul b g
    dsimp only [fL, fR, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1 h2 h3 h4
    change (b • g) ⊗ₜ[ℤ] (a • g) = (a • g) ⊗ₜ[ℤ] (b • g)
    rw [h1, h2, h3, h4, smul_comm]
  have hSf : S.f ≫ ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (𝟙_ (ModuleCat.{0} ℤ))).map (β_ M M).hom = -S.f := by
    refine GradedObject.mapObj_ext _ _ _ _ fun ⟨p, q⟩ hpq ↦ ?_
    have hpq' : p + q = 2 := hpq
    cases p with
    | zero =>
      obtain rfl : q = 2 := by omega
      have h2 : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (𝟙_ (ModuleCat.{0} ℤ))).obj M) := isZero_singularHomology_M_of_ge_two hd le_rfl
      exact ((tensorLeft _).map_isZero h2).eq_of_src _ _
    | succ p' =>
      cases p' with
      | zero =>
        obtain rfl : q = 1 := by omega
        let F : ℕ → ModuleCat.{0} ℤ := fun k ↦
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (𝟙_ (ModuleCat.{0} ℤ))).obj M
        change GradedObject.Monoidal.ιTensorObj F F 1 1 2 hpq' ≫
          (TopCat.singularHomologyKunneth M M (𝟙_ _) (𝟙_ _) 2 ≫
            ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map
              (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app (M ⊗ M)) ≫ _ =
          GradedObject.Monoidal.ιTensorObj F F 1 1 2 hpq' ≫ (-S.f)
        rw [← Category.assoc, TopCat.ι_singularHomologyKunneth_assoc, Category.assoc,
          TopCat.singularHomologyCross_comp_map_leftUnitor_comp_map_braiding, hbraid_id,
          Category.id_comp, Preadditive.comp_neg, show ((-1 : ℤ) ^ (1 * 1)) = -1 by norm_num,
          neg_one_zsmul]
        congr 1
        exact (TopCat.ι_singularHomologyKunneth_assoc M M (𝟙_ _) (𝟙_ _) 2 1 1 hpq' _).symm
      | succ p'' =>
        have h2 : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (p'' + 2)).obj
            (𝟙_ (ModuleCat.{0} ℤ))).obj M) := isZero_singularHomology_M_of_ge_two hd (by omega)
        exact ((tensorRight _).map_isZero h2).eq_of_src _ _
  have hten : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (𝟙_ (ModuleCat.{0} ℤ))).map (β_ M M).hom = -𝟙 _ := by
    rw [← cancel_epi S.f, hSf, Preadditive.comp_neg, Category.comp_id]
  have hswap : (β_ M M).hom = TopCat.ofHom ContinuousMap.prodSwap := TopCat.ext fun ⟨_, _⟩ ↦ rfl
  rw [hswap] at hten
  exact ConcreteCategory.congr_hom hten z

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSmashHomology
