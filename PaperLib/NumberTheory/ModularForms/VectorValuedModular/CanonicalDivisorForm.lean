/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.VectorValuedModular.ModularFormDivisor
public import TauCeti.NumberTheory.Modular.Stabilizer
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.LocalMultiplicity
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Elliptic.LocalMultiplicity
import TauCeti.Analysis.Complex.RiemannSurface.Degree
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Comap
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Uniqueness
import TauCeti.NumberTheory.ModularForms.LevelOne.ValenceFormula
import TauCeti.NumberTheory.ModularForms.Order.Orbits

/-!
# Elliptic Points, Genus Formula, and Canonical Weight-2 Form for `X(H)`

For any finite-index subgroup `H ≤ SL(2, ℤ)` containing `-1` and any finite-index `Γ ≤ Γ(3)` with
`Γ ≤ H`, this module establishes:
1. Exact local multiplicities of `jMapToSphere H` and covering maps `X(Γ) → X(H)`, together with
   order pullbacks along `compactifiedQuotientComap`.
2. Exact bijection between order-2 / order-3 elliptic points of `X(H)` and fixed cosets of `S` /
   `(S * T)⁻¹` on `SL(2, ℤ) ⧸ H`.
3. The explicit genus formula
   `12 * (1 - genus(X(H))) = -H.index + 3 * ν₂(H) + 4 * ν₃(H) + 6 * ν_∞(H)`.
4. Exact vanishing orders of `E₄` and `E₆` and the canonical weight-2 meromorphic quotient
   `canonicalQuot hΓ e = E₄^2 * E₆ / (e * Δ)`, whose divisor on `X(Γ)` satisfies
   `divisorOfModularForm e + div(canonicalQuot hΓ e) - cuspDivisor Γ = canonicalDivisor Γ`.
-/

public noncomputable section

open scoped MatrixGroups ModularForm Topology Manifold Real
open Matrix Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup OnePoint UpperHalfPlane
open Filter Set Subgroup Subgroup.CompactifiedQuotient
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface TauCeti.Fuchsian
open TauCeti.Subgroup.CuspDatum

open ModularForm

namespace PaperLib.VectorValuedModular

private instance compactSpace_compactifiedQuotient_can
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    CompactSpace (H.map sl2zToPSL2R).CompactifiedQuotient :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

private instance fintype_cuspOrbit_can (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    Fintype (H.map sl2zToPSL2R).CuspOrbit :=
  Fintype.ofFinite _

private lemma ofCusp_injective_can {G : Subgroup PSL(2, ℝ)} :
    Function.Injective (ofCusp (Γ := G)) :=
  fun _ _ h ↦ by cases h; rfl

private lemma ofQuotient_injective_can {G : Subgroup PSL(2, ℝ)} :
    Function.Injective (ofQuotient (Γ := G)) :=
  fun _ _ h ↦ by cases h; rfl

private lemma ofQuotient_ne_ofCusp_can {G : Subgroup PSL(2, ℝ)}
    {p : MulAction.orbitRel.Quotient G ℍ} {C : G.CuspOrbit} :
    (ofQuotient (Γ := G) p : G.CompactifiedQuotient) ≠ ofCusp C :=
  fun h ↦ by cases h

/-! ### 1. Local Multiplicities and Order Pullbacks -/

/-- The local multiplicity of `jMapToSphere H` at any point `x : X(H)` equals the local
multiplicity of the covering map `X(H) → X(1)`. -/
theorem localMultiplicity_jMapToSphere_eq_compactifiedQuotientMap
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    localMultiplicity (jMapToSphere H) x =
      localMultiplicity
        (compactifiedQuotientMap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R) x := by
  let proj := compactifiedQuotientFiniteHolomorphicMap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  let jF := TauCeti.ModularGroup.jFiniteHolomorphicMap
  have hcomp := localMultiplicity_comp jF proj x
  have hj_inj : Function.Injective jF := by
    intro a b hab
    apply TauCeti.ModularGroup.jBiholomorph.injective
    simpa [jF, TauCeti.ModularGroup.coe_jBiholomorph] using hab
  have hj_mult : localMultiplicity jF (proj x) = 1 := by
    have hdeg := RiemannSurface.degree_eq_fiber_sum jF (jF (proj x))
    have hfib : (jF.finite_fiber (jF (proj x))).toFinset = {proj x} := by
      ext y
      simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
        Finset.mem_singleton]
      exact ⟨fun h ↦ hj_inj h, fun h ↦ h ▸ rfl⟩
    rw [hfib, Finset.sum_singleton] at hdeg
    have hj_deg : RiemannSurface.degree jF = 1 := by simp [jF]
    exact hdeg.symm.trans hj_deg
  have hfun : (jMapToSphere H : (H.map sl2zToPSL2R).CompactifiedQuotient → OnePoint ℂ) =
      (jF.comp proj : (H.map sl2zToPSL2R).CompactifiedQuotient → OnePoint ℂ) := by
    funext y
    rw [jMapToSphere_apply]
    simp [jF, proj, TauCeti.ModularGroup.coe_jBiholomorph]
  rw [hfun, hcomp, hj_mult, one_mul, coe_compactifiedQuotientFiniteHolomorphicMap]

private lemma card_mul_relIndex_eq_card {G : Type*} [Group G] {A B : Subgroup G} (hAB : A ≤ B) :
    Nat.card A * A.relIndex B = Nat.card B := by
  have hmap : (A.subgroupOf B).map B.subtype = A := by
    rw [Subgroup.map_subgroupOf_eq_of_le hAB]
  have hcard : Nat.card (A.subgroupOf B) = Nat.card A :=
    (Subgroup.card_map_of_injective B.subtype_injective).symm.trans
      (congrArg (fun S : Subgroup G ↦ Nat.card S) hmap)
  rw [Subgroup.relIndex, ← hcard, mul_comm, Subgroup.index_mul_card]

private lemma isFiniteRelIndex_map_sl2zToPSL2R {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hle : Γ ≤ H) : (Γ.map sl2zToPSL2R).IsFiniteRelIndex (H.map sl2zToPSL2R) := by
  refine ⟨fun h0 ↦ ?_⟩
  have h1 : Γ.map sl2zToPSL2R ≤ H.map sl2zToPSL2R := Subgroup.map_mono hle
  have h2 : H.map sl2zToPSL2R ≤ psl2zToPSL2R.range := H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  have hmul := Subgroup.relIndex_mul_relIndex (H := Γ.map sl2zToPSL2R) (K := H.map sl2zToPSL2R)
    (L := psl2zToPSL2R.range) h1 h2
  rw [h0, zero_mul] at hmul
  exact Subgroup.IsFiniteRelIndex.relIndex_ne_zero (H := Γ.map sl2zToPSL2R)
    (K := psl2zToPSL2R.range) hmul.symm

/-- `Nat.card (stabilizer psl2zToPSL2R.range z)` equals `TauCeti.ModularGroup.ellipticOrder ⟦z⟧`. -/
theorem natCard_stabilizer_range_psl2zToPSL2R (z : ℍ) :
    Nat.card (MulAction.stabilizer psl2zToPSL2R.range z) =
      TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' z) := by
  rw [TauCeti.ModularGroup.ellipticOrder_mk]
  have hsmul : ∀ m : PSL(2, ℤ), psl2zToPSL2R m • z = m • z := fun m ↦ by
    induction m using Quotient.inductionOn' with
    | _ m' => rw [psl2zToPSL2R_mk, UpperHalfPlane.sl2zToPSL2R_smul, UpperHalfPlane.pslMk_smul]
  let e : MulAction.stabilizer PSL(2, ℤ) z ≃ MulAction.stabilizer psl2zToPSL2R.range z :=
    { toFun := fun g ↦ ⟨⟨psl2zToPSL2R g.1, g.1, rfl⟩, by
        change psl2zToPSL2R g.1 • z = z
        rw [hsmul]; exact g.2⟩
      invFun := fun g ↦
        let m := Classical.choose g.1.2
        ⟨m, by
          have hm : psl2zToPSL2R m = g.1.1 := Classical.choose_spec g.1.2
          change m • z = z
          rw [← hsmul, hm]
          exact g.2⟩
      left_inv := fun g ↦ by
        apply Subtype.ext
        exact psl2zToPSL2R_injective
          (Classical.choose_spec (show psl2zToPSL2R g.1 ∈ psl2zToPSL2R.range from ⟨g.1, rfl⟩))
      right_inv := fun g ↦ by
        apply Subtype.ext; apply Subtype.ext
        exact Classical.choose_spec g.1.2 }
  exact (Nat.card_congr e).symm

/-- For any finite-index `H ≤ SL(2, ℤ)` and `z : ℍ`,
`localMultiplicity (jMapToSphere H) (ofQuotient ⟦z⟧) * |Stab_{H̄}(z)| = ellipticOrder ⟦z⟧`. -/
theorem localMultiplicity_jMapToSphere_mul_natCard_stabilizer
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] (z : ℍ) :
    localMultiplicity (jMapToSphere H) (ofQuotient (Quotient.mk _ z)) *
        Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R) z) =
      TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' z) := by
  have hle : H.map sl2zToPSL2R ≤ psl2zToPSL2R.range := H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [localMultiplicity_jMapToSphere_eq_compactifiedQuotientMap]
  change localMultiplicity (compactifiedQuotientMap hle) (ofQuotient (Quotient.mk'' z)) * _ = _
  rw [localMultiplicity_compactifiedQuotientMap_ofQuotient_eq_ellipticRamificationIndex hle z,
    ellipticRamificationIndex_def]
  let A : Subgroup PSL(2, ℝ) :=
    (MulAction.stabilizer (H.map sl2zToPSL2R) z).map (H.map sl2zToPSL2R).subtype
  let B : Subgroup PSL(2, ℝ) :=
    (MulAction.stabilizer psl2zToPSL2R.range z).map psl2zToPSL2R.range.subtype
  have hAB : A ≤ B := by
    rintro x ⟨g, hg, rfl⟩
    exact ⟨⟨g.1, hle g.2⟩, hg, rfl⟩
  have hA_card : Nat.card A = Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R) z) :=
    Subgroup.card_map_of_injective (H.map sl2zToPSL2R).subtype_injective
  have hB_card : Nat.card B = Nat.card (MulAction.stabilizer psl2zToPSL2R.range z) :=
    Subgroup.card_map_of_injective psl2zToPSL2R.range.subtype_injective
  rw [← hA_card, mul_comm, card_mul_relIndex_eq_card hAB, hB_card,
    natCard_stabilizer_range_psl2zToPSL2R]

/-- For `Γ ≤ Γ(3)`, `localMultiplicity (jMapToSphere Γ) (ofQuotient ⟦z⟧) = ellipticOrder ⟦z⟧`. -/
theorem localMultiplicity_jMapToSphere_ofQuotient_of_gamma3
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (z : ℍ) :
    localMultiplicity (jMapToSphere Γ) (ofQuotient (Quotient.mk _ z)) =
      TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' z) := by
  have h := localMultiplicity_jMapToSphere_mul_natCard_stabilizer Γ z
  rw [natCard_stabilizer_map_sl2zToPSL2R_eq_one hΓ z, mul_one] at h
  exact h

/-- For `Γ ≤ H` with `Γ ≤ Γ(3)`, the local multiplicity of `X(Γ) → X(H)` at `ofQuotient ⟦z⟧`
equals `Nat.card (stabilizer (H.map sl2zToPSL2R) z)`. -/
theorem localMultiplicity_compactifiedQuotientMap_ofQuotient_of_gamma3
    {Γ H : Subgroup SL(2, ℤ)}
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) (z : ℍ) :
    localMultiplicity (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle))
        (ofQuotient (Quotient.mk _ z)) =
      Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R) z) := by
  have hle' : Γ.map sl2zToPSL2R ≤ H.map sl2zToPSL2R := Subgroup.map_mono hle
  change localMultiplicity (compactifiedQuotientMap hle') (ofQuotient (Quotient.mk'' z)) = _
  rw [localMultiplicity_compactifiedQuotientMap_ofQuotient_eq_ellipticRamificationIndex hle' z,
    ellipticRamificationIndex_def]
  let A : Subgroup PSL(2, ℝ) :=
    (MulAction.stabilizer (Γ.map sl2zToPSL2R) z).map (Γ.map sl2zToPSL2R).subtype
  let B : Subgroup PSL(2, ℝ) :=
    (MulAction.stabilizer (H.map sl2zToPSL2R) z).map (H.map sl2zToPSL2R).subtype
  have hAB : A ≤ B := by
    rintro x ⟨g, hg, rfl⟩
    exact ⟨⟨g.1, hle' g.2⟩, hg, rfl⟩
  have hA_card : Nat.card A = 1 := by
    rw [Subgroup.card_map_of_injective (Γ.map sl2zToPSL2R).subtype_injective,
      natCard_stabilizer_map_sl2zToPSL2R_eq_one hΓ z]
  have hB_card : Nat.card B = Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R) z) :=
    Subgroup.card_map_of_injective (H.map sl2zToPSL2R).subtype_injective
  have hmul := card_mul_relIndex_eq_card hAB
  rw [hA_card, one_mul, hB_card] at hmul
  exact hmul

/-- Multiplicativity of local multiplicities for `X(Γ) → X(H) → ℙ¹`: for `Γ ≤ H` and `x : X(Γ)`,
`localMultiplicity (jMapToSphere Γ) x = localMultiplicity (jMapToSphere H) (p x) *
localMultiplicity p x`. -/
theorem localMultiplicity_jMapToSphere_eq_mul_compactifiedQuotientMap
    {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [H.FiniteIndex]
    (hle : Γ ≤ H) (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    localMultiplicity (jMapToSphere Γ) x =
      localMultiplicity (jMapToSphere H)
          (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x) *
        localMultiplicity
          (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)) x := by
  have hle' : Γ.map sl2zToPSL2R ≤ H.map sl2zToPSL2R := Subgroup.map_mono hle
  let _ : (Γ.map sl2zToPSL2R).IsFiniteRelIndex (H.map sl2zToPSL2R) :=
    isFiniteRelIndex_map_sl2zToPSL2R hle
  let pMap := compactifiedQuotientFiniteHolomorphicMap hle'
  have hfun : (jMapToSphere Γ : (Γ.map sl2zToPSL2R).CompactifiedQuotient → OnePoint ℂ) =
      ((jMapToSphere H).comp pMap : (Γ.map sl2zToPSL2R).CompactifiedQuotient → OnePoint ℂ) := by
    funext y
    cases y with
    | ofQuotient p =>
      induction p using Quotient.inductionOn with
      | _ z =>
        simp [pMap, jMapToSphere_ofQuotient, coe_compactifiedQuotientFiniteHolomorphicMap,
          compactifiedQuotientMap_ofQuotient]
    | ofCusp C =>
      simp [pMap, jMapToSphere_ofCusp, coe_compactifiedQuotientFiniteHolomorphicMap,
        compactifiedQuotientMap_ofCusp]
  rw [hfun, localMultiplicity_comp (jMapToSphere H) pMap x]
  simp [pMap, coe_compactifiedQuotientFiniteHolomorphicMap]

/-- At a cusp `g • ∞`, the cusp width of `Γ` equals the cusp width of `H` times the local
multiplicity of `X(Γ) → X(H)`. -/
theorem cuspWidth_eq_mul_localMultiplicity
    {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [H.FiniteIndex]
    (hle : Γ ≤ H) (g : SL(2, ℤ)) :
    cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) =
      cuspWidth H (H.cuspOrbitOfSL2Z g) *
        localMultiplicity (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle))
          (ofCusp (Γ.cuspOrbitOfSL2Z g)) := by
  have h := localMultiplicity_jMapToSphere_eq_mul_compactifiedQuotientMap hle
    (ofCusp (Γ.cuspOrbitOfSL2Z g))
  have hmap : compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)
        (ofCusp (Γ.cuspOrbitOfSL2Z g)) =
      ofCusp (H.cuspOrbitOfSL2Z g) := by
    rw [compactifiedQuotientMap_ofCusp]
    congr 1
    exact Subtype.ext (by simp [Subgroup.cuspOrbitMap_val, Subgroup.cuspOrbitOfSL2Z_val])
  rw [hmap, ← cuspWidth_eq_localMultiplicity, ← cuspWidth_eq_localMultiplicity] at h
  exact h

/-- Algebraic order pullback along `compactifiedQuotientComap`: for `Γ ≤ H`, `x : X(Γ)`, and
nonzero `ψ : M(X(H))`, `ord_x(comap ψ) = localMultiplicity p x * ord_{p x}(ψ)`. -/
theorem place_ord_compactifiedQuotientComap
    {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [H.FiniteIndex]
    (hle : Γ ≤ H) (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient)
    {ψ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient} (hψ : ψ ≠ 0) :
    (pointPlaceEquiv Γ x).ord
        (Subgroup.compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hle) ψ) =
      (localMultiplicity (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle))
          x : ℤ) *
        (pointPlaceEquiv H
          (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x)).ord ψ := by
  have hle' : Γ.map sl2zToPSL2R ≤ H.map sl2zToPSL2R := Subgroup.map_mono hle
  have hcomap_ne : Subgroup.compactifiedQuotientComap hle' ψ ≠ 0 := fun h0 ↦
    hψ (Subgroup.compactifiedQuotientComap_injective hle' (h0.trans (map_zero _).symm))
  have h1 := pointPlaceEquiv_ord Γ x hcomap_ne
  have h2 := pointPlaceEquiv_ord H (compactifiedQuotientMap hle' x) hψ
  rw [MeromorphicFunction.order_apply] at h1 h2
  have h3 : RiemannSurface.meromorphicOrderAt
      (Subgroup.compactifiedQuotientComap hle' ψ).finitePart x =
      RiemannSurface.meromorphicOrderAt ψ.finitePart (compactifiedQuotientMap hle' x) *
        localMultiplicity (compactifiedQuotientMap hle') x := by
    rw [Subgroup.finitePart_compactifiedQuotientComap,
      ← MeromorphicFunction.finitePart_comap (compactifiedQuotientMap hle')
        (mdifferentiable_compactifiedQuotientMap hle')
        (exists_compactifiedQuotientMap_ne hle')]
    exact MeromorphicFunction.meromorphicOrderAt_finitePart_comap
      (compactifiedQuotientMap hle')
      (mdifferentiable_compactifiedQuotientMap hle')
      (exists_compactifiedQuotientMap_ne hle') ψ x
  rw [h3, ← h2] at h1
  have h4 : (((pointPlaceEquiv Γ x).ord (Subgroup.compactifiedQuotientComap hle' ψ) : ℤ) :
      WithTop ℤ) =
      (((pointPlaceEquiv H (compactifiedQuotientMap hle' x)).ord ψ *
        (localMultiplicity (compactifiedQuotientMap hle') x : ℤ) : ℤ) : WithTop ℤ) := by
    simpa [WithTop.coe_mul] using h1
  linarith [WithTop.coe_injective h4]

/-! ### 2. Elliptic Points of `X(H)` and Coset Bijections -/

private lemma modularGroup_S_smul_I : (ModularGroup.S : SL(2, ℤ)) • UpperHalfPlane.I =
    UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul]
  simp [UpperHalfPlane.I]

private lemma modularGroup_ST_inv_smul_rho :
    ((ModularGroup.S * ModularGroup.T)⁻¹ : SL(2, ℤ)) • UpperHalfPlane.ρ = UpperHalfPlane.ρ := by
  have hmem : (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) ∈
      MulAction.stabilizer SL(2, ℤ) UpperHalfPlane.ρ :=
    _root_.ModularGroup.stabilizer_ρ.mpr (by simp)
  exact Subgroup.inv_mem _ hmem

private lemma natCard_stabilizer_eq_two_of_neg_one_mem {H : Subgroup SL(2, ℤ)}
    (hneg : (-1 : SL(2, ℤ)) ∈ H) (z : ℍ) :
    Nat.card (MulAction.stabilizer H z) =
      2 * Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R) z) := by
  have h1 := TauCeti.ModularGroup.card_stabilizer_eq_card_center_mul_card_stabilizer_psl (Γ := H) z
  have hcenter : Nat.card ((Subgroup.center SL(2, ℤ)).subgroupOf H) = 2 := by
    have hne : (-1 : SL(2, ℤ)) ≠ 1 := by decide
    have hmem_c : (-1 : SL(2, ℤ)) ∈ Subgroup.center SL(2, ℤ) :=
      Subgroup.mem_center_iff.mpr fun g ↦ by simp
    have hsub : ((Subgroup.center SL(2, ℤ)).subgroupOf H : Set H) =
        ({1, ⟨-1, hneg⟩} : Finset H) := by
      ext x
      simp only [SetLike.mem_coe, Subgroup.mem_subgroupOf, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hx with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
      · rintro (rfl | rfl)
        · exact Subgroup.one_mem _
        · exact hmem_c
    rw [← SetLike.coe_sort_coe, hsub, Nat.card_coe_set_eq]
    have hne' : (1 : H) ≠ ⟨-1, hneg⟩ := fun h ↦ hne (congrArg Subtype.val h).symm
    simp [hne']
  have hpsl : Nat.card (MulAction.stabilizer
        (H.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) z) =
      Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R) z) := by
    have hsmul : ∀ m : PSL(2, ℤ), psl2zToPSL2R m • z = m • z := fun m ↦ by
      induction m using Quotient.inductionOn' with
      | _ m' => rw [psl2zToPSL2R_mk, UpperHalfPlane.sl2zToPSL2R_smul, UpperHalfPlane.pslMk_smul]
    let e : MulAction.stabilizer (H.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) z ≃
        MulAction.stabilizer (H.map sl2zToPSL2R) z :=
      { toFun := fun g ↦ ⟨⟨psl2zToPSL2R g.1.1, by
            rcases g.1.2 with ⟨h, hh, hheq⟩
            exact ⟨h, hh, by rw [← hheq, QuotientGroup.mk'_apply, psl2zToPSL2R_mk]⟩⟩, by
            change psl2zToPSL2R g.1.1 • z = z
            rw [hsmul]; exact g.2⟩
        invFun := fun g ↦
          let h := Classical.choose g.1.2
          ⟨⟨QuotientGroup.mk' (Subgroup.center SL(2, ℤ)) h, h,
              (Classical.choose_spec g.1.2).1, rfl⟩, by
            have hh := (Classical.choose_spec g.1.2).2
            change (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)) h) • z = z
            rw [← hsmul, QuotientGroup.mk'_apply, psl2zToPSL2R_mk, hh]
            exact g.2⟩
        left_inv := fun g ↦ by
          apply Subtype.ext; apply Subtype.ext
          apply psl2zToPSL2R_injective
          have hmem : psl2zToPSL2R g.1.1 ∈ H.map sl2zToPSL2R := by
            rcases g.1.2 with ⟨h, hh, hheq⟩
            exact ⟨h, hh, by rw [← hheq, QuotientGroup.mk'_apply, psl2zToPSL2R_mk]⟩
          have hspec := Classical.choose_spec hmem
          simpa [QuotientGroup.mk'_apply, psl2zToPSL2R_mk] using hspec.2
        right_inv := fun g ↦ by
          apply Subtype.ext; apply Subtype.ext
          have hspec := Classical.choose_spec g.1.2
          simpa [QuotientGroup.mk'_apply, psl2zToPSL2R_mk] using hspec.2 }
    exact Nat.card_congr e
  rw [hcenter, hpsl] at h1
  exact h1

private instance fintype_quotient_sl2z (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    Fintype (SL(2, ℤ) ⧸ H) :=
  Fintype.ofFinite _

/-- Left cosets `c ∈ SL(2, ℤ) ⧸ H` fixed by `ModularGroup.S` (corresponding to order-2 elliptic
points of `X(H)`). -/
def ellipticTwoCosets (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    Finset (SL(2, ℤ) ⧸ H) := by
  classical
  exact Finset.univ.filter (fun c : SL(2, ℤ) ⧸ H ↦ ModularGroup.S • c = c)

/-- Left cosets `c ∈ SL(2, ℤ) ⧸ H` fixed by `(ModularGroup.S * ModularGroup.T)⁻¹` (corresponding
to order-3 elliptic points of `X(H)`). -/
def ellipticThreeCosets (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    Finset (SL(2, ℤ) ⧸ H) := by
  classical
  exact Finset.univ.filter (fun c : SL(2, ℤ) ⧸ H ↦ (ModularGroup.S * ModularGroup.T)⁻¹ • c = c)

theorem mem_ellipticTwoCosets_iff {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {g : SL(2, ℤ)} :
    (g : SL(2, ℤ) ⧸ H) ∈ ellipticTwoCosets H ↔ g⁻¹ * ModularGroup.S * g ∈ H := by
  classical
  simp only [ellipticTwoCosets, Finset.mem_filter, Finset.mem_univ, true_and]
  change (ModularGroup.S * g : SL(2, ℤ) ⧸ H) = (g : SL(2, ℤ) ⧸ H) ↔ _
  rw [QuotientGroup.eq, mul_assoc]
  exact ⟨fun h ↦ by simpa [mul_assoc] using H.inv_mem h,
         fun h ↦ by simpa [mul_assoc] using H.inv_mem h⟩

theorem mem_ellipticThreeCosets_iff {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {g : SL(2, ℤ)} :
    (g : SL(2, ℤ) ⧸ H) ∈ ellipticThreeCosets H ↔
      g⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g ∈ H := by
  classical
  simp only [ellipticThreeCosets, Finset.mem_filter, Finset.mem_univ, true_and]
  change ((ModularGroup.S * ModularGroup.T)⁻¹ * g : SL(2, ℤ) ⧸ H) = (g : SL(2, ℤ) ⧸ H) ↔ _
  rw [QuotientGroup.eq, mul_assoc]
  exact ⟨fun h ↦ by simpa [mul_assoc] using H.inv_mem h,
         fun h ↦ by simpa [mul_assoc] using H.inv_mem h⟩

/-- For `g ∈ SL(2, ℤ)` and `-1 ∈ H`, `|Stab_{H̄}(g⁻¹ • I)| = 2` iff `g H ∈ ellipticTwoCosets H`. -/
theorem natCard_stabilizer_I_eq_two_iff {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (hneg : (-1 : SL(2, ℤ)) ∈ H) (g : SL(2, ℤ)) :
    Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R) (g⁻¹ • UpperHalfPlane.I)) = 2 ↔
      (g : SL(2, ℤ) ⧸ H) ∈ ellipticTwoCosets H := by
  rw [mem_ellipticTwoCosets_iff]
  have hmul := localMultiplicity_jMapToSphere_mul_natCard_stabilizer H (g⁻¹ • UpperHalfPlane.I)
  have hell : TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' (g⁻¹ • UpperHalfPlane.I)) = 2 := by
    have hq : (Quotient.mk'' (g⁻¹ • UpperHalfPlane.I) : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) =
        Quotient.mk'' UpperHalfPlane.I := Quotient.sound' ⟨g⁻¹, rfl⟩
    rw [hq, TauCeti.ModularGroup.ellipticOrder_I]
  rw [hell] at hmul
  have hpos : 0 < localMultiplicity (jMapToSphere H)
      (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I))) :=
    localMultiplicity_pos (jMapToSphere H) _
  have h2 := natCard_stabilizer_eq_two_of_neg_one_mem hneg (g⁻¹ • UpperHalfPlane.I)
  constructor
  · intro hcard
    have hH4 : Nat.card (MulAction.stabilizer H (g⁻¹ • UpperHalfPlane.I)) = 4 := by omega
    have hSL4 : Nat.card (MulAction.stabilizer SL(2, ℤ) (g⁻¹ • UpperHalfPlane.I)) = 4 :=
      TauCeti.ModularGroup.card_stabilizer_of_orbit_eq_I (Quotient.sound' ⟨g⁻¹, rfl⟩)
    have hmemSL : g⁻¹ * ModularGroup.S * g ∈
        MulAction.stabilizer SL(2, ℤ) (g⁻¹ • UpperHalfPlane.I) := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, smul_inv_smul, modularGroup_S_smul_I]
    have hsub : (MulAction.stabilizer H (g⁻¹ • UpperHalfPlane.I)).map H.subtype ≤
        MulAction.stabilizer SL(2, ℤ) (g⁻¹ • UpperHalfPlane.I) := by
      rintro x ⟨y, hy, rfl⟩
      exact hy
    have hcard_eq : Nat.card ((MulAction.stabilizer H (g⁻¹ • UpperHalfPlane.I)).map H.subtype) =
        Nat.card (MulAction.stabilizer SL(2, ℤ) (g⁻¹ • UpperHalfPlane.I)) := by
      rw [Subgroup.card_map_of_injective H.subtype_injective, hH4, hSL4]
    have hfin : Finite (MulAction.stabilizer SL(2, ℤ) (g⁻¹ • UpperHalfPlane.I)) :=
      Nat.finite_of_card_ne_zero (by omega)
    have heq := Subgroup.eq_of_le_of_card_ge hsub hcard_eq.ge
    rw [← heq] at hmemSL
    rcases hmemSL with ⟨y, -, hy⟩
    exact hy ▸ y.2
  · intro hmem
    have h1 : (⟨g⁻¹ * ModularGroup.S * g, hmem⟩ : H) ∈
        MulAction.stabilizer H (g⁻¹ • UpperHalfPlane.I) := by
      change (g⁻¹ * ModularGroup.S * g) • (g⁻¹ • UpperHalfPlane.I) = g⁻¹ • UpperHalfPlane.I
      rw [mul_smul, mul_smul, smul_inv_smul, modularGroup_S_smul_I]
    have hne_c : sl2zToPSL2R (g⁻¹ * ModularGroup.S * g) ≠ 1 := by
      intro h0
      have hS1 : sl2zToPSL2R ModularGroup.S = 1 := by
        have := congrArg (fun x ↦ sl2zToPSL2R g * x * sl2zToPSL2R g⁻¹) h0
        simp only [map_mul, map_inv, mul_one, mul_inv_cancel] at this
        simpa [mul_assoc] using this
      have hSc : (ModularGroup.S : SL(2, ℤ)) ∈ Subgroup.center SL(2, ℤ) := by
        have hq : (ModularGroup.S : PSL(2, ℤ)) = 1 :=
          psl2zToPSL2R_injective (by rw [psl2zToPSL2R_mk, hS1, map_one])
        exact (QuotientGroup.eq_one_iff ModularGroup.S).mp hq
      rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hSc with h | h <;>
        exact absurd h (by decide)
    have hgt1 : 1 < Nat.card
        (MulAction.stabilizer (H.map sl2zToPSL2R) (g⁻¹ • UpperHalfPlane.I)) := by
      have hne1 : (⟨⟨sl2zToPSL2R (g⁻¹ * ModularGroup.S * g), _, hmem, rfl⟩, by
          change sl2zToPSL2R (g⁻¹ * ModularGroup.S * g) • (g⁻¹ • UpperHalfPlane.I) =
            g⁻¹ • UpperHalfPlane.I
          rw [UpperHalfPlane.sl2zToPSL2R_smul]
          exact h1⟩ :
          MulAction.stabilizer (H.map sl2zToPSL2R) (g⁻¹ • UpperHalfPlane.I)) ≠ 1 := by
        intro h0
        exact hne_c (congrArg (fun x ↦ x.1.1) h0)
      have hfin : Finite (MulAction.stabilizer (H.map sl2zToPSL2R) (g⁻¹ • UpperHalfPlane.I)) :=
        Nat.finite_of_card_ne_zero (by intro h0; rw [h0, mul_zero] at hmul; omega)
      exact Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨_, 1, hne1⟩⟩
    have hle2 : Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R) (g⁻¹ • UpperHalfPlane.I)) ≤
        2 := by
      nlinarith
    omega

/-- For `g ∈ SL(2, ℤ)` and `-1 ∈ H`, `|Stab_{H̄}(g⁻¹ • ρ)| = 3` iff
`g H ∈ ellipticThreeCosets H`. -/
theorem natCard_stabilizer_rho_eq_three_iff {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (hneg : (-1 : SL(2, ℤ)) ∈ H) (g : SL(2, ℤ)) :
    Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R) (g⁻¹ • UpperHalfPlane.ρ)) = 3 ↔
      (g : SL(2, ℤ) ⧸ H) ∈ ellipticThreeCosets H := by
  rw [mem_ellipticThreeCosets_iff]
  have hmul := localMultiplicity_jMapToSphere_mul_natCard_stabilizer H (g⁻¹ • UpperHalfPlane.ρ)
  have hell : TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' (g⁻¹ • UpperHalfPlane.ρ)) = 3 := by
    have hq : (Quotient.mk'' (g⁻¹ • UpperHalfPlane.ρ) : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) =
        Quotient.mk'' UpperHalfPlane.ρ := Quotient.sound' ⟨g⁻¹, rfl⟩
    rw [hq, TauCeti.ModularGroup.ellipticOrder_ρ]
  rw [hell] at hmul
  have hpos : 0 < localMultiplicity (jMapToSphere H)
      (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ))) :=
    localMultiplicity_pos (jMapToSphere H) _
  have h2 := natCard_stabilizer_eq_two_of_neg_one_mem hneg (g⁻¹ • UpperHalfPlane.ρ)
  constructor
  · intro hcard
    have hH6 : Nat.card (MulAction.stabilizer H (g⁻¹ • UpperHalfPlane.ρ)) = 6 := by omega
    have hSL6 : Nat.card (MulAction.stabilizer SL(2, ℤ) (g⁻¹ • UpperHalfPlane.ρ)) = 6 :=
      TauCeti.ModularGroup.card_stabilizer_of_orbit_eq_ρ (Quotient.sound' ⟨g⁻¹, rfl⟩)
    have hmemSL : g⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g ∈
        MulAction.stabilizer SL(2, ℤ) (g⁻¹ • UpperHalfPlane.ρ) := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, smul_inv_smul,
        modularGroup_ST_inv_smul_rho]
    have hsub : (MulAction.stabilizer H (g⁻¹ • UpperHalfPlane.ρ)).map H.subtype ≤
        MulAction.stabilizer SL(2, ℤ) (g⁻¹ • UpperHalfPlane.ρ) := by
      rintro x ⟨y, hy, rfl⟩
      exact hy
    have hcard_eq : Nat.card ((MulAction.stabilizer H (g⁻¹ • UpperHalfPlane.ρ)).map H.subtype) =
        Nat.card (MulAction.stabilizer SL(2, ℤ) (g⁻¹ • UpperHalfPlane.ρ)) := by
      rw [Subgroup.card_map_of_injective H.subtype_injective, hH6, hSL6]
    have hfin : Finite (MulAction.stabilizer SL(2, ℤ) (g⁻¹ • UpperHalfPlane.ρ)) :=
      Nat.finite_of_card_ne_zero (by omega)
    have heq := Subgroup.eq_of_le_of_card_ge hsub hcard_eq.ge
    rw [← heq] at hmemSL
    rcases hmemSL with ⟨y, -, hy⟩
    exact hy ▸ y.2
  · intro hmem
    have h1 : (⟨g⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g, hmem⟩ : H) ∈
        MulAction.stabilizer H (g⁻¹ • UpperHalfPlane.ρ) := by
      change (g⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g) • (g⁻¹ • UpperHalfPlane.ρ) =
        g⁻¹ • UpperHalfPlane.ρ
      rw [mul_smul, mul_smul, smul_inv_smul, modularGroup_ST_inv_smul_rho]
    have hne_c : sl2zToPSL2R (g⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g) ≠ 1 := by
      intro h0
      have hR1 : sl2zToPSL2R (ModularGroup.S * ModularGroup.T)⁻¹ = 1 := by
        have := congrArg (fun x ↦ sl2zToPSL2R g * x * sl2zToPSL2R g⁻¹) h0
        simp only [map_mul, map_inv, mul_one, mul_inv_cancel] at this
        simpa [mul_assoc] using this
      have hRc : ((ModularGroup.S * ModularGroup.T)⁻¹ : SL(2, ℤ)) ∈ Subgroup.center SL(2, ℤ) := by
        have hq : (((ModularGroup.S * ModularGroup.T)⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) = 1 :=
          psl2zToPSL2R_injective (by rw [psl2zToPSL2R_mk, hR1, map_one])
        exact (QuotientGroup.eq_one_iff _).mp hq
      rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hRc with h | h
      · have : (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) = 1 := by
          simpa using congrArg Inv.inv h
        exact absurd this (by decide)
      · have : (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) = -1 := by
          simpa using congrArg Inv.inv h
        exact absurd this (by decide)
    have hgt1 : 1 < Nat.card
        (MulAction.stabilizer (H.map sl2zToPSL2R) (g⁻¹ • UpperHalfPlane.ρ)) := by
      have hne1 : (⟨⟨sl2zToPSL2R (g⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g), _, hmem, rfl⟩,
          by
            change sl2zToPSL2R (g⁻¹ * (ModularGroup.S * ModularGroup.T)⁻¹ * g) •
                (g⁻¹ • UpperHalfPlane.ρ) = g⁻¹ • UpperHalfPlane.ρ
            rw [UpperHalfPlane.sl2zToPSL2R_smul]
            exact h1⟩ :
          MulAction.stabilizer (H.map sl2zToPSL2R) (g⁻¹ • UpperHalfPlane.ρ)) ≠ 1 := by
        intro h0
        exact hne_c (congrArg (fun x ↦ x.1.1) h0)
      have hfin : Finite (MulAction.stabilizer (H.map sl2zToPSL2R) (g⁻¹ • UpperHalfPlane.ρ)) :=
        Nat.finite_of_card_ne_zero (by intro h0; rw [h0, mul_zero] at hmul; omega)
      exact Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨_, 1, hne1⟩⟩
    have hdvd : Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R) (g⁻¹ • UpperHalfPlane.ρ)) ∣ 3 :=
      ⟨localMultiplicity (jMapToSphere H) (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ))),
        by linarith⟩
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1' | h3'
    · omega
    · exact h3'

/-- Map sending an order-2 elliptic coset `c = g H` to the point `ofQuotient ⟦g⁻¹ • I⟧ ∈ X(H)`. -/
def ellipticTwoPoint (H : Subgroup SL(2, ℤ)) (c : SL(2, ℤ) ⧸ H) :
    (H.map sl2zToPSL2R).CompactifiedQuotient :=
  Quotient.liftOn' c (fun g ↦ ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I))) fun g₁ g₂ h ↦ by
    apply congrArg ofQuotient
    apply Quotient.sound
    change MulAction.orbitRel (H.map sl2zToPSL2R) ℍ (g₁⁻¹ • UpperHalfPlane.I)
      (g₂⁻¹ • UpperHalfPlane.I)
    rw [MulAction.orbitRel_apply]
    have hmem : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp h
    refine ⟨⟨sl2zToPSL2R (g₁⁻¹ * g₂), g₁⁻¹ * g₂, hmem, rfl⟩, ?_⟩
    change sl2zToPSL2R (g₁⁻¹ * g₂) • (g₂⁻¹ • UpperHalfPlane.I) = g₁⁻¹ • UpperHalfPlane.I
    rw [UpperHalfPlane.sl2zToPSL2R_smul, mul_smul, smul_inv_smul]

/-- Map sending an order-3 elliptic coset `c = g H` to the point `ofQuotient ⟦g⁻¹ • ρ⟧ ∈ X(H)`. -/
def ellipticThreePoint (H : Subgroup SL(2, ℤ)) (c : SL(2, ℤ) ⧸ H) :
    (H.map sl2zToPSL2R).CompactifiedQuotient :=
  Quotient.liftOn' c (fun g ↦ ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ))) fun g₁ g₂ h ↦ by
    apply congrArg ofQuotient
    apply Quotient.sound
    change MulAction.orbitRel (H.map sl2zToPSL2R) ℍ (g₁⁻¹ • UpperHalfPlane.ρ)
      (g₂⁻¹ • UpperHalfPlane.ρ)
    rw [MulAction.orbitRel_apply]
    have hmem : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp h
    refine ⟨⟨sl2zToPSL2R (g₁⁻¹ * g₂), g₁⁻¹ * g₂, hmem, rfl⟩, ?_⟩
    change sl2zToPSL2R (g₁⁻¹ * g₂) • (g₂⁻¹ • UpperHalfPlane.ρ) = g₁⁻¹ • UpperHalfPlane.ρ
    rw [UpperHalfPlane.sl2zToPSL2R_smul, mul_smul, smul_inv_smul]

@[simp]
theorem ellipticTwoPoint_mk (H : Subgroup SL(2, ℤ)) (g : SL(2, ℤ)) :
    ellipticTwoPoint H (g : SL(2, ℤ) ⧸ H) =
      ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I)) := by
  simp [ellipticTwoPoint, QuotientGroup.mk]

@[simp]
theorem ellipticThreePoint_mk (H : Subgroup SL(2, ℤ)) (g : SL(2, ℤ)) :
    ellipticThreePoint H (g : SL(2, ℤ) ⧸ H) =
      ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ)) := by
  simp [ellipticThreePoint, QuotientGroup.mk]

/-- `ellipticTwoPoint H` is injective on `ellipticTwoCosets H` when `-1 ∈ H`. -/
theorem injOn_ellipticTwoPoint {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (hneg : (-1 : SL(2, ℤ)) ∈ H) :
    Set.InjOn (ellipticTwoPoint H) (ellipticTwoCosets H : Set (SL(2, ℤ) ⧸ H)) := by
  intro c₁ hc₁ c₂ hc₂ heq
  induction c₁ using Quotient.inductionOn' with
  | _ g₁ =>
    induction c₂ using Quotient.inductionOn' with
    | _ g₂ =>
      simp only [ellipticTwoPoint_mk] at heq
      have horb := Quotient.exact (ofQuotient_injective_can heq)
      obtain ⟨⟨_, h, hh, rfl⟩, hact⟩ := MulAction.orbitRel_apply.mp horb
      change sl2zToPSL2R h • (g₂⁻¹ • UpperHalfPlane.I) = g₁⁻¹ • UpperHalfPlane.I at hact
      rw [UpperHalfPlane.sl2zToPSL2R_smul] at hact
      have hstab : (g₁ * h * g₂⁻¹) • UpperHalfPlane.I = UpperHalfPlane.I := by
        rw [mul_smul, mul_smul, hact, smul_inv_smul]
      rw [_root_.ModularGroup.stabilizer_I] at hstab
      have hS_in : g₁⁻¹ * ModularGroup.S * g₁ ∈ H := mem_ellipticTwoCosets_iff.mp hc₁
      change (g₁ : SL(2, ℤ) ⧸ H) = (g₂ : SL(2, ℤ) ⧸ H)
      rw [QuotientGroup.eq]
      have hcase : ∀ (u : SL(2, ℤ)), g₁ * h * g₂⁻¹ = u → g₁⁻¹ * u * g₁ ∈ H → g₁⁻¹ * g₂ ∈ H := by
        intro u hu huH
        have : g₁⁻¹ * g₂ = (g₁⁻¹ * u * g₁)⁻¹ * h := by rw [← hu]; group
        exact this ▸ H.mul_mem (H.inv_mem huH) hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hstab
      rcases hstab with h0 | h0 | h0 | h0
      · exact hcase 1 h0 (by simp)
      · exact hcase (-1) h0 (by rw [show g₁⁻¹ * (-1 : SL(2, ℤ)) * g₁ = -1 by simp]; exact hneg)
      · exact hcase ModularGroup.S h0 hS_in
      · exact hcase (-ModularGroup.S) h0 (by
          have : g₁⁻¹ * (-ModularGroup.S) * g₁ =
              (-1 : SL(2, ℤ)) * (g₁⁻¹ * ModularGroup.S * g₁) := by simp [mul_assoc]
          exact this ▸ H.mul_mem hneg hS_in)

/-- `ellipticThreePoint H` is injective on `ellipticThreeCosets H` when `-1 ∈ H`. -/
theorem injOn_ellipticThreePoint {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (hneg : (-1 : SL(2, ℤ)) ∈ H) :
    Set.InjOn (ellipticThreePoint H) (ellipticThreeCosets H : Set (SL(2, ℤ) ⧸ H)) := by
  intro c₁ hc₁ c₂ hc₂ heq
  induction c₁ using Quotient.inductionOn' with
  | _ g₁ =>
    induction c₂ using Quotient.inductionOn' with
    | _ g₂ =>
      simp only [ellipticThreePoint_mk] at heq
      have horb := Quotient.exact (ofQuotient_injective_can heq)
      obtain ⟨⟨_, h, hh, rfl⟩, hact⟩ := MulAction.orbitRel_apply.mp horb
      change sl2zToPSL2R h • (g₂⁻¹ • UpperHalfPlane.ρ) = g₁⁻¹ • UpperHalfPlane.ρ at hact
      rw [UpperHalfPlane.sl2zToPSL2R_smul] at hact
      have hstab : (g₁ * h * g₂⁻¹) • UpperHalfPlane.ρ = UpperHalfPlane.ρ := by
        rw [mul_smul, mul_smul, hact, smul_inv_smul]
      rw [_root_.ModularGroup.stabilizer_ρ] at hstab
      let R : SL(2, ℤ) := (ModularGroup.S * ModularGroup.T)⁻¹
      have hR_in : g₁⁻¹ * R * g₁ ∈ H := mem_ellipticThreeCosets_iff.mp hc₁
      have hTinvS : ModularGroup.T⁻¹ * ModularGroup.S = -R := by
        ext i j; fin_cases i <;> fin_cases j <;> decide
      have hST_eq : ModularGroup.S * ModularGroup.T = R⁻¹ := (inv_inv _).symm
      change (g₁ : SL(2, ℤ) ⧸ H) = (g₂ : SL(2, ℤ) ⧸ H)
      rw [QuotientGroup.eq]
      have hRinv_in : g₁⁻¹ * R⁻¹ * g₁ ∈ H := by
        have : g₁⁻¹ * R⁻¹ * g₁ = (g₁⁻¹ * R * g₁)⁻¹ := by group
        exact this ▸ H.inv_mem hR_in
      have hcase : ∀ (u : SL(2, ℤ)), g₁ * h * g₂⁻¹ = u → g₁⁻¹ * u * g₁ ∈ H → g₁⁻¹ * g₂ ∈ H := by
        intro u hu huH
        have : g₁⁻¹ * g₂ = (g₁⁻¹ * u * g₁)⁻¹ * h := by rw [← hu]; group
        exact this ▸ H.mul_mem (H.inv_mem huH) hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hstab
      rcases hstab with h0 | h0 | h0 | h0 | h0 | h0
      · exact hcase 1 h0 (by simp)
      · exact hcase (-1) h0 (by rw [show g₁⁻¹ * (-1 : SL(2, ℤ)) * g₁ = -1 by simp]; exact hneg)
      · exact hcase R⁻¹ (hST_eq ▸ h0) hRinv_in
      · exact hcase (-R⁻¹) (by rw [← hST_eq]; exact h0) (by
          have : g₁⁻¹ * (-R⁻¹) * g₁ = (-1 : SL(2, ℤ)) * (g₁⁻¹ * R⁻¹ * g₁) := by simp [mul_assoc]
          exact this ▸ H.mul_mem hneg hRinv_in)
      · exact hcase (-R) (hTinvS ▸ h0) (by
          have : g₁⁻¹ * (-R) * g₁ = (-1 : SL(2, ℤ)) * (g₁⁻¹ * R * g₁) := by simp [mul_assoc]
          exact this ▸ H.mul_mem hneg hR_in)
      · exact hcase R (by rw [hTinvS, neg_neg] at h0; exact h0) hR_in

/-! ### 3. Explicit Genus Formula for `X(H)` -/

private def jValI : OnePoint ℂ :=
  TauCeti.ModularGroup.jBiholomorph (ofQuotient (Quotient.mk _ UpperHalfPlane.I))

private def jValρ : OnePoint ℂ :=
  TauCeti.ModularGroup.jBiholomorph (ofQuotient (Quotient.mk _ UpperHalfPlane.ρ))

private lemma jValI_ne_inf : jValI ≠ ∞ := by
  have := jMapToSphere_ofQuotient (H := ⊤) UpperHalfPlane.I
  have h1 : jValI = jMapToSphere ⊤ (ofQuotient (Quotient.mk _ UpperHalfPlane.I)) := by
    rw [jMapToSphere_apply, compactifiedQuotientMap_ofQuotient]; rfl
  rw [h1, this]; exact OnePoint.coe_ne_infty _

private lemma jValρ_ne_inf : jValρ ≠ ∞ := by
  have := jMapToSphere_ofQuotient (H := ⊤) UpperHalfPlane.ρ
  have h1 : jValρ = jMapToSphere ⊤ (ofQuotient (Quotient.mk _ UpperHalfPlane.ρ)) := by
    rw [jMapToSphere_apply, compactifiedQuotientMap_ofQuotient]; rfl
  rw [h1, this]; exact OnePoint.coe_ne_infty _

private lemma jValI_ne_jValρ : jValI ≠ jValρ := by
  intro h
  have hq := ofQuotient_injective_can (TauCeti.ModularGroup.jBiholomorph.injective h)
  obtain ⟨⟨_, g, rfl⟩, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hq)
  induction g using Quotient.inductionOn' with
  | _ g' =>
    have h4 := TauCeti.ModularGroup.card_stabilizer_I
    have h6 := TauCeti.ModularGroup.card_stabilizer_of_orbit_eq_ρ
      (z := UpperHalfPlane.I) (Quotient.sound' ⟨g', by
        change g' • UpperHalfPlane.ρ = UpperHalfPlane.I
        simpa [psl2zToPSL2R_mk, UpperHalfPlane.sl2zToPSL2R_smul] using hg⟩)
    omega

private lemma mem_fiber_jVal_iff (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] (z w : ℍ) :
    jMapToSphere H (ofQuotient (Quotient.mk _ z)) =
        TauCeti.ModularGroup.jBiholomorph (ofQuotient (Quotient.mk _ w)) ↔
      (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' w := by
  rw [jMapToSphere_apply, compactifiedQuotientMap_ofQuotient]
  constructor
  · intro h
    have hq := ofQuotient_injective_can (TauCeti.ModularGroup.jBiholomorph.injective h)
    obtain ⟨⟨_, g, rfl⟩, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hq)
    induction g using Quotient.inductionOn' with
    | _ g' =>
      exact Quotient.sound' ⟨g', by
        change g' • w = z
        simpa [psl2zToPSL2R_mk, UpperHalfPlane.sl2zToPSL2R_smul] using hg⟩
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact' h
    apply congrArg TauCeti.ModularGroup.jBiholomorph
    apply congrArg ofQuotient
    apply Quotient.sound
    change MulAction.orbitRel psl2zToPSL2R.range ℍ z w
    rw [MulAction.orbitRel_apply]
    exact ⟨⟨sl2zToPSL2R g, g, psl2zToPSL2R_mk g⟩, by
      simpa [UpperHalfPlane.sl2zToPSL2R_smul] using hg⟩

private lemma sum_canonicalDivisor_fibI (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (hneg : (-1 : SL(2, ℤ)) ∈ H) (hdeg_j : RiemannSurface.degree (jMapToSphere H) = H.index) :
    2 * ∑ x ∈ ((jMapToSphere H).finite_fiber jValI).toFinset,
        (canonicalDivisor H).coeff (pointPlaceEquiv H x) =
      (H.index : ℤ) - ((ellipticTwoCosets H).card : ℤ) := by
  classical
  let β := jMapToSphere H
  let fibI : Finset (H.map sl2zToPSL2R).CompactifiedQuotient := (β.finite_fiber jValI).toFinset
  let E2_pts : Finset (H.map sl2zToPSL2R).CompactifiedQuotient :=
    (ellipticTwoCosets H).image (ellipticTwoPoint H)
  have hE2_card : E2_pts.card = (ellipticTwoCosets H).card :=
    Finset.card_image_of_injOn (injOn_ellipticTwoPoint hneg)
  have hE2_sub : E2_pts ⊆ fibI := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
    induction c using Quotient.inductionOn' with
    | _ g =>
      simp only [fibI, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, β,
        ellipticTwoPoint_mk, jValI]
      exact (mem_fiber_jVal_iff H (g⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I).mpr
        (Quotient.sound' ⟨g⁻¹, rfl⟩)
  have hdegI : ∑ x ∈ fibI, (localMultiplicity β x : ℤ) = (H.index : ℤ) := by
    rw [← Nat.cast_sum, ← RiemannSurface.degree_eq_fiber_sum β jValI, hdeg_j]
  have hE2_sum : ∑ x ∈ fibI, (if x ∈ E2_pts then (1 : ℤ) else 0) =
      ((ellipticTwoCosets H).card : ℤ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hE2_sub, hE2_card]
  change 2 * ∑ x ∈ fibI, (canonicalDivisor H).coeff (pointPlaceEquiv H x) = _
  rw [Finset.mul_sum, ← hdegI, ← hE2_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  cases x with
  | ofCusp C =>
    exfalso
    simp only [fibI, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, β,
      jMapToSphere_ofCusp] at hx
    exact jValI_ne_inf hx.symm
  | ofQuotient p =>
    induction p using Quotient.inductionOn with
    | _ z =>
      rw [coeff_canonicalDivisor_ofQuotient]
      have hzI : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) =
          Quotient.mk'' UpperHalfPlane.I := by
        simp only [fibI, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, β,
          jValI] at hx
        exact (mem_fiber_jVal_iff H z UpperHalfPlane.I).mp hx
      obtain ⟨g₀, hg₀⟩ := Quotient.exact' hzI
      let g : SL(2, ℤ) := g₀⁻¹
      have hz_eq : z = g⁻¹ • UpperHalfPlane.I := by
        change g₀ • UpperHalfPlane.I = z at hg₀
        simpa [g] using hg₀.symm
      subst hz_eq
      have hmul := localMultiplicity_jMapToSphere_mul_natCard_stabilizer H (g⁻¹ • UpperHalfPlane.I)
      have hell : TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' (g⁻¹ • UpperHalfPlane.I)) =
          2 := by
        rw [hzI, TauCeti.ModularGroup.ellipticOrder_I]
      rw [hell] at hmul
      by_cases hmem : (g : SL(2, ℤ) ⧸ H) ∈ ellipticTwoCosets H
      · have hxE2 : ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I)) ∈ E2_pts :=
          Finset.mem_image.mpr ⟨(g : SL(2, ℤ) ⧸ H), hmem, ellipticTwoPoint_mk H g⟩
        have hst2 := (natCard_stabilizer_I_eq_two_iff hneg g).mpr hmem
        rw [hst2] at hmul
        have hm1 : localMultiplicity β (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I))) =
            1 := by
          dsimp only [β]; omega
        simp only [hxE2, ↓reduceIte, hm1, β]; norm_num
      · have hxE2 : ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I)) ∉ E2_pts := by
          intro hmem'
          obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hmem'
          induction c using Quotient.inductionOn' with
          | _ g' =>
            rw [ellipticTwoPoint_mk] at heq
            obtain ⟨⟨_, h, hh, rfl⟩, hact⟩ :=
              MulAction.orbitRel_apply.mp (Quotient.exact (ofQuotient_injective_can heq))
            have hcard_eq : Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R)
                  (g⁻¹ • UpperHalfPlane.I)) =
                Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R) (g'⁻¹ • UpperHalfPlane.I)) := by
              let hH : H.map sl2zToPSL2R := ⟨sl2zToPSL2R h, h, hh, rfl⟩
              rw [← (hact : hH • (g⁻¹ • UpperHalfPlane.I) = g'⁻¹ • UpperHalfPlane.I)]
              exact Nat.card_congr
                { toFun := fun x ↦ ⟨hH * x.1 * hH⁻¹, by
                    change (hH * x.1 * hH⁻¹) • _ = _; rw [mul_smul, mul_smul, inv_smul_smul, x.2]⟩
                  invFun := fun y ↦ ⟨hH⁻¹ * y.1 * hH, by
                    change (hH⁻¹ * y.1 * hH) • _ = _; rw [mul_smul, mul_smul, y.2, inv_smul_smul]⟩
                  left_inv := fun x ↦ Subtype.ext (by group)
                  right_inv := fun y ↦ Subtype.ext (by group) }
            rw [(natCard_stabilizer_I_eq_two_iff hneg g').mpr hc] at hcard_eq
            exact hmem ((natCard_stabilizer_I_eq_two_iff hneg g).mp hcard_eq)
        have hst_ne2 : Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R)
            (g⁻¹ • UpperHalfPlane.I)) ≠ 2 :=
          fun h ↦ hmem ((natCard_stabilizer_I_eq_two_iff hneg g).mp h)
        have hm2 : localMultiplicity β (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.I))) =
            2 := by
          rcases (Nat.dvd_prime Nat.prime_two).mp (⟨_, hmul.symm⟩ : _ ∣ 2) with h1 | h2
          · rw [h1, one_mul] at hmul; exact (hst_ne2 hmul).elim
          · exact h2
        simp only [hxE2, ↓reduceIte, hm2, β]; norm_num

private lemma sum_canonicalDivisor_fibρ (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (hneg : (-1 : SL(2, ℤ)) ∈ H) (hdeg_j : RiemannSurface.degree (jMapToSphere H) = H.index) :
    3 * ∑ x ∈ ((jMapToSphere H).finite_fiber jValρ).toFinset,
        (canonicalDivisor H).coeff (pointPlaceEquiv H x) =
      2 * ((H.index : ℤ) - ((ellipticThreeCosets H).card : ℤ)) := by
  classical
  let β := jMapToSphere H
  let fibρ : Finset (H.map sl2zToPSL2R).CompactifiedQuotient := (β.finite_fiber jValρ).toFinset
  let E3_pts : Finset (H.map sl2zToPSL2R).CompactifiedQuotient :=
    (ellipticThreeCosets H).image (ellipticThreePoint H)
  have hE3_card : E3_pts.card = (ellipticThreeCosets H).card :=
    Finset.card_image_of_injOn (injOn_ellipticThreePoint hneg)
  have hE3_sub : E3_pts ⊆ fibρ := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
    induction c using Quotient.inductionOn' with
    | _ g =>
      simp only [fibρ, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, β,
        ellipticThreePoint_mk, jValρ]
      exact (mem_fiber_jVal_iff H (g⁻¹ • UpperHalfPlane.ρ) UpperHalfPlane.ρ).mpr
        (Quotient.sound' ⟨g⁻¹, rfl⟩)
  have hdegρ : ∑ x ∈ fibρ, (localMultiplicity β x : ℤ) = (H.index : ℤ) := by
    rw [← Nat.cast_sum, ← RiemannSurface.degree_eq_fiber_sum β jValρ, hdeg_j]
  have hE3_sum : ∑ x ∈ fibρ, (if x ∈ E3_pts then (1 : ℤ) else 0) =
      ((ellipticThreeCosets H).card : ℤ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hE3_sub, hE3_card]
  change 3 * ∑ x ∈ fibρ, (canonicalDivisor H).coeff (pointPlaceEquiv H x) = _
  rw [Finset.mul_sum, ← hdegρ, ← hE3_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  cases x with
  | ofCusp C =>
    exfalso
    simp only [fibρ, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, β,
      jMapToSphere_ofCusp] at hx
    exact jValρ_ne_inf hx.symm
  | ofQuotient p =>
    induction p using Quotient.inductionOn with
    | _ z =>
      rw [coeff_canonicalDivisor_ofQuotient]
      have hzρ : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) =
          Quotient.mk'' UpperHalfPlane.ρ := by
        simp only [fibρ, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, β,
          jValρ] at hx
        exact (mem_fiber_jVal_iff H z UpperHalfPlane.ρ).mp hx
      obtain ⟨g₀, hg₀⟩ := Quotient.exact' hzρ
      let g : SL(2, ℤ) := g₀⁻¹
      have hz_eq : z = g⁻¹ • UpperHalfPlane.ρ := by
        change g₀ • UpperHalfPlane.ρ = z at hg₀
        simpa [g] using hg₀.symm
      subst hz_eq
      have hmul := localMultiplicity_jMapToSphere_mul_natCard_stabilizer H (g⁻¹ • UpperHalfPlane.ρ)
      have hell : TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' (g⁻¹ • UpperHalfPlane.ρ)) =
          3 := by rw [hzρ, TauCeti.ModularGroup.ellipticOrder_ρ]
      rw [hell] at hmul
      by_cases hmem : (g : SL(2, ℤ) ⧸ H) ∈ ellipticThreeCosets H
      · have hxE3 : ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ)) ∈ E3_pts :=
          Finset.mem_image.mpr ⟨(g : SL(2, ℤ) ⧸ H), hmem, ellipticThreePoint_mk H g⟩
        have hst3 := (natCard_stabilizer_rho_eq_three_iff hneg g).mpr hmem
        rw [hst3] at hmul
        have hm1 : localMultiplicity β (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ))) =
            1 := by dsimp only [β]; omega
        simp only [hxE3, ↓reduceIte, hm1, β]; norm_num
      · have hxE3 : ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ)) ∉ E3_pts := by
          intro hmem'
          obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hmem'
          induction c using Quotient.inductionOn' with
          | _ g' =>
            rw [ellipticThreePoint_mk] at heq
            obtain ⟨⟨_, h, hh, rfl⟩, hact⟩ :=
              MulAction.orbitRel_apply.mp (Quotient.exact (ofQuotient_injective_can heq))
            have hcard_eq : Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R)
                  (g⁻¹ • UpperHalfPlane.ρ)) =
                Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R) (g'⁻¹ • UpperHalfPlane.ρ)) := by
              let hH : H.map sl2zToPSL2R := ⟨sl2zToPSL2R h, h, hh, rfl⟩
              rw [← (hact : hH • (g⁻¹ • UpperHalfPlane.ρ) = g'⁻¹ • UpperHalfPlane.ρ)]
              exact Nat.card_congr
                { toFun := fun x ↦ ⟨hH * x.1 * hH⁻¹, by
                    change (hH * x.1 * hH⁻¹) • _ = _; rw [mul_smul, mul_smul, inv_smul_smul, x.2]⟩
                  invFun := fun y ↦ ⟨hH⁻¹ * y.1 * hH, by
                    change (hH⁻¹ * y.1 * hH) • _ = _; rw [mul_smul, mul_smul, y.2, inv_smul_smul]⟩
                  left_inv := fun x ↦ Subtype.ext (by group)
                  right_inv := fun y ↦ Subtype.ext (by group) }
            rw [(natCard_stabilizer_rho_eq_three_iff hneg g').mpr hc] at hcard_eq
            exact hmem ((natCard_stabilizer_rho_eq_three_iff hneg g).mp hcard_eq)
        have hst_ne3 : Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R)
            (g⁻¹ • UpperHalfPlane.ρ)) ≠ 3 :=
          fun h ↦ hmem ((natCard_stabilizer_rho_eq_three_iff hneg g).mp h)
        have hm3 : localMultiplicity β (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ))) =
            3 := by
          have hdvd : localMultiplicity β (ofQuotient (Quotient.mk _ (g⁻¹ • UpperHalfPlane.ρ))) ∣
              3 := ⟨_, hmul.symm⟩
          rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
          · rw [h1, one_mul] at hmul; exact (hst_ne3 hmul).elim
          · exact h3
        simp only [hxE3, ↓reduceIte, hm3, β]; norm_num

/-- **Explicit Genus Formula** for `X(H)` (`-1 ∈ H`, `[H.FiniteIndex]`):
`12 * (1 - genus(X(H))) = -H.index + 3 * ν₂(H) + 4 * ν₃(H) + 6 * ν_∞(H)`. -/
theorem twelve_mul_one_sub_genus (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (hneg : (-1 : SL(2, ℤ)) ∈ H) :
    12 * (1 - (genus ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) : ℤ)) =
      -(H.index : ℤ) +
        3 * ((ellipticTwoCosets H).card : ℤ) +
        4 * ((ellipticThreeCosets H).card : ℤ) +
        6 * (Nat.card (H.map sl2zToPSL2R).CuspOrbit : ℤ) := by
  classical
  have hwc : H.withCenter = H := by
    rw [Subgroup.withCenter_eq_self_iff]
    intro c hc
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hc with rfl | rfl
    · exact H.one_mem
    · exact hneg
  have hdeg_j : RiemannSurface.degree (jMapToSphere H) = H.index := by
    rw [degree_jMapToSphere H, hwc]
  let β := jMapToSphere H
  let fibI : Finset (H.map sl2zToPSL2R).CompactifiedQuotient := (β.finite_fiber jValI).toFinset
  let fibρ : Finset (H.map sl2zToPSL2R).CompactifiedQuotient := (β.finite_fiber jValρ).toFinset
  let fibInf : Finset (H.map sl2zToPSL2R).CompactifiedQuotient := (β.finite_fiber ∞).toFinset
  have hfibInf_eq : fibInf = Finset.univ.image (ofCusp (Γ := H.map sl2zToPSL2R)) := by
    ext x
    simp only [fibInf, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_image, Finset.mem_univ, true_and, β]
    cases x with
    | ofQuotient p =>
      induction p using Quotient.inductionOn with
      | _ z =>
        simp only [jMapToSphere_ofQuotient, OnePoint.coe_ne_infty, false_iff, not_exists]
        intro C h; exact ofQuotient_ne_ofCusp_can h.symm
    | ofCusp C => exact ⟨fun _ ↦ ⟨C, rfl⟩, fun _ ↦ jMapToSphere_ofCusp H C⟩
  let W := canonicalDivisor H
  have hW_deg : W.degree = 2 * (genus ℂ
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) : ℤ) - 2 :=
    (isRiemannRochDivisor_canonicalDivisor H).degree_eq
      (isFunctionField_meromorphicFunction H) (isIntegrallyClosedIn_meromorphicFunction H)
  let S_pts : Finset (H.map sl2zToPSL2R).CompactifiedQuotient := fibI ∪ fibρ ∪ fibInf
  have hsupp : W.support ⊆ S_pts.image (pointPlaceEquiv H) := by
    intro P hP
    obtain ⟨x, rfl⟩ := (pointPlaceEquiv H).surjective P
    refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
    by_contra hx
    have hW0 : W.coeff (pointPlaceEquiv H x) = 0 := by
      cases x with
      | ofCusp C =>
        exfalso; apply hx
        refine Finset.mem_union_right _ ?_
        rw [hfibInf_eq]; exact Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩
      | ofQuotient p =>
        induction p using Quotient.inductionOn with
        | _ z =>
          rw [coeff_canonicalDivisor_ofQuotient]
          have hnotI : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
              Quotient.mk'' UpperHalfPlane.I := fun h ↦ hx <|
            Finset.mem_union_left _ (Finset.mem_union_left _ (by
              simp only [fibI, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, β,
                jValI]
              exact (mem_fiber_jVal_iff H z UpperHalfPlane.I).mpr h))
          have hnotρ : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
              Quotient.mk'' UpperHalfPlane.ρ := fun h ↦ hx <|
            Finset.mem_union_left _ (Finset.mem_union_right _ (by
              simp only [fibρ, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, β,
                jValρ]
              exact (mem_fiber_jVal_iff H z UpperHalfPlane.ρ).mpr h))
          have hmul := localMultiplicity_jMapToSphere_mul_natCard_stabilizer H z
          have hell : TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' z) = 1 := by
            rw [TauCeti.ModularGroup.ellipticOrder_mk]
            exact TauCeti.ModularGroup.card_stabilizer_psl_eq_one_of_orbit_ne_I_of_orbit_ne_ρ
              z hnotI hnotρ
          rw [hell] at hmul
          have h1 : localMultiplicity (jMapToSphere H) (ofQuotient (Quotient.mk _ z)) = 1 :=
            Nat.eq_one_of_mul_eq_one_right hmul
          omega
    exact (Finsupp.mem_support_iff.mp hP) hW0
  have hdeg_sum : W.degree = ∑ x ∈ S_pts, W.coeff (pointPlaceEquiv H x) := by
    rw [Divisor.degree_eq_sum_support]
    have hsub : ∑ P ∈ W.support, W P * (P.degree : ℤ) =
        ∑ P ∈ S_pts.image (pointPlaceEquiv H), W P * (P.degree : ℤ) :=
      Finset.sum_subset hsupp fun P _ hP ↦ by
        rw [Finsupp.notMem_support_iff.mp hP, zero_mul]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ (pointPlaceEquiv H).injective h)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [(pointPlaceEquiv H x).degree_eq_one_of_isAlgClosed_of_isFunctionField
      (isFunctionField_meromorphicFunction H), Nat.cast_one, mul_one]
    rfl
  have hdisj_I_ρ : Disjoint fibI fibρ := by
    rw [Finset.disjoint_left]
    intro x hxI hxρ
    simp only [fibI, fibρ, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
      at hxI hxρ
    exact jValI_ne_jValρ (hxI.symm.trans hxρ)
  have hdisj_Iρ_Inf : Disjoint (fibI ∪ fibρ) fibInf := by
    rw [Finset.disjoint_left]
    intro x hx hxInf
    simp only [fibI, fibρ, fibInf, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_preimage,
      Set.mem_singleton_iff] at hx hxInf
    rcases hx with hxI | hxρ
    · exact jValI_ne_inf (hxI.symm.trans hxInf)
    · exact jValρ_ne_inf (hxρ.symm.trans hxInf)
  rw [Finset.sum_union hdisj_Iρ_Inf, Finset.sum_union hdisj_I_ρ] at hdeg_sum
  have hsum_Inf : ∑ x ∈ fibInf, W.coeff (pointPlaceEquiv H x) =
      -(H.index : ℤ) - (Nat.card (H.map sl2zToPSL2R).CuspOrbit : ℤ) := by
    rw [hfibInf_eq, Finset.sum_image (fun _ _ _ _ h ↦ ofCusp_injective_can h)]
    have hterm : ∀ C : (H.map sl2zToPSL2R).CuspOrbit,
        W.coeff (pointPlaceEquiv H (ofCusp C)) = -(cuspWidth H C : ℤ) - 1 := fun C ↦ by
      rw [coeff_canonicalDivisor_ofCusp, ← cuspWidth_eq_localMultiplicity]
    simp_rw [hterm, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
    have hcw : (∑ C : (H.map sl2zToPSL2R).CuspOrbit, (cuspWidth H C : ℤ)) = (H.index : ℤ) := by
      rw [← Nat.cast_sum, sum_cuspWidth_eq_index_withCenter H, hwc]
    linarith
  have hsum_I := sum_canonicalDivisor_fibI H hneg hdeg_j
  have hsum_ρ := sum_canonicalDivisor_fibρ H hneg hdeg_j
  linarith

/-! ### 4. Vanishing Orders of `E₄` and `E₆` and the Canonical Weight-2 Quotient -/

private lemma qExpansionOrderAtCusp_E4 (w : ℕ) :
    TauCeti.qExpansionOrderAtCusp (w : ℝ) (E₄ : ℍ → ℂ) = 0 := by
  have hper1 : Function.Periodic ((E₄ : ℍ → ℂ) ∘ ofComplex) (1 : ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL
  have h1 : TauCeti.qExpansionOrderAtCusp 1 (E₄ : ℍ → ℂ) = 0 := by
    have hana : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (E₄ : ℍ → ℂ)) 0 :=
      UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper1
        E₄.holo' (ModularFormClass.bdd_at_infty E₄)
    rw [TauCeti.qExpansionOrderAtCusp_eq_analyticOrderAt hana]
    have hne : UpperHalfPlane.cuspFunction 1 (E₄ : ℍ → ℂ) 0 ≠ 0 := by
      have hc := EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
      have h0 : UpperHalfPlane.cuspFunction 1 (E₄ : ℍ → ℂ) 0 = 1 := by
        simpa [UpperHalfPlane.qExpansion_coeff] using hc
      rw [h0]; exact one_ne_zero
    rw [hana.analyticOrderAt_eq_zero.mpr hne]; rfl
  have hmul := TauCeti.qExpansionOrderAtCusp_nat_mul (m := w) (h := 1)
    (g := (E₄ : ℍ → ℂ)) one_pos hper1 (ModularFormClass.bdd_at_infty E₄) E₄.holo'
  simpa [h1] using hmul

private lemma qExpansionOrderAtCusp_E6 (w : ℕ) :
    TauCeti.qExpansionOrderAtCusp (w : ℝ) (E₆ : ℍ → ℂ) = 0 := by
  have hper1 : Function.Periodic ((E₆ : ℍ → ℂ) ∘ ofComplex) (1 : ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL
  have h1 : TauCeti.qExpansionOrderAtCusp 1 (E₆ : ℍ → ℂ) = 0 := by
    have hana : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (E₆ : ℍ → ℂ)) 0 :=
      UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper1
        E₆.holo' (ModularFormClass.bdd_at_infty E₆)
    rw [TauCeti.qExpansionOrderAtCusp_eq_analyticOrderAt hana]
    have hne : UpperHalfPlane.cuspFunction 1 (E₆ : ℍ → ℂ) 0 ≠ 0 := by
      have hc := EisensteinSeries.E_qExpansion_coeff_zero (k := 6) (by norm_num) ⟨3, rfl⟩
      have h0 : UpperHalfPlane.cuspFunction 1 (E₆ : ℍ → ℂ) 0 = 1 := by
        simpa [UpperHalfPlane.qExpansion_coeff] using hc
      rw [h0]; exact one_ne_zero
    rw [hana.analyticOrderAt_eq_zero.mpr hne]; rfl
  have hmul := TauCeti.qExpansionOrderAtCusp_nat_mul (m := w) (h := 1)
    (g := (E₆ : ℍ → ℂ)) one_pos hper1 (ModularFormClass.bdd_at_infty E₆) E₆.holo'
  simpa [h1] using hmul

private lemma orderOfVanishingAt_E4_spec (z : ℍ) :
    ((Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) =
        Quotient.mk'' UpperHalfPlane.ρ →
      TauCeti.orderOfVanishingAt (E₄ : ℍ → ℂ) z = 1) ∧
    ((Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
        Quotient.mk'' UpperHalfPlane.ρ →
      TauCeti.orderOfVanishingAt (E₄ : ℍ → ℂ) z = 0) := by
  have hne : (E₄ : ℍ → ℂ) ≠ 0 := fun h ↦
    EisensteinSeries.E_ne_zero (k := 4) (by norm_num) ⟨2, rfl⟩ (DFunLike.ext' h)
  have hval := TauCeti.ModularForm.valence_formula_weighted E₄ hne
  have hq0_1 : TauCeti.qExpansionOrderAtCusp 1 (E₄ : ℍ → ℂ) = 0 := by
    simpa using qExpansionOrderAtCusp_E4 1
  rw [hq0_1, Int.cast_zero, add_zero] at hval
  have hq0 : ∀ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
      q ≠ Quotient.mk'' UpperHalfPlane.ρ →
        TauCeti.ModularForm.orderOfVanishingOnOrbit E₄ q = 0 := by
    intro q hqρ
    have hle : TauCeti.ModularGroup.ellipticOrder q ≤ 2 := by
      induction q using Quotient.inductionOn' with
      | _ w =>
        by_cases hwI : (Quotient.mk'' w : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) =
            Quotient.mk'' UpperHalfPlane.I
        · rw [hwI, TauCeti.ModularGroup.ellipticOrder_I]
        · rw [TauCeti.ModularGroup.ellipticOrder_mk,
            TauCeti.ModularGroup.card_stabilizer_psl_eq_one_of_orbit_ne_I_of_orbit_ne_ρ w hwI hqρ]
          omega
    exact TauCeti.ModularForm.orderOfVanishingOnOrbit_eq_zero_of_weight_mul_ellipticOrder_lt_twelve
      E₄ (by omega)
  have hsingle : (∑ᶠ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
      TauCeti.ModularForm.weightedOrderOfVanishingOnOrbit E₄ q) =
      TauCeti.ModularForm.weightedOrderOfVanishingOnOrbit E₄ (Quotient.mk'' UpperHalfPlane.ρ) := by
    rw [finsum_eq_single _ (Quotient.mk'' UpperHalfPlane.ρ)]
    intro q hq
    rw [TauCeti.ModularForm.weightedOrderOfVanishingOnOrbit_def, hq0 q hq]; simp
  rw [hsingle, TauCeti.ModularForm.weightedOrderOfVanishingOnOrbit_ρ] at hval
  have hρ1 : TauCeti.ModularForm.orderOfVanishingOnOrbit E₄
      (Quotient.mk'' UpperHalfPlane.ρ) = 1 := by
    rw [TauCeti.ModularForm.orderOfVanishingOnOrbit_mk]
    have : (TauCeti.orderOfVanishingAt (E₄ : ℍ → ℂ) UpperHalfPlane.ρ : ℚ) = 1 := by linarith
    exact_mod_cast this
  rw [← TauCeti.ModularForm.orderOfVanishingOnOrbit_mk E₄ z]
  exact ⟨fun h ↦ by rw [h, hρ1], fun h ↦ hq0 _ h⟩

private lemma orderOfVanishingAt_E6_spec (z : ℍ) :
    ((Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) =
        Quotient.mk'' UpperHalfPlane.I →
      TauCeti.orderOfVanishingAt (E₆ : ℍ → ℂ) z = 1) ∧
    ((Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
        Quotient.mk'' UpperHalfPlane.I →
      TauCeti.orderOfVanishingAt (E₆ : ℍ → ℂ) z = 0) := by
  have hne : (E₆ : ℍ → ℂ) ≠ 0 := fun h ↦
    EisensteinSeries.E_ne_zero (k := 6) (by norm_num) ⟨3, rfl⟩ (DFunLike.ext' h)
  have hval := TauCeti.ModularForm.valence_formula_weighted E₆ hne
  have hq0_1 : TauCeti.qExpansionOrderAtCusp 1 (E₆ : ℍ → ℂ) = 0 := by
    simpa using qExpansionOrderAtCusp_E6 1
  rw [hq0_1, Int.cast_zero, add_zero] at hval
  have hnotI : ∀ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ,
      q ≠ Quotient.mk'' UpperHalfPlane.I → q ≠ Quotient.mk'' UpperHalfPlane.ρ →
        TauCeti.ModularForm.orderOfVanishingOnOrbit E₆ q = 0 := by
    intro q hqI hqρ
    have he1 : TauCeti.ModularGroup.ellipticOrder q = 1 := by
      induction q using Quotient.inductionOn' with
      | _ w =>
        rw [TauCeti.ModularGroup.ellipticOrder_mk]
        exact TauCeti.ModularGroup.card_stabilizer_psl_eq_one_of_orbit_ne_I_of_orbit_ne_ρ w hqI hqρ
    exact TauCeti.ModularForm.orderOfVanishingOnOrbit_eq_zero_of_weight_mul_ellipticOrder_lt_twelve
      E₆ (by omega)
  have hne0 : (∑ᶠ q : TauCeti.ModularForm.NonEllipticOrbit,
      TauCeti.ModularForm.orderOfVanishingOnOrbit E₆ q.1) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun q ↦ hnotI q.1 q.2.1 q.2.2
  rw [TauCeti.ModularForm.finsum_weightedOrderOfVanishingOnOrbit_eq_finsum_nonElliptic_add_elliptic,
    hne0, Int.cast_zero, zero_add] at hval
  have hlin : 3 * TauCeti.orderOfVanishingAt (E₆ : ℍ → ℂ) UpperHalfPlane.I +
      2 * TauCeti.orderOfVanishingAt (E₆ : ℍ → ℂ) UpperHalfPlane.ρ = 3 := by
    have : (3 * TauCeti.orderOfVanishingAt (E₆ : ℍ → ℂ) UpperHalfPlane.I +
        2 * TauCeti.orderOfVanishingAt (E₆ : ℍ → ℂ) UpperHalfPlane.ρ : ℚ) = 3 := by linarith
    exact_mod_cast this
  have hI0 := TauCeti.orderOfVanishingAt_nonneg (ModularFormClass.holo E₆) UpperHalfPlane.I
  have hρ0' := TauCeti.orderOfVanishingAt_nonneg (ModularFormClass.holo E₆) UpperHalfPlane.ρ
  have hI1 : TauCeti.ModularForm.orderOfVanishingOnOrbit E₆
      (Quotient.mk'' UpperHalfPlane.I) = 1 := by
    rw [TauCeti.ModularForm.orderOfVanishingOnOrbit_mk]; omega
  have hρ0 : TauCeti.ModularForm.orderOfVanishingOnOrbit E₆
      (Quotient.mk'' UpperHalfPlane.ρ) = 0 := by
    rw [TauCeti.ModularForm.orderOfVanishingOnOrbit_mk]; omega
  rw [← TauCeti.ModularForm.orderOfVanishingOnOrbit_mk E₆ z]
  refine ⟨fun hI ↦ by rw [hI, hI1], fun hI ↦ ?_⟩
  by_cases hρ : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) =
      Quotient.mk'' UpperHalfPlane.ρ
  · rw [hρ, hρ0]
  · exact hnotI _ hI hρ

/-- Weight-14 level-1 modular form `E₄² · E₆`, restricted to `Γ`. -/
private def canonicalFormNum (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    ModularForm (Γ.map (mapGL ℝ)) 14 :=
  let f14 : ModularForm 𝒮ℒ 14 :=
    ModularForm.mcast (show 8 + 6 = 14 by decide)
      ((ModularForm.mcast (show 2 * 4 = 8 by decide) (E₄.pow 2) : ModularForm 𝒮ℒ 8).mul E₆)
  { toFun := f14
    slash_action_eq' := fun γ hγ ↦ by
      rcases hγ with ⟨g, -, rfl⟩
      exact f14.slash_action_eq' (mapGL ℝ g) ⟨g, rfl⟩
    holo' := f14.holo'
    bdd_at_cusps' := fun {c} hc ↦ by
      have hSL : IsCusp c 𝒮ℒ :=
        (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ.map (mapGL ℝ))).mp hc
      exact f14.bdd_at_cusps' hSL }

private lemma canonicalFormNum_apply (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (z : ℍ) :
    canonicalFormNum Γ z = E₄ z ^ 2 * E₆ z := rfl

private lemma canonicalFormNum_ne_zero (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    canonicalFormNum Γ ≠ 0 := by
  intro h0
  let z₀ : ℍ := ⟨2 * Complex.I, by simp⟩
  have hfd : z₀ ∈ ModularGroup.fd := ⟨by simp [z₀, Complex.normSq_apply]; norm_num, by simp [z₀]⟩
  have hnotI : (Quotient.mk'' z₀ : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
      Quotient.mk'' UpperHalfPlane.I := fun h ↦ by
    have him := congrArg UpperHalfPlane.im ((TauCeti.ModularGroup.orbit_mk_eq_I_iff hfd).mp h)
    simp [z₀, UpperHalfPlane.I] at him
  have hnotρ : (Quotient.mk'' z₀ : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
      Quotient.mk'' UpperHalfPlane.ρ := fun h ↦ by
    rcases (TauCeti.ModularGroup.orbit_mk_eq_ρ_iff hfd).mp h with h1 | h2 <;>
    · have hre := congrArg UpperHalfPlane.re ‹_›
      simp [z₀, UpperHalfPlane.ρ] at hre; norm_num at hre
  have h4ne : E₄ z₀ ≠ 0 :=
    (TauCeti.orderOfVanishingAt_eq_zero_iff E₄.holo' (fun h ↦
      EisensteinSeries.E_ne_zero (k := 4) (by norm_num) ⟨2, rfl⟩ (DFunLike.ext' h))).mp
      ((orderOfVanishingAt_E4_spec z₀).2 hnotρ)
  have h6ne : E₆ z₀ ≠ 0 :=
    (TauCeti.orderOfVanishingAt_eq_zero_iff E₆.holo' (fun h ↦
      EisensteinSeries.E_ne_zero (k := 6) (by norm_num) ⟨3, rfl⟩ (DFunLike.ext' h))).mp
      ((orderOfVanishingAt_E6_spec z₀).2 hnotI)
  have hz0 : canonicalFormNum Γ z₀ = 0 := by rw [h0]; rfl
  rw [canonicalFormNum_apply] at hz0
  exact mul_ne_zero (pow_ne_zero 2 h4ne) h6ne hz0

private def mulDelta {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (e : ModularForm (Γ.map (mapGL ℝ)) 2) :
    ModularForm (Γ.map (mapGL ℝ)) 14 :=
  ModularForm.mcast (show 2 + 12 = 14 by decide) (e.mul
    { toFun := ModularForm.discriminant
      slash_action_eq' := fun γ hγ ↦ by
        rcases hγ with ⟨g, -, rfl⟩
        exact CuspForm.discriminant.slash_action_eq' (mapGL ℝ g) ⟨g, rfl⟩
      holo' := CuspForm.discriminant.holo'
      bdd_at_cusps' := fun {c} hc ↦ by
        have hSL : IsCusp c 𝒮ℒ :=
          (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ.map (mapGL ℝ))).mp hc
        exact fun g hg ↦ (CuspForm.discriminant.zero_at_cusps' hSL g hg).isBoundedAtImInfty })

private lemma mulDelta_apply {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (e : ModularForm (Γ.map (mapGL ℝ)) 2) (z : ℍ) :
    mulDelta e z = e z * ModularForm.discriminant z := rfl

private lemma mulDelta_ne_zero {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {e : ModularForm (Γ.map (mapGL ℝ)) 2} (he : e ≠ 0) :
    mulDelta e ≠ 0 := fun h0 ↦ he <| by
  ext z
  have hz : mulDelta e z = 0 := by rw [h0]; rfl
  rw [mulDelta_apply] at hz
  exact (mul_eq_zero.mp hz).resolve_right (ModularForm.discriminant_ne_zero z)

/-- The canonical weight-2 meromorphic quotient `E₄² · E₆ / (e · Δ)` on `X(Γ)` for a nonzero
reference modular form `e ∈ M_2(Γ)`. -/
def canonicalQuot {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3)
    (e : ModularForm (Γ.map (mapGL ℝ)) 2) :
    MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient :=
  quotMeromorphic hΓ (canonicalFormNum Γ) (mulDelta e)

theorem canonicalQuot_ne_zero {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3)
    {e : ModularForm (Γ.map (mapGL ℝ)) 2} (he : e ≠ 0) :
    canonicalQuot hΓ e ≠ 0 :=
  (quotMeromorphic_eq_zero_iff hΓ (mulDelta_ne_zero he)).not.mpr (canonicalFormNum_ne_zero Γ)

theorem canonicalQuot_ofQuotient_of_ne_zero {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3)
    (e : ModularForm (Γ.map (mapGL ℝ)) 2) {z : ℍ} (hez : e z ≠ 0) :
    canonicalQuot hΓ e (ofQuotient (Quotient.mk _ z)) =
      ((E₄ z ^ 2 * E₆ z / (e z * ModularForm.discriminant z) : ℂ) : OnePoint ℂ) := by
  have hne : mulDelta e z ≠ 0 := mul_ne_zero hez (ModularForm.discriminant_ne_zero z)
  rw [canonicalQuot, quotMeromorphic_ofQuotient_of_ne_zero hΓ _ _ hne,
    canonicalFormNum_apply, mulDelta_apply]

/-- **Canonical Weight-2 Divisor Identity**: on `X(Γ)` (`Γ ≤ Γ(3)`), for any nonzero `e ∈ M_2(Γ)`,
`D_e + div(canonicalQuot hΓ e) - cuspDivisor Γ = canonicalDivisor Γ`. -/
theorem divisor_canonicalQuot_eq {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3)
    {e : ModularForm (Γ.map (mapGL ℝ)) 2} (he : e ≠ 0) :
    divisorOfModularForm hΓ (by omega) e he +
        Divisor.principal (isFunctionField_meromorphicFunction Γ)
          (Units.mk0 (canonicalQuot hΓ e) (canonicalQuot_ne_zero hΓ he)) -
        cuspDivisor Γ =
      canonicalDivisor Γ := by
  ext P
  obtain ⟨x, rfl⟩ := (pointPlaceEquiv Γ).surjective P
  rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
  cases x with
  | ofQuotient p =>
    induction p using Quotient.inductionOn with
    | _ z =>
      rw [coeff_divisorOfModularForm_ofQuotient hΓ (by omega) e he z,
        coeff_cuspDivisor_ofQuotient, sub_zero, coeff_canonicalDivisor_ofQuotient,
        localMultiplicity_jMapToSphere_ofQuotient_of_gamma3 hΓ z]
      have hord := pointPlaceEquiv_ord Γ (ofQuotient (Quotient.mk _ z))
        (canonicalQuot_ne_zero hΓ he)
      rw [canonicalQuot, order_quotMeromorphic_ofQuotient hΓ (canonicalFormNum_ne_zero Γ)
        (mulDelta_ne_zero he) z] at hord
      have hint : (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ z))).ord (canonicalQuot hΓ e) =
          (TauCeti.orderOfVanishingAt (canonicalFormNum Γ : ℍ → ℂ) z : ℤ) -
            (TauCeti.orderOfVanishingAt (mulDelta e : ℍ → ℂ) z : ℤ) :=
        WithTop.coe_injective hord
      have hE4ne : (E₄ : ℍ → ℂ) ≠ 0 := fun h ↦
        EisensteinSeries.E_ne_zero (k := 4) (by norm_num) ⟨2, rfl⟩ (DFunLike.ext' h)
      have hE6ne : (E₆ : ℍ → ℂ) ≠ 0 := fun h ↦
        EisensteinSeries.E_ne_zero (k := 6) (by norm_num) ⟨3, rfl⟩ (DFunLike.ext' h)
      have hnum : TauCeti.orderOfVanishingAt (canonicalFormNum Γ : ℍ → ℂ) z =
          2 * TauCeti.orderOfVanishingAt (E₄ : ℍ → ℂ) z +
            TauCeti.orderOfVanishingAt (E₆ : ℍ → ℂ) z := by
        have hfun : (canonicalFormNum Γ : ℍ → ℂ) = ((E₄ : ℍ → ℂ) ^ 2) * (E₆ : ℍ → ℂ) :=
          funext (canonicalFormNum_apply Γ)
        have h4h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (E₄ : ℍ → ℂ) := E₄.holo'
        have h6h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (E₆ : ℍ → ℂ) := E₆.holo'
        rw [hfun, TauCeti.orderOfVanishingAt_mul (h4h.pow 2) h6h (pow_ne_zero 2 hE4ne) hE6ne z,
          TauCeti.orderOfVanishingAt_pow h4h 2 z]; simp
      have hden : TauCeti.orderOfVanishingAt (mulDelta e : ℍ → ℂ) z =
          TauCeti.orderOfVanishingAt (e : ℍ → ℂ) z := by
        have hfun : (mulDelta e : ℍ → ℂ) = (e : ℍ → ℂ) * ModularForm.discriminant :=
          funext (mulDelta_apply e)
        have hΔne : ModularForm.discriminant ≠ 0 :=
          fun h ↦ ModularForm.discriminant_ne_zero z (congrFun h z)
        have heh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (e : ℍ → ℂ) := e.holo'
        have hΔh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ModularForm.discriminant := CuspForm.discriminant.holo'
        rw [hfun, TauCeti.orderOfVanishingAt_mul heh hΔh (fun h ↦ he (DFunLike.ext' h)) hΔne z,
          (TauCeti.orderOfVanishingAt_eq_zero_iff hΔh hΔne).mpr
            (ModularForm.discriminant_ne_zero z), add_zero]
      rw [hint, hnum, hden]
      by_cases hI : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) =
          Quotient.mk'' UpperHalfPlane.I
      · have hnotρ : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
            Quotient.mk'' UpperHalfPlane.ρ := fun hρ ↦ by
          have h4 := TauCeti.ModularGroup.card_stabilizer_of_orbit_eq_I hI
          have h6 := TauCeti.ModularGroup.card_stabilizer_of_orbit_eq_ρ hρ
          omega
        rw [(orderOfVanishingAt_E4_spec z).2 hnotρ, (orderOfVanishingAt_E6_spec z).1 hI, hI,
          TauCeti.ModularGroup.ellipticOrder_I]
        omega
      · by_cases hρ : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) =
            Quotient.mk'' UpperHalfPlane.ρ
        · rw [(orderOfVanishingAt_E4_spec z).1 hρ, (orderOfVanishingAt_E6_spec z).2 hI, hρ,
            TauCeti.ModularGroup.ellipticOrder_ρ]
          omega
        · have he1 : TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' z) = 1 := by
            rw [TauCeti.ModularGroup.ellipticOrder_mk]
            exact TauCeti.ModularGroup.card_stabilizer_psl_eq_one_of_orbit_ne_I_of_orbit_ne_ρ
              z hI hρ
          rw [(orderOfVanishingAt_E4_spec z).2 hρ, (orderOfVanishingAt_E6_spec z).2 hI, he1]
          omega
  | ofCusp C =>
    obtain ⟨g, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C
    rw [coeff_divisorOfModularForm_ofCusp hΓ (by omega) e he g,
      coeff_cuspDivisor_ofCusp, coeff_canonicalDivisor_ofCusp,
      ← cuspWidth_eq_localMultiplicity]
    have hord := pointPlaceEquiv_ord Γ (ofCusp (Γ.cuspOrbitOfSL2Z g))
      (canonicalQuot_ne_zero hΓ he)
    rw [canonicalQuot, order_quotMeromorphic_ofCusp hΓ (canonicalFormNum_ne_zero Γ)
      (mulDelta_ne_zero he) g] at hord
    have hint : (pointPlaceEquiv Γ (ofCusp (Γ.cuspOrbitOfSL2Z g))).ord (canonicalQuot hΓ e) =
        (TauCeti.qExpansionOrderAtCusp (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
            ((canonicalFormNum Γ : ℍ → ℂ) ∣[(14 : ℤ)] g) : ℤ) -
          (TauCeti.qExpansionOrderAtCusp (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
            ((mulDelta e : ℍ → ℂ) ∣[(14 : ℤ)] g) : ℤ) :=
      WithTop.coe_injective hord
    let w := cuspWidth Γ (Γ.cuspOrbitOfSL2Z g)
    have hnum_slash : ((canonicalFormNum Γ : ℍ → ℂ) ∣[(14 : ℤ)] g) =
        ((E₄ : ℍ → ℂ) ^ 2) * (E₆ : ℍ → ℂ) := by
      funext τ
      have h4 := congrFun (E₄.slash_action_eq' (mapGL ℝ g) ⟨g, rfl⟩) τ
      have h6 := congrFun (E₆.slash_action_eq' (mapGL ℝ g) ⟨g, rfl⟩) τ
      change ((E₄ : ℍ → ℂ) ∣[(4 : ℤ)] g) τ = E₄ τ at h4
      change ((E₆ : ℍ → ℂ) ∣[(6 : ℤ)] g) τ = E₆ τ at h6
      rw [ModularForm.SL_slash_apply] at h4 h6 ⊢
      rw [canonicalFormNum_apply]
      have hpow : (UpperHalfPlane.denom g τ) ^ (-14 : ℤ) =
          ((UpperHalfPlane.denom g τ) ^ (-4 : ℤ)) ^ 2 *
            (UpperHalfPlane.denom g τ) ^ (-6 : ℤ) := by
        rw [← zpow_natCast, ← _root_.zpow_mul,
          ← _root_.zpow_add₀ (UpperHalfPlane.denom_ne_zero g τ)]; rfl
      calc E₄ (g • τ) ^ 2 * E₆ (g • τ) * (UpperHalfPlane.denom g τ) ^ (-14 : ℤ)
          = (E₄ (g • τ) * (UpperHalfPlane.denom g τ) ^ (-4 : ℤ)) ^ 2 *
              (E₆ (g • τ) * (UpperHalfPlane.denom g τ) ^ (-6 : ℤ)) := by rw [hpow]; ring
        _ = E₄ τ ^ 2 * E₆ τ := by rw [h4, h6]
    have hden_slash : ((mulDelta e : ℍ → ℂ) ∣[(14 : ℤ)] g) =
        ((e : ℍ → ℂ) ∣[(2 : ℤ)] g) * ModularForm.discriminant := by
      funext τ
      have hΔ := congrFun (CuspForm.discriminant.slash_action_eq' (mapGL ℝ g) ⟨g, rfl⟩) τ
      change (ModularForm.discriminant ∣[(12 : ℤ)] g) τ = ModularForm.discriminant τ at hΔ
      rw [ModularForm.SL_slash_apply] at hΔ ⊢
      simp only [mulDelta_apply, Pi.mul_apply, ModularForm.SL_slash_apply]
      have hpow : (UpperHalfPlane.denom g τ) ^ (-14 : ℤ) =
          (UpperHalfPlane.denom g τ) ^ (-2 : ℤ) * (UpperHalfPlane.denom g τ) ^ (-12 : ℤ) := by
        rw [← _root_.zpow_add₀ (UpperHalfPlane.denom_ne_zero g τ)]; rfl
      calc e (g • τ) * ModularForm.discriminant (g • τ) * (UpperHalfPlane.denom g τ) ^ (-14 : ℤ)
          = (e (g • τ) * (UpperHalfPlane.denom g τ) ^ (-2 : ℤ)) *
              (ModularForm.discriminant (g • τ) * (UpperHalfPlane.denom g τ) ^ (-12 : ℤ)) := by
            rw [hpow]; ring
        _ = (e (g • τ) * (UpperHalfPlane.denom g τ) ^ (-2 : ℤ)) * ModularForm.discriminant τ := by
            rw [hΔ]
    have hΔ_ana : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (w : ℝ) ModularForm.discriminant) 0 :=
      UpperHalfPlane.analyticAt_cuspFunction_zero (Nat.cast_pos.mpr (cuspWidth_pos Γ _))
        (by simpa using (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
          one_mem_strictPeriods_SL).nat_mul w) CuspForm.discriminant.holo'
        ModularForm.discriminant_isZeroAtImInfty.isBoundedAtImInfty
    have hΔ_ord : TauCeti.qExpansionOrderAtCusp (w : ℝ) ModularForm.discriminant = w := by
      have hper1 : Function.Periodic (ModularForm.discriminant ∘ ofComplex) (1 : ℝ) :=
        SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
          one_mem_strictPeriods_SL
      have h1 : TauCeti.qExpansionOrderAtCusp 1 ModularForm.discriminant = 1 := by
        have hana1 : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 ModularForm.discriminant) 0 :=
          UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper1
            CuspForm.discriminant.holo' ModularForm.discriminant_isZeroAtImInfty.isBoundedAtImInfty
        rw [TauCeti.qExpansionOrderAtCusp_eq_analyticOrderAt hana1]
        have hd1 : deriv (UpperHalfPlane.cuspFunction 1 ModularForm.discriminant) 0 = 1 := by
          simpa [UpperHalfPlane.qExpansion_coeff] using
            ModularForm.discriminant_qExpansion_coeff_one
        simp [hana1.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
          (ModularForm.discriminant_isZeroAtImInfty.cuspFunction_apply_zero one_pos)
          (hd1 ▸ one_ne_zero)]
      simpa [h1] using TauCeti.qExpansionOrderAtCusp_nat_mul (m := w) (h := 1)
        (g := ModularForm.discriminant) one_pos hper1
        ModularForm.discriminant_isZeroAtImInfty.isBoundedAtImInfty CuspForm.discriminant.holo'
    have hnum_ord : TauCeti.qExpansionOrderAtCusp (w : ℝ)
        ((canonicalFormNum Γ : ℍ → ℂ) ∣[(14 : ℤ)] g) = 0 := by
      have hper1 : Function.Periodic ((((E₄ : ℍ → ℂ) ^ 2) * (E₆ : ℍ → ℂ)) ∘ ofComplex) (1 : ℝ) :=
        fun z ↦ by
          have h4 := SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL z
          have h6 := SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL z
          simp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply] at h4 h6 ⊢; rw [h4, h6]
      have h4 := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
        E₄.holo' (ModularFormClass.bdd_at_infty E₄)
      have h6 := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL)
        E₆.holo' (ModularFormClass.bdd_at_infty E₆)
      have hcf42 : UpperHalfPlane.cuspFunction 1 ((E₄ : ℍ → ℂ) ^ 2) =
          (UpperHalfPlane.cuspFunction 1 (E₄ : ℍ → ℂ)) ^ 2 :=
        UpperHalfPlane.cuspFunction_pow h4.continuousAt 2
      have hcf : UpperHalfPlane.cuspFunction 1 (((E₄ : ℍ → ℂ) ^ 2) * (E₆ : ℍ → ℂ)) =
          (UpperHalfPlane.cuspFunction 1 (E₄ : ℍ → ℂ)) ^ 2 *
            UpperHalfPlane.cuspFunction 1 (E₆ : ℍ → ℂ) := by
        rw [UpperHalfPlane.cuspFunction_mul (hcf42 ▸ (h4.pow 2).continuousAt) h6.continuousAt,
          hcf42]
      have hana1 := hcf ▸ (h4.pow 2).mul h6
      have h1 : TauCeti.qExpansionOrderAtCusp 1 (((E₄ : ℍ → ℂ) ^ 2) * (E₆ : ℍ → ℂ)) = 0 := by
        rw [TauCeti.qExpansionOrderAtCusp_eq_analyticOrderAt hana1]
        have h40 : UpperHalfPlane.cuspFunction 1 (E₄ : ℍ → ℂ) 0 = 1 := by
          simpa [UpperHalfPlane.qExpansion_coeff] using
            EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
        have h60 : UpperHalfPlane.cuspFunction 1 (E₆ : ℍ → ℂ) 0 = 1 := by
          simpa [UpperHalfPlane.qExpansion_coeff] using
            EisensteinSeries.E_qExpansion_coeff_zero (k := 6) (by norm_num) ⟨3, rfl⟩
        rw [hana1.analyticOrderAt_eq_zero.mpr (by
          rw [hcf, Pi.mul_apply, Pi.pow_apply, h40, h60]; norm_num)]; rfl
      rw [hnum_slash]
      have hbdd : UpperHalfPlane.IsBoundedAtImInfty (((E₄ : ℍ → ℂ) ^ 2) * (E₆ : ℍ → ℂ)) := by
        rw [sq]
        exact ((ModularFormClass.bdd_at_infty E₄).mul (ModularFormClass.bdd_at_infty E₄)).mul
          (ModularFormClass.bdd_at_infty E₆)
      simpa [h1] using TauCeti.qExpansionOrderAtCusp_nat_mul (m := w) (h := 1)
        (g := ((E₄ : ℍ → ℂ) ^ 2) * (E₆ : ℍ → ℂ)) one_pos hper1 hbdd ((E₄.holo'.pow 2).mul E₆.holo')
    have hden_ord : TauCeti.qExpansionOrderAtCusp (w : ℝ)
        ((mulDelta e : ℍ → ℂ) ∣[(14 : ℤ)] g) =
        TauCeti.qExpansionOrderAtCusp (w : ℝ) ((e : ℍ → ℂ) ∣[(2 : ℤ)] g) + w := by
      have he_ana := analyticAt_cuspFunction_slash hΓ e g
      have hΔ_ntop : analyticOrderAt (UpperHalfPlane.cuspFunction (w : ℝ)
          ModularForm.discriminant) 0 ≠ ⊤ := fun h ↦ by
        have h0 : TauCeti.qExpansionOrderAtCusp (w : ℝ) ModularForm.discriminant = 0 := by
          rw [TauCeti.qExpansionOrderAtCusp_eq_analyticOrderAt hΔ_ana, h]; rfl
        exact (cuspWidth_pos Γ (Γ.cuspOrbitOfSL2Z g)).ne' (Nat.cast_eq_zero.mp (hΔ_ord ▸ h0))
      have hcf_mul := UpperHalfPlane.cuspFunction_mul he_ana.continuousAt hΔ_ana.continuousAt
      have hmul_ana := hcf_mul ▸ he_ana.mul hΔ_ana
      rw [hden_slash, TauCeti.qExpansionOrderAtCusp_eq_analyticOrderAt hmul_ana,
        TauCeti.qExpansionOrderAtCusp_eq_analyticOrderAt he_ana, ← hΔ_ord,
        TauCeti.qExpansionOrderAtCusp_eq_analyticOrderAt hΔ_ana, hcf_mul,
        analyticOrderAt_mul he_ana hΔ_ana,
        ENat.toNat_add (analyticOrderAt_cuspFunction_slash_ne_top hΓ he g) hΔ_ntop, Nat.cast_add]
    rw [hint]
    change (TauCeti.qExpansionOrderAtCusp (w : ℝ) ((e : ℍ → ℂ) ∣[(2 : ℤ)] g) : ℤ) +
        ((TauCeti.qExpansionOrderAtCusp (w : ℝ) ((canonicalFormNum Γ : ℍ → ℂ) ∣[(14 : ℤ)] g) : ℤ) -
          (TauCeti.qExpansionOrderAtCusp (w : ℝ) ((mulDelta e : ℍ → ℂ) ∣[(14 : ℤ)] g) : ℤ)) - 1 =
      -(w : ℤ) - 1
    rw [hnum_ord, hden_ord]; ring

end PaperLib.VectorValuedModular
