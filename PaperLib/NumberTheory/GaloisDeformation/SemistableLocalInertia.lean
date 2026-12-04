/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.NumberTheory.NumberField.Basic
public import PaperLib.NumberTheory.ModularForms.HilbertNewform
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.OrdinaryReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Basic
public import TauCeti.NumberTheory.LocalField.AdicCompletion
public import TauCeti.NumberTheory.LocalField.Unramified.Basic

import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic
import PaperLib.NumberTheory.GaloisDeformation.EllipticTorsionFrobenius
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.OrdinaryTorsionReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.DivisionField
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AdicCompletion
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Unramified
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Classification
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.SplitMultiplicative
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Inertia
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Unramified
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Unramified

/-!
# Local Inertia Action on Mod-`p` Torsion of Semistable Elliptic Curves

Under standard Lean axioms (`0` megatheorems), this module establishes the local-global bridges
and local inertia classification for a Galois-invariant order-$p$ subgroup of the mod-$p$ torsion
of a semistable elliptic curve:

- Local-global bridges (`exists_localTorsionEquiv_galois`,
  `toZMod_cyclotomicCharacter_restrictInertiaHom`,
  `toZMod_cyclotomicCharacter_inertia_eq_one_of_ne`,
  `exists_variableChange_good_or_multiplicative_adicCompletion`).
- Characteristic-free unramifiedness of multiplicative Tate twists
  (`isUnramified_quadraticTwist_of_hasMultiplicativeReduction`), including residue char. $2$.
- Local inertia character dichotomies for multiplicative and good ordinary reduction
  (`inertia_character_of_hasMultiplicativeReduction`,
  `inertia_character_of_hasGoodOrdinaryReduction`), and triviality of local inertia at semistable
  primes $v \nmid p$ (`inertia_character_eq_one_of_semistable_ne`).

## References

- J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), 259–331. DOI: `10.1007/bf01405086`.
- B. Mazur, *Modular curves and the Eisenstein ideal*, Publ. Math. IHÉS 47 (1977), 33–186.
  DOI: `10.1007/bf02684339`.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009. DOI: `10.1007/978-0-387-09494-6`.
-/

public section

universe u

open scoped NumberField

namespace PaperLib.NumberTheory

/-! ### Section 1: Torsion, Cyclotomic, and Local-Global Bridges -/

section LocalGlobalHelpers

private def pointCast {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point :=
  h ▸ AddEquiv.refl _

private lemma pointCast_map {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) (f : K →ₐ[F] K)
    (P : (W₁.baseChange K).toAffine.Point) :
    pointCast (congrArg (fun E : WeierstrassCurve F ↦ (E.baseChange K).toAffine) h)
        (WeierstrassCurve.Affine.Point.map f P) =
      WeierstrassCurve.Affine.Point.map f
        (pointCast (congrArg (fun E : WeierstrassCurve F ↦ (E.baseChange K).toAffine) h) P) := by
  subst h
  rfl

private lemma natCard_torsionPoints_eq {F : Type u} [Field F] [CharZero F]
    [DecidableEq (AlgebraicClosure F)] (W : WeierstrassCurve F) [W.IsElliptic]
    {N : ℕ} (hN : N ≠ 0) :
    Nat.card (W.torsionPoints F N) = N ^ 2 := by
  have hNF : ((N : ℤ) : AlgebraicClosure F) ≠ 0 := by exact_mod_cast hN
  convert (W.baseChange (AlgebraicClosure F)).natCard_torsionBy (n := (N : ℤ)) hNF
  exact (Int.natAbs_natCast N).symm

private lemma baseChange_variableChange_smul {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (D : WeierstrassCurve.VariableChange R) (E : WeierstrassCurve R) :
    (D.map (algebraMap R S)) • (E.baseChange S) = (D • E).baseChange S := by
  ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.VariableChange.map,
    WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, map_ofNat]

private lemma zmod_eq_of_nsmul_eq {G : Type*} [AddCommGroup G] {p : ℕ} [Fact p.Prime]
    {x : G} (hx : x ≠ 0) (hpx : p • x = 0) {a b : ZMod p} (h : a.val • x = b.val • x) :
    a = b := by
  have hp : p.Prime := Fact.out
  have hord : addOrderOf x = p := addOrderOf_eq_prime hpx hx
  suffices hval : a.val = b.val from ZMod.val_injective p hval
  wlog hab : b.val ≤ a.val generalizing a b
  · exact (this h.symm (le_of_not_ge hab)).symm
  have hsub : (a.val - b.val) • x = 0 := by
    rw [← add_right_inj (b.val • x), ← add_nsmul, Nat.add_sub_cancel' hab, add_zero, h]
  have hdvd : p ∣ a.val - b.val := by
    have h0 := addOrderOf_dvd_of_nsmul_eq_zero hsub; rwa [hord] at h0
  have hlt : a.val - b.val < p := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a)
  have h0 : a.val - b.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  omega

private lemma natCard_torsionBy_normalExt_eq {F : Type u} [Field F] [CharZero F]
    (E : WeierstrassCurve F) [E.IsElliptic]
    {p : ℕ} (hp : p.Prime)
    (N : IntermediateField F (AlgebraicClosure F)) [DecidableEq N]
    (hdiv_le : IntermediateField.map (separableClosure F (AlgebraicClosure F)).val
      (E.divisionField p) ≤ N) :
    Nat.card (Submodule.torsionBy ℤ (E.baseChange N).toAffine.Point (p : ℤ)) = p ^ 2 := by
  classical
  let fN : (E.baseChange N).toAffine.Point →+
      (E.baseChange (AlgebraicClosure F)).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := E.toAffine) N.val
  let hN_tor : Submodule.torsionBy ℤ (E.baseChange N).toAffine.Point (p : ℤ) →+
      E.torsionPoints F p :=
    { toFun := fun P ↦ ⟨fN P.1, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        have hP2 : (p : ℤ) • P.1 = 0 := P.2; rw [← natCast_zsmul, ← map_zsmul, hP2, map_zero])⟩
      map_zero' := Subtype.ext (map_zero fN), map_add' := fun _ _ ↦ Subtype.ext (map_add fN _ _) }
  have hN_inj : Function.Injective hN_tor := fun _ _ h ↦
    Subtype.ext (WeierstrassCurve.Affine.Point.map_injective N.val (congrArg Subtype.val h))
  have hcard_Ω : Nat.card (E.torsionPoints F p) = p ^ 2 := natCard_torsionPoints_eq E hp.ne_zero
  have _ : Finite (E.torsionPoints F p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_Ω]; exact pow_ne_zero 2 hp.ne_zero)
  have _ : Finite (Submodule.torsionBy ℤ (E.baseChange N).toAffine.Point (p : ℤ)) :=
    Finite.of_injective hN_tor hN_inj
  let E_sep := E.divisionField p
  have hsep_card := WeierstrassCurve.natCard_torsionBy_of_divisionField_le (W := E)
    (Nat.cast_ne_zero.mpr hp.ne_zero) (le_refl E_sep)
  let emb : E_sep →ₐ[F] N :=
    { toFun := fun x ↦ ⟨(separableClosure F (AlgebraicClosure F)).val x.1, hdiv_le ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun _ ↦ Subtype.ext (AlgHom.commutes _ _) }
  let g : AddSubgroup.torsionBy (E.baseChange E_sep).toAffine.Point (p : ℤ) →
      Submodule.torsionBy ℤ (E.baseChange N).toAffine.Point (p : ℤ) :=
    fun P ↦ ⟨WeierstrassCurve.Affine.Point.map (W' := E.toAffine) emb P.1, by
      change (p : ℤ) • WeierstrassCurve.Affine.Point.map (W' := E.toAffine) emb P.1 = 0
      rw [← map_zsmul, natCast_zsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero]⟩
  have hg_inj : Function.Injective g := fun _ _ h ↦
    Subtype.ext (WeierstrassCurve.Affine.Point.map_injective emb (congrArg Subtype.val h))
  have _ : Finite (AddSubgroup.torsionBy (E.baseChange E_sep).toAffine.Point (p : ℤ)) :=
    Finite.of_injective g hg_inj
  let _ := Fintype.ofFinite (AddSubgroup.torsionBy (E.baseChange E_sep).toAffine.Point (p : ℤ))
  let _ := Fintype.ofFinite (Submodule.torsionBy ℤ (E.baseChange N).toAffine.Point (p : ℤ))
  let _ := Fintype.ofFinite (E.torsionPoints F p)
  exact le_antisymm
    (by rw [← hcard_Ω, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective hN_tor hN_inj)
    (by rw [← hsep_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective g hg_inj)

private lemma exists_isPrimitiveRoot_of_isAlgClosed {F : Type*} [Field F] [CharZero F]
    [IsAlgClosed F] {p : ℕ} (hp : p.Prime) :
    ∃ ζ : F, IsPrimitiveRoot ζ p := by
  have _ : NeZero (p : ℕ) := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p F)
    (Polynomial.degree_cyclotomic_pos p F hp.pos).ne'
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff).mp hζ⟩

private lemma padicInt_toZModPow_one_val {p : ℕ} [Fact p.Prime] (c : ℤ_[p]) :
    (PadicInt.toZModPow 1 c).val = (PadicInt.toZMod c).val := by
  have hker : RingHom.ker (PadicInt.toZMod (p := p)) =
      RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
    rw [PadicInt.ker_toZMod, PadicInt.ker_toZModPow, pow_one]; exact PadicInt.maximalIdeal_eq_span_p
  have hsub : c - (PadicInt.toZMod c).val ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, show PadicInt.toZMod c = c.zmodRepr from rfl,
      ZMod.natCast_zmod_val, sub_self]
  rw [hker, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at hsub
  rw [hsub, ZMod.val_natCast, pow_one]; exact Nat.mod_eq_of_lt (ZMod.val_lt _)

private lemma valued_adicCompletion_algebraMap {K : Type u} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : K) :
    Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x :=
  v.valuedAdicCompletion_eq_valuation' x

private lemma natCast_ne_zero_residueField_adicCompletion
    {K : Type u} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {p : ℕ} (hvp : (p : 𝓞 K) ∉ v.asIdeal) :
    (p : IsLocalRing.ResidueField ↥(ValuativeRel.valuation (v.adicCompletion K)).integer) ≠ 0 := by
  let K_v := v.adicCompletion K; let O_v := ↥(ValuativeRel.valuation K_v).integer
  have hp_val : Valued.v (p : K_v) = 1 := by
    have h1 : (p : K_v) = algebraMap K K_v (algebraMap (𝓞 K) K (p : 𝓞 K)) := by simp
    rw [h1, valued_adicCompletion_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; exact hvp
  have heq := ValuativeRel.isEquiv (Valued.v (R := K_v)) (ValuativeRel.valuation K_v)
  have hp_val_eq : (ValuativeRel.valuation K_v) (p : K_v) = 1 :=
    le_antisymm (by rw [← map_one (ValuativeRel.valuation K_v), ← heq, map_one, hp_val])
      (by rw [← map_one (ValuativeRel.valuation K_v), ← heq, map_one, hp_val])
  have hp_ne : (p : K_v) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hp_val_eq; exact zero_ne_one hp_val_eq
  have hp_unit : IsUnit (p : O_v) := by
    have hinv_mem : (p : K_v)⁻¹ ∈ (ValuativeRel.valuation K_v).integer := by
      rw [Valuation.mem_integer_iff, map_inv₀, hp_val_eq, inv_one]
    refine isUnit_iff_exists_inv.mpr ⟨⟨(p : K_v)⁻¹, hinv_mem⟩, Subtype.ext ?_⟩
    change ((p : O_v) : K_v) * (p : K_v)⁻¹ = 1; rw [Subring.coe_natCast, mul_inv_cancel₀ hp_ne]
  simpa using (hp_unit.map (IsLocalRing.residue O_v)).ne_zero

/-- Local-global Galois-equivariant torsion equivalence at a height-one prime `v` of `𝓞 K`:
for any elliptic curve `E / K`, variable change `D`, and prime `p`, there is an additive
equivalence `E.torsionPoints K p ≃+ ((D • E).baseChange (v.adicCompletion K)).torsionPoints _ p`
intertwining the local absolute Galois group (via `mapOfAlgebra` and `restrictInertiaHom`) with
the local mod-`p` Galois representation. -/
theorem exists_localTorsionEquiv_galois
    {K : Type u} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
    (E : WeierstrassCurve K) [E.IsElliptic] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (D : WeierstrassCurve.VariableChange K) {p : ℕ} (hp : p.Prime)
    [DecidableEq (AlgebraicClosure (v.adicCompletion K))] :
    let K_v := v.adicCompletion K
    let W := (D • E).baseChange K_v
    let ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure K_v := IsAlgClosed.lift
    let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure K_v) := ι.toAlgebra
    have _ : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure K_v) :=
      IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
    ∃ Ψ : E.torsionPoints K p ≃+ W.torsionPoints K_v p,
      (∀ (σ : Field.absoluteGaloisGroup K_v) (P : E.torsionPoints K p),
        Ψ (Multiplicative.toAdd (E.modPGaloisRep K p
            (Field.absoluteGaloisGroup.mapOfAlgebra K K_v σ)) P) =
          Multiplicative.toAdd (W.modPGaloisRep K_v p σ) (Ψ P)) ∧
      (∀ (σ : TauCeti.inertiaSubgroup K_v) (P : E.torsionPoints K p),
        Ψ (Multiplicative.toAdd (E.modPGaloisRep K p
            (WeierstrassCurve.restrictInertiaHom K v σ)) P) =
          Multiplicative.toAdd (W.modPGaloisRep K_v p σ.1) (Ψ P)) := by
  intro K_v W ι _ _
  have heq : E.toAffine.baseChange (AlgebraicClosure K_v) =
      ((E.baseChange K_v).baseChange (AlgebraicClosure K_v)).toAffine := by
    change (E.map (algebraMap K (AlgebraicClosure K_v))).toAffine =
      ((E.map (algebraMap K K_v)).map (algebraMap K_v (AlgebraicClosure K_v))).toAffine
    rw [WeierstrassCurve.map_map]
    exact congrArg (fun f ↦ (E.map f).toAffine)
      (IsScalarTower.algebraMap_eq K K_v (AlgebraicClosure K_v))
  let f_pt : (E.baseChange (AlgebraicClosure K)).toAffine.Point →+
      ((E.baseChange K_v).baseChange (AlgebraicClosure K_v)).toAffine.Point :=
    (pointCast heq).toAddMonoidHom.comp (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) ι)
  have hf_inj : Function.Injective f_pt :=
    (pointCast heq).injective.comp
      (WeierstrassCurve.Affine.Point.map_injective (W' := E.toAffine) ι)
  let hmap : E.torsionPoints K p →+ (E.baseChange K_v).torsionPoints K_v p :=
    { toFun := fun P ↦ ⟨f_pt P.1, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero])⟩
      map_zero' := Subtype.ext (map_zero f_pt)
      map_add' := fun _ _ ↦ Subtype.ext (map_add f_pt _ _) }
  have hmap_inj : Function.Injective hmap := fun _ _ h ↦
    Subtype.ext (hf_inj (congrArg Subtype.val h))
  have hcard1 : Nat.card (E.torsionPoints K p) = p ^ 2 := natCard_torsionPoints_eq E hp.ne_zero
  have hcard2 : Nat.card ((E.baseChange K_v).torsionPoints K_v p) = p ^ 2 :=
    natCard_torsionPoints_eq (E.baseChange K_v) hp.ne_zero
  have _ : Finite (E.torsionPoints K p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard1]; exact pow_ne_zero 2 hp.ne_zero)
  have _ : Finite ((E.baseChange K_v).torsionPoints K_v p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard2]; exact pow_ne_zero 2 hp.ne_zero)
  let e_loc : E.torsionPoints K p ≃+ (E.baseChange K_v).torsionPoints K_v p :=
    AddEquiv.ofBijective hmap (hmap_inj.bijective_of_nat_card_le (by rw [hcard1, hcard2]))
  let eD_pt := (E.baseChange K_v).pointEquivVariableChange (AlgebraicClosure K_v)
    (D.map (algebraMap K K_v))
  have hDE_eq : (D.map (algebraMap K K_v)) • (E.baseChange K_v) = W :=
    baseChange_variableChange_smul D E
  let eCast := pointCast (congrArg
    (fun V : WeierstrassCurve K_v ↦ (V.baseChange (AlgebraicClosure K_v)).toAffine) hDE_eq)
  let eD : (E.baseChange K_v).torsionPoints K_v p ≃+ W.torsionPoints K_v p :=
    AddEquiv.torsionByCongr (eD_pt.symm.trans eCast) (p : ℤ)
  let Ψ : E.torsionPoints K p ≃+ W.torsionPoints K_v p := e_loc.trans eD
  have hΨ_all : ∀ (σ : Field.absoluteGaloisGroup K_v) (P : E.torsionPoints K p),
      Ψ (Multiplicative.toAdd (E.modPGaloisRep K p
          (Field.absoluteGaloisGroup.mapOfAlgebra K K_v σ)) P) =
        Multiplicative.toAdd (W.modPGaloisRep K_v p σ) (Ψ P) := by
    intro σ P
    have he_σ : e_loc (Multiplicative.toAdd (E.modPGaloisRep K p
        (Field.absoluteGaloisGroup.mapOfAlgebra K K_v σ)) P) =
        Multiplicative.toAdd ((E.baseChange K_v).modPGaloisRep K_v p σ) (e_loc P) := by
      apply Subtype.ext
      change f_pt ((Multiplicative.toAdd (E.modPGaloisRep K p
          (Field.absoluteGaloisGroup.mapOfAlgebra K K_v σ)) P : E.torsionPoints K p) :
          (E.baseChange (AlgebraicClosure K)).toAffine.Point) =
        ((Multiplicative.toAdd ((E.baseChange K_v).modPGaloisRep K_v p σ) (e_loc P) :
          (E.baseChange K_v).torsionPoints K_v p) :
          ((E.baseChange K_v).baseChange (AlgebraicClosure K_v)).toAffine.Point)
      rw [WeierstrassCurve.coe_modPGaloisRep_apply, WeierstrassCurve.coe_modPGaloisRep_apply]
      have hcomm : (σ.toAlgHom.restrictScalars K).comp ι =
          ι.comp ((Field.absoluteGaloisGroup.mapOfAlgebra K K_v σ :
            Gal(AlgebraicClosure K/K)).toAlgHom) := by
        ext x
        exact (((σ : Gal(AlgebraicClosure K_v/K_v)).restrictScalarsHom K).restrictNormal_commutes
          (AlgebraicClosure K) x).symm
      have hmap_cast : ∀ Q : (E.toAffine.baseChange (AlgebraicClosure K_v)).Point,
          WeierstrassCurve.Affine.Point.map (W' := (E.baseChange K_v).toAffine) σ.toAlgHom
            (pointCast heq Q) =
            pointCast heq (WeierstrassCurve.Affine.Point.map (W' := E.toAffine)
              (σ.toAlgHom.restrictScalars K) Q) := fun Q ↦ by cases Q <;> cases heq <;> rfl
      change pointCast heq (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) ι
          (WeierstrassCurve.Affine.Point.map (W' := E.toAffine)
            ((Field.absoluteGaloisGroup.mapOfAlgebra K K_v σ :
              Gal(AlgebraicClosure K/K)).toAlgHom) P.1)) =
        WeierstrassCurve.Affine.Point.map (W' := (E.baseChange K_v).toAffine) σ.toAlgHom
          (pointCast heq (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) ι P.1))
      rw [hmap_cast, WeierstrassCurve.Affine.Point.map_map,
        WeierstrassCurve.Affine.Point.map_map, hcomm]
    simp only [Ψ, AddEquiv.trans_apply, he_σ]
    apply Subtype.ext
    rw [AddEquiv.torsionByCongr_apply_coe, WeierstrassCurve.coe_modPGaloisRep_apply,
      WeierstrassCurve.coe_modPGaloisRep_apply, AddEquiv.torsionByCongr_apply_coe]
    simp only [AddEquiv.trans_apply]
    rw [← (E.baseChange K_v).map_pointEquivVariableChange_symm (AlgebraicClosure K_v)
      (D.map (algebraMap K K_v)) σ.toAlgHom (e_loc P).1, pointCast_map hDE_eq σ.toAlgHom]
  refine ⟨Ψ, hΨ_all, fun σ P ↦ ?_⟩
  have hres_eq : WeierstrassCurve.restrictInertiaHom K v σ =
      Field.absoluteGaloisGroup.mapOfAlgebra K K_v σ.1 := by
    apply AlgEquiv.ext; intro x; apply ι.injective
    exact (WeierstrassCurve.restrictInertiaHom_commutes K v σ x).trans
      (((σ.1 : Gal(AlgebraicClosure K_v/K_v)).restrictScalarsHom K).restrictNormal_commutes
        (AlgebraicClosure K) x).symm
  rw [hres_eq]; exact hΨ_all σ.1 P

/-- Compatibility of the mod-`p` cyclotomic character with `WeierstrassCurve.restrictInertiaHom`.
-/
theorem toZMod_cyclotomicCharacter_restrictInertiaHom
    {K : Type u} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {p : ℕ} [Fact p.Prime]
    (σ : TauCeti.inertiaSubgroup (v.adicCompletion K)) :
    PadicInt.toZMod (((cyclotomicCharacter (AlgebraicClosure K) p)
        (WeierstrassCurve.restrictInertiaHom K v σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) =
      PadicInt.toZMod (((cyclotomicCharacter (AlgebraicClosure (v.adicCompletion K)) p)
        σ.1.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) := by
  have hp : p.Prime := Fact.out
  let K_v := v.adicCompletion K
  let ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure K_v := IsAlgClosed.lift
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed (F := AlgebraicClosure K) hp
  have hζ_loc : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
  let σg : Gal(AlgebraicClosure K/K) := WeierstrassCurve.restrictInertiaHom K v σ
  let σl : Gal(AlgebraicClosure K_v/K_v) := σ.1
  let c₁ : ℤ_[p] := ((cyclotomicCharacter (AlgebraicClosure K) p) σg.toRingEquiv : ℤ_[p]ˣ)
  let c₂ : ℤ_[p] := ((cyclotomicCharacter (AlgebraicClosure K_v) p) σl.toRingEquiv : ℤ_[p]ˣ)
  have h1 : σg ζ = ζ ^ (PadicInt.toZMod c₁).val := by
    simpa [c₁, padicInt_toZModPow_one_val c₁] using
      cyclotomicCharacter.spec p (n := 1) σg.toRingEquiv ζ (by simpa [pow_one] using hζ.pow_eq_one)
  have h2 : σl (ι ζ) = (ι ζ) ^ (PadicInt.toZMod c₂).val := by
    simpa [c₂, padicInt_toZModPow_one_val c₂] using
      cyclotomicCharacter.spec p (n := 1) σl.toRingEquiv (ι ζ)
        (by simpa [pow_one] using hζ_loc.pow_eq_one)
  have heq_pow : (ι ζ) ^ (PadicInt.toZMod c₁).val = (ι ζ) ^ (PadicInt.toZMod c₂).val := by
    rw [← map_pow, ← h1, WeierstrassCurve.restrictInertiaHom_commutes K v σ ζ, h2]
  exact ZMod.val_injective p (hζ_loc.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) heq_pow)

/-- Away from `p`, the mod-`p` cyclotomic character is trivial on local inertia. -/
theorem toZMod_cyclotomicCharacter_inertia_eq_one_of_ne
    {K : Type u} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {p : ℕ} [Fact p.Prime] (hvp : (p : 𝓞 K) ∉ v.asIdeal)
    (σ : TauCeti.inertiaSubgroup (v.adicCompletion K)) :
    PadicInt.toZMod (((cyclotomicCharacter (AlgebraicClosure K) p)
        (WeierstrassCurve.restrictInertiaHom K v σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
  have hp : p.Prime := Fact.out
  let K_v := v.adicCompletion K
  let σl : Gal(AlgebraicClosure K_v/K_v) := σ.1
  rw [toZMod_cyclotomicCharacter_restrictInertiaHom v σ]
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed (F := AlgebraicClosure K_v) hp
  have hp_res := natCast_ne_zero_residueField_adicCompletion v hvp
  have hcop : p.Coprime
      (ringChar (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K_v).integer)) := by
    let k := IsLocalRing.ResidueField ↥(ValuativeRel.valuation K_v).integer
    have _ : CharP k (ringChar k) := ringChar.charP k
    have hrc_prime : (ringChar k).Prime :=
      (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right fun h0 ↦ by
        have _ : CharP k 0 := h0 ▸ ringChar.charP k
        have _ : CharZero k := CharP.charP_to_charZero k; exact not_finite k
    refine hp.coprime_iff_not_dvd.mpr fun hd ↦ hp_res ?_
    rw [(Nat.prime_dvd_prime_iff_eq hp hrc_prime).mp hd]; exact ringChar.Nat.cast_ringChar
  have hfix : σl ζ = ζ :=
    TauCeti.apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one σ.2 hcop hζ.pow_eq_one
  let c₂ : ℤ_[p] := ((cyclotomicCharacter (AlgebraicClosure K_v) p) σl.toRingEquiv : ℤ_[p]ˣ)
  have h2 : σl ζ = ζ ^ (PadicInt.toZMod c₂).val := by
    simpa [c₂, padicInt_toZModPow_one_val c₂] using
      cyclotomicCharacter.spec p (n := 1) σl.toRingEquiv ζ (by simpa [pow_one] using hζ.pow_eq_one)
  exact ZMod.val_injective p (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    (by rw [← h2, hfix, ZMod.val_one, pow_one]))

/-- Local model transfer: `algorithmicOggExponent ≤ 1` at `v` yields a `K`-variable change whose
base change to `v.adicCompletion K` has either good or multiplicative reduction over its valuation
integers. -/
theorem exists_variableChange_good_or_multiplicative_adicCompletion
    {K : Type u} [Field K] [NumberField K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hogg : E.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1) :
    ∃ C : WeierstrassCurve.VariableChange K,
      ((C • E).baseChange (v.adicCompletion K)).HasGoodReduction
          (ValuativeRel.valuation (v.adicCompletion K)).integer ∨
        ((C • E).baseChange (v.adicCompletion K)).HasMultiplicativeReduction
          (ValuativeRel.valuation (v.adicCompletion K)).integer := by
  let R := Localization.AtPrime v.asIdeal
  let K_v := v.adicCompletion K
  let S := ↥(ValuativeRel.valuation K_v).integer
  have heq_val := ValuativeRel.isEquiv (Valued.v (R := K_v)) (ValuativeRel.valuation K_v)
  have hle_iff : ∀ x : K, ValuativeRel.valuation K_v (algebraMap K K_v x) ≤ 1 ↔
      v.valuation K x ≤ 1 := fun x ↦ by
    rw [← map_one (ValuativeRel.valuation K_v), ← heq_val, map_one,
      valued_adicCompletion_algebraMap]
  have hlt_iff : ∀ x : K, ValuativeRel.valuation K_v (algebraMap K K_v x) < 1 ↔
      v.valuation K x < 1 := fun x ↦ by
    rw [← map_one (ValuativeRel.valuation K_v), ← heq_val.lt_iff_lt, map_one,
      valued_adicCompletion_algebraMap]
  obtain ⟨C, hC⟩ := E.exists_smul_eq_minimal R
  have hE_int : WeierstrassCurve.IsIntegral R (C • E) := by rw [hC]; infer_instance
  let gO : 𝓞 K →+* S :=
    { toFun := fun a ↦ ⟨algebraMap K K_v (algebraMap (𝓞 K) K a), by
        rw [Valuation.mem_integer_iff, hle_iff, v.valuation_of_algebraMap]
        exact v.intValuation_le_one a⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (by change _ = _ * _; simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by change _ = _ + _; simp) }
  let fRS : R →+* S := IsLocalization.lift (M := v.asIdeal.primeCompl) (g := gO) (by
    rintro ⟨a, ha⟩; rw [← IsLocalRing.notMem_maximalIdeal]; intro hmem
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one] at hmem
    have hlt : ValuativeRel.valuation K_v (algebraMap K K_v (algebraMap (𝓞 K) K a)) < 1 := hmem
    rw [hlt_iff, v.valuation_of_algebraMap, v.intValuation_lt_one_iff_mem] at hlt; exact ha hlt)
  let _ : Algebra R S := fRS.toAlgebra
  have hcomm : (algebraMap S K_v).comp (algebraMap R S) =
      (algebraMap K K_v).comp (algebraMap R K) := by
    apply IsLocalization.ringHom_ext v.asIdeal.primeCompl; apply RingHom.ext; intro a
    change (fRS (algebraMap (𝓞 K) R a) : K_v) =
      algebraMap K K_v (algebraMap R K (algebraMap (𝓞 K) R a))
    rw [IsLocalization.lift_eq, ← IsScalarTower.algebraMap_apply (𝓞 K) R K]; rfl
  have hloc : IsLocalHom (algebraMap R S) := ⟨fun x hx ↦ by
    by_contra hnu; obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq v.asIdeal.primeCompl x
    have ha_mem : a ∈ v.asIdeal := by
      by_contra ha_not; apply hnu
      refine isUnit_iff_exists_inv.mpr
        ⟨IsLocalization.mk' R s.1 ⟨a, Ideal.mem_primeCompl_iff.mpr ha_not⟩, ?_⟩
      rw [← IsLocalization.mk'_mul, mul_comm a s.1]; exact IsLocalization.mk'_self' R
    have hlt_a : v.valuation K (algebraMap (𝓞 K) K a) < 1 := by
      rw [v.valuation_of_algebraMap, v.intValuation_lt_one_iff_mem]; exact ha_mem
    have hval_s : v.valuation K (algebraMap (𝓞 K) K s.1) = 1 := by
      rw [v.valuation_of_algebraMap]; exact v.intValuation_eq_one_iff.mpr s.2
    have hlt_x : ValuativeRel.valuation K_v (algebraMap S K_v (algebraMap R S
        (IsLocalization.mk' R a s))) < 1 := by
      have heq : algebraMap S K_v (algebraMap R S (IsLocalization.mk' R a s)) =
          algebraMap K K_v (algebraMap R K (IsLocalization.mk' R a s)) :=
        RingHom.congr_fun hcomm _
      rw [heq, hlt_iff]
      have hs0 : algebraMap (𝓞 K) K s.1 ≠ 0 := fun h0 ↦
        s.2 (((FaithfulSMul.algebraMap_injective (𝓞 K) K) (by simpa using h0)) ▸ v.asIdeal.zero_mem)
      have hq : algebraMap R K (IsLocalization.mk' R a s) =
          algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K s.1 := by
        rw [eq_div_iff hs0]
        have hspec := congrArg (algebraMap R K) (IsLocalization.mk'_spec' R a s)
        rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 K) R K,
          ← IsScalarTower.algebraMap_apply (𝓞 K) R K] at hspec
        rw [mul_comm]; exact hspec
      rw [hq, map_div₀, hval_s, div_one]; exact hlt_a
    exact (Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr hlt_x) hx⟩
  refine ⟨C, ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hogg with h0 | h1
  · exact Or.inl ((WeierstrassCurve.hasGoodReduction_baseChange_iff R S hcomm (C • E)).mpr
      (hC ▸ (WeierstrassCurve.algorithmicOggExponent_eq_zero_iff E).mp h0))
  · exact Or.inr ((WeierstrassCurve.hasMultiplicativeReduction_baseChange_iff R S hcomm (C • E)).mpr
      (hC ▸ (WeierstrassCurve.algorithmicOggExponent_eq_one_iff E).mp h1))

end LocalGlobalHelpers

/-! ### Section 2: Characteristic-Free Multiplicative Tate Inertia -/

section MultiplicativeTateInertia

/-- **Characteristic-free unramifiedness of multiplicative Tate twists**: over any nonarchimedean
local field `F` of characteristic zero (including residue characteristic `2`), if an elliptic curve
`W / F` with multiplicative reduction is `F`-isomorphic to the quadratic twist
`(tateCurveAt q hq).quadraticTwist L` for a quadratic extension `L ⊂ AlgebraicClosure F`, then
`L / F` is unramified (i.e., `TauCeti.inertiaSubgroup F ≤ L.fixingSubgroup`). -/
theorem isUnramified_quadraticTwist_of_hasMultiplicativeReduction
    {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hmult : W.HasMultiplicativeReduction (ValuativeRel.valuation F).integer)
    (q : Fˣ)
    (hq : @Norm.norm F (TauCeti.normalizedNormedField F).toNorm (q : F) < 1)
    (L : IntermediateField F (AlgebraicClosure F))
    [Algebra.IsQuadraticExtension F L]
    (C : WeierstrassCurve.VariableChange F)
    (hCE : C • W =
      (@TauCeti.tateCurveAt F (TauCeti.normalizedNormedField F).toNormedCommRing
        (TauCeti.normalizedNormedField_completeSpace F)
        (TauCeti.normalizedNormedField_isUltrametricDist F) q hq).quadraticTwist L) :
    TauCeti.inertiaSubgroup F ≤ L.fixingSubgroup := by
  classical
  let _ : NormedField F := TauCeti.normalizedNormedField F
  have _ : CompleteSpace F := TauCeti.normalizedNormedField_completeSpace F
  have _ : IsUltrametricDist F := TauCeti.normalizedNormedField_isUltrametricDist F
  let E_tate := TauCeti.tateCurveAt q hq
  have _ : E_tate.IsElliptic := TauCeti.isElliptic_tateCurveAt q hq
  let k_F := IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer
  have _ : CharP k_F (ringChar k_F) := ringChar.charP k_F
  have hrc_prime : (ringChar k_F).Prime :=
    (CharP.char_is_prime_or_zero k_F (ringChar k_F)).resolve_right fun h0 ↦ by
      have _ : CharP k_F 0 := h0 ▸ ringChar.charP k_F
      have _ : CharZero k_F := CharP.charP_to_charZero k_F; exact not_finite k_F
  obtain ⟨r, hr_ge, hr⟩ := Nat.exists_infinite_primes (max 5 (ringChar k_F + 1))
  have hr_gt4 : 4 < r := by omega
  have hr_ne_rc : r ≠ ringChar k_F := by omega
  have hr_res : (r : k_F) ≠ 0 := fun h0 ↦
    hr_ne_rc ((hr.dvd_iff_eq hrc_prime.ne_one).mp ((ringChar.spec k_F r).mp h0))
  have hr_cop : r.Coprime (ringChar k_F) :=
    hr.coprime_iff_not_dvd.mpr fun hd ↦ hr_ne_rc ((hrc_prime.dvd_iff_eq hr.ne_one).mp hd).symm
  obtain ⟨d, PM, _, hPM_ord⟩ :=
    WeierstrassCurve.Affine.Point.exists_addOrderOf_eq_unramifiedExtension hmult hr hr_res
      (AlgebraicClosure F)
  let M : IntermediateField F (AlgebraicClosure F) :=
    TauCeti.unramifiedExtension F (AlgebraicClosure F) d
  have _ : FiniteDimensional F M := inferInstance
  have _ : FiniteDimensional F L := Module.finite_of_finrank_pos
    (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F L]; norm_num)
  let _ : ValuativeRel M := TauCeti.algebraicExtensionValuativeRel F M
  let _ : TopologicalSpace M := TauCeti.algebraicExtensionNormedFieldTopology F M
  have _ : ValuativeExtension F M := TauCeti.algebraicExtension_valuativeExtension F M
  have _ : IsNonarchimedeanLocalField M := TauCeti.finiteExtension_isNonarchimedeanLocalField F M
  have _ : TauCeti.IsUnramified F M := TauCeti.isUnramified_unramifiedExtension
  let N₀ : IntermediateField F (AlgebraicClosure F) := M ⊔ L
  have _ : FiniteDimensional F N₀ := IntermediateField.finiteDimensional_sup M L
  let N : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.normalClosure F N₀ (AlgebraicClosure F)
  have _ : FiniteDimensional F N := normalClosure.is_finiteDimensional F N₀ (AlgebraicClosure F)
  have _ : Normal F N := normalClosure.normal F N₀ (AlgebraicClosure F)
  have hMN : M ≤ N := le_sup_left.trans (IntermediateField.le_normalClosure N₀)
  have hLN : L ≤ N := le_sup_right.trans (IntermediateField.le_normalClosure N₀)
  let _ : Algebra L N := (IntermediateField.inclusion hLN).toAlgebra
  have _ : IsScalarTower F L N := IsScalarTower.of_algebraMap_eq' rfl
  let _ : ValuativeRel N := TauCeti.algebraicExtensionValuativeRel F N
  have _ : ValuativeExtension F N := TauCeti.algebraicExtension_valuativeExtension F N
  let N_F : NormedField F := TauCeti.normalizedNormedField F
  let N_N : NormedField N := TauCeti.algebraicExtensionNormedField F N
  let hNA_FN : @NormedAlgebra F N N_F N_N.toNormedDivisionRing.toNormedRing.toSeminormedRing :=
    { norm_smul_le := fun a x ↦ by
        let _ : NormedField N := N_N
        rw [Algebra.smul_def, norm_mul, TauCeti.algebraicExtensionNormedField_norm_algebraMap,
          TauCeti.normalizedNormedField_norm_def] }
  let iM : M →ₐ[F] N := IntermediateField.inclusion hMN
  let PN : (W.baseChange N).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := W.toAffine) iM PM
  let eC := W.pointEquivVariableChange N C
  let eCast := pointCast (congrArg (fun V : WeierstrassCurve F ↦ (V.baseChange N).toAffine) hCE)
  let eTw := E_tate.quadraticTwistPointEquiv L N
  let Φpt := (eC.symm.trans eCast).trans eTw
  let Q := Φpt PN
  have hQ_ord : addOrderOf Q = r := by
    have hPN_ord : addOrderOf PN = r := by
      rw [← hPM_ord]
      exact addOrderOf_injective (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) iM)
        (WeierstrassCurve.Affine.Point.map_injective (W' := W.toAffine) iM) PM
    rw [← hPN_ord]; exact Φpt.addOrderOf_eq PN
  have hQ_tors : r • Q = 0 := hQ_ord ▸ addOrderOf_nsmul_eq_zero Q
  intro σ hσ
  let σA : Gal(AlgebraicClosure F/F) := σ
  have hσM : σA.restrictNormal M = 1 := by
    apply AlgEquiv.ext; intro x; apply Subtype.ext
    exact (AlgEquiv.restrictNormal_commutes σA M x).trans
      ((IntermediateField.mem_fixingSubgroup_iff M σA).mp
        ((TauCeti.inertiaSubgroup_le_fixingSubgroup_iff M).mpr inferInstance hσ) x x.2)
  let σN : Gal(N/F) := σA.restrictNormal N
  have hσN_M : σN.toAlgHom.comp iM = iM := by
    ext x
    exact (AlgEquiv.restrictNormal_commutes σA N (iM x)).trans
      ((AlgEquiv.restrictNormal_commutes σA M x).symm.trans (by rw [hσM]; rfl))
  have hσPN : WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σN.toAlgHom PN = PN := by
    dsimp only [PN]; rw [WeierstrassCurve.Affine.Point.map_map, hσN_M]
  have hrestL : σN.restrictNormal L = σA.restrictNormal L := by
    apply AlgEquiv.ext; intro x; apply Subtype.ext
    have h1 : algebraMap L N (σN.restrictNormal L x) = σN (algebraMap L N x) :=
      AlgEquiv.restrictNormal_commutes σN L x
    calc ((σN.restrictNormal L x : L) : AlgebraicClosure F)
        = ((algebraMap L N (σN.restrictNormal L x) : N) : AlgebraicClosure F) := rfl
      _ = ((σN (algebraMap L N x) : N) : AlgebraicClosure F) := congrArg Subtype.val h1
      _ = σA x.1 := AlgEquiv.restrictNormal_commutes σA N (algebraMap L N x)
      _ = ((σA.restrictNormal L x : L) : AlgebraicClosure F) :=
          (AlgEquiv.restrictNormal_commutes σA L x).symm
  have hσQ : WeierstrassCurve.Affine.Point.map (W' := E_tate.toAffine) σN.toAlgHom Q =
      (Algebra.IsQuadraticExtension.quadraticCharacter F L (σA.restrictNormal L) : ℤ) • Q := by
    have hΦ : Φpt (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σN.toAlgHom PN) =
        (Algebra.IsQuadraticExtension.quadraticCharacter F L (σA.restrictNormal L) : ℤ) •
          WeierstrassCurve.Affine.Point.map (W' := E_tate.toAffine) σN.toAlgHom (Φpt PN) := by
      have h1 := (W.map_pointEquivVariableChange_symm N C σN.toAlgHom PN).symm
      have h2 := pointCast_map hCE σN.toAlgHom (eC.symm PN)
      dsimp only [Φpt, eC, eCast, eTw]
      simp only [AddEquiv.trans_apply]
      rw [h1, h2, E_tate.quadraticTwistPointEquiv_map_eq_quadraticCharacter_smul_map L N σN, hrestL]
    rw [hσPN] at hΦ
    have hsq :
        (Algebra.IsQuadraticExtension.quadraticCharacter F L (σA.restrictNormal L) : ℤ) *
        (Algebra.IsQuadraticExtension.quadraticCharacter F L (σA.restrictNormal L) : ℤ) = 1 := by
      rcases Int.units_eq_one_or
          (Algebra.IsQuadraticExtension.quadraticCharacter F L (σA.restrictNormal L)) with h1 | hm1
      · simp [h1]
      · simp [hm1]
    have hsm := congrArg
      ((Algebra.IsQuadraticExtension.quadraticCharacter F L (σA.restrictNormal L) : ℤ) • ·) hΦ
    rw [smul_smul, hsq, one_zsmul] at hsm; exact hsm.symm
  have hχ1 : Algebra.IsQuadraticExtension.quadraticCharacter F L (σA.restrictNormal L) = 1 := by
    rcases Int.units_eq_one_or
        (Algebra.IsQuadraticExtension.quadraticCharacter F L (σA.restrictNormal L)) with h1 | hm1
    · exact h1
    · exfalso
      have hneg : WeierstrassCurve.Affine.Point.map (W' := E_tate.toAffine) σN.toAlgHom Q = -Q := by
        rw [hσQ, hm1]; simp
      have hcont :
          @Continuous N N N_N.toUniformSpace.toTopologicalSpace
            N_N.toUniformSpace.toTopologicalSpace σN :=
        @AlgEquiv.continuous_of_valuativeExtension F _ _ _ _ N _ _ _ _ _
          (TauCeti.algebraicExtensionNormedFieldTopology F N)
          (TauCeti.algebraicExtension_isValuativeTopology F N) σN
      have hfix_μ : ∀ ζ : rootsOfUnity r N, restrictRootsOfUnity σN.toAlgHom r ζ = ζ := fun ζ ↦ by
        apply Subtype.ext; apply Units.ext; apply Subtype.ext
        have hpow : (((ζ : Nˣ) : N) : AlgebraicClosure F) ^ r = 1 := by
          have h1 : (ζ : Nˣ) ^ r = 1 := (mem_rootsOfUnity r _).mp ζ.2
          have h2 : (((((ζ : Nˣ) ^ r : Nˣ) : N) : AlgebraicClosure F)) = 1 := by rw [h1]; simp
          simpa [Units.val_pow_eq_pow_val] using h2
        exact (σA.restrictNormal_commutes N ((ζ : Nˣ) : N)).trans
          (TauCeti.apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one hσ hr_cop hpow)
      have hsq0 := @TauCeti.torsionByMap_tateCurveAt_sub_id_sq_eq_zero F N_F
        (TauCeti.normalizedNormedField_completeSpace F)
        (TauCeti.normalizedNormedField_isUltrametricDist F) N N_N hNA_FN
        (TauCeti.algebraicExtensionNormedField_completeSpace F N)
        (TauCeti.algebraicExtensionNormedField_isUltrametricDist F N) _
        q hq r σN.toAlgHom hcont hfix_μ
      let Qt : Submodule.torsionBy ℤ (E_tate.baseChange N).toAffine.Point (r : ℤ) :=
        ⟨Q, AddSubgroup.torsionBy.nsmul_iff.mpr hQ_tors⟩
      let T : Module.End ℤ (Submodule.torsionBy ℤ (E_tate.baseChange N).toAffine.Point (r : ℤ)) :=
        TauCeti.torsionByMap (r : ℤ)
          (WeierstrassCurve.Affine.Point.map (W' := E_tate.toAffine) σN.toAlgHom).toIntLinearMap -
          LinearMap.id
      have hstep : T Qt = (-2 : ℤ) • Qt := by
        apply Subtype.ext
        simp only [T, LinearMap.sub_apply, LinearMap.id_apply, Submodule.coe_sub,
          AddSubgroupClass.coe_zsmul]
        rw [TauCeti.coe_torsionByMap_apply]
        change WeierstrassCurve.Affine.Point.map (W' := E_tate.toAffine) σN.toAlgHom Q - Q =
          (-2 : ℤ) • Q
        rw [hneg]; abel
      have happ : (T ^ 2) Qt = 0 := LinearMap.congr_fun hsq0 Qt
      rw [pow_two, mul_apply_eq_comp, hstep, map_zsmul, hstep, smul_smul] at happ
      have h4Q : (4 : ℕ) • Q = 0 := by
        have hv : ((4 : ℕ) : ℤ) • Q = 0 := by simpa [Qt] using congrArg Subtype.val happ
        rwa [natCast_zsmul] at hv
      exact Nat.not_dvd_of_pos_of_lt (by decide) hr_gt4
        (hQ_ord ▸ addOrderOf_dvd_of_nsmul_eq_zero h4Q)
  have hL1 : σA.restrictNormal L = 1 :=
    (Algebra.IsQuadraticExtension.quadraticCharacter_eq_one_iff F L).mp hχ1
  change σA ∈ L.fixingSubgroup; rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact (AlgEquiv.restrictNormal_commutes σA L ⟨x, hx⟩).symm.trans
    (congrArg Subtype.val (AlgEquiv.congr_fun hL1 ⟨x, hx⟩))

private lemma natCard_rootsOfUnity_eq_of_isPrimitiveRoot {N : Type*} [Field N] {p : ℕ}
    (hp : p.Prime) {ζ : N} (hζ : IsPrimitiveRoot ζ p) :
    Nat.card (rootsOfUnity p N) = p := by
  classical
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let ζ_u : rootsOfUnity p N :=
    ⟨Units.mk0 ζ (hζ.ne_zero hp.ne_zero), (mem_rootsOfUnity p _).mpr (Units.ext hζ.pow_eq_one)⟩
  have hle : Nat.card (rootsOfUnity p N) ≤ p := by
    have _ : Finite (rootsOfUnity p N) := inferInstance
    let _ := Fintype.ofFinite (rootsOfUnity p N)
    rw [Nat.card_eq_fintype_card]
    have hinj : Function.Injective (fun z : rootsOfUnity p N ↦ (z.1 : N)) :=
      fun _ _ h ↦ Subtype.ext (Units.ext h)
    have hsub : Finset.image (fun z : rootsOfUnity p N ↦ (z.1 : N)) Finset.univ ⊆
        (Polynomial.X ^ p - 1 : Polynomial N).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
      rw [Multiset.mem_toFinset]
      exact (Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hp.pos 1)).mpr (by
        simp [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity p _).mp z.2])
    calc Fintype.card (rootsOfUnity p N)
        = (Finset.image (fun z : rootsOfUnity p N ↦ (z.1 : N)) Finset.univ).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Polynomial.X ^ p - 1 : Polynomial N).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (Polynomial.X ^ p - 1 : Polynomial N).roots.card := Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ p - 1 : Polynomial N).natDegree := Polynomial.card_roots' _
      _ = p := by simpa using Polynomial.natDegree_X_pow_sub_C (n := p) (a := (1 : N))
  have hge : p ≤ Nat.card (rootsOfUnity p N) := by
    have hord : orderOf ζ_u = p := by
      rw [orderOf_eq_iff hp.pos]
      refine ⟨by apply Subtype.ext; apply Units.ext; simpa [ζ_u, Units.val_pow_eq_pow_val]
        using hζ.pow_eq_one, fun m hmp hm hpow ↦ ?_⟩
      have h1 : ζ ^ m = 1 := by
        have hval := congrArg (fun a : rootsOfUnity p N ↦ (a.1 : N)) hpow
        simpa [ζ_u, Units.val_pow_eq_pow_val] using hval
      exact (Nat.not_dvd_of_pos_of_lt hm hmp) (hζ.dvd_of_pow_eq_one m h1)
    have hdv := orderOf_dvd_natCard ζ_u
    rw [hord] at hdv; exact Nat.le_of_dvd Nat.card_pos hdv
  exact le_antisymm hle hge

private lemma tateCurveAt_inertia_character_on_ext
    {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (q : Fˣ) (hq : @Norm.norm F (TauCeti.normalizedNormedField F).toNorm (q : F) < 1)
    {p : ℕ} [Fact p.Prime]
    (N : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F N] [Normal F N]
    [DecidableEq N] (ζN : N) (hζN : IsPrimitiveRoot ζN p)
    (C_T : AddSubgroup (Submodule.torsionBy ℤ
      ((@TauCeti.tateCurveAt F (TauCeti.normalizedNormedField F).toNormedCommRing
        (TauCeti.normalizedNormedField_completeSpace F)
        (TauCeti.normalizedNormedField_isUltrametricDist F) q hq).baseChange N).toAffine.Point
      (p : ℤ)))
    (hCT_card : Nat.card C_T = p) (φ : TauCeti.inertiaSubgroup F → (ZMod p)ˣ)
    (hCT_act : ∀ (σ : TauCeti.inertiaSubgroup F)
      (Q : Submodule.torsionBy ℤ
        ((@TauCeti.tateCurveAt F (TauCeti.normalizedNormedField F).toNormedCommRing
          (TauCeti.normalizedNormedField_completeSpace F)
          (TauCeti.normalizedNormedField_isUltrametricDist F) q hq).baseChange N).toAffine.Point
        (p : ℤ)), Q ∈ C_T →
      TauCeti.torsionByMap (p : ℤ)
        (WeierstrassCurve.Affine.Point.map (W' :=
          (@TauCeti.tateCurveAt F (TauCeti.normalizedNormedField F).toNormedCommRing
            (TauCeti.normalizedNormedField_completeSpace F)
            (TauCeti.normalizedNormedField_isUltrametricDist F) q hq).toAffine)
          ((σ.1 : Gal(AlgebraicClosure F/F)).restrictNormal N).toAlgHom).toIntLinearMap Q =
        (φ σ).1.val • Q) :
    (∀ σ : TauCeti.inertiaSubgroup F, φ σ = 1) ∨
      (∀ σ : TauCeti.inertiaSubgroup F,
        ((φ σ : (ZMod p)ˣ) : ZMod p) =
          PadicInt.toZMod (((cyclotomicCharacter (AlgebraicClosure F) p)
            σ.1.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])) := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let N_F : NormedField F := TauCeti.normalizedNormedField F
  let _ : ValuativeRel N := TauCeti.algebraicExtensionValuativeRel F N
  have _ : ValuativeExtension F N := TauCeti.algebraicExtension_valuativeExtension F N
  let N_N : NormedField N := TauCeti.algebraicExtensionNormedField F N
  let hNA_FN : @NormedAlgebra F N N_F N_N.toNormedDivisionRing.toNormedRing.toSeminormedRing :=
    { norm_smul_le := fun a x ↦ by
        let _ : NormedField N := N_N
        rw [Algebra.smul_def, norm_mul,
          TauCeti.algebraicExtensionNormedField_norm_algebraMap,
          TauCeti.normalizedNormedField_norm_def] }
  have hcont_of_gal : ∀ σN : Gal(N/F),
      @Continuous N N N_N.toUniformSpace.toTopologicalSpace
        N_N.toUniformSpace.toTopologicalSpace σN := fun σN ↦
    @AlgEquiv.continuous_of_valuativeExtension F _ _ _ _ N _ _ _ _ _
      (TauCeti.algebraicExtensionNormedFieldTopology F N)
      (TauCeti.algebraicExtension_isValuativeTopology F N) σN
  let ι_μ := @TauCeti.tateRootsOfUnityHom F N_F (TauCeti.normalizedNormedField_completeSpace F)
    (TauCeti.normalizedNormedField_isUltrametricDist F) N N_N hNA_FN
    (TauCeti.algebraicExtensionNormedField_completeSpace F N)
    (TauCeti.algebraicExtensionNormedField_isUltrametricDist F N) _ q hq p
  let π_u := @TauCeti.tateTorsionExponent F N_F (TauCeti.normalizedNormedField_completeSpace F)
    (TauCeti.normalizedNormedField_isUltrametricDist F) N N_N hNA_FN
    (TauCeti.algebraicExtensionNormedField_completeSpace F N)
    (TauCeti.algebraicExtensionNormedField_isUltrametricDist F N) _ q hq p
  let ζ_u : rootsOfUnity p N :=
    ⟨Units.mk0 ζN (hζN.ne_zero hp.ne_zero), (mem_rootsOfUnity p _).mpr (Units.ext hζN.pow_eq_one)⟩
  have hι_inj : Function.Injective ι_μ :=
    @TauCeti.tateRootsOfUnityHom_injective F N_F (TauCeti.normalizedNormedField_completeSpace F)
      (TauCeti.normalizedNormedField_isUltrametricDist F) N N_N hNA_FN
      (TauCeti.algebraicExtensionNormedField_completeSpace F N)
      (TauCeti.algebraicExtensionNormedField_isUltrametricDist F N) _ q hq p hp.ne_zero
  let M₀ := ι_μ.range
  by_cases hCM : C_T = M₀
  · right; intro σ
    let σA : Gal(AlgebraicClosure F/F) := σ.1; let σN : Gal(N/F) := σA.restrictNormal N
    let Q := ι_μ (Additive.ofMul ζ_u)
    have hQ_mem : Q ∈ C_T := hCM ▸ ⟨Additive.ofMul ζ_u, rfl⟩
    have hQ_ne : Q ≠ 0 := fun h0 ↦ by
      have hu : ζ_u = 1 := hι_inj (h0.trans (map_zero ι_μ).symm)
      exact hζN.ne_one hp.one_lt (congrArg (fun a : rootsOfUnity p N ↦ (a.1 : N)) hu)
    let c : ℤ_[p] := ((cyclotomicCharacter (AlgebraicClosure F) p) σA.toRingEquiv : ℤ_[p]ˣ)
    have hζ₀ : IsPrimitiveRoot (N.val ζN) p := hζN.map_of_injective N.val.injective
    have hσζ : σN ζN = ζN ^ (PadicInt.toZMod c).val := by
      apply Subtype.ext
      change algebraMap N (AlgebraicClosure F) (σA.restrictNormal N ζN) =
        (algebraMap N (AlgebraicClosure F) ζN) ^ (PadicInt.toZMod c).val
      rw [AlgEquiv.restrictNormal_commutes σA N ζN, ← padicInt_toZModPow_one_val c]
      exact cyclotomicCharacter.spec p (n := 1) σA.toRingEquiv (N.val ζN)
        (by simpa [pow_one] using hζ₀.pow_eq_one)
    have hres_ζ : restrictRootsOfUnity σN.toAlgHom p ζ_u = ζ_u ^ (PadicInt.toZMod c).val := by
      apply Subtype.ext; apply Units.ext; simpa [ζ_u, Units.val_pow_eq_pow_val] using hσζ
    have h2 : TauCeti.torsionByMap (p : ℤ)
        (WeierstrassCurve.Affine.Point.map σN.toAlgHom).toIntLinearMap Q =
        (PadicInt.toZMod c).val • Q := by
      have ht := @TauCeti.torsionByMap_tateRootsOfUnityHom F N_F
        (TauCeti.normalizedNormedField_completeSpace F)
        (TauCeti.normalizedNormedField_isUltrametricDist F) N N_N hNA_FN
        (TauCeti.algebraicExtensionNormedField_completeSpace F N)
        (TauCeti.algebraicExtensionNormedField_isUltrametricDist F N) _ q hq p N N_N hNA_FN
        (TauCeti.algebraicExtensionNormedField_completeSpace F N)
        (TauCeti.algebraicExtensionNormedField_isUltrametricDist F N) _ σN.toAlgHom
        (hcont_of_gal σN) ζ_u
      rw [hres_ζ] at ht; simpa [Q, ι_μ, ofMul_pow, map_nsmul] using ht
    have hpQ : p • Q = 0 := Subtype.ext (by
      rw [AddSubgroupClass.coe_nsmul, ← natCast_zsmul]; exact Q.2)
    exact zmod_eq_of_nsmul_eq hQ_ne hpQ ((hCT_act σ Q hQ_mem).symm.trans h2)
  · left
    have hM₀_card : Nat.card M₀ = p := by
      have heq : Nat.card M₀ = Nat.card (Additive (rootsOfUnity p N)) :=
        Nat.card_congr (AddEquiv.ofBijective (ι_μ.rangeRestrict)
          ⟨fun _ _ h ↦ hι_inj (congrArg Subtype.val h), ι_μ.rangeRestrict_surjective⟩).symm.toEquiv
      rw [heq, Nat.card_congr Additive.toMul, natCard_rootsOfUnity_eq_of_isPrimitiveRoot hp hζN]
    have hex_not : ∃ Q ∈ C_T, Q ∉ M₀ := by
      by_contra hall; push Not at hall
      have hle : C_T ≤ M₀ := fun Q hQ ↦ hall Q hQ
      have _ : Finite M₀ := Nat.finite_of_card_ne_zero (by rw [hM₀_card]; exact hp.ne_zero)
      let inc : C_T → M₀ := fun Q ↦ ⟨Q.1, hle Q.2⟩
      have hinj : Function.Injective inc := fun _ _ h ↦ Subtype.ext (congrArg (fun a : M₀ ↦ a.1) h)
      have hbij := hinj.bijective_of_nat_card_le (by rw [hCT_card, hM₀_card])
      apply hCM; ext Q
      exact ⟨fun hQ ↦ hle hQ, fun hQ ↦ by
        obtain ⟨R, hR⟩ := hbij.2 ⟨Q, hQ⟩
        have hRQ : R.1 = Q := congrArg (fun a : M₀ ↦ a.1) hR
        exact hRQ ▸ R.2⟩
    obtain ⟨Q, hQC, hQM⟩ := hex_not
    have hexact := @TauCeti.exact_tateRootsOfUnityHom_tateTorsionExponent F N_F
      (TauCeti.normalizedNormedField_completeSpace F)
      (TauCeti.normalizedNormedField_isUltrametricDist F) N N_N hNA_FN
      (TauCeti.algebraicExtensionNormedField_completeSpace F N)
      (TauCeti.algebraicExtensionNormedField_isUltrametricDist F N) _ q hq p
    have hπQ_ne : π_u Q ≠ 0 := fun h0 ↦ by rcases (hexact Q).mp h0 with ⟨ζ, rfl⟩; exact hQM ⟨ζ, rfl⟩
    intro σ
    let σN : Gal(N/F) := (σ.1 : Gal(AlgebraicClosure F/F)).restrictNormal N
    have hinv := @TauCeti.tateTorsionExponent_torsionByMap F N_F
      (TauCeti.normalizedNormedField_completeSpace F)
      (TauCeti.normalizedNormedField_isUltrametricDist F) N N_N hNA_FN
      (TauCeti.algebraicExtensionNormedField_completeSpace F N)
      (TauCeti.algebraicExtensionNormedField_isUltrametricDist F N) _ q hq p N N_N hNA_FN
      (TauCeti.algebraicExtensionNormedField_completeSpace F N)
      (TauCeti.algebraicExtensionNormedField_isUltrametricDist F N) _ σN.toAlgHom
      (hcont_of_gal σN) Q
    rw [hCT_act σ Q hQC, map_nsmul] at hinv
    have hpπ : p • π_u Q = 0 := by
      rw [← map_nsmul]
      have hpQ : p • Q = 0 := Subtype.ext (by
        rw [AddSubgroupClass.coe_nsmul, ← natCast_zsmul]; exact Q.2)
      rw [hpQ, map_zero]
    exact Units.ext (zmod_eq_of_nsmul_eq hπQ_ne hpπ (by simpa [ZMod.val_one] using hinv))

/-- **Local inertia dichotomy for multiplicative reduction**: if an elliptic curve `W / F` over a
nonarchimedean local field of characteristic zero has multiplicative reduction and `C ≤ W[p]` is an
order-`p` subgroup on which `TauCeti.inertiaSubgroup F` acts via `φ`, then either `φ = 1` or
`φ = χ_p mod p`. -/
theorem inertia_character_of_hasMultiplicativeReduction
    {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hmult : W.HasMultiplicativeReduction (ValuativeRel.valuation F).integer)
    {p : ℕ} [Fact p.Prime]
    (C : AddSubgroup (W.torsionPoints F p)) (hC_card : Nat.card C = p)
    (φ : TauCeti.inertiaSubgroup F → (ZMod p)ˣ)
    (hφ : ∀ (σ : TauCeti.inertiaSubgroup F) (P : W.torsionPoints F p), P ∈ C →
      Multiplicative.toAdd (W.modPGaloisRep F p σ.1) P = (φ σ).1.val • P) :
    (∀ σ : TauCeti.inertiaSubgroup F, φ σ = 1) ∨
      (∀ σ : TauCeti.inertiaSubgroup F,
        ((φ σ : (ZMod p)ˣ) : ZMod p) =
          PadicInt.toZMod (((cyclotomicCharacter (AlgebraicClosure F) p)
            σ.1.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])) := by
  classical
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NormedField F := TauCeti.normalizedNormedField F
  have _ : CompleteSpace F := TauCeti.normalizedNormedField_completeSpace F
  have _ : IsUltrametricDist F := TauCeti.normalizedNormedField_isUltrametricDist F
  have hnpg : ¬ W.HasPotentialGoodReduction (ValuativeRel.valuation F).integer :=
    hmult.not_hasPotentialGoodReduction
  have hj_gt : 1 < ‖W.j‖ := by
    have hnotint : ¬ W.j ∈ (ValuativeRel.valuation F).integer := fun hmem ↦
      hnpg ((WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j _).mpr ⟨⟨W.j, hmem⟩, rfl⟩)
    rw [TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one, not_le] at hnotint
    rw [TauCeti.normalizedNormedField_norm_def]; exact_mod_cast hnotint
  have hj0 : W.j ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hj_gt; linarith
  have hj1728 : W.j ≠ 1728 := fun h1728 ↦
    hnpg ((WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j _).mpr
      ⟨1728, by rw [h1728]; exact map_ofNat _ 1728⟩)
  let q : Fˣ := TauCeti.tateParameterOfJ W.j hj_gt
  have hq : ‖(q : F)‖ < 1 := TauCeti.norm_tateParameterOfJ_lt_one W.j hj_gt
  let E_tate := TauCeti.tateCurveAt q hq
  have _ : E_tate.IsElliptic := TauCeti.isElliptic_tateCurveAt q hq
  have hj_eq : E_tate.j = W.j := TauCeti.j_tateCurveAt_tateParameterOfJ W.j hj_gt
  have hex_iso : ∃ Ψ : W.torsionPoints F p ≃+ E_tate.torsionPoints F p,
      ∀ (σ : TauCeti.inertiaSubgroup F) (P : W.torsionPoints F p),
        Ψ (Multiplicative.toAdd (W.modPGaloisRep F p σ.1) P) =
          Multiplicative.toAdd (E_tate.modPGaloisRep F p σ.1) (Ψ P) := by
    rcases WeierstrassCurve.exists_smul_eq_or_exists_smul_eq_quadraticTwist_of_j_eq
        E_tate (Ω := AlgebraicClosure F) (hj_eq ▸ hj0) (hj_eq ▸ hj1728) W hj_eq.symm with
        ⟨C₁, hC₁⟩ | ⟨L, hquad, C₁, hC₁⟩
    · let eC := W.pointEquivVariableChange (AlgebraicClosure F) C₁
      let eCast := pointCast (congrArg
        (fun V : WeierstrassCurve F ↦ (V.baseChange (AlgebraicClosure F)).toAffine) hC₁)
      let Φ := eC.symm.trans eCast
      refine ⟨AddEquiv.torsionByCongr Φ (p : ℤ), fun σ P ↦ Subtype.ext ?_⟩
      rw [AddEquiv.torsionByCongr_apply_coe, WeierstrassCurve.coe_modPGaloisRep_apply,
        WeierstrassCurve.coe_modPGaloisRep_apply, AddEquiv.torsionByCongr_apply_coe]
      simp only [Φ, AddEquiv.trans_apply]
      rw [← W.map_pointEquivVariableChange_symm (AlgebraicClosure F) C₁ σ.1.toAlgHom P.1,
        pointCast_map hC₁ σ.1.toAlgHom]
    · have hunram : TauCeti.inertiaSubgroup F ≤ L.fixingSubgroup :=
        isUnramified_quadraticTwist_of_hasMultiplicativeReduction W hmult q hq L C₁ hC₁
      let eC := W.pointEquivVariableChange (AlgebraicClosure F) C₁
      let eCast := pointCast (congrArg
        (fun V : WeierstrassCurve F ↦ (V.baseChange (AlgebraicClosure F)).toAffine) hC₁)
      let eTw := E_tate.quadraticTwistPointEquiv L (AlgebraicClosure F)
      let Φ := (eC.symm.trans eCast).trans eTw
      refine ⟨AddEquiv.torsionByCongr Φ (p : ℤ), fun σ P ↦ Subtype.ext ?_⟩
      rw [AddEquiv.torsionByCongr_apply_coe, WeierstrassCurve.coe_modPGaloisRep_apply,
        WeierstrassCurve.coe_modPGaloisRep_apply, AddEquiv.torsionByCongr_apply_coe]
      have hL1 : (σ.1 : Gal(AlgebraicClosure F/F)).restrictNormal L = 1 := by
        apply AlgEquiv.ext; intro x; apply Subtype.ext
        have hfix := (IntermediateField.mem_fixingSubgroup_iff L σ.1).mp (hunram σ.2) x.1 x.2
        exact (AlgEquiv.restrictNormal_commutes (σ.1 : Gal(AlgebraicClosure F/F)) L x).trans hfix
      have hχ1 : Algebra.IsQuadraticExtension.quadraticCharacter F L
          ((σ.1 : Gal(AlgebraicClosure F/F)).restrictNormal L) = 1 := by rw [hL1, map_one]
      simp only [Φ, AddEquiv.trans_apply]
      rw [← W.map_pointEquivVariableChange_symm (AlgebraicClosure F) C₁ σ.1.toAlgHom P.1,
        pointCast_map hC₁ σ.1.toAlgHom,
        E_tate.quadraticTwistPointEquiv_map_eq_quadraticCharacter_smul_map L (AlgebraicClosure F)
          (σ.1 : Gal(AlgebraicClosure F/F)), hχ1, Units.val_one, one_zsmul]
  obtain ⟨Ψ, hΨ⟩ := hex_iso
  obtain ⟨ζ₀, hζ₀⟩ := exists_isPrimitiveRoot_of_isAlgClosed (F := AlgebraicClosure F) hp
  let M_div : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.map (separableClosure F (AlgebraicClosure F)).val (E_tate.divisionField p)
  have _ : FiniteDimensional F (E_tate.divisionField p) :=
    WeierstrassCurve.finiteDimensional_divisionField E_tate p
  have _ : FiniteDimensional F M_div :=
    Module.Finite.equiv (IntermediateField.equivMap _ _).toLinearEquiv
  have _ : FiniteDimensional F (IntermediateField.adjoin F ({ζ₀} : Set (AlgebraicClosure F))) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ₀)
  let N₀ : IntermediateField F (AlgebraicClosure F) :=
    M_div ⊔ IntermediateField.adjoin F ({ζ₀} : Set (AlgebraicClosure F))
  have _ : FiniteDimensional F N₀ := IntermediateField.finiteDimensional_sup _ _
  let N : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.normalClosure F N₀ (AlgebraicClosure F)
  have _ : FiniteDimensional F N := normalClosure.is_finiteDimensional F N₀ (AlgebraicClosure F)
  have _ : Normal F N := normalClosure.normal F N₀ (AlgebraicClosure F)
  let fN : (E_tate.baseChange N).toAffine.Point →+
      (E_tate.baseChange (AlgebraicClosure F)).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := E_tate.toAffine) N.val
  let hN_tor : Submodule.torsionBy ℤ (E_tate.baseChange N).toAffine.Point (p : ℤ) →+
      E_tate.torsionPoints F p :=
    { toFun := fun P ↦ ⟨fN P.1, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        have hP2 : (p : ℤ) • P.1 = 0 := P.2
        rw [← natCast_zsmul, ← map_zsmul, hP2, map_zero])⟩
      map_zero' := Subtype.ext (map_zero fN)
      map_add' := fun P Q ↦ Subtype.ext (map_add fN P.1 Q.1) }
  have hN_inj : Function.Injective hN_tor := fun P Q h ↦
    Subtype.ext (WeierstrassCurve.Affine.Point.map_injective N.val (congrArg Subtype.val h))
  have hcard_Ω : Nat.card (E_tate.torsionPoints F p) = p ^ 2 :=
    natCard_torsionPoints_eq E_tate hp.ne_zero
  have hcard_N : Nat.card (Submodule.torsionBy ℤ (E_tate.baseChange N).toAffine.Point (p : ℤ)) =
      p ^ 2 := natCard_torsionBy_normalExt_eq E_tate hp N
    (le_sup_left.trans (IntermediateField.le_normalClosure N₀))
  have _ : Finite (E_tate.torsionPoints F p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_Ω]; exact pow_ne_zero 2 hp.ne_zero)
  have _ : Finite (Submodule.torsionBy ℤ (E_tate.baseChange N).toAffine.Point (p : ℤ)) :=
    Finite.of_injective hN_tor hN_inj
  let eN : Submodule.torsionBy ℤ (E_tate.baseChange N).toAffine.Point (p : ℤ) ≃+
      E_tate.torsionPoints F p :=
    AddEquiv.ofBijective hN_tor (hN_inj.bijective_of_nat_card_le (by rw [hcard_N, hcard_Ω]))
  let Φ_tot := Ψ.trans eN.symm
  let C_T := C.map Φ_tot.toAddMonoidHom
  have hCT_card : Nat.card C_T = p :=
    ((Nat.card_congr (AddSubgroup.equivMapOfInjective C Φ_tot.toAddMonoidHom
      Φ_tot.injective).toEquiv).symm).trans hC_card
  have hζ_mem : ζ₀ ∈ N := (le_sup_right.trans (IntermediateField.le_normalClosure N₀))
    (IntermediateField.mem_adjoin_simple_self F ζ₀)
  let ζN : N := ⟨ζ₀, hζ_mem⟩
  have hζN_prim : IsPrimitiveRoot ζN p :=
    (IsPrimitiveRoot.map_iff_of_injective N.val.injective).mp hζ₀
  refine tateCurveAt_inertia_character_on_ext q hq N ζN hζN_prim C_T hCT_card φ ?_
  rintro σ _ ⟨P, hPC, rfl⟩
  apply eN.injective; apply Subtype.ext
  have hcomm : (σ.1 : Gal(AlgebraicClosure F/F)).toAlgHom.comp N.val =
      N.val.comp ((σ.1 : Gal(AlgebraicClosure F/F)).restrictNormal N).toAlgHom := by
    ext x; exact (AlgEquiv.restrictNormal_commutes (σ.1 : Gal(AlgebraicClosure F/F)) N x).symm
  have hleft : (eN (TauCeti.torsionByMap (p : ℤ)
      (WeierstrassCurve.Affine.Point.map (W' := E_tate.toAffine)
        ((σ.1 : Gal(AlgebraicClosure F/F)).restrictNormal N).toAlgHom).toIntLinearMap
        (Φ_tot.toAddMonoidHom P))).1 =
      WeierstrassCurve.Affine.Point.map (W' := E_tate.toAffine)
        (σ.1 : Gal(AlgebraicClosure F/F)).toAlgHom (Ψ P).1 := by
    change fN ((TauCeti.torsionByMap (p : ℤ)
        (WeierstrassCurve.Affine.Point.map (W' := E_tate.toAffine)
          ((σ.1 : Gal(AlgebraicClosure F/F)).restrictNormal N).toAlgHom).toIntLinearMap
          (eN.symm (Ψ P))).1) = _
    rw [TauCeti.coe_torsionByMap_apply]
    change fN (WeierstrassCurve.Affine.Point.map (W' := E_tate.toAffine)
        ((σ.1 : Gal(AlgebraicClosure F/F)).restrictNormal N).toAlgHom (eN.symm (Ψ P)).1) = _
    dsimp only [fN]
    rw [WeierstrassCurve.Affine.Point.map_map, ← hcomm, ← WeierstrassCurve.Affine.Point.map_map]
    have h2 : WeierstrassCurve.Affine.Point.map (W' := E_tate.toAffine) N.val (eN.symm (Ψ P)).1 =
        (Ψ P).1 := congrArg Subtype.val (eN.apply_symm_apply (Ψ P))
    rw [h2]
  have hright : (eN ((φ σ).1.val • Φ_tot.toAddMonoidHom P)).1 = ((φ σ).1.val • Ψ P).1 := by
    rw [map_nsmul]; exact congrArg (fun x ↦ ((φ σ).1.val • x).1) (eN.apply_symm_apply (Ψ P))
  rw [hleft, hright]
  have hact := congrArg Subtype.val (hΨ σ P)
  rw [WeierstrassCurve.coe_modPGaloisRep_apply, hφ σ P hPC, map_nsmul] at hact
  exact hact.symm

end MultiplicativeTateInertia

/-! ### Section 3: Good Ordinary Reduction and Semistable Inertia Away from `p` -/

section GoodOrdinaryAndTameInertia

private lemma isAlgClosed_residueField_valuationSubring
    {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) :
    IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring) := by
  refine IsAlgClosed.of_exists_root _ fun f hf_mon hf_irr ↦ ?_
  let O := v.valuationSubring; let π := IsLocalRing.residue O
  have hsurj : Function.Surjective π := IsLocalRing.residue_surjective
  let liftC : ℕ → O := fun i ↦ Classical.choose (hsurj (f.coeff i))
  let g : Polynomial O := Polynomial.X ^ f.natDegree +
    ∑ i ∈ Finset.range f.natDegree, Polynomial.C (liftC i) * Polynomial.X ^ i
  have hcoeff_sum : ∀ n : ℕ, (∑ i ∈ Finset.range f.natDegree,
      Polynomial.C (liftC i) * Polynomial.X ^ i).coeff n =
      if n < f.natDegree then liftC n else 0 := fun n ↦ by
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
      mul_one, mul_zero]
    by_cases hlt : n < f.natDegree
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), Finset.sum_eq_single n]
      · simp
      · intro b _ hbn; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hbn
      · intro hn; exact absurd (Finset.mem_range.mpr hlt) hn
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
      exact Finset.sum_eq_zero fun b hb ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ Finset.mem_range.mp hb) hlt
  have hg_map : g.map π = f := by
    ext n; rw [Polynomial.coeff_map]
    simp only [g, Polynomial.coeff_add, Polynomial.coeff_X_pow, hcoeff_sum]
    by_cases hlt : n < f.natDegree
    · have hne : n ≠ f.natDegree := Nat.ne_of_lt hlt
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
        zero_add]
      exact Classical.choose_spec (hsurj (f.coeff n))
    · by_cases heq : n = f.natDegree
      · subst heq
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)), add_zero, map_one]
        exact hf_mon.coeff_natDegree.symm
      · have hgt : f.natDegree < n := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), add_zero, map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
  have hg_mon : g.Monic := by
    have hdeg_sum : (∑ i ∈ Finset.range f.natDegree,
        Polynomial.C (liftC i) * Polynomial.X ^ i).degree <
        (Polynomial.X ^ f.natDegree : Polynomial O).degree := by
      rw [Polynomial.degree_X_pow]; refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      exact fun i hi ↦ lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i _)
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
    exact (Polynomial.monic_X_pow f.natDegree).add_of_left hdeg_sum
  have hg_ne0 : (g.map (algebraMap O K)).degree ≠ 0 := by
    have hmonK : (g.map (algebraMap O K)).Monic := hg_mon.map (algebraMap O K)
    rw [Polynomial.degree_eq_natDegree hmonK.ne_zero,
      Polynomial.natDegree_map_eq_of_injective Subtype.val_injective]
    have hdeg_g : g.natDegree = f.natDegree := by
      have h1 := congrArg Polynomial.natDegree hg_map; rwa [hg_mon.natDegree_map] at h1
    rw [hdeg_g]; exact Nat.cast_ne_zero.mpr hf_irr.natDegree_pos.ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (g.map (algebraMap O K)) hg_ne0
  have hr_mem : r ∈ O := by
    have hr_int : IsIntegral O r := ⟨g, hg_mon, by simpa [Polynomial.aeval_def] using hr⟩
    obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
    exact (hx : (x : K) = r) ▸ x.2
  refine ⟨π ⟨r, hr_mem⟩, ?_⟩
  rw [← hg_map]; change Polynomial.eval (π ⟨r, hr_mem⟩) (g.map π) = 0
  rw [Polynomial.eval_map_apply]
  have hgeval : g.eval ⟨r, hr_mem⟩ = 0 := Subtype.val_injective (by
    change algebraMap O K (g.eval ⟨r, hr_mem⟩) = 0; rw [← Polynomial.eval_map_apply]; exact hr)
  rw [hgeval, map_zero]

open PaperLib.GaloisRepresentation.ModularNewform.OrdinaryTorsionReduction in
private lemma canonical_and_noncanonical_ell_subgroups_of_eq
    {K Γ₀ : Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) [DecidableEq (IsLocalRing.ResidueField v.valuationSubring)]
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP (IsLocalRing.ResidueField v.valuationSubring) ℓ]
    [IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring)]
    (W_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic]
    (hord : (W_O.map (IsLocalRing.residue v.valuationSubring)).IsOrdinary ℓ)
    {W_K : WeierstrassCurve K} (hW_eq : W_O.baseChange K = W_K)
    [WeierstrassCurve.IsIntegral v.valuationSubring W_K.toAffine]
    [(WeierstrassCurve.integralModel v.valuationSubring W_K.toAffine).IsElliptic] :
    let W := W_K.toAffine
    let W_k := ((WeierstrassCurve.integralModel v.valuationSubring W).map
      (IsLocalRing.residue v.valuationSubring)).toAffine
    let T := AddSubgroup.torsionBy W.Point (ℓ : ℤ)
    let C₀ := T ⊓ (WeierstrassCurve.Affine.Point.reductionHom v (W := W)).ker
    Nat.card T = ℓ ^ 2 ∧ Nat.card C₀ = ℓ ∧
    (∀ C : AddSubgroup W.Point, C ≤ T → Nat.card C = ℓ → C ≠ C₀ →
      Set.BijOn (WeierstrassCurve.Affine.Point.reductionHom v (W := W)) (C : Set W.Point)
        (AddSubgroup.torsionBy W_k.Point (ℓ : ℤ) : Set W_k.Point)) ∧
    Nat.card {C : AddSubgroup W.Point // C ≤ T ∧ Nat.card C = ℓ} = ℓ + 1 := by
  subst hW_eq; exact canonical_and_noncanonical_ell_subgroups v W_O hord

open scoped Pointwise in
private lemma mem_valuationSubring_inertiaSubgroup
    {F Γ₀ : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [LinearOrderedCommGroupWithZero Γ₀]
    (v_Ω : Valuation (AlgebraicClosure F) Γ₀)
    (hv_Ω : (v_Ω.comap (algebraMap F (AlgebraicClosure F))).IsEquiv (ValuativeRel.valuation F))
    (σ : TauCeti.inertiaSubgroup F) :
    ∃ τ : ValuationSubring.decompositionSubgroup F v_Ω.valuationSubring,
      (τ : Gal(AlgebraicClosure F/F)) = σ.1 ∧
      τ ∈ ValuationSubring.inertiaSubgroup F v_Ω.valuationSubring := by
  classical
  let Ω := AlgebraicClosure F
  let σA : Gal(Ω/F) := σ.1; let σA_inv : Gal(Ω/F) := σA⁻¹
  have hcomap_inv : (v_Ω.comap (σA_inv : Ω →+* Ω)).IsEquiv v_Ω := by
    have h1 : ((v_Ω.comap (σA_inv : Ω →+* Ω)).comap (algebraMap F Ω)).IsEquiv
        (ValuativeRel.valuation F) := by
      have heq : (v_Ω.comap (σA_inv : Ω →+* Ω)).comap (algebraMap F Ω) =
          v_Ω.comap (algebraMap F Ω) := by ext a; simp [Valuation.comap_apply]
      rwa [heq]
    exact TauCeti.algebraicExtensionValuation_isEquiv h1 hv_Ω
  have hdecomp : σA ∈ ValuationSubring.decompositionSubgroup F v_Ω.valuationSubring := by
    ext x
    have hsm : x ∈ σA • v_Ω.valuationSubring ↔ σA_inv x ∈ v_Ω.valuationSubring :=
      Subring.mem_pointwise_smul_iff_inv_smul_mem (S := v_Ω.valuationSubring.toSubring)
    rw [hsm, v_Ω.mem_valuationSubring_iff, v_Ω.mem_valuationSubring_iff]
    exact hcomap_inv.le_one_iff_le_one
  refine ⟨⟨σA, hdecomp⟩, rfl, ?_⟩
  rw [ValuationSubring.mem_inertiaSubgroup_iff_sub_mem_maximalIdeal]; intro x
  let E : IntermediateField F Ω := IntermediateField.adjoin F ({x.1} : Set Ω)
  have _ : FiniteDimensional F E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x.1)
  let M : IntermediateField F Ω := IntermediateField.normalClosure F E Ω
  let _ : ValuativeRel M := TauCeti.finiteIntermediateFieldValuativeRel F Ω M
  let _ : TopologicalSpace M := TauCeti.finiteIntermediateFieldTopology F Ω M
  have _ : IsNonarchimedeanLocalField M :=
    TauCeti.finiteIntermediateField_isNonarchimedeanLocalField F Ω M
  have _ : ValuativeExtension F M := TauCeti.finiteIntermediateField_valuativeExtension F Ω M
  let xM : M := algebraMap E M ⟨x.1, IntermediateField.subset_adjoin F _ (Set.mem_singleton x.1)⟩
  have hvM : (v_Ω.comap (algebraMap M Ω)).IsEquiv (ValuativeRel.valuation M) := by
    have h1 : ((v_Ω.comap (algebraMap M Ω)).comap (algebraMap F M)).IsEquiv
        (ValuativeRel.valuation F) := by
      have heq : (v_Ω.comap (algebraMap M Ω)).comap (algebraMap F M) =
          v_Ω.comap (algebraMap F Ω) := by
        ext a; change v_Ω (algebraMap M Ω (algebraMap F M a)) = v_Ω (algebraMap F Ω a)
        rw [← IsScalarTower.algebraMap_apply F M Ω]
      rwa [heq]
    exact TauCeti.algebraicExtensionValuation_isEquiv h1 (ValuativeRel.isEquiv _ _)
  have hxM_int : xM ∈ (ValuativeRel.valuation M).integer := by
    rw [Valuation.mem_integer_iff, ← hvM.le_one_iff_le_one]
    exact (v_Ω.mem_valuationSubring_iff _).mp x.2
  have hres_mem := TauCeti.restrictNormal_mem_lowerRamificationGroup_zero (L := M) σ.2
  rw [TauCeti.LocalFieldsRamification.lowerRamificationGroup_def,
    TauCeti.IsLocalRing.mem_ramificationGroup_zero_iff] at hres_mem
  have hltM := hres_mem ⟨xM, hxM_int⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one] at hltM
  have hltΩ : v_Ω (σA x.1 - x.1) < 1 := by
    have h := hvM.lt_one_iff_lt_one.mpr hltM
    have hcomm : algebraMap M Ω ((σA.restrictNormal M • (⟨xM, hxM_int⟩ :
        ↥(ValuativeRel.valuation M).integer) - ⟨xM, hxM_int⟩ :
        ↥(ValuativeRel.valuation M).integer) : M) = σA x.1 - x.1 := by
      change algebraMap M Ω (σA.restrictNormal M xM - xM) = σA x.1 - x.1
      rw [map_sub, AlgEquiv.restrictNormal_commutes]; rfl
    rwa [Valuation.comap_apply, hcomm] at h
  exact (Valuation.mem_maximalIdeal_iff (v := v_Ω)).mpr hltΩ

private lemma character_eq_cyclotomic_of_trivial_quotient
    {F : Type u} [Field F] [CharZero F] [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (C : AddSubgroup (W.torsionPoints F p)) (hC_card : Nat.card C = p)
    (σ : Field.absoluteGaloisGroup F) (u : (ZMod p)ˣ)
    (hC_act : ∀ P ∈ C, Multiplicative.toAdd (W.modPGaloisRep F p σ) P = u.1.val • P)
    (hquot : ∀ Q : W.torsionPoints F p,
      Multiplicative.toAdd (W.modPGaloisRep F p σ) Q - Q ∈ C) :
    (u : ZMod p) = PadicInt.toZMod (((cyclotomicCharacter (AlgebraicClosure F) p)
      σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) := by
  classical
  have hp : p.Prime := Fact.out
  have _ : Finite C := Nat.finite_of_card_ne_zero (by rw [hC_card]; exact hp.ne_zero)
  have _ : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (by rw [hC_card]; exact hp.one_lt)
  open PaperLib.NumberTheory in
  have hfin2 : Module.finrank (ZMod p) (W.torsionPoints F p) = 2 := torsionPoints_zmod_finrank W
  obtain ⟨⟨P₀, hP₀C⟩, hP₀_ne⟩ := exists_ne (0 : C)
  have hP₀_ne0 : P₀ ≠ 0 := fun h ↦ hP₀_ne (Subtype.ext h)
  have hT_card : Nat.card (W.torsionPoints F p) = p ^ 2 := natCard_torsionPoints_eq W hp.ne_zero
  have hQ_ex : ∃ Q : W.torsionPoints F p, Q ∉ C := by
    by_contra hall; push Not at hall
    have htop : C = ⊤ := eq_top_iff.mpr fun Q _ ↦ hall Q
    have hc : Nat.card C = Nat.card (W.torsionPoints F p) := by
      rw [htop]; exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
    rw [hC_card, hT_card] at hc
    exact ne_of_lt (by nlinarith [hp.two_le] : p < p ^ 2) hc
  obtain ⟨Q, hQ_notC⟩ := hQ_ex
  have hlin : LinearIndependent (ZMod p) ![P₀, Q] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hsum : g 0 • P₀ + g 1 • Q = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hQ_eq : Q = (-(g 1)⁻¹ * g 0) • P₀ := by
        have h3 := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hsum)
        rw [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_neg, smul_smul] at h3
        simpa [neg_mul] using h3
      have hsm : (-(g 1)⁻¹ * g 0) • P₀ = (-(g 1)⁻¹ * g 0).val • P₀ := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (-(g 1)⁻¹ * g 0), Nat.cast_smul_eq_nsmul]
      exact hQ_notC (hQ_eq ▸ hsm ▸ C.nsmul_mem hP₀C _)
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hsum; exact (smul_eq_zero.mp hsum).resolve_right hP₀_ne0
    intro i; fin_cases i <;> assumption
  let b : Module.Basis (Fin 2) (ZMod p) (W.torsionPoints F p) :=
    basisOfLinearIndependentOfCardEqFinrank hlin (by rw [Fintype.card_fin, hfin2])
  have hb0 : b 0 = P₀ := by simp [b]
  have hb1 : b 1 = Q := by simp [b]
  let T_σ := modPGaloisRepEnd F W p σ
  have hT_P₀ : T_σ (b 0) = (u : ZMod p) • b 0 := by
    rw [hb0, modPGaloisRepEnd_apply, hC_act P₀ hP₀C]
    conv_rhs => rw [← ZMod.natCast_zmod_val (u : ZMod p), Nat.cast_smul_eq_nsmul]
  have hdiff_in_C : T_σ (b 1) - b 1 ∈ C := by rw [hb1, modPGaloisRepEnd_apply]; exact hquot Q
  have hex_a : ∃ a : ZMod p, T_σ (b 1) - b 1 = a • b 0 := by
    have hpP₀ : p • P₀ = 0 := Subtype.ext (by
      rw [AddSubgroup.coe_nsmul, ← natCast_zsmul]; exact AddSubgroup.torsionBy.nsmul_iff.mp P₀.2)
    have hordP₀ : addOrderOf P₀ = p := addOrderOf_eq_prime hpP₀ hP₀_ne0
    have hle : AddSubgroup.zmultiples P₀ ≤ C := AddSubgroup.zmultiples_le.mpr hP₀C
    let inc : AddSubgroup.zmultiples P₀ → C := fun x ↦ ⟨x.1, hle x.2⟩
    have hinj : Function.Injective inc := fun _ _ h ↦ Subtype.ext (congrArg (fun a : C ↦ a.1) h)
    have hbij := hinj.bijective_of_nat_card_le (by rw [Nat.card_zmultiples, hordP₀, hC_card])
    obtain ⟨⟨_, ⟨m, rfl⟩⟩, hm⟩ := hbij.2 ⟨T_σ (b 1) - b 1, hdiff_in_C⟩
    refine ⟨(m : ZMod p), ?_⟩
    have hm_eq : m • P₀ = T_σ (b 1) - b 1 := congrArg (fun a : C ↦ a.1) hm
    rw [← hm_eq, hb0]
    have hdvd : (p : ℤ) ∣ m - ((m : ZMod p).val : ℤ) := by
      rw [← Int.modEq_iff_dvd]; exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by simp)
    obtain ⟨t, ht⟩ := hdvd
    have h1 : m = ((m : ZMod p).val : ℤ) + t * (p : ℤ) := by linarith
    conv_lhs => rw [h1]
    rw [add_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul, hpP₀, zsmul_zero, add_zero]
    conv_rhs => rw [← ZMod.natCast_zmod_val (m : ZMod p), Nat.cast_smul_eq_nsmul]
  obtain ⟨a, ha⟩ := hex_a
  have hT_Q : T_σ (b 1) = a • b 0 + (1 : ZMod p) • b 1 := by
    rw [one_smul]; exact eq_add_of_sub_eq ha
  have hdet_mat : (LinearMap.toMatrix b b T_σ).det = (u : ZMod p) := by
    rw [Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix b b T_σ 0 0 = (u : ZMod p) := by
      rw [LinearMap.toMatrix_apply, hT_P₀, map_smul, b.repr_self]; simp
    have h10 : LinearMap.toMatrix b b T_σ 1 0 = 0 := by
      rw [LinearMap.toMatrix_apply, hT_P₀, map_smul, b.repr_self]; simp
    have h11 : LinearMap.toMatrix b b T_σ 1 1 = 1 := by
      rw [LinearMap.toMatrix_apply, hT_Q, map_add, map_smul, map_smul, b.repr_self, b.repr_self]
      simp
    rw [h00, h10, h11]; ring
  rw [← hdet_mat, LinearMap.det_toMatrix]; exact modPGaloisRep_end_det_eq_cyclotomic W σ

private lemma goodOrdinary_canonical_of_val_model
    {F Γ₀ : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [DecidableEq (AlgebraicClosure F)]
    [LinearOrderedCommGroupWithZero Γ₀]
    (v_Ω : Valuation (AlgebraicClosure F) Γ₀)
    (hv_Ω : (v_Ω.comap (algebraMap F (AlgebraicClosure F))).IsEquiv (ValuativeRel.valuation F))
    {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer) p]
    (W : WeierstrassCurve F)
    (hord : W.HasGoodOrdinaryReduction (ValuativeRel.valuation F).integer p) :
    ∃ C₀ : AddSubgroup (W.torsionPoints F p),
      (∀ (σ : TauCeti.inertiaSubgroup F) (Q : W.torsionPoints F p),
        Multiplicative.toAdd (W.modPGaloisRep F p σ.1) Q - Q ∈ C₀) ∧
      (∀ (C : AddSubgroup (W.torsionPoints F p)), Nat.card C = p → C ≠ C₀ →
        ∃ P ∈ C, P ≠ 0 ∧ ∀ (σ : TauCeti.inertiaSubgroup F) (u : (ZMod p)ˣ),
          Multiplicative.toAdd (W.modPGaloisRep F p σ.1) P = u.1.val • P → u = 1) := by
  classical
  have hp : p.Prime := Fact.out
  let O_F := ↥(ValuativeRel.valuation F).integer; let Ω := AlgebraicClosure F
  have hgood : W.HasGoodReduction O_F := hord.toHasGoodReduction
  have _ : WeierstrassCurve.IsIntegral O_F W := by
    simpa [one_smul] using hgood.toIsMinimal.val_Δ_maximal.1
  have _ : (WeierstrassCurve.integralModel O_F W).IsElliptic :=
    ⟨(WeierstrassCurve.hasGoodReduction_iff_isUnit_integralModel_Δ O_F W).mp hgood⟩
  let fO : O_F →+* v_Ω.valuationSubring :=
    { toFun := fun a ↦ ⟨algebraMap F Ω a.1, (v_Ω.mem_valuationSubring_iff _).mpr <|
        hv_Ω.le_one_iff_le_one.mpr ((Valuation.mem_integer_iff _ _).mp a.2)⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have hfO_loc : IsLocalHom fO := ⟨fun a ha ↦ by
    by_contra hnu
    have hlt' : v_Ω (fO a : Ω) < 1 :=
      hv_Ω.lt_one_iff_lt_one.mpr (Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp hnu)
    exact (IsLocalRing.mem_maximalIdeal _).mp
      ((Valuation.mem_maximalIdeal_iff (v := v_Ω)).mpr hlt') ha⟩
  have _ : IsAlgClosed (IsLocalRing.ResidueField v_Ω.valuationSubring) :=
    isAlgClosed_residueField_valuationSubring v_Ω
  have _ : CharP (IsLocalRing.ResidueField v_Ω.valuationSubring) p := by
    have hp0 : ((p : ℕ) : IsLocalRing.ResidueField v_Ω.valuationSubring) = 0 := by
      rw [← map_natCast (IsLocalRing.ResidueField.map fO),
        CharP.cast_eq_zero (IsLocalRing.ResidueField O_F) p, map_zero]
    rw [← CharP.ringChar_of_prime_eq_zero hp hp0]; exact ringChar.charP _
  let W_val : WeierstrassCurve v_Ω.valuationSubring := (WeierstrassCurve.integralModel O_F W).map fO
  have _ : W_val.IsElliptic := inferInstance
  have hW_val_base : W_val.baseChange Ω = W.baseChange Ω := by
    dsimp only [W_val]; rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    have hcomp : (algebraMap v_Ω.valuationSubring Ω).comp fO =
        (algebraMap F Ω).comp (algebraMap O_F F) := by ext; rfl
    have hbase : (WeierstrassCurve.integralModel O_F W).map (algebraMap O_F F) = W :=
      WeierstrassCurve.baseChange_integralModel_eq O_F W
    rw [hcomp, ← WeierstrassCurve.map_map, hbase]; rfl
  have _ : WeierstrassCurve.IsIntegral v_Ω.valuationSubring (W.baseChange Ω).toAffine :=
    ⟨W_val, hW_val_base.symm⟩
  have hmod_val : WeierstrassCurve.integralModel v_Ω.valuationSubring (W.baseChange Ω).toAffine =
      W_val := WeierstrassCurve.integralModel_eq_of_baseChange_eq hW_val_base
  have _ : (WeierstrassCurve.integralModel v_Ω.valuationSubring
      (W.baseChange Ω).toAffine).IsElliptic := hmod_val.symm ▸ inferInstance
  have hord_val : (W_val.map (IsLocalRing.residue v_Ω.valuationSubring)).IsOrdinary p := by
    let _ : Algebra (IsLocalRing.ResidueField O_F)
        (IsLocalRing.ResidueField v_Ω.valuationSubring) :=
      (IsLocalRing.ResidueField.map fO).toAlgebra
    have hmap_eq : W_val.map (IsLocalRing.residue v_Ω.valuationSubring) =
        ((WeierstrassCurve.integralModel O_F W).map (IsLocalRing.residue O_F)).baseChange
          (IsLocalRing.ResidueField v_Ω.valuationSubring) := by
      dsimp only [W_val, WeierstrassCurve.baseChange]
      rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]; congr 1
    rw [hmap_eq]; exact (WeierstrassCurve.isOrdinary_baseChange_iff _).mpr hord.isOrdinary_reduction
  let red := WeierstrassCurve.Affine.Point.reductionHom v_Ω (W := (W.baseChange Ω).toAffine)
  let T := AddSubgroup.torsionBy (W.baseChange Ω).toAffine.Point (p : ℤ)
  let C₀_pt : AddSubgroup (W.baseChange Ω).toAffine.Point := T ⊓ red.ker
  have hcanon := canonical_and_noncanonical_ell_subgroups_of_eq v_Ω W_val hord_val hW_val_base
  have hred_inv : ∀ (σ : TauCeti.inertiaSubgroup F) (P : (W.baseChange Ω).toAffine.Point),
      red (WeierstrassCurve.Affine.Point.map σ.1.toAlgHom P) = red P := fun σ P ↦ by
    obtain ⟨τ, hτ_eq, hτ_in⟩ := mem_valuationSubring_inertiaSubgroup v_Ω hv_Ω σ
    simpa [red, hτ_eq] using
      WeierstrassCurve.Affine.Point.reductionHom_map_of_mem_inertiaSubgroup v_Ω (W := W) hτ_in P
  let C₀ : AddSubgroup (W.torsionPoints F p) := red.ker.comap T.subtype
  refine ⟨C₀, fun σ Q ↦ ?_, fun C hC_card hne ↦ ?_⟩
  · change red ((Multiplicative.toAdd (W.modPGaloisRep F p σ.1) Q - Q :
        W.torsionPoints F p) : (W.baseChange Ω).toAffine.Point) = 0
    rw [AddSubgroup.coe_sub, WeierstrassCurve.coe_modPGaloisRep_apply, map_sub,
      hred_inv σ Q.1, sub_self]
  · let C_pt := C.map T.subtype
    have hCpt_ne : C_pt ≠ C₀_pt := fun heq ↦ hne (by
      ext P; constructor
      · intro hP; exact (heq ▸ ⟨P, hP, rfl⟩ : P.1 ∈ C₀_pt).2
      · intro hP; rcases (heq.symm ▸ ⟨P.2, hP⟩ : P.1 ∈ C_pt) with ⟨R, hRC, hRP⟩
        exact (Subtype.ext hRP : R = P) ▸ hRC)
    have hCpt_card : Nat.card C_pt = p := ((Nat.card_congr (AddSubgroup.equivMapOfInjective C
      T.subtype Subtype.val_injective).toEquiv).symm).trans hC_card
    have hbij := hcanon.2.2.1 C_pt (by rintro _ ⟨P, _, rfl⟩; exact P.2) hCpt_card hCpt_ne
    have _ : Finite C := Nat.finite_of_card_ne_zero (by rw [hC_card]; exact hp.ne_zero)
    have _ : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (by rw [hC_card]; exact hp.one_lt)
    obtain ⟨⟨P, hPC⟩, hP_ne⟩ := exists_ne (0 : C)
    have hP_ne0 : P.1 ≠ 0 := fun h ↦ hP_ne (Subtype.ext (Subtype.ext h))
    have hred_ne0 : red P.1 ≠ 0 := fun h0 ↦
      hP_ne0 (hbij.injOn ⟨P, hPC, rfl⟩ C_pt.zero_mem (h0.trans (map_zero red).symm))
    refine ⟨P, hPC, fun h ↦ hP_ne0 (congrArg Subtype.val h), fun σ u hu ↦ ?_⟩
    have hact := congrArg Subtype.val hu; rw [WeierstrassCurve.coe_modPGaloisRep_apply] at hact
    have hred_eq : u.1.val • red P.1 = (1 : ZMod p).val • red P.1 := by
      rw [ZMod.val_one, one_nsmul, ← map_nsmul, show u.1.val • P.1 =
        (u.1.val • P : W.torsionPoints F p).1 from rfl, ← hact, hred_inv σ P.1]
    have hp_red : p • red P.1 = 0 := by
      rw [← map_nsmul, show p • P.1 = 0 from by
        rw [← natCast_zsmul]; exact AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero]
    exact Units.ext (zmod_eq_of_nsmul_eq hred_ne0 hp_red hred_eq)

/-- **Local inertia dichotomy for good ordinary reduction**: if an elliptic curve `W / F` over a
nonarchimedean local field of characteristic zero with residue characteristic `p` has good ordinary
reduction and `C ≤ W[p]` is an order-`p` subgroup on which `TauCeti.inertiaSubgroup F` acts via
`φ`, then either `φ = 1` or `φ = χ_p mod p`. -/
theorem inertia_character_of_hasGoodOrdinaryReduction
    {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [DecidableEq (AlgebraicClosure F)]
    {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer) p]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hord : W.HasGoodOrdinaryReduction (ValuativeRel.valuation F).integer p)
    (C : AddSubgroup (W.torsionPoints F p)) (hC_card : Nat.card C = p)
    (φ : TauCeti.inertiaSubgroup F → (ZMod p)ˣ)
    (hφ : ∀ (σ : TauCeti.inertiaSubgroup F) (P : W.torsionPoints F p), P ∈ C →
      Multiplicative.toAdd (W.modPGaloisRep F p σ.1) P = (φ σ).1.val • P) :
    (∀ σ : TauCeti.inertiaSubgroup F, φ σ = 1) ∨
      (∀ σ : TauCeti.inertiaSubgroup F,
        ((φ σ : (ZMod p)ˣ) : ZMod p) =
          PadicInt.toZMod (((cyclotomicCharacter (AlgebraicClosure F) p)
            σ.1.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])) := by
  classical
  let _ : ValuativeRel (AlgebraicClosure F) :=
    TauCeti.algebraicExtensionValuativeRel F (AlgebraicClosure F)
  have _ : ValuativeExtension F (AlgebraicClosure F) :=
    TauCeti.algebraicExtension_valuativeExtension F (AlgebraicClosure F)
  obtain ⟨C₀, hquot, hnon⟩ := goodOrdinary_canonical_of_val_model
    (ValuativeRel.valuation (AlgebraicClosure F)) (ValuativeRel.isEquiv _ _) W hord
  by_cases hC0 : C = C₀
  · exact Or.inr fun σ ↦ character_eq_cyclotomic_of_trivial_quotient W C hC_card σ.1 (φ σ)
      (hφ σ) (hC0 ▸ hquot σ)
  · obtain ⟨P, hPC, _, htriv⟩ := hnon C hC_card hC0
    exact Or.inl fun σ ↦ htriv σ (φ σ) (hφ σ P hPC)

/-- **Triviality of local inertia at semistable primes away from `p`**: if `E / ℚ` has Ogg
conductor exponent `≤ 1` at a height-one prime `v ∤ p` of `𝓞 ℚ` and `C ≤ E.torsionPoints ℚ p` is a
Galois-invariant order-`p` subgroup with character `φ : G_ℚ →* (ZMod p)ˣ`, then `φ` is trivial on
the image of `TauCeti.inertiaSubgroup (v.adicCompletion ℚ)`. -/
theorem inertia_character_eq_one_of_semistable_ne
    [DecidableEq (AlgebraicClosure ℚ)]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    {p : ℕ} (hp : p.Prime) (hvp : (p : 𝓞 ℚ) ∉ v.asIdeal)
    (hogg : E.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1)
    (C : AddSubgroup (E.torsionPoints ℚ p)) (hC_card : Nat.card C = p)
    (φ : Field.absoluteGaloisGroup ℚ →* (ZMod p)ˣ)
    (hφ : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : E.torsionPoints ℚ p), P ∈ C →
      Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) P = (φ σ).1.val • P)
    (σ : TauCeti.inertiaSubgroup (v.adicCompletion ℚ)) :
    φ (WeierstrassCurve.restrictInertiaHom ℚ v σ) = 1 := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  suffices hgen : ∀ {K : Type} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
      (E' : WeierstrassCurve K) [E'.IsElliptic]
      (v' : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (_ : (p : 𝓞 K) ∉ v'.asIdeal)
      (_ : E'.algorithmicOggExponent (Localization.AtPrime v'.asIdeal) ≤ 1)
      (C' : AddSubgroup (E'.torsionPoints K p)) (_ : Nat.card C' = p)
      (φ' : Field.absoluteGaloisGroup K →* (ZMod p)ˣ)
      (_ : ∀ (τ : Field.absoluteGaloisGroup K) (P : E'.torsionPoints K p), P ∈ C' →
        Multiplicative.toAdd (E'.modPGaloisRep K p τ) P = (φ' τ).1.val • P)
      (τ : TauCeti.inertiaSubgroup (v'.adicCompletion K)),
      φ' (WeierstrassCurve.restrictInertiaHom K v' τ) = 1 from
    hgen E v hvp hogg C hC_card φ hφ σ
  intro K _ _ _ E' _ v' hv'p hogg' C' hC'_card φ' hφ' τ
  obtain ⟨D, hD⟩ := exists_variableChange_good_or_multiplicative_adicCompletion E' v' hogg'
  obtain ⟨Ψ, _, hΨ⟩ := exists_localTorsionEquiv_galois E' v' D hp
  let K_v := v'.adicCompletion K; let W := (D • E').baseChange K_v
  have _ : W.IsElliptic := inferInstance
  let C_W : AddSubgroup (W.torsionPoints K_v p) := C'.map Ψ.toAddMonoidHom
  have hCW_card : Nat.card C_W = p := ((Nat.card_congr (AddSubgroup.equivMapOfInjective C'
    Ψ.toAddMonoidHom Ψ.injective).toEquiv).symm).trans hC'_card
  have _ : Finite C_W := Nat.finite_of_card_ne_zero (by rw [hCW_card]; exact hp.ne_zero)
  have hCW_act : ∀ (ρ : TauCeti.inertiaSubgroup K_v) (Q : W.torsionPoints K_v p), Q ∈ C_W →
      Multiplicative.toAdd (W.modPGaloisRep K_v p ρ.1) Q =
        (φ' (WeierstrassCurve.restrictInertiaHom K v' ρ)).1.val • Q := by
    rintro ρ _ ⟨P, hP, rfl⟩
    change Multiplicative.toAdd (W.modPGaloisRep K_v p ρ.1) (Ψ P) =
      (φ' (WeierstrassCurve.restrictInertiaHom K v' ρ)).1.val • Ψ P
    rw [← hΨ ρ P, hφ' _ P hP, map_nsmul]
  rcases hD with hgood | hmult
  · have _ : WeierstrassCurve.IsIntegral (ValuativeRel.valuation K_v).integer W := by
      simpa [one_smul] using hgood.toIsMinimal.val_Δ_maximal.1
    have _ : (WeierstrassCurve.integralModel (ValuativeRel.valuation K_v).integer W).IsElliptic :=
      ⟨(WeierstrassCurve.hasGoodReduction_iff_isUnit_integralModel_Δ _ W).mp hgood⟩
    have _ : Nontrivial C_W :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [hCW_card]; exact hp.one_lt)
    obtain ⟨⟨Q, hQ⟩, hQ_ne⟩ := exists_ne (0 : C_W)
    have hQ_ne0 : Q ≠ 0 := fun h ↦ hQ_ne (Subtype.ext h)
    have hpQ : p • Q = 0 := Subtype.ext (by
      rw [AddSubgroup.coe_nsmul, ← natCast_zsmul]; exact AddSubgroup.torsionBy.nsmul_iff.mp Q.2)
    have hfix : Multiplicative.toAdd (W.modPGaloisRep K_v p τ.1) Q = Q := by
      apply Subtype.ext; rw [WeierstrassCurve.coe_modPGaloisRep_apply]
      have hpQ1 : p • Q.1 = 0 := congrArg Subtype.val hpQ
      exact WeierstrassCurve.Affine.Point.map_eq_self_of_mem_inertiaSubgroup_algebraicClosure
        (natCast_ne_zero_residueField_adicCompletion v' hv'p) τ.2 (by rw [hpQ1, map_zero])
    exact Units.ext (zmod_eq_of_nsmul_eq hQ_ne0 hpQ
      (by simpa [ZMod.val_one] using (hCW_act τ Q hQ).symm.trans hfix))
  · rcases inertia_character_of_hasMultiplicativeReduction W hmult C_W hCW_card
        (fun ρ ↦ φ' (WeierstrassCurve.restrictInertiaHom K v' ρ)) hCW_act with h1 | hχ
    · exact h1 τ
    · apply Units.ext
      rw [hχ τ, ← toZMod_cyclotomicCharacter_restrictInertiaHom v' τ,
        toZMod_cyclotomicCharacter_inertia_eq_one_of_ne v' hv'p τ, Units.val_one]

end GoodOrdinaryAndTameInertia

end PaperLib.NumberTheory

end
