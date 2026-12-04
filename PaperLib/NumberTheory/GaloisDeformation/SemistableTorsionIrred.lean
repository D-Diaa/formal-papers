/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.NumberTheory.NumberField.Basic
public import PaperLib.NumberTheory.ModularForms.HilbertNewform

import Mathlib.FieldTheory.Normal.Closure
import Mathlib.Tactic
import PaperLib.AlgebraicGeometry.AbelianVariety.MazurTorsion
import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.VeluQuotientMap
import PaperLib.NumberTheory.GaloisDeformation.EllipticTorsionFrobenius
import PaperLib.NumberTheory.GaloisDeformation.SemistableGlobalCharacter
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.DivisionField
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure

/-!
# Mod-`p` Irreducibility for Semistable Elliptic Curves with Full Rational 2-Torsion

This module proves Mazur's irreducibility theorem (1977/1978) for semistable elliptic curves
$E / \mathbb{Q}$ with full rational $2$-torsion ($|E(\mathbb{Q})[2]| = 4$) and primes $p \ge 5$,
via standard-Lean-axioms Vélu quotient descent and a single `@[megatheorem_corollary]` invoking
`PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion`.

## Main results

- `PaperLib.NumberTheory.exists_isogenous_four_mul_prime_le_torsion`: descending the Vélu
  quotient $E / C$ yields an elliptic curve $E' / \mathbb{Q}$ containing a rational torsion
  subgroup of exact cardinality $4p$.
- `PaperLib.NumberTheory.isModPIrreducible_of_semistable_of_fullTwoTorsion`
  (`@[megatheorem_corollary]`): combining `global_character_eq_one_or_cyclotomic_of_semistable`,
  Vélu descent, and Mazur's torsion bound $|E'(\mathbb{Q})_{\mathrm{tors}}| \le 16$ proves
  `E.IsModPIrreducible ℚ p` for all primes $p \ge 5$.

## References

- B. Mazur, *Modular curves and the Eisenstein ideal*, Publ. Math. IHÉS 47 (1977), 33–186.
  DOI: `10.1007/bf02684339`.
- B. Mazur, *Rational isogenies of prime degree*, Invent. Math. 44 (1978), 129–162.
  DOI: `10.1007/bf01390348`.
- J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), 259–331. DOI: `10.1007/bf01405086`.
-/

public section

open scoped NumberField

namespace PaperLib.NumberTheory

/-! ### Vélu Quotient Descent and Mazur Irreducibility -/

section VeluAndMazurIrred

open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

private noncomputable def embedRatPoint
    [DecidableEq (AlgebraicClosure ℚ)] (E : WeierstrassCurve ℚ) :
    E.toAffine.Point →+ (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point :=
  (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (Algebra.ofId ℚ (AlgebraicClosure ℚ))).comp
    (WeierstrassCurve.Affine.Point.equivBaseChangeSelf E.toAffine).toAddMonoidHom

private lemma embedRatPoint_injective
    [DecidableEq (AlgebraicClosure ℚ)] (E : WeierstrassCurve ℚ) :
    Function.Injective (embedRatPoint E) :=
  (WeierstrassCurve.Affine.Point.map_injective (Algebra.ofId ℚ (AlgebraicClosure ℚ))).comp
    (WeierstrassCurve.Affine.Point.equivBaseChangeSelf E.toAffine).injective

private lemma map_embedRatPoint [DecidableEq (AlgebraicClosure ℚ)] (E : WeierstrassCurve ℚ)
    (σ : Field.absoluteGaloisGroup ℚ) (P : E.toAffine.Point) :
    WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom (embedRatPoint E P) =
      embedRatPoint E P := by
  dsimp only [embedRatPoint, AddMonoidHom.comp_apply]
  rw [WeierstrassCurve.Affine.Point.map_map]
  have hc : σ.toAlgHom.comp (Algebra.ofId ℚ (AlgebraicClosure ℚ)) =
      Algebra.ofId ℚ (AlgebraicClosure ℚ) := by ext
  rw [hc]

private lemma veluCurve_congr {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic] (hW : W₁ = W₂)
    {Φ₁ : AddSubgroup (W₁.baseChange F).toAffine.Point} [Finite Φ₁]
    {Φ₂ : AddSubgroup (W₂.baseChange F).toAffine.Point} [Finite Φ₂]
    (hΦ : ∀ P : (W₁.baseChange F).toAffine.Point,
      cast (congrArg (fun V : WeierstrassCurve F ↦ (V.baseChange F).toAffine.Point) hW) P ∈ Φ₂ ↔
        P ∈ Φ₁) :
    WeierstrassCurve.Affine.veluCurve W₁.toAffine Φ₁ =
      WeierstrassCurve.Affine.veluCurve W₂.toAffine Φ₂ := by
  subst hW; congr 1; ext P; exact (hΦ P).symm

private lemma veluImagePoint_congr {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic] (hW : W₁ = W₂)
    {Φ₁ : AddSubgroup (W₁.baseChange F).toAffine.Point} [Finite Φ₁]
    {Φ₂ : AddSubgroup (W₂.baseChange F).toAffine.Point} [Finite Φ₂]
    (hΦ : ∀ P : (W₁.baseChange F).toAffine.Point,
      cast (congrArg (fun V : WeierstrassCurve F ↦ (V.baseChange F).toAffine.Point) hW) P ∈ Φ₂ ↔
        P ∈ Φ₁)
    (P : W₁.toAffine.Point) :
    cast (congrArg (fun V : WeierstrassCurve F ↦ V.toAffine.Point) (veluCurve_congr hW hΦ))
      (veluImagePoint W₁ Φ₁ P) =
      veluImagePoint W₂ Φ₂
        (cast (congrArg (fun V : WeierstrassCurve F ↦ V.toAffine.Point) hW) P) := by
  subst hW
  have hΦeq : Φ₁ = Φ₂ := by ext Q; exact (hΦ Q).symm
  subst hΦeq; rfl

private lemma mapAlong_eq_map_baseChange {Ω : Type*} [Field Ω] [Algebra ℚ Ω] [DecidableEq Ω]
    (E : WeierstrassCurve ℚ) (σ : Ω ≃ₐ[ℚ] Ω)
    (hW : (E.baseChange Ω).map σ.toAlgHom.toRingHom = E.baseChange Ω)
    (P : (E.baseChange Ω).toAffine.Point) :
    cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) hW)
      (P.mapAlong σ.toAlgHom.toRingHom σ.toAlgHom.toRingHom.injective) =
      WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom P := by
  cases P with
  | zero =>
    change cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) hW)
      (WeierstrassCurve.Affine.Point.mapAlong σ.toAlgHom.toRingHom
        σ.toAlgHom.toRingHom.injective 0) =
      WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom 0
    rw [WeierstrassCurve.Affine.Point.mapAlong_zero, map_zero]
    have h0 : ∀ {V₁ V₂ : WeierstrassCurve Ω} (h : V₁ = V₂),
        cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) h) (0 : V₁.toAffine.Point) =
          (0 : V₂.toAffine.Point) := fun h ↦ by subst h; rfl
    exact h0 hW
  | some x y hns =>
    rw [WeierstrassCurve.Affine.Point.mapAlong_some, WeierstrassCurve.Affine.Point.map_some]
    have hs : ∀ {V₁ V₂ : WeierstrassCurve Ω} (h : V₁ = V₂) {x' y' : Ω}
        (h₁ : V₁.toAffine.Nonsingular x' y') (h₂ : V₂.toAffine.Nonsingular x' y'),
        cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) h)
          (WeierstrassCurve.Affine.Point.some x' y' h₁) =
          WeierstrassCurve.Affine.Point.some x' y' h₂ := fun {V₁ V₂} h {x' y'} _ _ ↦ by
      subst h; rfl
    exact hs hW _ _

private lemma exists_rat_of_galois_fixed (a : AlgebraicClosure ℚ)
    (hfix : ∀ σ : Gal(AlgebraicClosure ℚ/ℚ), σ a = a) :
    ∃ q : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) q = a := by
  let K : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin ℚ ({a} : Set (AlgebraicClosure ℚ))
  have _ : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ)
  have _ : FiniteDimensional ℚ L := normalClosure.is_finiteDimensional ℚ K (AlgebraicClosure ℚ)
  have _ : Normal ℚ L := normalClosure.normal ℚ K (AlgebraicClosure ℚ)
  have _ : IsGalois ℚ L := ⟨⟩
  have haL : a ∈ L := IntermediateField.le_normalClosure K
    (IntermediateField.mem_adjoin_simple_self ℚ a)
  have hmem_fix : (⟨a, haL⟩ : L) ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(L/ℚ)) := by
    rw [IntermediateField.mem_fixedField_iff]; intro τ _
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := L)
      (AlgebraicClosure ℚ) τ
    apply Subtype.ext
    have h1 : (τ ⟨a, haL⟩ : AlgebraicClosure ℚ) = σ a := by
      rw [← hσ]; exact AlgEquiv.restrictNormal_commutes σ L ⟨a, haL⟩
    exact h1.trans (hfix σ)
  rw [IsGalois.fixedField_top] at hmem_fix
  rcases IntermediateField.mem_bot.mp hmem_fix with ⟨q, hq⟩
  exact ⟨q, congrArg Subtype.val hq⟩

private lemma exists_rat_point_of_galois_fixed
    [DecidableEq (AlgebraicClosure ℚ)] (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point)
    (hfix : ∀ σ : Field.absoluteGaloisGroup ℚ,
      WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom P = P) :
    ∃ Q : E.toAffine.Point, embedRatPoint E Q = P := by
  cases P with
  | zero => exact ⟨0, map_zero _⟩
  | some x y hns =>
    have hx_fix : ∀ σ : Gal(AlgebraicClosure ℚ/ℚ), σ x = x := fun σ ↦ by
      have h := hfix σ; rw [WeierstrassCurve.Affine.Point.map_some] at h
      exact (WeierstrassCurve.Affine.Point.some.inj h).1
    have hy_fix : ∀ σ : Gal(AlgebraicClosure ℚ/ℚ), σ y = y := fun σ ↦ by
      have h := hfix σ; rw [WeierstrassCurve.Affine.Point.map_some] at h
      exact (WeierstrassCurve.Affine.Point.some.inj h).2
    obtain ⟨xq, hxq⟩ := exists_rat_of_galois_fixed x hx_fix
    obtain ⟨yq, hyq⟩ := exists_rat_of_galois_fixed y hy_fix
    have heq_q : E.toAffine.Equation xq yq := by
      rw [WeierstrassCurve.Affine.equation_iff]
      apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
      have hEq := (WeierstrassCurve.Affine.equation_iff
        (W := (E.baseChange (AlgebraicClosure ℚ)).toAffine) x y).mp hns.1
      simpa [WeierstrassCurve.baseChange, hxq, hyq, map_add, map_mul, map_pow] using hEq
    have hns_q : E.toAffine.Nonsingular xq yq :=
      (E.toAffine.equation_iff_nonsingular_of_Δ_ne_zero E.isUnit_Δ.ne_zero).mp heq_q
    refine ⟨.some xq yq hns_q, ?_⟩
    dsimp only [embedRatPoint, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [WeierstrassCurve.Affine.Point.equivBaseChangeSelf_some,
      WeierstrassCurve.Affine.Point.map_some]
    simp only [Algebra.ofId_apply, hxq, hyq]

private lemma exists_torsion_subgroup_card_four_mul_prime
    {G : Type*} [AddCommGroup G] {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (h2 : Nat.card (AddSubgroup.torsionBy G (2 : ℤ)) = 4)
    {P : G} (hP_ord : addOrderOf P = p) :
    ∃ S : AddSubgroup (AddCommGroup.torsion G), Nat.card S = 4 * p := by
  classical
  let T := AddCommGroup.torsion G
  let A : AddSubgroup T := (AddSubgroup.torsionBy G (2 : ℤ)).comap T.subtype
  have hA_card : Nat.card A = 4 := by
    let e : A ≃ AddSubgroup.torsionBy G (2 : ℤ) :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, isOfFinAddOrder_iff_nsmul_eq_zero.mpr
          ⟨2, by decide, AddSubgroup.torsionBy.nsmul_iff.mp x.2⟩⟩, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, h2]
  have hP_tor : P ∈ T := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨p, hp.pos, hP_ord ▸ addOrderOf_nsmul_eq_zero P⟩
  let PT : T := ⟨P, hP_tor⟩
  have hPT_ord : addOrderOf PT = p := by
    rw [← hP_ord]; exact (addOrderOf_injective T.subtype Subtype.val_injective PT).symm
  let B : AddSubgroup T := AddSubgroup.zmultiples PT
  have hB_card : Nat.card B = p := by rw [Nat.card_zmultiples, hPT_ord]
  have hdisj : A ⊓ B = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxA, hxB⟩
    have h2x : 2 • x = 0 := Subtype.ext (by
      rw [AddSubgroup.coe_nsmul]; exact AddSubgroup.torsionBy.nsmul_iff.mp hxA)
    have hpx : p • x = 0 := by
      rcases AddSubgroup.mem_zmultiples_iff.mp hxB with ⟨k, rfl⟩
      rw [← natCast_zsmul, zsmul_comm, natCast_zsmul, ← hPT_ord, addOrderOf_nsmul_eq_zero,
        zsmul_zero]
    have hcop : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun hd ↦
      hp_odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
    have hbez : (1 : ℤ) = (2 : ℤ) * Nat.gcdA 2 p + (p : ℤ) * Nat.gcdB 2 p := by
      have h := Nat.gcd_eq_gcd_ab 2 p; rw [hcop.gcd_eq_one] at h; exact_mod_cast h
    have h1 : (1 : ℤ) • x = ((2 : ℤ) * Nat.gcdA 2 p + (p : ℤ) * Nat.gcdB 2 p) • x := by rw [← hbez]
    rw [one_zsmul, add_zsmul, mul_comm (2 : ℤ), mul_comm (p : ℤ), mul_zsmul, mul_zsmul,
      show (2 : ℤ) • x = (2 : ℕ) • x from natCast_zsmul x 2, natCast_zsmul, h2x, hpx,
      zsmul_zero, zsmul_zero, add_zero] at h1
    exact h1
  refine ⟨A ⊔ B, ?_⟩
  let f : A × B → ↥(A ⊔ B) := fun ab ↦ ⟨ab.1.1 + ab.2.1,
    (A ⊔ B).add_mem ((le_sup_left : A ≤ A ⊔ B) ab.1.2) ((le_sup_right : B ≤ A ⊔ B) ab.2.2)⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun ab₁ ab₂ h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · have hadd : ab₁.1.1 + ab₁.2.1 = ab₂.1.1 + ab₂.2.1 := congrArg Subtype.val h
      have hdiff : ab₁.1.1 - ab₂.1.1 = ab₂.2.1 - ab₁.2.1 :=
        sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm ab₂.2.1, hadd])
      have hmem : ab₁.1.1 - ab₂.1.1 ∈ A ⊓ B :=
        ⟨A.sub_mem ab₁.1.2 ab₂.1.2, hdiff ▸ B.sub_mem ab₂.2.2 ab₁.2.2⟩
      rw [hdisj, AddSubgroup.mem_bot] at hmem
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp hmem))
        (Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans hmem)).symm)
    · rcases AddSubgroup.mem_sup.mp hz with ⟨a, ha, b, hb, hab⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, hA_card, hB_card]

/-- **Rational torsion on a `ℚ`-isogenous curve** (under standard Lean axioms): if `E / ℚ` has
full rational `2`-torsion (`Nat.card (AddSubgroup.torsionBy E.toAffine.Point (2 : ℤ)) = 4`) and
admits a Galois-invariant order-`p` subgroup `C ≤ E.torsionPoints ℚ p` (`p ≥ 5` prime) whose
character is globally `1` or `χ_p mod p`, then there exists an elliptic curve `E' / ℚ` whose
rational torsion subgroup contains a subgroup `S` of cardinality `4 * p`. -/
theorem exists_isogenous_four_mul_prime_le_torsion
    [DecidableEq (AlgebraicClosure ℚ)]
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (h2 : Nat.card (AddSubgroup.torsionBy E.toAffine.Point (2 : ℤ)) = 4)
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (C : AddSubgroup (E.torsionPoints ℚ p)) (hC_card : Nat.card C = p)
    (φ : Field.absoluteGaloisGroup ℚ →* (ZMod p)ˣ)
    (hφ : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : E.torsionPoints ℚ p), P ∈ C →
      Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) P = (φ σ).1.val • P)
    (hchar : (∀ σ : Field.absoluteGaloisGroup ℚ, φ σ = 1) ∨
      (∀ σ : Field.absoluteGaloisGroup ℚ,
        ((φ σ : (ZMod p)ˣ) : ZMod p) =
          PadicInt.toZMod (((cyclotomicCharacter (AlgebraicClosure ℚ) p)
            σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))) :
    ∃ (E' : WeierstrassCurve ℚ) (_ : E'.IsElliptic)
      (S : AddSubgroup (AddCommGroup.torsion E'.toAffine.Point)), Nat.card S = 4 * p := by
  classical
  have hp : p.Prime := Fact.out; have hp_odd : p ≠ 2 := by omega
  let Ω := AlgebraicClosure ℚ
  have _ : Finite C := Nat.finite_of_card_ne_zero (by rw [hC_card]; exact hp.ne_zero)
  have _ : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (by rw [hC_card]; exact hp.one_lt)
  rcases hchar with hφ1 | hφχ
  · obtain ⟨⟨P, hPC⟩, hP_ne⟩ := exists_ne (0 : C)
    have hP_ne0 : P.1 ≠ 0 := fun h ↦ hP_ne (Subtype.ext (Subtype.ext h))
    obtain ⟨Q, hQ⟩ := exists_rat_point_of_galois_fixed E P.1 fun σ ↦ by
      have h := congrArg Subtype.val (hφ σ P hPC)
      rwa [WeierstrassCurve.coe_modPGaloisRep_apply, hφ1 σ, Units.val_one, ZMod.val_one,
        one_nsmul] at h
    have hQ_ne0 : Q ≠ 0 := fun h0 ↦ hP_ne0 (by rw [← hQ, h0, map_zero])
    have hpQ : p • Q = 0 := embedRatPoint_injective E (by
      rw [map_nsmul, hQ, map_zero]; exact AddSubgroup.torsionBy.nsmul_iff.mp P.2)
    obtain ⟨S, hS⟩ := exists_torsion_subgroup_card_four_mul_prime hp hp_odd h2
      (addOrderOf_eq_prime hpQ hQ_ne0)
    exact ⟨E, inferInstance, S, hS⟩
  · let W_Ω : WeierstrassCurve Ω := E.baseChange Ω; have _ : W_Ω.IsElliptic := inferInstance
    let eSelf := WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_Ω.toAffine
    let T := AddSubgroup.torsionBy W_Ω.toAffine.Point (p : ℤ)
    let Φ : AddSubgroup (W_Ω.baseChange Ω).toAffine.Point :=
      C.map (eSelf.toAddMonoidHom.comp T.subtype)
    have hΦ_card : Nat.card Φ = p := ((Nat.card_congr (AddSubgroup.equivMapOfInjective C _
      (eSelf.injective.comp Subtype.val_injective)).toEquiv).symm).trans hC_card
    have _ : Finite Φ := Nat.finite_of_card_ne_zero (by rw [hΦ_card]; exact hp.ne_zero)
    let E'_Ω : WeierstrassCurve Ω := WeierstrassCurve.Affine.veluCurve W_Ω.toAffine Φ
    have _ : E'_Ω.IsElliptic := inferInstance
    have hW_map : ∀ σ : Field.absoluteGaloisGroup ℚ,
        W_Ω.map σ.toAlgHom.toRingHom = W_Ω := fun σ ↦ by
      dsimp only [W_Ω, WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_map]
      congr 1; ext r; exact σ.commutes r
    have hΦ_inv : ∀ (σ : Field.absoluteGaloisGroup ℚ)
        (R : ((W_Ω.map σ.toAlgHom.toRingHom).baseChange Ω).toAffine.Point),
        cast (congrArg (fun V : WeierstrassCurve Ω ↦ (V.baseChange Ω).toAffine.Point) (hW_map σ))
          R ∈ Φ ↔ R ∈ subgroupMapAlong W_Ω σ.toAlgHom.toRingHom Φ := fun σ R ↦ by
      have hC_inv : ∀ τ : Field.absoluteGaloisGroup ℚ, ∀ P ∈ C,
          Multiplicative.toAdd (E.modPGaloisRep ℚ p τ) P ∈ C := fun τ P hP ↦ by
        rw [hφ τ P hP]; exact C.nsmul_mem hP _
      let eW := WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        (W_Ω.map σ.toAlgHom.toRingHom).toAffine
      obtain ⟨R₀, rfl⟩ := eW.surjective R
      have hcast_eSelf :
          cast (congrArg (fun V : WeierstrassCurve Ω ↦ (V.baseChange Ω).toAffine.Point) (hW_map σ))
            (eW R₀) =
          eSelf (cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point)
            (hW_map σ)) R₀) := by
        have h : ∀ {V₁ V₂ : WeierstrassCurve Ω} (hV : V₁ = V₂) (S : V₁.toAffine.Point),
            cast (congrArg (fun V : WeierstrassCurve Ω ↦ (V.baseChange Ω).toAffine.Point) hV)
              (WeierstrassCurve.Affine.Point.equivBaseChangeSelf V₁.toAffine S) =
            WeierstrassCurve.Affine.Point.equivBaseChangeSelf V₂.toAffine
              (cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) hV) S) :=
          fun hV _ ↦ by subst hV; rfl
        exact h (hW_map σ) R₀
      rw [hcast_eSelf]
      let S₀ : W_Ω.toAffine.Point :=
        cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) (hW_map σ)) R₀
      have hR₀_eq : R₀ = (WeierstrassCurve.Affine.Point.map
          (W' := E.toAffine) σ⁻¹.toAlgHom S₀).mapAlong
          σ.toAlgHom.toRingHom σ.toAlgHom.toRingHom.injective := by
        have h1 := mapAlong_eq_map_baseChange E σ (hW_map σ)
          (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ⁻¹.toAlgHom S₀)
        have h2 : WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom
            (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ⁻¹.toAlgHom S₀) = S₀ := by
          rw [WeierstrassCurve.Affine.Point.map_map]
          have hc : σ.toAlgHom.comp σ⁻¹.toAlgHom = AlgHom.id ℚ Ω := by
            ext z; exact σ.apply_symm_apply z
          rw [hc]; cases S₀ <;> rfl
        rw [h2] at h1
        have hinj : ∀ {V₁ V₂ : WeierstrassCurve Ω} (hV : V₁ = V₂) {a b : V₁.toAffine.Point},
            cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) hV) a =
              cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) hV) b → a = b :=
          fun hV _ _ h ↦ by subst hV; exact h
        exact hinj (hW_map σ) h1.symm
      have hcast_R₀ :
          cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) (hW_map σ)) R₀ = S₀ := rfl
      rw [hcast_R₀]
      conv_rhs => rw [hR₀_eq]
      rw [mem_subgroupMapAlong_iff]
      constructor
      · rintro ⟨P, hPC, hPS⟩
        have hPS' : P.1 = S₀ := eSelf.injective hPS
        refine ⟨Multiplicative.toAdd (E.modPGaloisRep ℚ p σ⁻¹) P, hC_inv σ⁻¹ P hPC, ?_⟩
        rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
          WeierstrassCurve.coe_modPGaloisRep_apply, hPS']; rfl
      · rintro ⟨P, hPC, hPS⟩
        have hPS' : P.1 = WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ⁻¹.toAlgHom S₀ :=
          eSelf.injective hPS
        refine ⟨Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) P, hC_inv σ P hPC, ?_⟩
        rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, AddEquiv.coe_toAddMonoidHom,
          WeierstrassCurve.coe_modPGaloisRep_apply, hPS', WeierstrassCurve.Affine.Point.map_map]
        have hc : σ.toAlgHom.comp σ⁻¹.toAlgHom = AlgHom.id ℚ Ω := by
          ext z; exact σ.apply_symm_apply z
        rw [hc]; congr 1; cases S₀ <;> rfl
    have hE'_map : ∀ σ : Field.absoluteGaloisGroup ℚ, E'_Ω.map σ.toAlgHom.toRingHom = E'_Ω :=
      fun σ ↦ (map_veluCurve_of_ringHom W_Ω σ.toAlgHom.toRingHom Φ).trans
        (veluCurve_congr (hW_map σ) (hΦ_inv σ))
    obtain ⟨q₁, hq₁⟩ := exists_rat_of_galois_fixed E'_Ω.a₁
      (fun σ ↦ congrArg WeierstrassCurve.a₁ (hE'_map σ))
    obtain ⟨q₂, hq₂⟩ := exists_rat_of_galois_fixed E'_Ω.a₂
      (fun σ ↦ congrArg WeierstrassCurve.a₂ (hE'_map σ))
    obtain ⟨q₃, hq₃⟩ := exists_rat_of_galois_fixed E'_Ω.a₃
      (fun σ ↦ congrArg WeierstrassCurve.a₃ (hE'_map σ))
    obtain ⟨q₄, hq₄⟩ := exists_rat_of_galois_fixed E'_Ω.a₄
      (fun σ ↦ congrArg WeierstrassCurve.a₄ (hE'_map σ))
    obtain ⟨q₆, hq₆⟩ := exists_rat_of_galois_fixed E'_Ω.a₆
      (fun σ ↦ congrArg WeierstrassCurve.a₆ (hE'_map σ))
    let E' : WeierstrassCurve ℚ := ⟨q₁, q₂, q₃, q₄, q₆⟩
    have hE'_base : E'.baseChange Ω = E'_Ω := by
      ext
      · exact hq₁
      · exact hq₂
      · exact hq₃
      · exact hq₄
      · exact hq₆
    have hE'_ell : E'.IsElliptic := ⟨isUnit_iff_ne_zero.mpr fun h0 ↦ E'_Ω.isUnit_Δ.ne_zero (by
      have hΔ : E'_Ω.Δ = algebraMap ℚ Ω E'.Δ := by
        rw [← hE'_base]; exact E'.map_Δ (algebraMap ℚ Ω)
      rw [hΔ, h0, map_zero])⟩
    let eCast' : E'_Ω.toAffine.Point ≃+ (E'.baseChange Ω).toAffine.Point :=
      AddEquiv.cast (M := fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) hE'_base.symm
    let ψ : W_Ω.toAffine.Point →+ (E'.baseChange Ω).toAffine.Point :=
      eCast'.toAddMonoidHom.comp (veluImagePoint W_Ω Φ)
    have hψ_ker : ∀ P : W_Ω.toAffine.Point, ψ P = 0 ↔ eSelf P ∈ Φ := fun P ↦ by
      simp only [ψ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        map_eq_zero_iff _ eCast'.injective]
      exact veluImagePoint_eq_zero_iff W_Ω Φ P
    have hψ_gal : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : W_Ω.toAffine.Point),
        WeierstrassCurve.Affine.Point.map (W' := E'.toAffine) σ.toAlgHom (ψ P) =
          ψ (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom P) := fun σ P ↦ by
      have hE'σ : (E'.baseChange Ω).map σ.toAlgHom.toRingHom = E'.baseChange Ω := by
        rw [hE'_base, hE'_map σ]
      rw [← mapAlong_eq_map_baseChange E' σ hE'σ (ψ P),
        ← mapAlong_eq_map_baseChange E σ (hW_map σ) P]
      let fσ := σ.toAlgHom.toRingHom; let hfσ := fσ.injective
      have hcast_mapAlong : ∀ {V₁ V₂ : WeierstrassCurve Ω} (hV : V₁ = V₂) (R : V₁.toAffine.Point),
          HEq ((cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) hV) R).mapAlong
            fσ hfσ) (R.mapAlong fσ hfσ) := fun hV _ ↦ by subst hV; rfl
      have hA : HEq (cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) hE'σ)
          ((ψ P).mapAlong fσ hfσ)) ((ψ P).mapAlong fσ hfσ) := cast_heq _ _
      have hB : HEq ((ψ P).mapAlong fσ hfσ) ((veluImagePoint W_Ω Φ P).mapAlong fσ hfσ) :=
        hcast_mapAlong hE'_base.symm (veluImagePoint W_Ω Φ P)
      have hC : HEq ((veluImagePoint W_Ω Φ P).mapAlong fσ hfσ)
          (veluImagePoint (W_Ω.map fσ) (subgroupMapAlong W_Ω fσ Φ) (P.mapAlong fσ hfσ)) :=
        (cast_heq _ _).symm.trans (heq_of_eq (mapAlong_veluImagePoint W_Ω fσ Φ P))
      have hD : HEq (veluImagePoint (W_Ω.map fσ) (subgroupMapAlong W_Ω fσ Φ) (P.mapAlong fσ hfσ))
          (veluImagePoint W_Ω Φ (cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point)
            (hW_map σ)) (P.mapAlong fσ hfσ))) := by
        rw [← veluImagePoint_congr (hW_map σ) (hΦ_inv σ)]; exact (cast_heq _ _).symm
      have hE : HEq (veluImagePoint W_Ω Φ (cast (congrArg (fun V : WeierstrassCurve Ω ↦
            V.toAffine.Point) (hW_map σ)) (P.mapAlong fσ hfσ)))
          (ψ (cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) (hW_map σ))
            (P.mapAlong fσ hfσ))) := (cast_heq _ _).symm
      exact eq_of_heq (hA.trans (hB.trans (hC.trans (hD.trans hE))))
    have h2_E' : Nat.card (AddSubgroup.torsionBy E'.toAffine.Point (2 : ℤ)) = 4 := by
      let iE' := embedRatPoint E'; let iE := embedRatPoint E
      let j' : AddSubgroup.torsionBy E'.toAffine.Point (2 : ℤ) →
          AddSubgroup.torsionBy (E'.baseChange Ω).toAffine.Point (2 : ℤ) :=
        fun P ↦ ⟨iE' P.1, AddSubgroup.torsionBy.nsmul_iff.mpr (by
          rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero])⟩
      have hj'_inj : Function.Injective j' := fun _ _ h ↦
        Subtype.ext (embedRatPoint_injective E' (congrArg Subtype.val h))
      have hcard_Ω2 : Nat.card (AddSubgroup.torsionBy (E'.baseChange Ω).toAffine.Point (2 : ℤ)) =
          4 := by
        have h := (E'.baseChange Ω).natCard_torsionBy (n := (2 : ℤ)) (by norm_num)
        refine (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ ?_)).trans
          (by simpa using h)
        cases Subsingleton.elim (inferInstance : DecidableEq Ω) (Classical.decEq Ω); rfl
      have _ : Finite (AddSubgroup.torsionBy (E'.baseChange Ω).toAffine.Point (2 : ℤ)) :=
        Nat.finite_of_card_ne_zero (by rw [hcard_Ω2]; decide)
      have _ : Finite (AddSubgroup.torsionBy E'.toAffine.Point (2 : ℤ)) :=
        Finite.of_injective j' hj'_inj
      have hle4 : Nat.card (AddSubgroup.torsionBy E'.toAffine.Point (2 : ℤ)) ≤ 4 :=
        hcard_Ω2 ▸ Nat.card_le_card_of_injective j' hj'_inj
      have hlift : ∀ P : AddSubgroup.torsionBy E.toAffine.Point (2 : ℤ),
          ∃ Q : AddSubgroup.torsionBy E'.toAffine.Point (2 : ℤ), iE' Q.1 = ψ (iE P.1) := fun P ↦ by
        obtain ⟨Q, hQ⟩ := exists_rat_point_of_galois_fixed E' (ψ (iE P.1))
          (fun σ ↦ by rw [hψ_gal σ, map_embedRatPoint])
        have h2Q : (2 : ℕ) • Q = 0 := embedRatPoint_injective E' (by
          change iE' (2 • Q) = iE' 0
          rw [map_nsmul, hQ, ← map_nsmul, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.2,
            map_zero, map_zero, map_zero])
        exact ⟨⟨Q, AddSubgroup.torsionBy.nsmul_iff.mpr h2Q⟩, hQ⟩
      let g : AddSubgroup.torsionBy E.toAffine.Point (2 : ℤ) →
          AddSubgroup.torsionBy E'.toAffine.Point (2 : ℤ) := fun P ↦ Classical.choose (hlift P)
      have hg_inj : Function.Injective g := fun P₁ P₂ h ↦ by
        have h1 : iE' (g P₁).1 = ψ (iE P₁.1) := Classical.choose_spec (hlift P₁)
        have h2' : iE' (g P₂).1 = ψ (iE P₂.1) := Classical.choose_spec (hlift P₂)
        rw [h] at h1
        have hsub0 : ψ (iE (P₁.1 - P₂.1)) = 0 := by rw [map_sub, map_sub, ← h1, ← h2', sub_self]
        rcases (hψ_ker _).mp hsub0 with ⟨R, _, hReq⟩
        have hR_eq : R.1 = iE (P₁.1 - P₂.1) := eSelf.injective hReq
        have h2R : (2 : ℕ) • R.1 = 0 := by
          rw [hR_eq, ← map_nsmul, nsmul_sub, AddSubgroup.torsionBy.nsmul_iff.mp P₁.2,
            AddSubgroup.torsionBy.nsmul_iff.mp P₂.2, sub_self, map_zero]
        have hpR : p • R.1 = 0 := AddSubgroup.torsionBy.nsmul_iff.mp R.2
        have hcop : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun hd ↦
          hp_odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
        have hbez : (1 : ℤ) = (2 : ℤ) * Nat.gcdA 2 p + (p : ℤ) * Nat.gcdB 2 p := by
          have hb := Nat.gcd_eq_gcd_ab 2 p; rw [hcop.gcd_eq_one] at hb; exact_mod_cast hb
        have hR0 : R.1 = 0 := by
          have h1' : (1 : ℤ) • R.1 = ((2 : ℤ) * Nat.gcdA 2 p + (p : ℤ) * Nat.gcdB 2 p) • R.1 := by
            rw [← hbez]
          rw [one_zsmul, add_zsmul, mul_comm (2 : ℤ), mul_comm (p : ℤ), mul_zsmul, mul_zsmul,
            show (2 : ℤ) • R.1 = (2 : ℕ) • R.1 from natCast_zsmul R.1 2, natCast_zsmul, h2R, hpR,
            zsmul_zero, zsmul_zero, add_zero] at h1'
          exact h1'
        exact Subtype.ext (sub_eq_zero.mp (embedRatPoint_injective E
          (by change iE (P₁.1 - P₂.1) = iE 0; rw [← hR_eq, hR0, map_zero])))
      exact le_antisymm hle4 (h2 ▸ Nat.card_le_card_of_injective g hg_inj)
    have hT_card : Nat.card (E.torsionPoints ℚ p) = p ^ 2 := by
      have hpΩ : ((p : ℤ) : Ω) ≠ 0 := by exact_mod_cast hp.ne_zero
      convert (E.baseChange Ω).natCard_torsionBy (n := (p : ℤ)) hpΩ
      exact (Int.natAbs_natCast p).symm
    have hQ_ex : ∃ Q : E.torsionPoints ℚ p, Q ∉ C := by
      by_contra hall; push Not at hall
      have htop : C = ⊤ := eq_top_iff.mpr fun Q _ ↦ hall Q
      have hc : Nat.card C = Nat.card (E.torsionPoints ℚ p) := by
        rw [htop]; exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
      rw [hC_card, hT_card] at hc
      exact ne_of_lt (by nlinarith [hp.two_le] : p < p ^ 2) hc
    obtain ⟨Q, hQ_notC⟩ := hQ_ex
    have hQ_quot : ∀ σ : Field.absoluteGaloisGroup ℚ,
        Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) Q - Q ∈ C := fun σ ↦ by
      open PaperLib.NumberTheory in
      have hfin2 : Module.finrank (ZMod p) (E.torsionPoints ℚ p) = 2 := torsionPoints_zmod_finrank E
      obtain ⟨⟨P₀, hP₀C⟩, hP₀_ne⟩ := exists_ne (0 : C)
      have hP₀_ne0 : P₀ ≠ 0 := fun h ↦ hP₀_ne (Subtype.ext h)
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
          rw [hg1, zero_smul, add_zero] at hsum
          exact (smul_eq_zero.mp hsum).resolve_right hP₀_ne0
        intro i; fin_cases i <;> assumption
      let b : Module.Basis (Fin 2) (ZMod p) (E.torsionPoints ℚ p) :=
        basisOfLinearIndependentOfCardEqFinrank hlin (by rw [Fintype.card_fin, hfin2])
      have hb0 : b 0 = P₀ := by simp [b]
      have hb1 : b 1 = Q := by simp [b]
      let T_σ := modPGaloisRepEnd ℚ E p σ
      have hT_P₀ : T_σ (b 0) = ((φ σ : (ZMod p)ˣ) : ZMod p) • b 0 := by
        rw [hb0, modPGaloisRepEnd_apply, hφ σ P₀ hP₀C]
        conv_rhs => rw [← ZMod.natCast_zmod_val (φ σ : ZMod p), Nat.cast_smul_eq_nsmul]
      set c₀ := b.repr (T_σ (b 1)) 0; set c₁ := b.repr (T_σ (b 1)) 1
      have hT_Q : T_σ (b 1) = c₀ • b 0 + c₁ • b 1 := by
        have h := (b.sum_repr (T_σ (b 1))).symm
        rw [Fin.sum_univ_two] at h; exact h
      have hdet_mat : (LinearMap.toMatrix b b T_σ).det = ((φ σ : (ZMod p)ˣ) : ZMod p) * c₁ := by
        rw [Matrix.det_fin_two]
        have h00 : LinearMap.toMatrix b b T_σ 0 0 = ((φ σ : (ZMod p)ˣ) : ZMod p) := by
          rw [LinearMap.toMatrix_apply, hT_P₀, map_smul, b.repr_self]; simp
        have h10 : LinearMap.toMatrix b b T_σ 1 0 = 0 := by
          rw [LinearMap.toMatrix_apply, hT_P₀, map_smul, b.repr_self]; simp
        have h11 : LinearMap.toMatrix b b T_σ 1 1 = c₁ := by
          rw [LinearMap.toMatrix_apply, hT_Q, map_add, map_smul, map_smul, b.repr_self, b.repr_self]
          simp
        rw [h00, h10, h11]; ring
      have hc₁ : c₁ = 1 := mul_left_cancel₀ (φ σ).ne_zero (by
        rw [← hdet_mat, LinearMap.det_toMatrix, modPGaloisRep_end_det_eq_cyclotomic E σ, ← hφχ σ,
          mul_one])
      have hsub : T_σ (b 1) - b 1 = c₀ • b 0 := by rw [hT_Q, hc₁, one_smul]; abel
      rw [hb1, hb0, modPGaloisRepEnd_apply] at hsub
      have hsm : c₀ • P₀ = c₀.val • P₀ := by
        conv_lhs => rw [← ZMod.natCast_zmod_val c₀, Nat.cast_smul_eq_nsmul]
      rw [hsub, hsm]; exact C.nsmul_mem hP₀C _
    obtain ⟨Q', hQ'⟩ := exists_rat_point_of_galois_fixed E' (ψ Q.1) fun σ ↦ by
      rw [hψ_gal σ Q.1]
      have hdiff0 : ψ (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom Q.1 - Q.1) =
          0 := (hψ_ker _).mpr ⟨Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) Q - Q, hQ_quot σ, by
        rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, AddSubgroup.coe_sub,
          WeierstrassCurve.coe_modPGaloisRep_apply]; rfl⟩
      rw [map_sub] at hdiff0; exact sub_eq_zero.mp hdiff0
    have hQ'_ne0 : Q' ≠ 0 := fun h0 ↦ by
      have hψ0 : ψ Q.1 = 0 := by rw [← hQ', h0, map_zero]
      rcases (hψ_ker Q.1).mp hψ0 with ⟨R, hRC, hReq⟩
      exact hQ_notC ((Subtype.ext (eSelf.injective hReq) : R = Q) ▸ hRC)
    have hpQ' : p • Q' = 0 := embedRatPoint_injective E' (by
      rw [map_nsmul, hQ', ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp Q.2, map_zero, map_zero])
    obtain ⟨S, hS⟩ := exists_torsion_subgroup_card_four_mul_prime hp hp_odd h2_E'
      (addOrderOf_eq_prime hpQ' hQ'_ne0)
    exact ⟨E', hE'_ell, S, hS⟩

/-- **Mod-`p` irreducibility for semistable elliptic curves over `ℚ` with full `2`-torsion**
(Mazur 1977/1978, Serre 1972): for every prime `p ≥ 5` and every elliptic curve `E / ℚ` that is
semistable at every finite place (`algorithmicOggExponent ≤ 1`) and has full rational `2`-torsion
(`Nat.card (AddSubgroup.torsionBy E.toAffine.Point (2 : ℤ)) = 4`), the mod-`p` Galois representation
of `E` is irreducible (`E.IsModPIrreducible ℚ p`). -/
@[megatheorem_corollary]
theorem isModPIrreducible_of_semistable_of_fullTwoTorsion
    [DecidableEq (AlgebraicClosure ℚ)]
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hsemi : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      E.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1)
    (h2 : Nat.card (AddSubgroup.torsionBy E.toAffine.Point (2 : ℤ)) = 4)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    E.IsModPIrreducible ℚ p := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  rw [WeierstrassCurve.isModPIrreducible_iff]
  intro H hH_inv
  by_contra hneither; push Not at hneither
  have hT_card : Nat.card (E.torsionPoints ℚ p) = p ^ 2 := by
    have hpΩ : ((p : ℤ) : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    convert (E.baseChange (AlgebraicClosure ℚ)).natCard_torsionBy (n := (p : ℤ)) hpΩ
    exact (Int.natAbs_natCast p).symm
  have _ : Finite (E.torsionPoints ℚ p) :=
    Nat.finite_of_card_ne_zero (by rw [hT_card]; exact pow_ne_zero 2 hp.ne_zero)
  have hdvd : Nat.card H ∣ p ^ 2 := by
    have h1 := AddSubgroup.card_dvd_of_le (le_top : H ≤ ⊤)
    rwa [Nat.card_congr AddSubgroup.topEquiv.toEquiv, hT_card] at h1
  have hcard_H : Nat.card H = p := by
    rw [Nat.dvd_prime_pow hp] at hdvd
    rcases hdvd with ⟨k, hk_le, hk_eq⟩
    interval_cases k
    · exfalso; apply hneither.1
      rw [pow_zero] at hk_eq
      exact eq_bot_iff.mpr fun x hx ↦
        (AddSubgroup.card_eq_one.mp hk_eq ▸ hx : x ∈ (⊥ : AddSubgroup _))
    · simpa using hk_eq
    · exfalso; apply hneither.2
      have hcard_eq : Nat.card H = Nat.card (E.torsionPoints ℚ p) := by rw [hk_eq, hT_card]
      have hbij := (H.subtype_injective).bijective_of_nat_card_le hcard_eq.symm.le
      exact eq_top_iff.mpr fun x _ ↦ by
        obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 x; exact (hyx : y = x) ▸ hy
  obtain ⟨φ, hφ⟩ := exists_galois_character_of_invariant_order_p hp E H hcard_H hH_inv
  have hchar := global_character_eq_one_or_cyclotomic_of_semistable E hsemi hp5 H hcard_H φ hφ
  obtain ⟨E', _, S, hS⟩ :=
    exists_isogenous_four_mul_prime_le_torsion E h2 hp5 H hcard_H φ hφ hchar
  have hmaz := PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion_corollaries E'
  have _ : Finite (AddCommGroup.torsion E'.toAffine.Point) := hmaz.2.1
  have hle : 4 * p ≤ Nat.card (AddCommGroup.torsion E'.toAffine.Point) :=
    hS ▸ Nat.card_le_card_of_injective S.subtype Subtype.val_injective
  have h16 := hmaz.2.2.2.1
  omega

end VeluAndMazurIrred

end PaperLib.NumberTheory

end
