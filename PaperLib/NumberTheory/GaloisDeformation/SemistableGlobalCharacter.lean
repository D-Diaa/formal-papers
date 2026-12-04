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
public import TauCeti.NumberTheory.LocalField.AdicCompletion
public import TauCeti.NumberTheory.LocalField.Unramified.Basic

import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic
import PaperLib.NumberTheory.GaloisDeformation.SemistableLocalInertia
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.OrdinaryTorsionReduction
import PaperLib.NumberTheory.NumberField.RootDiscriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Roots
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.DivisionField
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AdicCompletion
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.NumberTheory.NumberField.Inertia

/-!
# Global Mod-`p` Character Classification for Semistable Elliptic Curves over `ℚ`

Under standard Lean axioms (`0` megatheorems), this module classifies the Galois action on a
Galois-invariant order-$p$ subgroup of a semistable elliptic curve over $\mathbb{Q}$.

## Main results

- `PaperLib.NumberTheory.exists_galois_character_of_invariant_order_p`: every Galois-invariant
  order-`p` subgroup of `W[p]` acts through a character `Gal(F) →* (ZMod p)ˣ`.
- `PaperLib.NumberTheory.not_exists_invariant_order_p_of_good_supersingular`: no Galois-invariant
  order-`p` subgroup exists in the good supersingular case over an unramified local field
  (`p ≥ 5`).
- `PaperLib.NumberTheory.inertia_character_at_p_of_semistable`: local inertia at `p ≥ 5` acts on
  any Galois-invariant order-`p` subgroup of a semistable curve `E / ℚ` via `1` or `χ_p mod p`.
- `PaperLib.NumberTheory.global_character_eq_one_or_cyclotomic_of_semistable`: by Minkowski's
  theorem, the global character `φ : G_ℚ →* (ZMod p)ˣ` is either `1` or `χ_p mod p`.

## References

- B. Mazur, *Modular curves and the Eisenstein ideal*, Publ. Math. IHÉS 47 (1977), 33–186.
  DOI: `10.1007/bf02684339`.
- B. Mazur, *Rational isogenies of prime degree*, Invent. Math. 44 (1978), 129–162.
  DOI: `10.1007/bf01390348`.
- J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), 259–331. DOI: `10.1007/bf01405086`.
-/

public section

universe u

open scoped NumberField

namespace PaperLib.NumberTheory

/-! ### Section 1: Shared Torsion Helpers and Good Supersingular Impossibility -/

section SupersingularAndInertiaAtP

private lemma zmod_eq_of_nsmul_eq' {G : Type*} [AddCommGroup G] {p : ℕ} [Fact p.Prime]
    {x : G} (hx : x ≠ 0) (hpx : p • x = 0) {a b : ZMod p} (h : a.val • x = b.val • x) :
    a = b := by
  have hord : addOrderOf x = p := addOrderOf_eq_prime hpx hx
  suffices hval : a.val = b.val from ZMod.val_injective p hval
  wlog hab : b.val ≤ a.val generalizing a b
  · exact (this h.symm (le_of_not_ge hab)).symm
  have hsub : (a.val - b.val) • x = 0 := by
    rw [← add_right_inj (b.val • x), ← add_nsmul, Nat.add_sub_cancel' hab, add_zero, h]
  have hdvd : p ∣ a.val - b.val := by
    have h0 := addOrderOf_dvd_of_nsmul_eq_zero hsub; rwa [hord] at h0
  have h0 : a.val - b.val = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvd (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a))
  omega

private lemma torsion_coords_mem_divisionField
    {F : Type u} [Field F] [CharZero F] [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) {p : ℕ}
    {P : W.torsionPoints F p} {x y : AlgebraicClosure F}
    (hns : (W.baseChange (AlgebraicClosure F)).toAffine.Nonsingular x y)
    (hP_eq : P.1 = .some x y hns) :
    let M_div := IntermediateField.map (separableClosure F (AlgebraicClosure F)).val
      (W.divisionField p)
    x ∈ M_div ∧ y ∈ M_div := by
  classical
  let j : SeparableClosure F →ₐ[F] AlgebraicClosure F :=
    (separableClosure F (AlgebraicClosure F)).val
  let je := AlgEquiv.ofBijective j
    ⟨j.injective, fun a ↦ ⟨⟨a, Algebra.IsSeparable.isSeparable F a⟩, rfl⟩⟩
  let Qs := WeierstrassCurve.Affine.Point.map (W' := W.toAffine) je.symm.toAlgHom P.1
  have hQs : WeierstrassCurve.Affine.Point.map (W' := W.toAffine) j Qs = P.1 := by
    dsimp only [Qs]; rw [WeierstrassCurve.Affine.Point.map_map]
    have hcomp : j.comp je.symm.toAlgHom = AlgHom.id F (AlgebraicClosure F) := by
      ext z; exact je.apply_symm_apply z
    rw [hcomp]; cases P.1 <;> rfl
  have hpQs : (p : ℤ) • Qs = 0 := by
    apply WeierstrassCurve.Affine.Point.map_injective j
    rw [map_zsmul, hQs, map_zero, natCast_zsmul]; exact AddSubgroup.torsionBy.nsmul_iff.mp P.2
  have hmem : ∀ (d₁ d₂ : DecidableEq (SeparableClosure F)),
      (let _ := d₁
       Qs ∈ AddSubgroup.torsionBy (W.baseChange (SeparableClosure F)).toAffine.Point (p : ℤ)) →
      (let _ := d₂
       Qs ∈ AddSubgroup.torsionBy (W.baseChange (SeparableClosure F)).toAffine.Point (p : ℤ)) :=
    fun d₁ d₂ h ↦ by cases Subsingleton.elim d₁ d₂; exact h
  have hcoord := (WeierstrassCurve.divisionField_le_iff.mp (le_refl (W.divisionField p))) Qs
    (hmem _ _ (AddSubgroup.torsionBy.nsmul_iff.mpr hpQs))
  cases hQ : Qs with
  | zero =>
    rw [hQ, ← WeierstrassCurve.Affine.Point.zero_def, map_zero, hP_eq] at hQs
    exact absurd hQs.symm (WeierstrassCurve.Affine.Point.some_ne_zero hns)
  | some xs ys _ =>
    rw [hQ, WeierstrassCurve.Affine.Point.map_some, hP_eq] at hQs; injection hQs with hxs hys
    rw [hQ, WeierstrassCurve.Affine.Point.xCoord_some,
      WeierstrassCurve.Affine.Point.yCoord_some] at hcoord
    exact ⟨⟨xs, hcoord.1, hxs⟩, ⟨ys, hcoord.2, hys⟩⟩

private lemma supersingular_divPoly_finrank_ge
    {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [DecidableEq (AlgebraicClosure F)]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    [CharP (IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer) p]
    (hp_irr : Irreducible (p : ↥(ValuativeRel.valuation F).integer))
    (W : WeierstrassCurve F)
    (hss : W.HasGoodSupersingularReduction (ValuativeRel.valuation F).integer p)
    {x y : AlgebraicClosure F}
    (hns : (W.baseChange (AlgebraicClosure F)).toAffine.Nonsingular x y)
    (hpP : (p : ℤ) • (WeierstrassCurve.Affine.Point.some x y hns :
      (W.baseChange (AlgebraicClosure F)).toAffine.Point) = 0) :
    (p ^ 2 - 1) / 2 ≤
      Module.finrank F (IntermediateField.adjoin F ({x} : Set (AlgebraicClosure F))) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩; have _ : NeZero p := ⟨hp.ne_zero⟩
  let O_F := ↥(ValuativeRel.valuation F).integer; let k_F := IsLocalRing.ResidueField O_F
  let π := IsLocalRing.residue O_F
  have hgood : W.HasGoodReduction O_F := hss.toHasGoodReduction
  have _ : WeierstrassCurve.IsIntegral O_F W := by
    simpa [one_smul] using hgood.toIsMinimal.val_Δ_maximal.1
  let W_O : WeierstrassCurve O_F := WeierstrassCurve.integralModel O_F W
  have _ : W_O.IsElliptic :=
    ⟨(WeierstrassCurve.hasGoodReduction_iff_isUnit_integralModel_Δ O_F W).mp hgood⟩
  have hWO_base : W_O.baseChange F = W := WeierstrassCurve.baseChange_integralModel_eq O_F W
  let W_k : WeierstrassCurve k_F := W_O.map π; have _ : W_k.IsElliptic := inferInstance
  let f : Polynomial O_F := W_O.preΨ (p : ℤ); set d : ℕ := (p ^ 2 - 1) / 2
  have hp_odd : ¬ Even (p : ℤ) := by
    rw [Int.even_natCast]; intro hev
    have h2 : p = 2 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (even_iff_two_dvd.mp hev)).symm
    omega
  have hp_O_ne : ((p : ℤ) : O_F) ≠ 0 := fun h0 ↦ hp.ne_zero
    (Nat.cast_eq_zero.mp (by simpa using congrArg (algebraMap O_F F) h0 : (p : F) = 0))
  have hf_deg : f.natDegree = d := by
    simpa [f, d, hp_odd] using WeierstrassCurve.natDegree_preΨ W_O hp_O_ne
  have hf_lead : f.leadingCoeff = (p : O_F) := by
    simpa [f, hp_odd] using WeierstrassCurve.leadingCoeff_preΨ W_O hp_O_ne
  let f_k : Polynomial k_F := f.map π
  have hfk_eq : f_k = W_k.preΨ (p : ℤ) := (WeierstrassCurve.map_preΨ W_O π (p : ℤ)).symm
  have hfk_ne0 : f_k ≠ 0 := fun h0 ↦ by
    let kbar := AlgebraicClosure k_F
    have h3_ne : ((3 : ℤ) : kbar) ≠ 0 := fun h30 ↦ by
      have h3k : ((3 : ℕ) : k_F) = 0 :=
        (algebraMap k_F kbar).injective (by simpa [map_ofNat] using h30)
      exact absurd (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff k_F p 3).mp h3k)) (by omega)
    have hcard3 : Nat.card (AddSubgroup.torsionBy (W_k.baseChange kbar).toAffine.Point (3 : ℤ)) =
        9 := by convert (W_k.baseChange kbar).natCard_torsionBy (n := (3 : ℤ)) h3_ne; decide
    have _ : Finite (AddSubgroup.torsionBy (W_k.baseChange kbar).toAffine.Point (3 : ℤ)) :=
      Nat.finite_of_card_ne_zero (by rw [hcard3]; decide)
    have _ : Nontrivial (AddSubgroup.torsionBy (W_k.baseChange kbar).toAffine.Point (3 : ℤ)) :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard3]; decide)
    obtain ⟨⟨Q₃, hQ₃_mem⟩, hQ₃_ne⟩ := exists_ne
      (0 : AddSubgroup.torsionBy (W_k.baseChange kbar).toAffine.Point (3 : ℤ))
    have hQ₃_ne0 : Q₃ ≠ 0 := fun h ↦ hQ₃_ne (Subtype.ext h)
    have hord3 : addOrderOf Q₃ = 3 := addOrderOf_eq_prime
      (AddSubgroup.torsionBy.nsmul_iff.mp hQ₃_mem) hQ₃_ne0
    have hpQ_ne : (p : ℤ) • WeierstrassCurve.Jacobian.Point.fromAffine Q₃ ≠ 0 := fun hpQ ↦ by
      rw [WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero, natCast_zsmul] at hpQ
      have h3p : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
        (hord3 ▸ addOrderOf_dvd_of_nsmul_eq_zero hpQ)).symm
      omega
    obtain ⟨x₃, y₃, hns₃, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hQ₃_ne0
    have heval_ne := (WeierstrassCurve.eval_preΨ_eq_zero_iff_zsmul_eq_zero_of_odd
      (W_k.baseChange kbar) hp_odd hns₃).not.mpr hpQ_ne
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_preΨ, ← hfk_eq, h0, Polynomial.map_zero,
      Polynomial.eval_zero] at heval_ne
    exact heval_ne rfl
  have hfk_deg0 : f_k.natDegree = 0 := by
    by_contra hpos; let kbar := AlgebraicClosure k_F
    have hdeg_bar : (f_k.map (algebraMap k_F kbar)).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hfk_ne0),
        Polynomial.natDegree_map_eq_of_injective (algebraMap k_F kbar).injective]
      exact Nat.cast_ne_zero.mpr hpos
    obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root (f_k.map (algebraMap k_F kbar)) hdeg_bar
    let Wb := W_k.baseChange kbar
    let qY : Polynomial kbar :=
      Polynomial.X ^ 2 + Polynomial.C (Wb.a₁ * x₀ + Wb.a₃) * Polynomial.X -
        Polynomial.C (x₀ ^ 3 + Wb.a₂ * x₀ ^ 2 + Wb.a₄ * x₀ + Wb.a₆)
    have hqY_deg : qY.degree ≠ 0 := by
      open PaperLib.GaloisRepresentation.ModularNewform.OrdinaryTorsionReduction in
      have hq := monic_and_natDegree_quadratic
        (Wb.a₁ * x₀ + Wb.a₃) (x₀ ^ 3 + Wb.a₂ * x₀ ^ 2 + Wb.a₄ * x₀ + Wb.a₆)
      rw [Polynomial.degree_eq_natDegree hq.1.ne_zero, hq.2 inferInstance]; norm_num
    obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root qY hqY_deg
    have hns₀ : Wb.toAffine.Nonsingular x₀ y₀ :=
      (Wb.toAffine.equation_iff_nonsingular_of_Δ_ne_zero Wb.isUnit_Δ.ne_zero).mp (by
        rw [WeierstrassCurve.Affine.equation_iff]
        simp only [qY, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hy₀
        linear_combination hy₀)
    have hx₀_pre : Polynomial.eval x₀ (Wb.preΨ (p : ℤ)) = 0 := by
      dsimp only [Wb]; rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_preΨ, ← hfk_eq]
      exact hx₀
    have hpQ₀ : p • (WeierstrassCurve.Affine.Point.some x₀ y₀ hns₀ : Wb.toAffine.Point) = 0 := by
      have hz := (Wb.eval_preΨ_eq_zero_iff_zsmul_eq_zero_of_odd hp_odd hns₀).mp hx₀_pre
      rwa [WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero, natCast_zsmul] at hz
    exact WeierstrassCurve.Affine.Point.some_ne_zero (h := hns₀)
      ((WeierstrassCurve.isSupersingular_iff_forall.mp hss.isSupersingular_reduction)
        (.some x₀ y₀ hns₀) hpQ₀)
  let N_F : NormedField F := TauCeti.normalizedNormedField F
  have _ : CompleteSpace F := TauCeti.normalizedNormedField_completeSpace F
  have _ : IsUltrametricDist F := TauCeti.normalizedNormedField_isUltrametricDist F
  have hunit_norm : ∀ u : O_Fˣ, @Norm.norm F N_F.toNorm ((u : O_F) : F) = 1 := fun u ↦ by
    let _ : NormedField F := N_F
    have h1 : ‖((u : O_F) : F)‖ ≤ 1 := by
      rw [TauCeti.normalizedNormedField_norm_def]
      exact_mod_cast (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mp u.1.2
    have h2 : ‖(((u⁻¹ : O_Fˣ) : O_F) : F)‖ ≤ 1 := by
      rw [TauCeti.normalizedNormedField_norm_def]
      exact_mod_cast (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mp (u⁻¹ : O_Fˣ).1.2
    have h3 : ‖((u : O_F) : F)‖ * ‖(((u⁻¹ : O_Fˣ) : O_F) : F)‖ = 1 := by
      rw [← norm_mul, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, norm_one]
    nlinarith [norm_nonneg ((u : O_F) : F), norm_nonneg (((u⁻¹ : O_Fˣ) : O_F) : F)]
  have hnorm_c0 : @Norm.norm F N_F.toNorm ((f.coeff 0 : O_F) : F) = 1 := by
    have hc0_res : π (f.coeff 0) ≠ 0 := fun h0 ↦ hfk_ne0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hfk_deg0]; simp [f_k, h0])
    obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp fun hm ↦
      hc0_res ((IsLocalRing.residue_eq_zero_iff _).mpr hm)
    rw [← hu]; exact hunit_norm u
  have hnorm_p_lt : @Norm.norm F N_F.toNorm (p : F) < 1 := by
    let _ : NormedField F := N_F
    have hle : ‖(p : F)‖ ≤ 1 := by
      rw [TauCeti.normalizedNormedField_norm_def]
      exact_mod_cast (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mp (p : O_F).2
    refine lt_of_le_of_ne hle fun h1 ↦ hp_irr.not_isUnit ?_
    have hinv_mem : (p : F)⁻¹ ∈ (ValuativeRel.valuation F).integer := by
      rw [TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one]
      have h1_nn : TauCeti.normalizedAbsoluteValue F (p : F) = 1 := by
        exact_mod_cast (by simpa [TauCeti.normalizedNormedField_norm_def] using h1 :
          (TauCeti.normalizedAbsoluteValue F (p : F) : ℝ) = 1)
      rw [map_inv₀, h1_nn, inv_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨(p : F)⁻¹, hinv_mem⟩,
      Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero))⟩
  have hnorm_ci_le : ∀ i : ℕ, 1 ≤ i → @Norm.norm F N_F.toNorm ((f.coeff i : O_F) : F) ≤
      @Norm.norm F N_F.toNorm (p : F) := fun i hi ↦ by
    let _ : NormedField F := N_F
    by_cases hci0 : f.coeff i = 0
    · simp [hci0]
    · have hres0 : π (f.coeff i) = 0 := by
        have h1 : f_k.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simpa [f_k, Polynomial.coeff_map] using h1
      have hnu : ¬ IsUnit (f.coeff i) :=
        (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp hres0)
      obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hci0 hp_irr
      have hm_pos : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, pow_zero] at hu; exact hnu (isUnit_iff_exists_inv.mpr ⟨u, hu⟩)
      have hcoe : (algebraMap O_F F) (f.coeff i) * (algebraMap O_F F) (u : O_F) = (p : F) ^ m := by
        simpa [map_mul, map_pow] using congrArg (algebraMap O_F F) hu
      have hu0 : ‖(algebraMap O_F F) (u : O_F)‖ = 1 := hunit_norm u
      have hnm : ‖((f.coeff i : O_F) : F)‖ = ‖(p : F)‖ ^ m := by
        have := congrArg (‖·‖) hcoe; rwa [norm_mul, hu0, mul_one, norm_pow] at this
      rw [hnm]
      exact (pow_le_pow_of_le_one (norm_nonneg _) hnorm_p_lt.le hm_pos).trans_eq (pow_one _)
  have hfx0 : Polynomial.eval x ((W.baseChange (AlgebraicClosure F)).preΨ (p : ℤ)) = 0 := by
    rw [WeierstrassCurve.eval_preΨ_eq_zero_iff_zsmul_eq_zero_of_odd _ hp_odd hns,
      WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero]; exact hpP
  let K : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.adjoin F ({x} : Set (AlgebraicClosure F))
  have _ : FiniteDimensional F K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let xK : K := ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩
  let N_K : NormedField K := TauCeti.algebraicExtensionNormedField F K
  have _ : IsUltrametricDist K := TauCeti.algebraicExtensionNormedField_isUltrametricDist F K
  have hnorm_alg : ∀ a : F, @Norm.norm K N_K.toNorm (algebraMap F K a) =
      @Norm.norm F N_F.toNorm a := fun a ↦ by
    rw [TauCeti.algebraicExtensionNormedField_norm_algebraMap,
      TauCeti.normalizedNormedField_norm_def]
  have hsum0 : ∑ i ∈ Finset.range (d + 1), algebraMap F K ((f.coeff i : O_F) : F) * xK ^ i = 0 := by
    have hbase : (W.baseChange (AlgebraicClosure F)).preΨ (p : ℤ) =
        f.map ((algebraMap F (AlgebraicClosure F)).comp (algebraMap O_F F)) := by
      dsimp only [f]; rw [← hWO_base, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_map, WeierstrassCurve.map_preΨ]
    rw [hbase, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, hf_deg] at hfx0
    have hfx0' : ∑ i ∈ Finset.range (d + 1),
        (algebraMap F (AlgebraicClosure F)) ((f.coeff i : O_F) : F) * x ^ i = 0 := hfx0
    apply Subtype.ext
    change (∑ i ∈ Finset.range (d + 1), algebraMap F K ((f.coeff i : O_F) : F) * xK ^ i : K).1 = 0
    simpa [xK] using hfx0'
  have hnorm_x_gt1 : 1 < @Norm.norm K N_K.toNorm xK := by
    let _ : NormedField K := N_K
    by_contra hle; push Not at hle
    have hlt_tail : ‖∑ i ∈ Finset.Ico 1 (d + 1),
        algebraMap F K ((f.coeff i : O_F) : F) * xK ^ i‖ < 1 := by
      have hsum_lt : ∀ (s : Finset ℕ), (∀ i ∈ s, 1 ≤ i) →
          ‖∑ i ∈ s, algebraMap F K ((f.coeff i : O_F) : F) * xK ^ i‖ < 1 := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hs
          rw [Finset.sum_insert ha]
          refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ (ih fun i hi ↦
            hs i (Finset.mem_insert_of_mem hi)))
          rw [norm_mul, show ‖xK ^ a‖ = ‖xK‖ ^ a from norm_pow xK a, hnorm_alg]
          exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg _) hle))
            (lt_of_le_of_lt (hnorm_ci_le a (hs a (Finset.mem_insert_self a s))) hnorm_p_lt)
      exact hsum_lt _ fun i hi ↦ (Finset.mem_Ico.mp hi).1
    have hsplit : algebraMap F K ((f.coeff 0 : O_F) : F) +
        ∑ i ∈ Finset.Ico 1 (d + 1), algebraMap F K ((f.coeff i : O_F) : F) * xK ^ i = 0 := by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos d)] at hsum0; simpa using hsum0
    have h1 : (1 : ℝ) < 1 := by
      calc (1 : ℝ) = ‖algebraMap F K ((f.coeff 0 : O_F) : F)‖ := by rw [hnorm_alg, hnorm_c0]
        _ = ‖∑ i ∈ Finset.Ico 1 (d + 1), algebraMap F K ((f.coeff i : O_F) : F) * xK ^ i‖ := by
            rw [eq_neg_of_add_eq_zero_left hsplit, norm_neg]
        _ < 1 := hlt_tail
    exact lt_irrefl _ h1
  have hnorm_xd : @Norm.norm K N_K.toNorm xK ^ d = (@Norm.norm F N_F.toNorm (p : F))⁻¹ := by
    let _ : NormedField K := N_K
    have hd_pos : 1 ≤ d := by
      have : 25 ≤ p ^ 2 := by nlinarith
      exact Nat.div_pos (by omega) (by decide)
    have hcd : ((f.coeff d : O_F) : F) = (p : F) := by
      have : f.coeff d = (p : O_F) := by rw [← hf_deg, ← Polynomial.leadingCoeff, hf_lead]
      rw [this]; exact Subring.coe_natCast _ p
    have hsplit : algebraMap F K ((f.coeff 0 : O_F) : F) +
        (∑ i ∈ Finset.Ico 1 d, algebraMap F K ((f.coeff i : O_F) : F) * xK ^ i) +
        algebraMap F K (p : F) * xK ^ d = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hd_pos, hcd] at hsum0
      simpa [add_assoc] using hsum0
    have hmid_lt : ‖∑ i ∈ Finset.Ico 1 d,
        algebraMap F K ((f.coeff i : O_F) : F) * xK ^ i‖ < ‖algebraMap F K (p : F) * xK ^ d‖ := by
      rw [norm_mul, show ‖xK ^ d‖ = ‖xK‖ ^ d from norm_pow xK d, hnorm_alg]
      have hp_pos : 0 < @Norm.norm F N_F.toNorm (p : F) := by
        let _ : NormedField F := N_F; exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hsum_lt : ∀ (s : Finset ℕ), (∀ i ∈ s, 1 ≤ i ∧ i < d) →
          ‖∑ i ∈ s, algebraMap F K ((f.coeff i : O_F) : F) * xK ^ i‖ <
            @Norm.norm F N_F.toNorm (p : F) * ‖xK‖ ^ d := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => intro _; rw [Finset.sum_empty, norm_zero]
                   exact mul_pos hp_pos (pow_pos (lt_trans zero_lt_one hnorm_x_gt1) d)
        | insert a s ha ih =>
          intro hs
          rw [Finset.sum_insert ha]
          refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ (ih fun i hi ↦
            hs i (Finset.mem_insert_of_mem hi)))
          rw [norm_mul, show ‖xK ^ a‖ = ‖xK‖ ^ a from norm_pow xK a, hnorm_alg]
          have ha_bd := hs a (Finset.mem_insert_self a s)
          have hxi : ‖xK‖ ^ a < ‖xK‖ ^ d := pow_lt_pow_right₀ hnorm_x_gt1 ha_bd.2
          calc @Norm.norm F N_F.toNorm ((f.coeff a : O_F) : F) * ‖xK‖ ^ a
              ≤ @Norm.norm F N_F.toNorm (p : F) * ‖xK‖ ^ a :=
                mul_le_mul_of_nonneg_right (hnorm_ci_le a ha_bd.1) (by positivity)
            _ < @Norm.norm F N_F.toNorm (p : F) * ‖xK‖ ^ d := mul_lt_mul_of_pos_left hxi hp_pos
      exact hsum_lt _ fun i hi ↦ Finset.mem_Ico.mp hi
    have hnorm_eq : ‖algebraMap F K ((f.coeff 0 : O_F) : F)‖ =
        ‖algebraMap F K (p : F) * xK ^ d‖ := by
      set a := algebraMap F K ((f.coeff 0 : O_F) : F)
      set b := ∑ i ∈ Finset.Ico 1 d, algebraMap F K ((f.coeff i : O_F) : F) * xK ^ i
      set c := algebraMap F K (p : F) * xK ^ d
      have hba : ‖b + c‖ = ‖c‖ := by
        rw [add_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hmid_lt.ne',
          max_eq_left hmid_lt.le]
      rw [show a = -(b + c) by linear_combination hsplit, norm_neg, hba]
    rw [hnorm_alg, hnorm_c0, norm_mul, show ‖xK ^ d‖ = ‖xK‖ ^ d from norm_pow xK d, hnorm_alg]
      at hnorm_eq
    exact eq_inv_of_mul_eq_one_right hnorm_eq.symm
  let Ω := AlgebraicClosure F; let N_Ω : NormedField Ω := TauCeti.algebraicExtensionNormedField F Ω
  let _ : NontriviallyNormedField F :=
    { N_F with
      non_trivial := ⟨(p : F)⁻¹, by
        let _ : NormedField F := N_F; rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))).mpr hnorm_p_lt⟩ }
  have hσ_norm : ∀ σ : K →ₐ[F] Ω, @Norm.norm Ω N_Ω.toNorm (σ xK) = @Norm.norm K N_K.toNorm xK := by
    intro σ
    let f_abs : AbsoluteValue K ℝ :=
      { toFun := fun z ↦ @Norm.norm Ω N_Ω.toNorm (σ z)
        map_mul' := fun _ _ ↦ by let _ : NormedField Ω := N_Ω; simp [map_mul, norm_mul]
        nonneg' := fun _ ↦ by let _ : NormedField Ω := N_Ω; exact norm_nonneg _
        eq_zero' := fun _ ↦ by let _ : NormedField Ω := N_Ω; simp [norm_eq_zero]
        add_le' := fun _ _ ↦ by let _ : NormedField Ω := N_Ω; rw [map_add]; exact norm_add_le _ _ }
    have hf_ext : ∀ r : F, f_abs (algebraMap F K r) = @Norm.norm F N_F.toNorm r := fun r ↦ by
      change @Norm.norm Ω N_Ω.toNorm (σ (algebraMap F K r)) = @Norm.norm F N_F.toNorm r
      rw [σ.commutes, TauCeti.algebraicExtensionNormedField_norm_algebraMap,
        TauCeti.normalizedNormedField_norm_def]
    rw [TauCeti.algebraicExtensionNormedField_norm_def]
    exact spectralNorm_unique_field_norm_ext (K := F) (L := K) hf_ext xK
  have hnorm_Nm : @Norm.norm F N_F.toNorm (Algebra.norm F xK) =
      @Norm.norm K N_K.toNorm xK ^ Module.finrank F K := by
    have h1 : @Norm.norm F N_F.toNorm (Algebra.norm F xK) =
        @Norm.norm Ω N_Ω.toNorm (algebraMap F Ω (Algebra.norm F xK)) := by
      rw [TauCeti.algebraicExtensionNormedField_norm_algebraMap,
        TauCeti.normalizedNormedField_norm_def]
    rw [h1, Algebra.norm_eq_prod_embeddings F Ω xK]
    let _ : NormedField Ω := N_Ω
    rw [norm_prod]; simp_rw [hσ_norm]
    rw [Finset.prod_const, Finset.card_univ, AlgHom.card F K Ω]
  have hNm_ne : Algebra.norm F xK ≠ 0 := fun h0 ↦ by
    rw [h0, show @Norm.norm F N_F.toNorm 0 = 0 from norm_zero] at hnorm_Nm
    exact pow_ne_zero _ (lt_trans zero_lt_one hnorm_x_gt1).ne' hnorm_Nm.symm
  obtain ⟨b, c, hc_mem, hbc⟩ := IsFractionRing.div_surjective (A := O_F) (Algebra.norm F xK)
  have hc_ne : c ≠ 0 := nonZeroDivisors.ne_zero hc_mem
  have hb_ne : b ≠ 0 := fun h0 ↦ hNm_ne (by rw [← hbc, h0, map_zero, zero_div])
  obtain ⟨m, u₁, hu₁⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb_ne hp_irr
  obtain ⟨n, u₂, hu₂⟩ := IsDiscreteValuationRing.associated_pow_irreducible hc_ne hp_irr
  have hNm_zpow : @Norm.norm F N_F.toNorm (Algebra.norm F xK) =
      @Norm.norm F N_F.toNorm (p : F) ^ ((m : ℤ) - (n : ℤ)) := by
    let _ : NormedField F := N_F
    have hbN : ‖(algebraMap O_F F) b‖ = ‖(p : F)‖ ^ m := by
      have h1 : (algebraMap O_F F) b * (algebraMap O_F F) (u₁ : O_F) = (p : F) ^ m := by
        simpa [map_mul, map_pow] using congrArg (algebraMap O_F F) hu₁
      have hu1 : ‖(algebraMap O_F F) (u₁ : O_F)‖ = 1 := hunit_norm u₁
      have := congrArg (‖·‖) h1; rwa [norm_mul, hu1, mul_one, norm_pow] at this
    have hcN : ‖(algebraMap O_F F) c‖ = ‖(p : F)‖ ^ n := by
      have h1 : (algebraMap O_F F) c * (algebraMap O_F F) (u₂ : O_F) = (p : F) ^ n := by
        simpa [map_mul, map_pow] using congrArg (algebraMap O_F F) hu₂
      have hu2 : ‖(algebraMap O_F F) (u₂ : O_F)‖ = 1 := hunit_norm u₂
      have := congrArg (‖·‖) h1; rwa [norm_mul, hu2, mul_one, norm_pow] at this
    rw [← hbc, norm_div, hbN, hcN, ← zpow_natCast, ← zpow_natCast,
      ← zpow_sub₀ (norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))]
  have hzpow_eq : @Norm.norm F N_F.toNorm (p : F) ^ (((m : ℤ) - (n : ℤ)) * (d : ℤ)) =
      @Norm.norm F N_F.toNorm (p : F) ^ (-(Module.finrank F K : ℤ)) := by
    rw [zpow_mul, ← hNm_zpow, zpow_natCast, hnorm_Nm, ← pow_mul, mul_comm, pow_mul,
      hnorm_xd, inv_pow, zpow_neg, zpow_natCast]
  have hp_pos : 0 < @Norm.norm F N_F.toNorm (p : F) := by
    let _ : NormedField F := N_F; exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hinv_gt : 1 < (@Norm.norm F N_F.toNorm (p : F))⁻¹ := (one_lt_inv₀ hp_pos).mpr hnorm_p_lt
  have hexp_eq : ((m : ℤ) - (n : ℤ)) * (d : ℤ) = -(Module.finrank F K : ℤ) := by
    have h1 : ((@Norm.norm F N_F.toNorm (p : F))⁻¹) ^ (-(((m : ℤ) - (n : ℤ)) * (d : ℤ))) =
        ((@Norm.norm F N_F.toNorm (p : F))⁻¹) ^ (Module.finrank F K : ℤ) := by
      rw [inv_zpow, zpow_neg, inv_inv, inv_zpow, ← zpow_neg, hzpow_eq]
    have h2 := (zpow_right_strictMono₀ hinv_gt).injective h1; omega
  exact Nat.le_of_dvd Module.finrank_pos
    (Int.natCast_dvd_natCast.mp ⟨-((m : ℤ) - (n : ℤ)), by linarith⟩)

/-- **Character of an invariant order-`p` subgroup**: the Galois action on a
`Gal(F)`-invariant subgroup `C ≤ W[p]` of cardinality `p` factors through a character
`χ : Field.absoluteGaloisGroup F →* (ZMod p)ˣ`. -/
theorem exists_galois_character_of_invariant_order_p
    {F : Type u} [Field F] [DecidableEq (AlgebraicClosure F)]
    {p : ℕ} (hp : p.Prime) (W : WeierstrassCurve F)
    (C : AddSubgroup (W.torsionPoints F p)) (hC_card : Nat.card C = p)
    (hC_inv : ∀ (σ : Field.absoluteGaloisGroup F), ∀ P ∈ C,
      Multiplicative.toAdd (W.modPGaloisRep F p σ) P ∈ C) :
    ∃ χ : Field.absoluteGaloisGroup F →* (ZMod p)ˣ,
      ∀ (σ : Field.absoluteGaloisGroup F) (P : W.torsionPoints F p), P ∈ C →
        Multiplicative.toAdd (W.modPGaloisRep F p σ) P = (χ σ).1.val • P := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Finite C := Nat.finite_of_card_ne_zero (by rw [hC_card]; exact hp.ne_zero)
  have _ : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (by rw [hC_card]; exact hp.one_lt)
  obtain ⟨⟨P₀, hP₀C⟩, hP₀_ne⟩ := exists_ne (0 : C)
  have hP₀_ne0 : P₀ ≠ 0 := fun h ↦ hP₀_ne (Subtype.ext h)
  have hpP₀ : p • P₀ = 0 := Subtype.ext (by
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact AddSubgroup.torsionBy.nsmul_iff.mp P₀.2)
  have hordP₀ : addOrderOf P₀ = p := addOrderOf_eq_prime hpP₀ hP₀_ne0
  have hgen : ∀ Q ∈ C, ∃ k : ZMod p, Q = k.val • P₀ := fun Q hQ ↦ by
    have hle : AddSubgroup.zmultiples P₀ ≤ C := AddSubgroup.zmultiples_le.mpr hP₀C
    let inc : AddSubgroup.zmultiples P₀ → C := fun a ↦ ⟨a.1, hle a.2⟩
    have hinj : Function.Injective inc := fun _ _ h ↦ Subtype.ext (congrArg (fun a : C ↦ a.1) h)
    have hbij := hinj.bijective_of_nat_card_le (by rw [Nat.card_zmultiples, hordP₀, hC_card])
    obtain ⟨⟨_, ⟨m, rfl⟩⟩, hm⟩ := hbij.2 ⟨Q, hQ⟩
    refine ⟨(m : ZMod p), ?_⟩
    have hQm : m • P₀ = Q := congrArg (fun a : C ↦ a.1) hm
    rw [← hQm]
    obtain ⟨t, ht⟩ : (p : ℤ) ∣ m - ((m : ZMod p).val : ℤ) := by
      rw [← Int.modEq_iff_dvd]; exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by simp)
    have h1 : m = ((m : ZMod p).val : ℤ) + t * (p : ℤ) := by linarith
    conv_lhs => rw [h1]
    rw [add_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul, hpP₀, zsmul_zero, add_zero]
  have huniq : ∀ (σ : Field.absoluteGaloisGroup F),
      ∃! u : (ZMod p)ˣ, Multiplicative.toAdd (W.modPGaloisRep F p σ) P₀ = u.1.val • P₀ := by
    intro σ; obtain ⟨k, hk⟩ := hgen _ (hC_inv σ P₀ hP₀C)
    have hk_ne : k ≠ 0 := fun h0 ↦ by
      rw [h0, ZMod.val_zero, zero_nsmul] at hk
      exact hP₀_ne0 ((Multiplicative.toAdd (W.modPGaloisRep F p σ)).injective
        (hk.trans (map_zero _).symm))
    exact ⟨Units.mk0 k hk_ne, hk, fun u hu ↦
      Units.ext (zmod_eq_of_nsmul_eq' hP₀_ne0 hpP₀ (hu.symm.trans hk))⟩
  let χ : Field.absoluteGaloisGroup F →* (ZMod p)ˣ :=
    { toFun := fun σ ↦ Classical.choose (huniq σ)
      map_one' := (huniq 1).unique (Classical.choose_spec (huniq 1)).1 (by simp [ZMod.val_one])
      map_mul' := fun σ τ ↦ (huniq (σ * τ)).unique (Classical.choose_spec (huniq (σ * τ))).1 (by
        let uσ := Classical.choose (huniq σ); let uτ := Classical.choose (huniq τ)
        have hτ : Multiplicative.toAdd (W.modPGaloisRep F p τ) P₀ = uτ.1.val • P₀ :=
          (Classical.choose_spec (huniq τ)).1
        have hσ : Multiplicative.toAdd (W.modPGaloisRep F p σ) P₀ = uσ.1.val • P₀ :=
          (Classical.choose_spec (huniq σ)).1
        have hcomp : Multiplicative.toAdd (W.modPGaloisRep F p (σ * τ)) P₀ =
            (uτ.1.val * uσ.1.val) • P₀ := by
          calc Multiplicative.toAdd (W.modPGaloisRep F p (σ * τ)) P₀
              = Multiplicative.toAdd (W.modPGaloisRep F p σ)
                  (Multiplicative.toAdd (W.modPGaloisRep F p τ) P₀) := by
                rw [map_mul, toAdd_mul]; rfl
            _ = Multiplicative.toAdd (W.modPGaloisRep F p σ) (uτ.1.val • P₀) := by rw [hτ]
            _ = uτ.1.val • Multiplicative.toAdd (W.modPGaloisRep F p σ) P₀ := map_nsmul _ _ _
            _ = (uτ.1.val * uσ.1.val) • P₀ := by rw [hσ, smul_smul]
        rw [hcomp]
        set a := uτ.1.val * uσ.1.val
        have hsub : a • P₀ = (a % p) • P₀ := by
          conv_lhs => rw [← Nat.div_add_mod a p]
          rw [add_nsmul, mul_nsmul, hpP₀, smul_zero, zero_add]
        have hval : (uσ * uτ).1.val = a % p := by
          have hmod : (uσ * uτ).1.val ≡ a [MOD p] := by
            rw [← ZMod.natCast_eq_natCast_iff]
            change (((uσ * uτ : (ZMod p)ˣ) : ZMod p).val : ZMod p) =
              ((uτ.1.val * uσ.1.val : ℕ) : ZMod p)
            rw [ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
              Units.val_mul, mul_comm]
          rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod; exact hmod
        rw [hsub, ← hval]) }
  refine ⟨χ, fun σ P hPC ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hgen P hPC
  have hσ₀ : Multiplicative.toAdd (W.modPGaloisRep F p σ) P₀ = (χ σ).1.val • P₀ :=
    (Classical.choose_spec (huniq σ)).1
  rw [map_nsmul, hσ₀, smul_comm]

private lemma finrank_le_half_pred_of_sq_hom
    {F : Type u} [Field F] {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (M : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F M] [IsGalois F M]
    (K : IntermediateField F (AlgebraicClosure F)) (hKM : K ≤ M)
    (φ_M : Gal(M/F) →* (ZMod p)ˣ)
    (hker : ∀ τ : Gal(M/F), (φ_M τ) ^ 2 = 1 → τ ∈ (K.comap M.val).fixingSubgroup) :
    Module.finrank F K ≤ (p - 1) / 2 := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  let sqHom : (ZMod p)ˣ →* (ZMod p)ˣ :=
    { toFun := fun u ↦ u ^ 2, map_one' := one_pow 2, map_mul' := fun a b ↦ mul_pow a b 2 }
  let ψ₂ : Gal(M/F) →* (ZMod p)ˣ := sqHom.comp φ_M
  let KM : IntermediateField F M := K.comap M.val
  have hidx_le : KM.fixingSubgroup.index ≤ ψ₂.ker.index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite))
      (Subgroup.index_dvd_of_le fun τ hτ ↦ hker τ hτ)
  have hfin_KM : Module.finrank F KM = KM.fixingSubgroup.index := by
    have hcard := IntermediateField.finrank_fixedField_eq_card KM.fixingSubgroup
    rw [IsGalois.fixedField_fixingSubgroup] at hcard
    have hmul := Module.finrank_mul_finrank F KM M
    rw [hcard, ← IsGalois.card_aut_eq_finrank F M] at hmul
    have hidx := Subgroup.index_mul_card KM.fixingSubgroup
    rw [Nat.card_eq_fintype_card] at hidx hmul
    exact Nat.mul_right_cancel Fintype.card_pos (hmul.trans hidx.symm)
  have heq_K : Module.finrank F K = Module.finrank F KM :=
    (AlgEquiv.ofBijective ((M.val.comp KM.val).codRestrict K.toSubalgebra fun y ↦ y.2)
      ⟨fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : K ↦ (z : AlgebraicClosure F)) h)),
       fun y ↦ ⟨⟨⟨y.1, hKM y.2⟩, y.2⟩, rfl⟩⟩).symm.toLinearEquiv.finrank_eq
  have hker_idx : ψ₂.ker.index = Nat.card ψ₂.range := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ₂).toEquiv
  have hcard_le : Nat.card ψ₂.range ≤ Nat.card sqHom.range :=
    Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, by rcases x.2 with ⟨τ, hτ⟩; exact ⟨φ_M τ, hτ⟩⟩)
      (fun _ _ h ↦ Subtype.ext (congrArg (fun a : sqHom.range ↦ a.1) h))
  have h2_le_ker : 2 ≤ Nat.card sqHom.ker := by
    have hne : (1 : (ZMod p)ˣ) ≠ -1 := fun h1 ↦ by
      have h2 : (2 : ZMod p) = 0 := by
        have hv : (1 : ZMod p) = -1 := congrArg Units.val h1
        calc (2 : ZMod p) = 1 + 1 := by ring
          _ = 1 + (-1) := by rw [← hv]
          _ = 0 := add_neg_cancel 1
      exact absurd (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp
        (by simpa using h2))) (by omega)
    let f2 : Fin 2 → sqHom.ker := ![⟨1, sqHom.ker.one_mem⟩, ⟨-1, by simp [sqHom]⟩]
    have hf2 : Function.Injective f2 := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [f2, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Subtype.mk.injEq] at hij ⊢
      · exact absurd hij hne
      · exact absurd hij.symm hne
    simpa using Nat.card_le_card_of_injective f2 hf2
  have hmul := Subgroup.card_mul_index sqHom.ker
  have hidx_sq : sqHom.ker.index = Nat.card sqHom.range := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
  have htot : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  rw [hidx_sq, htot] at hmul
  have h2mul : 2 * Nat.card sqHom.range ≤ p - 1 := (Nat.mul_le_mul_right _ h2_le_ker).trans hmul.le
  omega

private lemma finrank_xCoord_le_of_invariant_order_p
    {F : Type u} [Field F] [CharZero F] [DecidableEq (AlgebraicClosure F)]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (W : WeierstrassCurve F) [W.IsElliptic]
    (C : AddSubgroup (W.torsionPoints F p)) (hC_card : Nat.card C = p)
    (hC_inv : ∀ (σ : Field.absoluteGaloisGroup F), ∀ P ∈ C,
      Multiplicative.toAdd (W.modPGaloisRep F p σ) P ∈ C)
    {P : W.torsionPoints F p} (hPC : P ∈ C)
    {x y : AlgebraicClosure F}
    (hns : (W.baseChange (AlgebraicClosure F)).toAffine.Nonsingular x y)
    (hP_eq : P.1 = .some x y hns) :
    Module.finrank F (IntermediateField.adjoin F ({x} : Set (AlgebraicClosure F))) ≤
      (p - 1) / 2 := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩; have _ : NeZero p := ⟨hp.ne_zero⟩
  have hP_ne0 : P.1 ≠ 0 := by rw [hP_eq]; exact WeierstrassCurve.Affine.Point.some_ne_zero hns
  have hpP : p • P = 0 := Subtype.ext (by
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact AddSubgroup.torsionBy.nsmul_iff.mp P.2)
  let K : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.adjoin F ({x} : Set (AlgebraicClosure F))
  have _ : FiniteDimensional F K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let embSep : SeparableClosure F →ₐ[F] AlgebraicClosure F :=
    (separableClosure F (AlgebraicClosure F)).val
  let M_div : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.map embSep (W.divisionField p)
  have _ : FiniteDimensional F (W.divisionField p) :=
    WeierstrassCurve.finiteDimensional_divisionField W p
  have _ : FiniteDimensional F M_div :=
    Module.Finite.equiv (IntermediateField.equivMap (W.divisionField p) embSep).toLinearEquiv
  let M₀ : IntermediateField F (AlgebraicClosure F) := M_div ⊔ K
  have _ : FiniteDimensional F M₀ := IntermediateField.finiteDimensional_sup M_div K
  let M : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.normalClosure F M₀ (AlgebraicClosure F)
  have _ : FiniteDimensional F M := normalClosure.is_finiteDimensional F M₀ (AlgebraicClosure F)
  have _ : Normal F M := normalClosure.normal F M₀ (AlgebraicClosure F)
  have _ : IsGalois F M := ⟨⟩
  have hKM : K ≤ M := le_sup_right.trans (IntermediateField.le_normalClosure M₀)
  obtain ⟨χ, hχ⟩ := exists_galois_character_of_invariant_order_p hp W C hC_card hC_inv
  let resM : Field.absoluteGaloisGroup F →* Gal(M/F) := AlgEquiv.restrictNormalHom M
  have hsurj : Function.Surjective resM :=
    AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)
  have hP_in_M : x ∈ M ∧ y ∈ M := by
    have h := torsion_coords_mem_divisionField W hns hP_eq
    have hle : M_div ≤ M := le_sup_left.trans (IntermediateField.le_normalClosure M₀)
    exact ⟨hle h.1, hle h.2⟩
  have hχ_well : ∀ (σ₁ σ₂ : Field.absoluteGaloisGroup F), resM σ₁ = resM σ₂ → χ σ₁ = χ σ₂ :=
    fun σ₁ σ₂ hres ↦ by
      let σ₁A : Gal(AlgebraicClosure F/F) := σ₁; let σ₂A : Gal(AlgebraicClosure F/F) := σ₂
      have heq_act : Multiplicative.toAdd (W.modPGaloisRep F p σ₁) P =
          Multiplicative.toAdd (W.modPGaloisRep F p σ₂) P := by
        apply Subtype.ext
        rw [WeierstrassCurve.coe_modPGaloisRep_apply, WeierstrassCurve.coe_modPGaloisRep_apply,
          hP_eq, WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        refine ⟨?_, ?_⟩
        · have h1 := AlgEquiv.restrictNormal_commutes σ₁A M ⟨x, hP_in_M.1⟩
          have h2 := AlgEquiv.restrictNormal_commutes σ₂A M ⟨x, hP_in_M.1⟩
          change σ₁A x = σ₂A x
          rw [show σ₁A x = (resM σ₁ ⟨x, hP_in_M.1⟩ : AlgebraicClosure F) from h1.symm,
            show σ₂A x = (resM σ₂ ⟨x, hP_in_M.1⟩ : AlgebraicClosure F) from h2.symm, hres]
        · have h1 := AlgEquiv.restrictNormal_commutes σ₁A M ⟨y, hP_in_M.2⟩
          have h2 := AlgEquiv.restrictNormal_commutes σ₂A M ⟨y, hP_in_M.2⟩
          change σ₁A y = σ₂A y
          rw [show σ₁A y = (resM σ₁ ⟨y, hP_in_M.2⟩ : AlgebraicClosure F) from h1.symm,
            show σ₂A y = (resM σ₂ ⟨y, hP_in_M.2⟩ : AlgebraicClosure F) from h2.symm, hres]
      rw [hχ σ₁ P hPC, hχ σ₂ P hPC] at heq_act
      exact Units.ext (zmod_eq_of_nsmul_eq' (fun h ↦ hP_ne0 (congrArg Subtype.val h)) hpP heq_act)
  let φ_M : Gal(M/F) →* (ZMod p)ˣ :=
    { toFun := fun τ ↦ χ (Classical.choose (hsurj τ))
      map_one' := by
        have h1 : resM (Classical.choose (hsurj 1)) = resM 1 := by
          rw [Classical.choose_spec (hsurj 1), map_one]
        exact (hχ_well _ 1 h1).trans (map_one χ)
      map_mul' := fun τ₁ τ₂ ↦ by
        have h1 : resM (Classical.choose (hsurj (τ₁ * τ₂))) =
            resM (Classical.choose (hsurj τ₁) * Classical.choose (hsurj τ₂)) := by
          rw [Classical.choose_spec (hsurj (τ₁ * τ₂)), map_mul,
            Classical.choose_spec (hsurj τ₁), Classical.choose_spec (hsurj τ₂)]
        exact (hχ_well _ _ h1).trans (map_mul χ _ _) }
  refine finrank_le_half_pred_of_sq_hom hp hp5 M K hKM φ_M fun τ hτ ↦ ?_
  have hpm : (φ_M τ : (ZMod p)ˣ) = 1 ∨ (φ_M τ : (ZMod p)ˣ) = -1 :=
    (sq_eq_one_iff.mp (congrArg Units.val hτ)).imp Units.ext Units.ext
  let σ : Field.absoluteGaloisGroup F := Classical.choose (hsurj τ)
  let σA : Gal(AlgebraicClosure F/F) := σ
  have hσ_res : resM σ = τ := Classical.choose_spec (hsurj τ)
  have hσx : σA x = x := by
    have h0 := congrArg Subtype.val (hχ σ P hPC)
    rw [WeierstrassCurve.coe_modPGaloisRep_apply, AddSubgroup.coe_nsmul] at h0
    rcases hpm with h1 | hm1
    · rw [show χ σ = 1 from h1, Units.val_one, ZMod.val_one, one_nsmul, hP_eq,
        WeierstrassCurve.Affine.Point.map_some] at h0
      exact (WeierstrassCurve.Affine.Point.some.inj h0).1
    · rw [show χ σ = -1 from hm1] at h0
      have hneg_sm : ((-1 : (ZMod p)ˣ).1.val) • P.1 = -P.1 := by
        have hadd : (p - 1) • P.1 + P.1 = 0 := by
          rw [← succ_nsmul, Nat.sub_add_cancel hp.pos]; exact congrArg Subtype.val hpP
        have hval : ((-1 : (ZMod p)ˣ).1).val = p - 1 := by
          change (-1 : ZMod p).val = p - 1
          cases p with
          | zero => exact absurd rfl hp.ne_zero
          | succ m => simp [ZMod.val_neg_one m]
        rw [hval]; exact eq_neg_of_add_eq_zero_left hadd
      rw [hneg_sm, hP_eq, WeierstrassCurve.Affine.Point.map_some,
        WeierstrassCurve.Affine.Point.neg_some] at h0
      exact (WeierstrassCurve.Affine.Point.some.inj h0).1
  rw [IntermediateField.mem_fixingSubgroup_iff]; intro z hz
  have hτx : τ ⟨x, hKM (IntermediateField.mem_adjoin_simple_self F x)⟩ =
      ⟨x, hKM (IntermediateField.mem_adjoin_simple_self F x)⟩ :=
    Subtype.ext (by rw [← hσ_res]; exact (AlgEquiv.restrictNormal_commutes σA M _).trans hσx)
  have hfix_sub : K ≤ (IntermediateField.fixedField (Subgroup.zpowers τ)).map M.val := by
    rw [IntermediateField.adjoin_le_iff]; intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    refine ⟨⟨x, hKM (IntermediateField.mem_adjoin_simple_self F x)⟩, ?_, rfl⟩
    change ⟨x, hKM (IntermediateField.mem_adjoin_simple_self F x)⟩ ∈
      IntermediateField.fixedField (Subgroup.zpowers τ)
    rw [IntermediateField.mem_fixedField_iff]; intro g hg
    rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, rfl⟩
    clear hg
    have hτinv : τ⁻¹ ⟨x, hKM (IntermediateField.mem_adjoin_simple_self F x)⟩ =
        ⟨x, hKM (IntermediateField.mem_adjoin_simple_self F x)⟩ :=
      (τ.symm_apply_apply _).symm.trans (congrArg τ.symm hτx) |>.symm
    induction k using Int.induction_on with
    | zero => simp
    | succ _ ih => rw [zpow_add_one, AlgEquiv.mul_apply, hτx, ih]
    | pred _ ih => rw [zpow_sub_one, AlgEquiv.mul_apply, hτinv, ih]
  rcases hfix_sub hz with ⟨w, hw, hwz⟩
  have hw_eq : w = z := Subtype.ext hwz; subst hw_eq
  exact (IntermediateField.mem_fixedField_iff _ _).mp hw τ (Subgroup.mem_zpowers τ)

/-- **Impossibility of a Galois-invariant order-`p` subgroup in the good supersingular case**:
over a nonarchimedean local field `F` of characteristic zero whose residue field has prime
characteristic `p ≥ 5` and in which `p` is a uniformizer (`Irreducible (p : 𝒪[F])`), an elliptic
curve `W / F` with good supersingular reduction has no `Gal(AlgebraicClosure F / F)`-invariant
subgroup of `W.torsionPoints F p` of cardinality `p`. -/
theorem not_exists_invariant_order_p_of_good_supersingular
    {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [DecidableEq (AlgebraicClosure F)]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    [CharP (IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer) p]
    (hp_irr : Irreducible (p : ↥(ValuativeRel.valuation F).integer))
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hss : W.HasGoodSupersingularReduction (ValuativeRel.valuation F).integer p) :
    ¬ ∃ C : AddSubgroup (W.torsionPoints F p), Nat.card C = p ∧
        ∀ (σ : Field.absoluteGaloisGroup F), ∀ P ∈ C,
          Multiplicative.toAdd (W.modPGaloisRep F p σ) P ∈ C := by
  rintro ⟨C, hC_card, hC_inv⟩
  have _ : Finite C := Nat.finite_of_card_ne_zero (by rw [hC_card]; exact hp.ne_zero)
  have _ : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (by rw [hC_card]; exact hp.one_lt)
  obtain ⟨⟨P, hPC⟩, hP_ne⟩ := exists_ne (0 : C)
  have hP_ne0 : P.1 ≠ 0 := fun h0 ↦ hP_ne (Subtype.ext (Subtype.ext h0))
  obtain ⟨x, y, hns, hP_eq⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hP_ne0
  have hpP : (p : ℤ) • (WeierstrassCurve.Affine.Point.some x y hns :
      (W.baseChange (AlgebraicClosure F)).toAffine.Point) = 0 := by
    rw [← hP_eq]; exact AddSubgroup.torsionBy.nsmul_iff.mp P.2
  have hge := supersingular_divPoly_finrank_ge hp hp5 hp_irr W hss hns hpP
  have hle := finrank_xCoord_le_of_invariant_order_p hp hp5 W C hC_card hC_inv hPC hns hP_eq
  have hsq : p + 3 ≤ p ^ 2 := by nlinarith
  omega

private lemma rat_adicCompletion_prime_props
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    {q : ℕ} (hq : q.Prime) (hvq : (q : 𝓞 ℚ) ∈ v.asIdeal) :
    Irreducible (q : ↥(ValuativeRel.valuation (v.adicCompletion ℚ)).integer) ∧
      CharP (IsLocalRing.ResidueField ↥(ValuativeRel.valuation (v.adicCompletion ℚ)).integer) q ∧
      v.asIdeal = Ideal.span {(q : 𝓞 ℚ)} := by
  let K_v := v.adicCompletion ℚ; let O_v := ↥(ValuativeRel.valuation K_v).integer
  have heq_val := ValuativeRel.isEquiv (Valued.v (R := K_v)) (ValuativeRel.valuation K_v)
  have hv_span : v.asIdeal = Ideal.span {(q : 𝓞 ℚ)} := by
    let eZ : ℤ ≃+* 𝓞 ℚ := Rat.ringOfIntegersEquiv.symm
    have hmaxZ : (Ideal.span {(q : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
    have hcomap_le : Ideal.span {(q : ℤ)} ≤ v.asIdeal.comap eZ.toRingHom := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]; simpa [eZ] using hvq
    have hcomap_eq : v.asIdeal.comap eZ.toRingHom = Ideal.span {(q : ℤ)} :=
      (hmaxZ.eq_of_le (Ideal.IsPrime.ne_top (Ideal.comap_isPrime eZ.toRingHom v.asIdeal))
        hcomap_le).symm
    ext x
    have hx : x ∈ v.asIdeal ↔ eZ.symm x ∈ v.asIdeal.comap eZ.toRingHom := by
      change x ∈ v.asIdeal ↔ eZ (eZ.symm x) ∈ v.asIdeal
      rw [RingEquiv.apply_symm_apply]
    rw [hx, hcomap_eq, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨eZ a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨eZ.symm a, ?_⟩⟩
    · have h1 := congrArg eZ ha; rw [RingEquiv.apply_symm_apply, map_mul] at h1
      simpa [eZ] using h1
    · have h1 := congrArg eZ.symm ha; rw [map_mul] at h1; simpa [eZ] using h1
  have hq_val_v : v.intValuation (q : 𝓞 ℚ) = WithZero.exp (-1 : ℤ) := by
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg _ (Nat.cast_ne_zero.mpr hq.ne_zero)]
    congr 1
    have hcnt : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(q : 𝓞 ℚ)})).factors =
        1 := by
      rw [← hv_span, Associates.count_self (Associates.irreducible_mk.mpr
        (IsDedekindDomain.HeightOneSpectrum.prime v).irreducible)]
    simp [hcnt]
  have hq_valued : Valued.v (q : K_v) = WithZero.exp (-1 : ℤ) := by
    convert (v.valuedAdicCompletion_eq_valuation (q : 𝓞 ℚ)).trans
      ((v.valuation_of_algebraMap (q : 𝓞 ℚ)).trans hq_val_v)
    push_cast; rfl
  have hq_not_unit : ¬ IsUnit (q : O_v) := by
    rw [Valuation.Integer.not_isUnit_iff_valuation_lt_one, ← map_one (ValuativeRel.valuation K_v),
      ← heq_val.lt_iff_lt, map_one, show (((q : ℕ) : O_v) : K_v) = (q : K_v) from
        Subring.coe_natCast _ q, hq_valued]
    exact WithZero.exp_lt_exp.mpr (by decide)
  have hq_irr : Irreducible (q : O_v) := by
    refine ⟨hq_not_unit, fun a b hab ↦ ?_⟩
    by_contra hboth; push Not at hboth
    have ha_lt : Valued.v (a : K_v) < 1 := by
      rw [← map_one (Valued.v (R := K_v)), heq_val.lt_iff_lt, map_one]
      exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp hboth.1
    have hb_lt : Valued.v (b : K_v) < 1 := by
      rw [← map_one (Valued.v (R := K_v)), heq_val.lt_iff_lt, map_one]
      exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp hboth.2
    have hle_m1 : ∀ z : K_v, Valued.v z < 1 → Valued.v z ≤ WithZero.exp (-1 : ℤ) := fun z hz ↦ by
      by_cases hz0 : Valued.v z = 0
      · rw [hz0]; exact zero_le
      · have hlog : (Valued.v z).log < 0 := by
          rw [← WithZero.exp_lt_exp, WithZero.exp_log hz0]; simpa using hz
        rw [← WithZero.exp_log hz0]; exact WithZero.exp_le_exp.mpr (by omega)
    have hmul : Valued.v ((a : K_v) * (b : K_v)) ≤ WithZero.exp (-2 : ℤ) := by
      rw [map_mul]
      exact (mul_le_mul' (hle_m1 a ha_lt) (hle_m1 b hb_lt)).trans_eq
        (by rw [← WithZero.exp_add]; rfl)
    have habK : ((q : ℕ) : K_v) = (a : K_v) * (b : K_v) := by
      exact_mod_cast congrArg Subtype.val hab
    rw [← habK, hq_valued] at hmul
    have := WithZero.exp_le_exp.mp hmul; omega
  have hchar : CharP (IsLocalRing.ResidueField O_v) q := by
    have hq0 : ((q : ℕ) : IsLocalRing.ResidueField O_v) = 0 := by
      rw [← map_natCast (IsLocalRing.residue O_v), IsLocalRing.residue_eq_zero_iff]
      exact (IsLocalRing.mem_maximalIdeal _).mpr hq_not_unit
    rw [← CharP.ringChar_of_prime_eq_zero hq hq0]; exact ringChar.charP _
  exact ⟨hq_irr, hchar, hv_span⟩

/-- **Local inertia character at `p` in the semistable case**: if `E / ℚ` has Ogg conductor
exponent `≤ 1` at the prime `v` of `𝓞 ℚ` above a prime `p ≥ 5` and `C ≤ E.torsionPoints ℚ p` is a
Galois-invariant order-`p` subgroup with character `φ : G_ℚ →* (ZMod p)ˣ`, then on
`TauCeti.inertiaSubgroup (v.adicCompletion ℚ)`, either `φ = 1` or `φ = χ_p mod p`. -/
theorem inertia_character_at_p_of_semistable
    [DecidableEq (AlgebraicClosure ℚ)]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hvp : (p : 𝓞 ℚ) ∈ v.asIdeal)
    (hogg : E.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1)
    (C : AddSubgroup (E.torsionPoints ℚ p)) (hC_card : Nat.card C = p)
    (φ : Field.absoluteGaloisGroup ℚ →* (ZMod p)ˣ)
    (hφ : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : E.torsionPoints ℚ p), P ∈ C →
      Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) P = (φ σ).1.val • P) :
    (∀ σ : TauCeti.inertiaSubgroup (v.adicCompletion ℚ),
      φ (WeierstrassCurve.restrictInertiaHom ℚ v σ) = 1) ∨
    (∀ σ : TauCeti.inertiaSubgroup (v.adicCompletion ℚ),
      ((φ (WeierstrassCurve.restrictInertiaHom ℚ v σ) : (ZMod p)ˣ) : ZMod p) =
        PadicInt.toZMod (((cyclotomicCharacter (AlgebraicClosure ℚ) p)
          (WeierstrassCurve.restrictInertiaHom ℚ v σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨hp_irr, hchar_p, _⟩ := rat_adicCompletion_prime_props v hp hvp
  suffices hgen : ∀ {K : Type} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
      (E' : WeierstrassCurve K) [E'.IsElliptic]
      (v' : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
      (_ : Irreducible (p : ↥(ValuativeRel.valuation (v'.adicCompletion K)).integer))
      [CharP (IsLocalRing.ResidueField ↥(ValuativeRel.valuation (v'.adicCompletion K)).integer) p]
      (_ : E'.algorithmicOggExponent (Localization.AtPrime v'.asIdeal) ≤ 1)
      (C' : AddSubgroup (E'.torsionPoints K p)) (_ : Nat.card C' = p)
      (φ' : Field.absoluteGaloisGroup K →* (ZMod p)ˣ)
      (_ : ∀ (τ : Field.absoluteGaloisGroup K) (P : E'.torsionPoints K p), P ∈ C' →
        Multiplicative.toAdd (E'.modPGaloisRep K p τ) P = (φ' τ).1.val • P),
      (∀ σ : TauCeti.inertiaSubgroup (v'.adicCompletion K),
        φ' (WeierstrassCurve.restrictInertiaHom K v' σ) = 1) ∨
      (∀ σ : TauCeti.inertiaSubgroup (v'.adicCompletion K),
        ((φ' (WeierstrassCurve.restrictInertiaHom K v' σ) : (ZMod p)ˣ) : ZMod p) =
          PadicInt.toZMod (((cyclotomicCharacter (AlgebraicClosure K) p)
            (WeierstrassCurve.restrictInertiaHom K v' σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])) from
    hgen E v hp_irr hogg C hC_card φ hφ
  intro K _ _ _ E' _ v' hp_irr' _ hogg' C' hC'_card φ' hφ'
  obtain ⟨D, hD⟩ := exists_variableChange_good_or_multiplicative_adicCompletion E' v' hogg'
  obtain ⟨Ψ, hΨ_gal, hΨ⟩ := exists_localTorsionEquiv_galois E' v' D hp
  let K_v := v'.adicCompletion K; let W := (D • E').baseChange K_v
  have _ : W.IsElliptic := inferInstance
  let C_W : AddSubgroup (W.torsionPoints K_v p) := C'.map Ψ.toAddMonoidHom
  have hCW_card : Nat.card C_W = p := ((Nat.card_congr (AddSubgroup.equivMapOfInjective C'
    Ψ.toAddMonoidHom Ψ.injective).toEquiv).symm).trans hC'_card
  have hCW_act : ∀ (ρ : TauCeti.inertiaSubgroup K_v) (Q : W.torsionPoints K_v p), Q ∈ C_W →
      Multiplicative.toAdd (W.modPGaloisRep K_v p ρ.1) Q =
        (φ' (WeierstrassCurve.restrictInertiaHom K v' ρ)).1.val • Q := by
    rintro ρ _ ⟨P, hP, rfl⟩
    change Multiplicative.toAdd (W.modPGaloisRep K_v p ρ.1) (Ψ P) =
      (φ' (WeierstrassCurve.restrictInertiaHom K v' ρ)).1.val • Ψ P
    rw [← hΨ ρ P, hφ' _ P hP, map_nsmul]
  rcases hD with hgood | hmult
  · open WeierstrassCurve in
    have hsplit :=
      (hasGoodReduction_iff_hasGoodOrdinaryReduction_or_hasGoodSupersingularReduction
        (W := W) (p := p)).mp hgood
    rcases hsplit with hord | hss
    · rcases inertia_character_of_hasGoodOrdinaryReduction W hord C_W hCW_card
          (fun ρ ↦ φ' (WeierstrassCurve.restrictInertiaHom K v' ρ)) hCW_act with h1 | hχ
      · exact Or.inl h1
      · exact Or.inr fun σ ↦ by rw [hχ σ, toZMod_cyclotomicCharacter_restrictInertiaHom v' σ]
    · exfalso
      exact not_exists_invariant_order_p_of_good_supersingular hp hp5 hp_irr' W hss
        ⟨C_W, hCW_card, by
          rintro σ _ ⟨P, hP, rfl⟩
          change Multiplicative.toAdd (W.modPGaloisRep K_v p σ) (Ψ P) ∈ C_W
          let ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure K_v := IsAlgClosed.lift
          let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure K_v) := ι.toAlgebra
          have _ : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure K_v) :=
            IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
          rw [← hΨ_gal σ P, hφ' _ P hP, map_nsmul]; exact C_W.nsmul_mem ⟨P, hP, rfl⟩ _⟩
  · rcases inertia_character_of_hasMultiplicativeReduction W hmult C_W hCW_card
        (fun ρ ↦ φ' (WeierstrassCurve.restrictInertiaHom K v' ρ)) hCW_act with h1 | hχ
    · exact Or.inl h1
    · exact Or.inr fun σ ↦ by rw [hχ σ, toZMod_cyclotomicCharacter_restrictInertiaHom v' σ]

end SupersingularAndInertiaAtP

/-! ### Section 2: Global Character Classification via Minkowski's Theorem -/

section GlobalCharacterMinkowski

private noncomputable def inertiaLift {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K) :=
  IsAlgClosed.lift (R := K) (S := AlgebraicClosure K)
    (M := AlgebraicClosure (v.adicCompletion K))

private lemma eq_bot_of_forall_restrictInertiaHom_mem_fixingSubgroup
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [Normal ℚ L]
    (hunram : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
      (σ : TauCeti.inertiaSubgroup (v.adicCompletion ℚ)),
      WeierstrassCurve.restrictInertiaHom ℚ v σ ∈ L.fixingSubgroup) :
    L = ⊥ := by
  classical
  have _ : NumberField L := NumberField.of_module_finite ℚ L; have _ : IsGalois ℚ L := ⟨⟩
  rw [← IntermediateField.finrank_eq_one_iff, ← NumberField.rootDiscr_eq_one_iff_finrank_eq_one]
  have hmul := NumberField.rootDiscr_eq_mul_relRootDiscr ℚ L
  have hrdQ : NumberField.rootDiscr ℚ = 1 :=
    NumberField.rootDiscr_eq_one_iff_finrank_eq_one.mpr (Module.finrank_self ℚ)
  rw [hmul, hrdQ, one_mul, NumberField.relRootDiscr_eq_one_iff_forall_isUnramifiedAt]
  intro w
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
  have _ : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let eZ : ℤ ≃+* 𝓞 ℚ := Rat.ringOfIntegersEquiv.symm
  let pZ : Ideal ℤ := v.asIdeal.comap eZ.toRingHom
  have hpZ_prime : pZ.IsPrime := Ideal.comap_isPrime eZ.toRingHom v.asIdeal
  have hpZ_ne0 : pZ ≠ ⊥ := fun h0 ↦ v.ne_bot (by
    ext x; simp only [Ideal.mem_bot]
    have hx : x ∈ v.asIdeal ↔ eZ.symm x ∈ pZ := by
      change x ∈ v.asIdeal ↔ eZ (eZ.symm x) ∈ v.asIdeal
      rw [RingEquiv.apply_symm_apply]
    rw [hx, h0, Ideal.mem_bot]
    exact ⟨fun h ↦ eZ.symm.injective (by simpa using h), fun h ↦ by simp [h]⟩)
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal pZ
  have hg_span : Ideal.span {g} = pZ := hg.symm
  have hg_prime : Prime g :=
    (Ideal.span_singleton_prime (fun h0 ↦ hpZ_ne0 (by rw [← hg_span, h0]; simp))).mp
      (hg_span.symm ▸ hpZ_prime)
  let q : ℕ := g.natAbs
  have hq_prime : q.Prime := Int.prime_iff_natAbs_prime.mp hg_prime
  have hvq : (q : 𝓞 ℚ) ∈ v.asIdeal := by
    have hqZ : (q : ℤ) ∈ pZ := by
      rw [← hg_span, Ideal.mem_span_singleton]; exact (Int.associated_natAbs g).dvd
    simpa [pZ, eZ] using hqZ
  obtain ⟨hq_irr, _, hv_span⟩ := rat_adicCompletion_prime_props v hq_prime hvq
  let K_v := v.adicCompletion ℚ
  let ι := inertiaLift v
  let ιℚ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K_v :=
    { toFun := fun z ↦ ι z
      map_one' := map_one ι
      map_mul' := fun x y ↦ map_mul ι x y
      map_zero' := map_zero ι
      map_add' := fun x y ↦ map_add ι x y
      commutes' := fun r ↦ by
        have hL : (algebraMap ℚ (AlgebraicClosure ℚ) r) = (r : AlgebraicClosure ℚ) := by simp
        have hR : (algebraMap ℚ (AlgebraicClosure K_v) r) = (r : AlgebraicClosure K_v) := by simp
        rw [hL, hR, map_ratCast] }
  let L_v : IntermediateField K_v (AlgebraicClosure K_v) :=
    IntermediateField.adjoin K_v (ιℚ '' (L : Set (AlgebraicClosure ℚ)))
  have _ : FiniteDimensional K_v L_v := by
    obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ L
    let Kα : IntermediateField K_v (AlgebraicClosure K_v) :=
      IntermediateField.adjoin K_v ({ιℚ α.1} : Set (AlgebraicClosure K_v))
    have hle : L_v ≤ Kα := by
      rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨y, hy, rfl⟩
      have hmap : IntermediateField.adjoin ℚ ({α} : Set L) ≤
          (Kα.restrictScalars ℚ).comap (ιℚ.comp L.val) := by
        rw [IntermediateField.adjoin_le_iff]; intro u hu
        rw [Set.mem_singleton_iff.mp hu]
        exact IntermediateField.mem_adjoin_simple_self K_v (ιℚ α.1)
      exact hmap (by rw [hα]; trivial : (⟨y, hy⟩ : L) ∈ IntermediateField.adjoin ℚ ({α} : Set L))
    have _ : FiniteDimensional K_v Kα :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (ιℚ α.1))
    exact Submodule.finiteDimensional_of_le (show L_v.toSubmodule ≤ Kα.toSubmodule from hle)
  let _ : ValuativeRel L_v := TauCeti.finiteIntermediateFieldValuativeRel K_v _ L_v
  let _ : TopologicalSpace L_v := TauCeti.finiteIntermediateFieldTopology K_v _ L_v
  have _ : IsNonarchimedeanLocalField L_v :=
    TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K_v _ L_v
  have _ : ValuativeExtension K_v L_v :=
    TauCeti.finiteIntermediateField_valuativeExtension K_v _ L_v
  have hLv_unram : TauCeti.IsUnramified K_v L_v :=
    (TauCeti.inertiaSubgroup_le_fixingSubgroup_iff L_v).mp fun σ hσ ↦ by
      let σA : Gal(AlgebraicClosure K_v/K_v) := σ
      change σA ∈ L_v.fixingSubgroup
      rw [IntermediateField.mem_fixingSubgroup_iff]; intro z hz
      have hle : L_v ≤ IntermediateField.fixedField (Subgroup.zpowers σA) := by
        rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨y, hy, rfl⟩
        change ιℚ y ∈ IntermediateField.fixedField (Subgroup.zpowers σA)
        rw [IntermediateField.mem_fixedField_iff]; intro g hg
        rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, rfl⟩
        clear hg
        have hσy : σA (ιℚ y) = ιℚ y := by
          let σg : Gal(AlgebraicClosure ℚ/ℚ) := WeierstrassCurve.restrictInertiaHom ℚ v ⟨σ, hσ⟩
          have h1 : ι (σg y) = σA (ι y) :=
            WeierstrassCurve.restrictInertiaHom_commutes ℚ v ⟨σ, hσ⟩ y
          have h2 : σg y = y :=
            (IntermediateField.mem_fixingSubgroup_iff L _).mp (hunram v ⟨σ, hσ⟩) y hy
          rw [h2] at h1
          dsimp only [ιℚ]
          exact h1.symm
        have hσinv : σA⁻¹ (ιℚ y) = ιℚ y :=
          (σA.symm_apply_apply (ιℚ y)).symm.trans (congrArg σA.symm hσy) |>.symm
        induction k using Int.induction_on with
        | zero => simp
        | succ _ ih => rw [zpow_add_one, AlgEquiv.mul_apply, hσy, ih]
        | pred _ ih => rw [zpow_sub_one, AlgEquiv.mul_apply, hσinv, ih]
      exact (IntermediateField.mem_fixedField_iff _ _).mp (hle hz) σA (Subgroup.mem_zpowers _)
  let O_Lv := ↥(ValuativeRel.valuation L_v).integer
  have hq_irr_Lv : Irreducible (q : O_Lv) := by
    simpa using TauCeti.IsUnramified.irreducible_algebraMap (L := L_v) hq_irr
  let fL : L →ₐ[ℚ] L_v :=
    { toFun := fun y ↦ ⟨ιℚ y.1, IntermediateField.subset_adjoin K_v _ ⟨y.1, y.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun r ↦ Subtype.ext (ιℚ.commutes r) }
  have hfL_val : ∀ a : 𝓞 L, (ValuativeRel.valuation L_v) (fL a.1) ≤ 1 := fun a ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨P, hP_mon, hP_eval⟩ := a.2
    have hP0 : Polynomial.eval₂ (Int.castRingHom L_v) (fL a.1) P = 0 := by
      have hcomp : Int.castRingHom L_v = fL.toRingHom.comp (algebraMap ℤ L) := RingHom.ext_int _ _
      have h1 := Polynomial.hom_eval₂ P (algebraMap ℤ L) fL.toRingHom (a : L)
      rw [← hcomp] at h1
      change Polynomial.eval₂ (Int.castRingHom L_v) (fL.toRingHom (a : L)) P = 0
      rw [← h1, show Polynomial.eval₂ (algebraMap ℤ L) (a : L) P = 0 from hP_eval, map_zero]
    have hint_le : ∀ m : ℤ, (ValuativeRel.valuation L_v) (m : L_v) ≤ 1 := fun m ↦ by
      have hnat : ∀ k : ℕ, (ValuativeRel.valuation L_v) (k : L_v) ≤ 1 := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_succ]
          exact (Valuation.map_add _ _ _).trans (max_le ih (by rw [map_one]))
      rcases Int.natAbs_eq m with hm | hm
      · rw [hm, Int.cast_natCast]; exact hnat m.natAbs
      · rw [hm, Int.cast_neg, Valuation.map_neg, Int.cast_natCast]; exact hnat m.natAbs
    set n := P.natDegree
    have hsum0 : (fL a.1) ^ n + ∑ i ∈ Finset.range n, (P.coeff i : L_v) * (fL a.1) ^ i = 0 := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP_mon.coeff_natDegree,
        map_one, one_mul, add_comm] at hP0
      simpa using hP0
    have hlt_sum : (ValuativeRel.valuation L_v)
        (∑ i ∈ Finset.range n, (P.coeff i : L_v) * (fL a.1) ^ i) <
        (ValuativeRel.valuation L_v) ((fL a.1) ^ n) := by
      have hsum_lt : ∀ (s : Finset ℕ), (∀ i ∈ s, i < n) →
          (ValuativeRel.valuation L_v) (∑ i ∈ s, (P.coeff i : L_v) * (fL a.1) ^ i) <
            (ValuativeRel.valuation L_v) ((fL a.1) ^ n) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty =>
          intro _; rw [Finset.sum_empty, map_zero, map_pow]
          exact pow_pos (lt_trans zero_lt_one hgt) n
        | insert k s hk ih =>
          intro hs; rw [Finset.sum_insert hk]
          refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ (ih fun i hi ↦
            hs i (Finset.mem_insert_of_mem hi)))
          rw [map_mul, map_pow, map_pow]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint_le (P.coeff k)))
            (pow_lt_pow_right₀ hgt (hs k (Finset.mem_insert_self k s)))
      exact hsum_lt _ fun i hi ↦ Finset.mem_range.mp hi
    have hlt : (ValuativeRel.valuation L_v) ((fL a.1) ^ n) <
        (ValuativeRel.valuation L_v) ((fL a.1) ^ n) := by
      have heq : (fL a.1) ^ n = -(∑ i ∈ Finset.range n, (P.coeff i : L_v) * (fL a.1) ^ i) :=
        eq_neg_of_add_eq_zero_left hsum0
      conv_lhs => rw [heq, Valuation.map_neg]
      exact hlt_sum
    exact lt_irrefl _ hlt
  let fOL : 𝓞 L →+* O_Lv :=
    { toFun := fun a ↦ ⟨fL a.1, (Valuation.mem_integer_iff _ _).mpr (hfL_val a)⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  let w₀ : Ideal (𝓞 L) := (IsLocalRing.maximalIdeal O_Lv).comap fOL
  have hw₀_prime : w₀.IsPrime := Ideal.comap_isPrime fOL _
  have hw₀_lies : w₀.LiesOver v.asIdeal := ⟨by
    have hq_mem_m : (q : O_Lv) ∈ IsLocalRing.maximalIdeal O_Lv :=
      (IsLocalRing.mem_maximalIdeal _).mpr hq_irr_Lv.not_isUnit
    have hle : v.asIdeal ≤ w₀.under (𝓞 ℚ) := by
      rw [hv_span, Ideal.span_singleton_le_iff_mem, Ideal.mem_under]
      change fOL (algebraMap (𝓞 ℚ) (𝓞 L) (q : 𝓞 ℚ)) ∈ IsLocalRing.maximalIdeal O_Lv
      simpa using hq_mem_m
    exact v.isMaximal.eq_of_le (Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _)) hle⟩
  have hw₀_ram1 : w₀.ramificationIdx (𝓞 ℚ) = 1 := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w₀ v.ne_bot]
    have hpos : 0 < v.asIdeal.ramificationIdx' w₀ := by
      have hmap_ne : Ideal.map (algebraMap (𝓞 ℚ) (𝓞 L)) v.asIdeal ≠ ⊥ := by
        rw [hv_span, Ideal.map_span, Set.image_singleton, Ne, Ideal.span_singleton_eq_bot]
        exact fun h0 ↦ hq_prime.ne_zero (by simpa using congrArg (algebraMap (𝓞 L) L) h0)
      exact Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero hmap_ne hw₀_prime
        (Ideal.map_le_iff_le_comap.mpr (le_of_eq hw₀_lies.over)))
    by_contra hne1
    have hge2 : 2 ≤ v.asIdeal.ramificationIdx' w₀ := by omega
    have hq_in_w2 : (q : 𝓞 L) ∈ w₀ ^ 2 :=
      ((Ideal.le_pow_ramificationIdx' (p := v.asIdeal) (P := w₀)).trans
        (Ideal.pow_le_pow_right hge2)) (by
          rw [hv_span, Ideal.map_span, Set.image_singleton]; exact Ideal.subset_span rfl)
    have hq_in_m2 : (q : O_Lv) ∈ (IsLocalRing.maximalIdeal O_Lv) ^ 2 := by
      have hmap_le : Ideal.map fOL (w₀ ^ 2) ≤ (IsLocalRing.maximalIdeal O_Lv) ^ 2 := by
        rw [Ideal.map_pow, sq, sq]; exact Ideal.mul_mono Ideal.map_comap_le Ideal.map_comap_le
      exact hmap_le (by simpa using Ideal.mem_map_of_mem fOL hq_in_w2)
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hq_irr_Lv,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hq_in_m2
    obtain ⟨c, hc⟩ := hq_in_m2
    have h1 : (q : O_Lv) * 1 = (q : O_Lv) * ((q : O_Lv) * c) := by
      rw [mul_one, ← mul_assoc, ← sq]; exact hc
    exact hq_irr_Lv.not_isUnit (isUnit_iff_exists_inv.mpr
      ⟨c, (mul_left_cancel₀ hq_irr_Lv.ne_zero h1).symm⟩)
  have hw_unram_in : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
    intro P _ hP
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w₀ P (L ≃ₐ[ℚ] L)
    rw [← hg, Ideal.ramificationIdx_smul (𝓞 ℚ) w₀ g, hw₀_ram1]
  exact hw_unram_in w.asIdeal w.isPrime inferInstance

private lemma triv_character_of_unramified {G : Type*} [Group G]
    (ψ : Field.absoluteGaloisGroup ℚ →* G)
    (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ M] [Normal ℚ M]
    (hfact : ∀ σ : Field.absoluteGaloisGroup ℚ,
      (AlgEquiv.restrictNormalHom M : Field.absoluteGaloisGroup ℚ →* Gal(M/ℚ)) σ = 1 → ψ σ = 1)
    (hunr : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
      (σ : TauCeti.inertiaSubgroup (v.adicCompletion ℚ)),
      ψ (WeierstrassCurve.restrictInertiaHom ℚ v σ) = 1)
    (σ : Field.absoluteGaloisGroup ℚ) : ψ σ = 1 := by
  classical
  have _ : IsGalois ℚ M := ⟨⟩
  let resM : Field.absoluteGaloisGroup ℚ →* Gal(M/ℚ) := AlgEquiv.restrictNormalHom M
  have hsurj : Function.Surjective resM :=
    AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ)
  have hwell : ∀ σ₁ σ₂ : Field.absoluteGaloisGroup ℚ, resM σ₁ = resM σ₂ → ψ σ₁ = ψ σ₂ :=
    fun σ₁ σ₂ h ↦ by
      have h1 : resM (σ₁ * σ₂⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
      have h2 := hfact (σ₁ * σ₂⁻¹) h1
      rwa [map_mul, map_inv, mul_inv_eq_one] at h2
  let ψ_M : Gal(M/ℚ) →* G :=
    { toFun := fun τ ↦ ψ (Classical.choose (hsurj τ))
      map_one' := by
        have h1 : resM (Classical.choose (hsurj 1)) = resM 1 := by
          rw [Classical.choose_spec (hsurj 1), map_one]
        exact (hwell _ 1 h1).trans (map_one ψ)
      map_mul' := fun τ₁ τ₂ ↦ by
        have h1 : resM (Classical.choose (hsurj (τ₁ * τ₂))) =
            resM (Classical.choose (hsurj τ₁) * Classical.choose (hsurj τ₂)) := by
          rw [Classical.choose_spec (hsurj (τ₁ * τ₂)), map_mul,
            Classical.choose_spec (hsurj τ₁), Classical.choose_spec (hsurj τ₂)]
        exact (hwell _ _ h1).trans (map_mul ψ _ _) }
  let L_M : IntermediateField ℚ M := IntermediateField.fixedField ψ_M.ker
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) := L_M.map M.val
  have _ : FiniteDimensional ℚ L :=
    Module.Finite.equiv (IntermediateField.equivMap L_M M.val).toLinearEquiv
  have _ : Normal ℚ L := by
    have _ : IsGalois ℚ L_M := IsGalois.of_fixedField_normal_subgroup ψ_M.ker
    exact Normal.of_algEquiv (IntermediateField.equivMap L_M M.val)
  have hL_bot : L = ⊥ := eq_bot_of_forall_restrictInertiaHom_mem_fixingSubgroup L fun v τ ↦ by
    let ρ : Field.absoluteGaloisGroup ℚ := WeierstrassCurve.restrictInertiaHom ℚ v τ
    let ρA : Gal(AlgebraicClosure ℚ/ℚ) := ρ
    change ρA ∈ L.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]; rintro _ ⟨y, hy, rfl⟩
    have hker : resM ρ ∈ ψ_M.ker := by
      rw [MonoidHom.mem_ker]
      exact (hwell _ ρ (Classical.choose_spec (hsurj (resM ρ)))).trans (hunr v τ)
    exact (AlgEquiv.restrictNormal_commutes ρA M y).symm.trans
      (congrArg Subtype.val ((IntermediateField.mem_fixedField_iff _ _).mp hy _ hker))
  have hLM_bot : L_M = ⊥ := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ (bot_le : (⊥ : IntermediateField ℚ M) ≤ L_M) hx⟩
    rcases IntermediateField.mem_bot.mp (hL_bot ▸ ⟨x, hx, rfl⟩ :
      M.val x ∈ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))) with ⟨r, hr⟩
    exact IntermediateField.mem_bot.mpr ⟨r, M.val.injective (by simpa using hr)⟩
  have hker_top : ψ_M.ker = ⊤ := by
    rw [← IntermediateField.fixingSubgroup_fixedField ψ_M.ker,
      show IntermediateField.fixedField ψ_M.ker = ⊥ from hLM_bot,
      IntermediateField.fixingSubgroup_bot]
  have hmem : resM σ ∈ ψ_M.ker := hker_top ▸ trivial
  exact (hwell _ σ (Classical.choose_spec (hsurj (resM σ)))).symm.trans
    (MonoidHom.mem_ker.mp hmem)

/-- **Global character classification for semistable elliptic curves over `ℚ`**: if `E / ℚ` is
semistable at every finite place, `p ≥ 5` is prime, and `C ≤ E.torsionPoints ℚ p` is a
Galois-invariant order-`p` subgroup with character `φ : G_ℚ →* (ZMod p)ˣ`, then globally either
`φ = 1` or `φ = χ_p mod p`. -/
theorem global_character_eq_one_or_cyclotomic_of_semistable
    [DecidableEq (AlgebraicClosure ℚ)]
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hsemi : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      E.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1)
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (C : AddSubgroup (E.torsionPoints ℚ p)) (hC_card : Nat.card C = p)
    (φ : Field.absoluteGaloisGroup ℚ →* (ZMod p)ˣ)
    (hφ : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : E.torsionPoints ℚ p), P ∈ C →
      Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) P = (φ σ).1.val • P) :
    (∀ σ : Field.absoluteGaloisGroup ℚ, φ σ = 1) ∨
    (∀ σ : Field.absoluteGaloisGroup ℚ,
      ((φ σ : (ZMod p)ˣ) : ZMod p) =
        PadicInt.toZMod (((cyclotomicCharacter (AlgebraicClosure ℚ) p)
          σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])) := by
  classical
  have hp : p.Prime := Fact.out
  let χ : Field.absoluteGaloisGroup ℚ →* (ZMod p)ˣ :=
    (Units.map (PadicInt.toZMod (p := p)).toMonoidHom).comp
      ((cyclotomicCharacter (AlgebraicClosure ℚ) p).comp
        { toFun := fun σ ↦ σ.toRingEquiv, map_one' := rfl, map_mul' := fun _ _ ↦ rfl })
  let eZ : ℤ ≃+* 𝓞 ℚ := Rat.ringOfIntegersEquiv.symm
  have hp_prime_O : (Ideal.span {(p : 𝓞 ℚ)}).IsPrime := by
    have h1 : (Ideal.span {(p : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp)
    have h2 : Ideal.span {(p : 𝓞 ℚ)} = (Ideal.span {(p : ℤ)}).comap eZ.symm.toRingHom := by
      ext x; simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
      refine ⟨fun ⟨a, ha⟩ ↦ ⟨eZ.symm a, by rw [ha, map_mul]; simp [eZ]⟩,
        fun ⟨a, ha⟩ ↦ ⟨eZ a, ?_⟩⟩
      have h3 : eZ (eZ.symm x) = eZ ((p : ℤ) * a) := congrArg eZ ha
      rw [RingEquiv.apply_symm_apply, map_mul] at h3; simpa [eZ] using h3
    rw [h2]; exact Ideal.comap_isPrime eZ.symm.toRingHom _
  let v_p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
    ⟨Ideal.span {(p : 𝓞 ℚ)}, hp_prime_O, by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have hv_p_mem : (p : 𝓞 ℚ) ∈ v_p.asIdeal := Ideal.subset_span rfl
  let embSep : SeparableClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ :=
    (separableClosure ℚ (AlgebraicClosure ℚ)).val
  let M_div : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.map embSep (E.divisionField p)
  have _ : FiniteDimensional ℚ (E.divisionField p) :=
    WeierstrassCurve.finiteDimensional_divisionField E p
  have _ : FiniteDimensional ℚ M_div :=
    Module.Finite.equiv (IntermediateField.equivMap (E.divisionField p) embSep).toLinearEquiv
  have _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p (AlgebraicClosure ℚ))
    (Polynomial.degree_cyclotomic_pos p (AlgebraicClosure ℚ) hp.pos).ne'
  have hζ_prim : IsPrimitiveRoot ζ p := (Polynomial.isRoot_cyclotomic_iff).mp hζ
  let Kζ : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin ℚ ({ζ} : Set (AlgebraicClosure ℚ))
  have _ : FiniteDimensional ℚ Kζ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  let M₀ : IntermediateField ℚ (AlgebraicClosure ℚ) := M_div ⊔ Kζ
  have _ : FiniteDimensional ℚ M₀ := IntermediateField.finiteDimensional_sup M_div Kζ
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.normalClosure ℚ M₀ (AlgebraicClosure ℚ)
  have _ : FiniteDimensional ℚ M := normalClosure.is_finiteDimensional ℚ M₀ (AlgebraicClosure ℚ)
  have _ : Normal ℚ M := normalClosure.normal ℚ M₀ (AlgebraicClosure ℚ)
  have hφ_fact : ∀ σ : Field.absoluteGaloisGroup ℚ,
      (AlgEquiv.restrictNormalHom M : Field.absoluteGaloisGroup ℚ →* Gal(M/ℚ)) σ = 1 →
        φ σ = 1 := fun σ hM1 ↦ by
    let σA : Gal(AlgebraicClosure ℚ/ℚ) := σ
    have _ : Finite C := Nat.finite_of_card_ne_zero (by rw [hC_card]; exact hp.ne_zero)
    have _ : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (by rw [hC_card]; exact hp.one_lt)
    obtain ⟨⟨P, hPC⟩, hP_ne⟩ := exists_ne (0 : C)
    have hP_ne0 : P.1 ≠ 0 := fun h ↦ hP_ne (Subtype.ext (Subtype.ext h))
    obtain ⟨x, y, hns, hP_eq⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hP_ne0
    have hP_in_M : x ∈ M ∧ y ∈ M := by
      have h := torsion_coords_mem_divisionField E hns hP_eq
      have hle : M_div ≤ M := le_sup_left.trans (IntermediateField.le_normalClosure M₀)
      exact ⟨hle h.1, hle h.2⟩
    have hfix : Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) P = P := by
      apply Subtype.ext
      rw [WeierstrassCurve.coe_modPGaloisRep_apply, hP_eq, WeierstrassCurve.Affine.Point.map_some]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      refine ⟨?_, ?_⟩
      · have h1 := AlgEquiv.restrictNormal_commutes σA M ⟨x, hP_in_M.1⟩
        change σA x = x; rw [show σA.restrictNormal M = 1 from hM1] at h1; exact h1.symm
      · have h1 := AlgEquiv.restrictNormal_commutes σA M ⟨y, hP_in_M.2⟩
        change σA y = y; rw [show σA.restrictNormal M = 1 from hM1] at h1; exact h1.symm
    have hpP : p • P = 0 := Subtype.ext (by
      rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]
      exact AddSubgroup.torsionBy.nsmul_iff.mp P.2)
    exact Units.ext (zmod_eq_of_nsmul_eq' (fun h ↦ hP_ne0 (congrArg Subtype.val h)) hpP
      (by simpa [ZMod.val_one] using (hφ σ P hPC).symm.trans hfix))
  have hχ_fact : ∀ σ : Field.absoluteGaloisGroup ℚ,
      (AlgEquiv.restrictNormalHom M : Field.absoluteGaloisGroup ℚ →* Gal(M/ℚ)) σ = 1 →
        χ σ = 1 := fun σ hM1 ↦ by
    let σA : Gal(AlgebraicClosure ℚ/ℚ) := σ
    have hζM : ζ ∈ M := (le_sup_right.trans (IntermediateField.le_normalClosure M₀))
      (IntermediateField.mem_adjoin_simple_self ℚ ζ)
    have hfixζ : σA ζ = ζ := by
      have h1 := AlgEquiv.restrictNormal_commutes σA M ⟨ζ, hζM⟩
      rw [show σA.restrictNormal M = 1 from hM1] at h1; exact h1.symm
    let c : ℤ_[p] := ((cyclotomicCharacter (AlgebraicClosure ℚ) p) σ.toRingEquiv : ℤ_[p]ˣ)
    have hpow := cyclotomicCharacter.spec p (n := 1) σ.toRingEquiv ζ
      (by simpa [pow_one] using hζ_prim.pow_eq_one)
    have hval1 : (PadicInt.toZModPow 1 c).val = (PadicInt.toZMod c).val := by
      have hker : RingHom.ker (PadicInt.toZMod (p := p)) =
          RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
        rw [PadicInt.ker_toZMod, PadicInt.ker_toZModPow, pow_one]
        exact PadicInt.maximalIdeal_eq_span_p
      have hsub : c - (PadicInt.toZMod c).val ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
        rw [RingHom.mem_ker, map_sub, map_natCast, show PadicInt.toZMod c = c.zmodRepr from rfl,
          ZMod.natCast_zmod_val, sub_self]
      rw [hker, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at hsub
      rw [hsub, ZMod.val_natCast, pow_one]; exact Nat.mod_eq_of_lt (ZMod.val_lt _)
    apply Units.ext
    change PadicInt.toZMod c = (1 : ZMod p)
    exact ZMod.val_injective p (hζ_prim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (by rw [← hval1, ← hpow, show σ.toRingEquiv ζ = ζ from hfixζ, ZMod.val_one, pow_one]))
  rcases inertia_character_at_p_of_semistable E v_p hp5 hv_p_mem (hsemi v_p) C hC_card φ hφ with
      hIp1 | hIpχ
  · exact Or.inl (triv_character_of_unramified φ M hφ_fact fun v σ ↦ by
      by_cases hvp : (p : 𝓞 ℚ) ∈ v.asIdeal
      · have hv_eq : v = v_p := by ext1; exact (rat_adicCompletion_prime_props v hp hvp).2.2
        subst hv_eq; exact hIp1 σ
      · exact inertia_character_eq_one_of_semistable_ne E v hp hvp (hsemi v) C hC_card φ hφ σ)
  · right
    let ψ : Field.absoluteGaloisGroup ℚ →* (ZMod p)ˣ :=
      { toFun := fun σ ↦ φ σ * (χ σ)⁻¹
        map_one' := by simp
        map_mul' := fun a b ↦ by rw [map_mul, map_mul, mul_inv]; ac_rfl }
    have hψ_all := triv_character_of_unramified ψ M
      (fun σ hM1 ↦ by
        change φ σ * (χ σ)⁻¹ = 1; rw [hφ_fact σ hM1, hχ_fact σ hM1, inv_one, mul_one])
      fun v σ ↦ by
        change φ (WeierstrassCurve.restrictInertiaHom ℚ v σ) *
          (χ (WeierstrassCurve.restrictInertiaHom ℚ v σ))⁻¹ = 1
        by_cases hvp : (p : 𝓞 ℚ) ∈ v.asIdeal
        · have hv_eq : v = v_p := by ext1; exact (rat_adicCompletion_prime_props v hp hvp).2.2
          subst hv_eq
          have heq : φ (WeierstrassCurve.restrictInertiaHom ℚ v_p σ) =
              χ (WeierstrassCurve.restrictInertiaHom ℚ v_p σ) := Units.ext (hIpχ σ)
          rw [heq, mul_inv_cancel]
        · have h1 := inertia_character_eq_one_of_semistable_ne E v hp hvp (hsemi v) C hC_card φ hφ σ
          have h2 : χ (WeierstrassCurve.restrictInertiaHom ℚ v σ) = 1 :=
            Units.ext (toZMod_cyclotomicCharacter_inertia_eq_one_of_ne v hvp σ)
          rw [h1, h2, inv_one, mul_one]
    intro σ
    have h1 : φ σ * (χ σ)⁻¹ = 1 := hψ_all σ
    rw [mul_inv_eq_one.mp h1]; rfl

end GlobalCharacterMinkowski

end PaperLib.NumberTheory
