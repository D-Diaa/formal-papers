/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta.SiegelUnitNorm
public import PaperLib.NumberTheory.EulerSystems.Kato.SiegelUnitDistribution

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Surjective
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure

/-!
# Modular Siegel-Unit Norm Laws, Vélu Hecke Product, and Raabe Cusp Compatibility

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module proves Kato's
universal algebraic Siegel-unit norm relations (*Astérisque* **295**, 2004, Proposition 2.4 and
§3), the Vélu cyclic-$\ell$-isogeny Hecke correspondence product, and Raabe cusp-order
compatibility on $Y_1(L)$:

1. **Function-Field Degeneracy and Diamond Pullbacks**:
   proves `y1SiegelUnitField_degeneracy_pullback`, `y1SiegelUnitField_diamond_pullback`, and
   `beilinsonKatoZetaField_degeneracy_pullback`.
2. **Exact Modular-Tower Degrees and Kato Prop. 2.4 Wild/Tame Norm Laws**:
   computes `finrank_y1FunctionField_degeneracy_wild` ($\ell^2$) and
   `finrank_y1FunctionField_degeneracy_tame` ($\ell^2 - 1$), and proves the unconditional wild
   (`y1SiegelUnitField_degeneracy_norm_wild`) and tame $(1 - \langle \ell \rangle^{-1})$
   (`y1SiegelUnitField_degeneracy_norm_tame`) Siegel-unit norm relations in `Y1FunctionField K L`.
3. **Vélu Cyclic-$\ell$-Isogeny Hecke Correspondence Product and Cusp Compatibility**:
   constructs `y1VeluHeckeSubgroups` (of cardinality $\ell + 1$) and `y1VeluHeckeEval`, proves
   `y1VeluHeckeEval_siegelUnit_prod`, and establishes Raabe wild, tame, and smoothing compatibility
   for `SiegelUnitDistribution.smoothedCuspOrder`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MilnorKTheory Polynomial
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Isogeny WeierstrassCurve
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
open PaperLib.NumberTheory.EulerSystems.Kato.SiegelUnitDistribution
open scoped BigOperators IntermediateField WeierstrassCurve

namespace PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

/-! ### 1. Function-Field Degeneracy and Diamond Pullbacks -/

section Pullbacks

/-- **Degeneracy Pullback on Function-Field Siegel Units**: for `M ∣ N` (`4 ≤ M`),
`π^*({}_c g_{M, a}) = {}_c g_{N, (N/M) a}` in `(Y1FunctionField K N)ˣ`. -/
theorem y1SiegelUnitField_degeneracy_pullback {K : Type} [Field K] (φ : K →+* ℂ) {M N : ℕ}
    [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N) (c : ℕ) (hcN : Nat.Coprime c (6 * N))
    (a : ℤ) (ha : ¬((M : ℤ) ∣ a)) :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
    let _ : IsDomain (Y1CoordRing K N) := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
    have hcM : Nat.Coprime c (6 * M) := hcN.coprime_dvd_right (mul_dvd_mul_left 6 hMN)
    have haN : ¬((N : ℤ) ∣ ((N / M : ℕ) : ℤ) * a) := fun ⟨q, hq⟩ ↦ ha ⟨q, mul_left_cancel₀
      (by have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
            (Nat.pos_of_ne_zero (NeZero.ne M)); omega : ((N / M : ℕ) : ℤ) ≠ 0)
      (by have hM_mul : ((N / M : ℕ) : ℤ) * (M : ℤ) = (N : ℤ) := by
            exact_mod_cast Nat.div_mul_cancel hMN
          calc ((N / M : ℕ) : ℤ) * a = (N : ℤ) * q := hq
            _ = ((N / M : ℕ) : ℤ) * ((M : ℤ) * q) := by rw [← hM_mul]; ring)⟩
    Units.map (y1FunctionFieldDegeneracyHom φ h4M hMN :
        Y1FunctionField K M →* Y1FunctionField K N)
        (y1SiegelUnitField φ M h4M c hcM a ha) =
      y1SiegelUnitField φ N h4N c hcN (((N / M : ℕ) : ℤ) * a) haN := by
  classical
  have h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
  set FM := Y1FunctionField K M; set FN := Y1FunctionField K N
  let _ := (y1FunctionFieldDegeneracyHom φ h4M hMN).toRingHom.toAlgebra
  have _ : FiniteDimensional FM FN := finiteDimensional_y1FunctionField_degeneracy φ h4M hMN
  have _ : Algebra.IsAlgebraic FM FN := Algebra.IsAlgebraic.of_finite FM FN
  have hcM : Nat.Coprime c (6 * M) := hcN.coprime_dvd_right (mul_dvd_mul_left 6 hMN)
  have haN : ¬((N : ℤ) ∣ ((N / M : ℕ) : ℤ) * a) := fun ⟨q, hq⟩ ↦ ha ⟨q, mul_left_cancel₀
    (by have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
          (Nat.pos_of_ne_zero (NeZero.ne M)); omega : ((N / M : ℕ) : ℤ) ≠ 0)
    (by have hM_mul : ((N / M : ℕ) : ℤ) * (M : ℤ) = (N : ℤ) := by
          exact_mod_cast Nat.div_mul_cancel hMN
        calc ((N / M : ℕ) : ℤ) * a = (N : ℤ) * q := hq
          _ = ((N / M : ℕ) : ℤ) * ((M : ℤ) * q) := by rw [← hM_mul]; ring)⟩
  dsimp only
  set Ω := AlgebraicClosure FM; set W := y1CurveOver φ M h4M (Ω := Ω)
  have _ : W.IsElliptic := isElliptic_y1CurveOver φ M h4M
  let σ : FN →ₐ[FM] Ω := IsAlgClosed.lift (R := FM) (S := FN) (M := Ω)
  have hordP : addOrderOf (y1PointOver φ M h4M (Ω := Ω)) = M := y1PointOver_addOrderOf φ M h4M
  obtain ⟨xa, ya, hnsa, haP⟩ := Affine.Point.exists_eq_some_of_ne_zero (by
    intro h0; have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0; rw [hordP] at hd; exact ha hd :
      a • y1PointOver φ M h4M (Ω := Ω) ≠ 0)
  have hψc : IsUnit ((W.ψ (c : ℕ)).evalEval xa ya) := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hc0 := zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
      (zsmul_eq_zero_of_evalEval_ψ_eq_zero W hnsa c h0)
    rw [← haP, ← mul_zsmul] at hc0
    have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hc0; rw [hordP] at hd
    exact not_dvd_mul_of_coprime hcM ha hd
  have hR := (y1DegeneracyEmbeddingsEquiv φ h4M hMN (Ω := Ω) σ).2.1
  have haR : (((N / M : ℕ) : ℤ) * a) • (y1DegeneracyEmbeddingsEquiv φ h4M hMN (Ω := Ω) σ).1 =
      .some xa ya hnsa := by
    rw [mul_comm, mul_zsmul, hR, haP]
  apply Units.ext; apply σ.injective
  change σ (algebraMap FM FN (y1SiegelUnitField φ M h4M c hcM a ha : FM)) =
    σ (y1SiegelUnitField φ N h4N c hcN (((N / M : ℕ) : ℤ) * a) haN : FN)
  rw [σ.commutes, y1SiegelUnitField_eval_algClosure φ M h4M c hcM a ha xa ya hnsa haP hψc,
    y1DegeneracyEmbeddingsEquiv_eval_siegelUnit φ h4M hMN σ c hcN (((N / M : ℕ) : ℤ) * a) haN
      xa ya hnsa haR hψc]

private lemma y1FunctionFieldDiamondAut_algebraMap {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ)
    [NeZero L] (h4 : 4 ≤ L) (u : (ZMod L)ˣ) (x : Y1CoordRing K L) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    y1FunctionFieldDiamondAut φ L h4 u (algebraMap (Y1CoordRing K L) (Y1FunctionField K L) x) =
      algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1CoordRingDiamondAut K L h4 u x) :=
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (y1CoordRingDiamondAut K L h4 u).toRingEquiv x

/-- **Diamond Pullback on Function-Field Siegel Units**: for `u ∈ (ZMod L)ˣ`,
`⟨u⟩^*({}_c g_{L, a}) = {}_c g_{L, u a}` in `(Y1FunctionField K L)ˣ`. -/
theorem y1SiegelUnitField_diamond_pullback {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (u : (ZMod L)ˣ) (c : ℕ) (hc : Nat.Coprime c (6 * L)) (a : ℤ)
    (ha : ¬((L : ℤ) ∣ a)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    have hau : ¬((L : ℤ) ∣ (u.val.val : ℤ) * a) := fun h ↦ ha
      (((Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime u.val.val L).mp
        (by simp))).symm).dvd_of_dvd_mul_left h)
    Units.map ((y1FunctionFieldDiamondAut φ L h4 u).toRingHom :
        Y1FunctionField K L →* Y1FunctionField K L)
        (y1SiegelUnitField φ L h4 c hc a ha) =
      y1SiegelUnitField φ L h4 c hc ((u.val.val : ℤ) * a) hau := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  dsimp only; apply Units.ext
  rw [y1SiegelUnitField_def, y1SiegelUnitField_def]
  simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe, RingEquiv.toRingHom_eq_coe]
  rw [y1FunctionFieldDiamondAut_algebraMap]
  have h1 := congrArg Units.val (y1SiegelUnit_diamond_pullback K L h4
    (isUnit_natCast_of_ringHom_complex φ L) u c hc a ha)
  exact congrArg (algebraMap (Y1CoordRing K L) (Y1FunctionField K L))
    (by simpa only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe,
      RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv] using h1)

/-- **Degeneracy Pullback on Function-Field Beilinson--Kato Zeta Symbols** in
`MilnorKGroup (Y1FunctionField K N) 2`. -/
theorem beilinsonKatoZetaField_degeneracy_pullback {K : Type} [Field K] (φ : K →+* ℂ) {M N : ℕ}
    [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N) (c d : ℕ) (hcN : Nat.Coprime c (6 * N))
    (hdN : Nat.Coprime d (6 * N)) (a b : ℤ) (ha : ¬((M : ℤ) ∣ a)) (hb : ¬((M : ℤ) ∣ b)) :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
    let _ : IsDomain (Y1CoordRing K N) := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
    have hcM : Nat.Coprime c (6 * M) := hcN.coprime_dvd_right (mul_dvd_mul_left 6 hMN)
    have hdM : Nat.Coprime d (6 * M) := hdN.coprime_dvd_right (mul_dvd_mul_left 6 hMN)
    have hdiv_pos : ((N / M : ℕ) : ℤ) ≠ 0 := by
      have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
        (Nat.pos_of_ne_zero (NeZero.ne M)); omega
    have hM_mul : ((N / M : ℕ) : ℤ) * (M : ℤ) = (N : ℤ) := by exact_mod_cast Nat.div_mul_cancel hMN
    have haN : ¬((N : ℤ) ∣ ((N / M : ℕ) : ℤ) * a) := fun ⟨q, hq⟩ ↦ ha ⟨q, mul_left_cancel₀
      hdiv_pos (by calc ((N / M : ℕ) : ℤ) * a = (N : ℤ) * q := hq
        _ = ((N / M : ℕ) : ℤ) * ((M : ℤ) * q) := by rw [← hM_mul]; ring)⟩
    have hbN : ¬((N : ℤ) ∣ ((N / M : ℕ) : ℤ) * b) := fun ⟨q, hq⟩ ↦ hb ⟨q, mul_left_cancel₀
      hdiv_pos (by calc ((N / M : ℕ) : ℤ) * b = (N : ℤ) * q := hq
        _ = ((N / M : ℕ) : ℤ) * ((M : ℤ) * q) := by rw [← hM_mul]; ring)⟩
    MilnorKGroup.map 2 (y1FunctionFieldDegeneracyHom φ h4M hMN).toRingHom
        (beilinsonKatoZetaField φ M h4M c d hcM hdM a b ha hb) =
      beilinsonKatoZetaField φ N h4N c d hcN hdN
        (((N / M : ℕ) : ℤ) * a) (((N / M : ℕ) : ℤ) * b) haN hbN := by
  let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
  let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
  let _ : IsDomain (Y1CoordRing K N) := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
  dsimp only
  rw [beilinsonKatoZetaField_eq_symbol₂_y1SiegelUnitField,
    beilinsonKatoZetaField_eq_symbol₂_y1SiegelUnitField, MilnorKGroup.map_symbol₂]
  have hA := y1SiegelUnitField_degeneracy_pullback φ h4M hMN c hcN a ha
  have hB := y1SiegelUnitField_degeneracy_pullback φ h4M hMN d hdN b hb
  exact congrArg₂ symbol₂ hA hB

end Pullbacks

/-! ### 2. Wild and Tame Tower Degrees and Kato Prop. 2.4 Siegel-Unit Norm Laws -/

section WildAndTameNorms

private def y1WildTorsionEquiv {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}
    {L ℓ : ℕ} [NeZero L] (hℓ : ℓ.Prime) (hdvd : ℓ ∣ L) {P R₀ : W.toAffine.Point}
    (hordP : addOrderOf P = L) (hR₀ : (ℓ : ℤ) • R₀ = P)
    (Tℓ : Finset W.toAffine.Point) (hTℓ : ∀ Q, Q ∈ Tℓ ↔ (ℓ : ℤ) • Q = 0) :
    {R : W.toAffine.Point // ((L * ℓ / L : ℕ) : ℤ) • R = P ∧ addOrderOf R = L * ℓ} ≃ Tℓ where
  toFun R := ⟨R.1 - R₀, (hTℓ _).mpr (by
    have hdiv : L * ℓ / L = ℓ := Nat.mul_div_cancel_left ℓ (Nat.pos_of_ne_zero (NeZero.ne L))
    rcases R with ⟨r, hr1, _⟩; rw [hdiv] at hr1; rw [smul_sub, hR₀, hr1, sub_self])⟩
  invFun Q := ⟨R₀ + Q.1, by
    have hdiv : L * ℓ / L = ℓ := Nat.mul_div_cancel_left ℓ (Nat.pos_of_ne_zero (NeZero.ne L))
    have hQ0 : (ℓ : ℤ) • Q.1 = 0 := (hTℓ _).mp Q.2
    have hℓR : (ℓ : ℤ) • (R₀ + Q.1) = P := by rw [smul_add, hR₀, hQ0, add_zero]
    refine ⟨by rwa [hdiv], ?_⟩
    have hL_eq : L = addOrderOf (R₀ + Q.1) / Nat.gcd (addOrderOf (R₀ + Q.1)) ℓ := by
      rw [← hordP, ← hℓR, natCast_zsmul, addOrderOf_nsmul' _ hℓ.ne_zero]
    by_cases hℓd : ℓ ∣ addOrderOf (R₀ + Q.1)
    · rw [Nat.gcd_eq_right hℓd] at hL_eq
      have hdm := Nat.div_mul_cancel hℓd; rw [← hL_eq] at hdm; exact hdm.symm
    · have hcop : Nat.Coprime ℓ (addOrderOf (R₀ + Q.1)) := hℓ.coprime_iff_not_dvd.mpr hℓd
      rw [hcop.symm.gcd_eq_one, Nat.div_one] at hL_eq
      have hk0 : (L / ℓ) • P = 0 := by
        rw [← hℓR, natCast_zsmul, ← mul_smul, Nat.div_mul_cancel hdvd, hL_eq,
          addOrderOf_nsmul_eq_zero]
      have hdvdL := addOrderOf_dvd_of_nsmul_eq_zero hk0; rw [hordP] at hdvdL
      have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne L)) hℓ.one_lt
      have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) hdvd) hℓ.pos
      exact absurd (Nat.le_of_dvd hpos hdvdL) (not_le.mpr hlt)⟩
  left_inv _ := Subtype.ext (add_sub_cancel _ _)
  right_inv _ := Subtype.ext (add_sub_cancel_left _ _)

private def y1TameTorsionEquiv {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}
    {L ℓ : ℕ} [NeZero L] (hℓ : ℓ.Prime) (hnd : ¬(ℓ ∣ L)) {P : W.toAffine.Point}
    (hordP : addOrderOf P = L) (Tℓ : Finset W.toAffine.Point)
    (hTℓ : ∀ Q, Q ∈ Tℓ ↔ (ℓ : ℤ) • Q = 0) :
    {R : W.toAffine.Point // ((L * ℓ / L : ℕ) : ℤ) • R = P ∧ addOrderOf R = L * ℓ} ≃
      Tℓ.erase 0 := by
  have hcop : Nat.Coprime ℓ L := hℓ.coprime_iff_not_dvd.mpr hnd
  let uℓ : (ZMod L)ˣ := (ZMod.unitOfCoprime ℓ hcop)⁻¹
  let R₀ : W.toAffine.Point := (uℓ.val.val : ℤ) • P
  have hR₀ : (ℓ : ℤ) • R₀ = P := by
    dsimp only [R₀]; rw [← mul_zsmul]
    have hmod : ((ℓ : ZMod L) * (uℓ : ZMod L)) = 1 := by simp [uℓ]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((ℓ : ℤ) * (uℓ.val.val : ℤ) - 1) L).mp
      (by push_cast; simp only [ZMod.natCast_zmod_val, hmod, sub_self])
    have heq : (ℓ : ℤ) * (uℓ.val.val : ℤ) = 1 + k * (L : ℤ) := by linarith
    have hLP0 : L • P = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hordP.dvd
    rw [heq, add_zsmul, one_zsmul, mul_zsmul, natCast_zsmul, hLP0, zsmul_zero, add_zero]
  have hR₀_ord : addOrderOf R₀ = L := by
    have hcu' : Nat.Coprime (addOrderOf P) uℓ.val.val := by
      rw [hordP]; exact ((ZMod.isUnit_iff_coprime uℓ.val.val L).mp (by simp)).symm
    dsimp only [R₀]; rw [natCast_zsmul, hcu'.addOrderOf_nsmul, hordP]
  have hdiv : L * ℓ / L = ℓ := Nat.mul_div_cancel_left ℓ (Nat.pos_of_ne_zero (NeZero.ne L))
  exact
    { toFun := fun R ↦ ⟨R.1 - R₀, Finset.mem_erase.mpr ⟨fun h0 ↦ by
        rcases R with ⟨r, _, hr2⟩; have hEq : r = R₀ := sub_eq_zero.mp h0
        rw [hEq, hR₀_ord] at hr2; have := hℓ.one_lt
        nlinarith [Nat.pos_of_ne_zero (NeZero.ne L)],
        (hTℓ _).mpr (by
          rcases R with ⟨r, hr1, _⟩; rw [hdiv] at hr1; rw [smul_sub, hR₀, hr1, sub_self])⟩⟩
      invFun := fun Q ↦ ⟨R₀ + Q.1, by
        obtain ⟨hQne, hQmem⟩ := Finset.mem_erase.mp Q.2
        have hQ0 : (ℓ : ℤ) • Q.1 = 0 := (hTℓ _).mp hQmem
        have hℓR : (ℓ : ℤ) • (R₀ + Q.1) = P := by rw [smul_add, hR₀, hQ0, add_zero]
        refine ⟨by rwa [hdiv], ?_⟩
        have hL_eq : L = addOrderOf (R₀ + Q.1) / Nat.gcd (addOrderOf (R₀ + Q.1)) ℓ := by
          rw [← hordP, ← hℓR, natCast_zsmul, addOrderOf_nsmul' _ hℓ.ne_zero]
        by_cases hℓd : ℓ ∣ addOrderOf (R₀ + Q.1)
        · rw [Nat.gcd_eq_right hℓd] at hL_eq
          have hdm := Nat.div_mul_cancel hℓd; rw [← hL_eq] at hdm; exact hdm.symm
        · have hcop' : Nat.Coprime ℓ (addOrderOf (R₀ + Q.1)) := hℓ.coprime_iff_not_dvd.mpr hℓd
          rw [hcop'.symm.gcd_eq_one, Nat.div_one] at hL_eq
          have hLQ : L • Q.1 = 0 := by
            have h1 : L • (R₀ + Q.1) = 0 := by rw [hL_eq, addOrderOf_nsmul_eq_zero]
            have hLR0 : L • R₀ = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hR₀_ord.dvd
            rw [smul_add, hLR0, zero_add] at h1; exact h1
          obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
          exact absurd (by simpa [one_zsmul] using (show (1 : ℤ) • Q.1 = 0 by
            rw [← huv, add_smul, mul_smul, hQ0, smul_zero, zero_add, mul_smul, natCast_zsmul,
              hLQ, smul_zero])) hQne⟩
      left_inv := fun _ ↦ Subtype.ext (add_sub_cancel _ _)
      right_inv := fun _ ↦ Subtype.ext (add_sub_cancel_left _ _) }

private def zsmulTorsionEquiv {G : Type*} [AddCommGroup G] {ℓ : ℕ}
    (hℓ : ℓ.Prime) {a : ℤ} (haℓ : ¬((ℓ : ℤ) ∣ a)) (Tℓ : Finset G)
    (hTℓ : ∀ Q, Q ∈ Tℓ ↔ (ℓ : ℤ) • Q = 0) : Tℓ ≃ Tℓ := by
  have ha_cop : IsCoprime a (ℓ : ℤ) :=
    ((Int.prime_iff_natAbs_prime.mpr (by simpa using hℓ)).coprime_iff_not_dvd.mpr haℓ).symm
  let ua := ha_cop.choose; let va := ha_cop.choose_spec.choose
  have huv : ua * a + va * (ℓ : ℤ) = 1 := ha_cop.choose_spec.choose_spec
  exact
    { toFun := fun Q ↦ ⟨a • Q.1, (hTℓ _).mpr (by
        rw [← mul_zsmul, mul_comm, mul_zsmul, (hTℓ _).mp Q.2, zsmul_zero])⟩
      invFun := fun Q ↦ ⟨ua • Q.1, (hTℓ _).mpr (by
        rw [← mul_zsmul, mul_comm, mul_zsmul, (hTℓ _).mp Q.2, zsmul_zero])⟩
      left_inv := fun Q ↦ Subtype.ext (by
        have hQ0 := (hTℓ _).mp Q.2
        calc ua • (a • Q.1) = (ua * a + va * (ℓ : ℤ)) • Q.1 := by
              rw [add_zsmul, mul_zsmul, mul_zsmul, hQ0, zsmul_zero, add_zero]
          _ = Q.1 := by rw [huv, one_zsmul])
      right_inv := fun Q ↦ Subtype.ext (by
        have hQ0 := (hTℓ _).mp Q.2
        calc a • (ua • Q.1) = (ua * a + va * (ℓ : ℤ)) • Q.1 := by
              rw [add_zsmul, mul_comm ua a, mul_zsmul, mul_zsmul, hQ0, zsmul_zero, add_zero]
          _ = Q.1 := by rw [huv, one_zsmul]) }

/-- **Exact Wild Modular-Tower Degree** (`ℓ` prime, `ℓ ∣ L`):
`[K(Y₁(L ℓ)) : K(Y₁(L))] = ℓ²`. -/
theorem finrank_y1FunctionField_degeneracy_wild {K : Type} [Field K] (φ : K →+* ℂ) {L ℓ : ℕ}
    [NeZero L] (h4L : 4 ≤ L) (hℓ : ℓ.Prime) (hdvd : ℓ ∣ L) :
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let _ : NeZero (L * ℓ) := ⟨mul_ne_zero (NeZero.ne L) hℓ.ne_zero⟩
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ (L * ℓ)
      (le_trans h4L (Nat.le_mul_of_pos_right L hℓ.pos))
    let _ := (y1FunctionFieldDegeneracyHom φ h4L (dvd_mul_right L ℓ)).toRingHom.toAlgebra
    Module.finrank (Y1FunctionField K L) (Y1FunctionField K (L * ℓ)) = ℓ ^ 2 := by
  classical
  let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let _ : NeZero (L * ℓ) := ⟨mul_ne_zero (NeZero.ne L) hℓ.ne_zero⟩
  have h4N : 4 ≤ L * ℓ := le_trans h4L (Nat.le_mul_of_pos_right L hℓ.pos)
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ (L * ℓ) h4N
  set FL := Y1FunctionField K L; set FN := Y1FunctionField K (L * ℓ)
  have _ : CharZero FL := charZero_y1FunctionField φ L h4L
  let _ := (y1FunctionFieldDegeneracyHom φ h4L (dvd_mul_right L ℓ)).toRingHom.toAlgebra
  have _ : FiniteDimensional FL FN :=
    finiteDimensional_y1FunctionField_degeneracy φ h4L (dvd_mul_right L ℓ)
  have _ : Algebra.IsAlgebraic FL FN := Algebra.IsAlgebraic.of_finite FL FN
  set Ω := AlgebraicClosure FL; set W := y1CurveOver φ L h4L (Ω := Ω)
  have _ : W.IsElliptic := isElliptic_y1CurveOver φ L h4L
  have hℓΩ : ((ℓ : ℤ) : Ω) ≠ 0 := by
    have : (ℓ : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero; exact_mod_cast this
  obtain ⟨R₀, hR₀⟩ := W.toAffine.zsmul_surjective hℓΩ (y1PointOver φ L h4L)
  dsimp only at hR₀
  set Tℓ := (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W.toAffine hℓΩ) 0).toFinset
  have hbij := y1WildTorsionEquiv hℓ hdvd (y1PointOver_addOrderOf φ L h4L (Ω := Ω)) hR₀ Tℓ
    (fun _ ↦ Set.Finite.mem_toFinset _)
  dsimp only
  rw [← AlgHom.card FL FN Ω,
    Fintype.card_congr ((y1DegeneracyEmbeddingsEquiv φ h4L
      (dvd_mul_right L ℓ) (Ω := Ω)).trans hbij),
    Fintype.card_coe, ← Nat.card_eq_card_finite_toFinset,
    W.toAffine.natCard_setOf_zsmul_eq_zero hℓΩ, Int.natAbs_natCast]

/-- **Exact Tame Modular-Tower Degree** (`ℓ` prime, `ℓ ∤ L`):
`[K(Y₁(L ℓ)) : K(Y₁(L))] = ℓ² - 1`. -/
theorem finrank_y1FunctionField_degeneracy_tame {K : Type} [Field K] (φ : K →+* ℂ) {L ℓ : ℕ}
    [NeZero L] (h4L : 4 ≤ L) (hℓ : ℓ.Prime) (hnd : ¬(ℓ ∣ L)) :
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let _ : NeZero (L * ℓ) := ⟨mul_ne_zero (NeZero.ne L) hℓ.ne_zero⟩
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ (L * ℓ)
      (le_trans h4L (Nat.le_mul_of_pos_right L hℓ.pos))
    let _ := (y1FunctionFieldDegeneracyHom φ h4L (dvd_mul_right L ℓ)).toRingHom.toAlgebra
    Module.finrank (Y1FunctionField K L) (Y1FunctionField K (L * ℓ)) = ℓ ^ 2 - 1 := by
  classical
  let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let _ : NeZero (L * ℓ) := ⟨mul_ne_zero (NeZero.ne L) hℓ.ne_zero⟩
  have h4N : 4 ≤ L * ℓ := le_trans h4L (Nat.le_mul_of_pos_right L hℓ.pos)
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ (L * ℓ) h4N
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
  set FL := Y1FunctionField K L; set FN := Y1FunctionField K (L * ℓ)
  let _ := (y1FunctionFieldDegeneracyHom φ h4L (dvd_mul_right L ℓ)).toRingHom.toAlgebra
  have _ : FiniteDimensional FL FN :=
    finiteDimensional_y1FunctionField_degeneracy φ h4L (dvd_mul_right L ℓ)
  have _ : Algebra.IsAlgebraic FL FN := Algebra.IsAlgebraic.of_finite FL FN
  have _ : CharZero FL := charZero_y1FunctionField φ L h4L
  set Ω := AlgebraicClosure FL; set W := y1CurveOver φ L h4L (Ω := Ω)
  have _ : W.IsElliptic := isElliptic_y1CurveOver φ L h4L
  have hℓΩ : ((ℓ : ℤ) : Ω) ≠ 0 := by
    have : (ℓ : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero; exact_mod_cast this
  set Tℓ := (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W.toAffine hℓΩ) 0).toFinset
  have hbij := y1TameTorsionEquiv hℓ hnd (y1PointOver_addOrderOf φ L h4L (Ω := Ω)) Tℓ
    (fun _ ↦ Set.Finite.mem_toFinset _)
  dsimp only
  rw [← AlgHom.card FL FN Ω,
    Fintype.card_congr ((y1DegeneracyEmbeddingsEquiv φ h4L
      (dvd_mul_right L ℓ) (Ω := Ω)).trans hbij),
    Fintype.card_coe, Finset.card_erase_of_mem ((Set.Finite.mem_toFinset _).mpr (smul_zero _)),
    ← Nat.card_eq_card_finite_toFinset, W.toAffine.natCard_setOf_zsmul_eq_zero hℓΩ,
    Int.natAbs_natCast]

private lemma isUnit_evalEval_ψ_translate {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} {L ℓ c : ℕ} {a : ℤ} (hcL : Nat.Coprime c (6 * L))
    (haL : ¬((L : ℤ) ∣ a)) {P : W.toAffine.Point} (hordP : addOrderOf P = L)
    {xa₀ ya₀ xaP yaP : F} {hnsa₀ : W.toAffine.Nonsingular xa₀ ya₀}
    {hnsaP : W.toAffine.Nonsingular xaP yaP} (haP : a • P = .some xaP yaP hnsaP)
    (hℓa : (ℓ : ℤ) • Affine.Point.some (W' := W.toAffine) xa₀ ya₀ hnsa₀ = .some xaP yaP hnsaP)
    {Q : W.toAffine.Point} (hQ0 : (ℓ : ℤ) • Q = 0) :
    IsUnit ((W.ψ (c : ℕ)).evalEval (Affine.Point.xCoord (.some xa₀ ya₀ hnsa₀ + Q))
      (Affine.Point.yCoord (.some xa₀ ya₀ hnsa₀ + Q))) := by
  have hne : Affine.Point.some (W' := W.toAffine) xa₀ ya₀ hnsa₀ + Q ≠ 0 := fun h0 ↦ by
    have : a • P = 0 := by
      rw [haP, ← hℓa, show (ℓ : ℤ) • Affine.Point.some xa₀ ya₀ hnsa₀ =
        (ℓ : ℤ) • (Affine.Point.some xa₀ ya₀ hnsa₀ + Q) by rw [smul_add, hQ0, add_zero],
        h0, zsmul_zero]
    exact haL (hordP ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr this)
  obtain ⟨xQ, yQ, hnsQ, hQeq⟩ := Affine.Point.exists_eq_some_of_ne_zero hne
  rw [hQeq, Affine.Point.xCoord_some, Affine.Point.yCoord_some]
  refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
  have hc0 := zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
    (zsmul_eq_zero_of_evalEval_ψ_eq_zero W hnsQ c h0)
  have hℓc0 : ((c : ℤ) * a) • P = 0 := by
    rw [mul_zsmul, haP, ← hℓa, ← mul_zsmul, mul_comm (c : ℤ), mul_zsmul,
      show (c : ℤ) • Affine.Point.some xa₀ ya₀ hnsa₀ =
        (c : ℤ) • (Affine.Point.some xa₀ ya₀ hnsa₀ + Q) - (c : ℤ) • Q by
        rw [smul_add, add_sub_cancel_right],
      hQeq, hc0, zero_sub, smul_neg, ← mul_zsmul, mul_comm (ℓ : ℤ), mul_zsmul, hQ0,
      zsmul_zero, neg_zero]
  exact not_dvd_mul_of_coprime hcL haL (hordP ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr hℓc0)

/-- **Universal Wild Degeneracy Norm Law for Algebraic Siegel Units** (Kato, Prop. 2.4):
for a prime `ℓ ∣ L`, `gcd(c, 6 L ℓ) = 1`, and `ℓ ∤ a`, `L ∤ a`,
`N_{K(Y₁(Lℓ))/K(Y₁(L))}({}_c g_{Lℓ, a}) = {}_c g_{L, a}` in `(Y1FunctionField K L)ˣ`. -/
theorem y1SiegelUnitField_degeneracy_norm_wild {K : Type} [Field K] (φ : K →+* ℂ) {L ℓ : ℕ}
    [NeZero L] (h4L : 4 ≤ L) (hℓ : ℓ.Prime) (hdvd : ℓ ∣ L)
    (c : ℕ) (hc : Nat.Coprime c (6 * (L * ℓ))) (a : ℤ) (haℓ : ¬((ℓ : ℤ) ∣ a))
    (haL : ¬((L : ℤ) ∣ a)) :
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let _ : NeZero (L * ℓ) := ⟨mul_ne_zero (NeZero.ne L) hℓ.ne_zero⟩
    let h4N : 4 ≤ L * ℓ := le_trans h4L (Nat.le_mul_of_pos_right L hℓ.pos)
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let _ : IsDomain (Y1CoordRing K (L * ℓ)) :=
      isDomain_y1CoordRing_of_ringHom_complex φ (L * ℓ) h4N
    let _ : Algebra (Y1FunctionField K L) (Y1FunctionField K (L * ℓ)) :=
      (y1FunctionFieldDegeneracyHom φ h4L (dvd_mul_right L ℓ)).toRingHom.toAlgebra
    have haN : ¬(((L * ℓ : ℕ) : ℤ) ∣ a) :=
      fun h ↦ haL (dvd_trans (by exact_mod_cast dvd_mul_right L ℓ) h)
    have hcL : Nat.Coprime c (6 * L) :=
      hc.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
    Algebra.normUnits (Y1FunctionField K L) (y1SiegelUnitField φ (L * ℓ) h4N c hc a haN) =
      y1SiegelUnitField φ L h4L c hcL a haL := by
  classical
  let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let _ : NeZero (L * ℓ) := ⟨mul_ne_zero (NeZero.ne L) hℓ.ne_zero⟩
  have h4N : 4 ≤ L * ℓ := le_trans h4L (Nat.le_mul_of_pos_right L hℓ.pos)
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ (L * ℓ) h4N
  set FL := Y1FunctionField K L; set FN := Y1FunctionField K (L * ℓ)
  have _ : CharZero FL := charZero_y1FunctionField φ L h4L
  have haN : ¬(((L * ℓ : ℕ) : ℤ) ∣ a) :=
    fun h ↦ haL (dvd_trans (by exact_mod_cast dvd_mul_right L ℓ) h)
  have hcL : Nat.Coprime c (6 * L) := hc.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
  let _ := (y1FunctionFieldDegeneracyHom φ h4L (dvd_mul_right L ℓ)).toRingHom.toAlgebra
  have _ : FiniteDimensional FL FN :=
    finiteDimensional_y1FunctionField_degeneracy φ h4L (dvd_mul_right L ℓ)
  have _ : Algebra.IsAlgebraic FL FN := Algebra.IsAlgebraic.of_finite FL FN
  dsimp only
  set Ω := AlgebraicClosure FL
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap FL Ω).injective
  set W := y1CurveOver φ L h4L (Ω := Ω)
  have _ : W.IsElliptic := isElliptic_y1CurveOver φ L h4L
  have hℓΩ : ((ℓ : ℤ) : Ω) ≠ 0 := by
    have : (ℓ : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero; exact_mod_cast this
  have hcΩ : (c : Ω) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hc; have := hℓ.pos; omega
  obtain ⟨R₀, hR₀⟩ := W.toAffine.zsmul_surjective hℓΩ (y1PointOver φ L h4L)
  dsimp only at hR₀
  set Tℓ := (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W.toAffine hℓΩ) 0).toFinset
  have hTℓ : ∀ Q, Q ∈ Tℓ ↔ (ℓ : ℤ) • Q = 0 := fun _ ↦ Set.Finite.mem_toFinset _
  have hordP : addOrderOf (y1PointOver φ L h4L (Ω := Ω)) = L := y1PointOver_addOrderOf φ L h4L
  obtain ⟨xa₀, ya₀, hnsa₀, haR₀⟩ := Affine.Point.exists_eq_some_of_ne_zero (by
    intro h0; have : a • y1PointOver φ L h4L (Ω := Ω) = 0 := by
      rw [← hR₀, ← mul_zsmul, mul_comm, mul_zsmul, h0, zsmul_zero]
    have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr this; rw [hordP] at hd; exact haL hd :
      a • R₀ ≠ 0)
  obtain ⟨xaP, yaP, hnsaP, haP⟩ := Affine.Point.exists_eq_some_of_ne_zero (by
    intro h0; have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0; rw [hordP] at hd; exact haL hd :
      a • y1PointOver φ L h4L (Ω := Ω) ≠ 0)
  have hℓaR₀ : (ℓ : ℤ) • Affine.Point.some (W' := W.toAffine) xa₀ ya₀ hnsa₀ =
      .some xaP yaP hnsaP := by rw [← haR₀, ← mul_zsmul, mul_comm, mul_zsmul, hR₀, haP]
  have hψ_Q : ∀ Q ∈ Tℓ, IsUnit ((W.ψ (c : ℕ)).evalEval
      (Affine.Point.xCoord (.some xa₀ ya₀ hnsa₀ + Q))
      (Affine.Point.yCoord (.some xa₀ ya₀ hnsa₀ + Q))) := fun Q hQ ↦
    isUnit_evalEval_ψ_translate hcL haL hordP haP hℓaR₀ ((hTℓ Q).mp hQ)
  have hψP : IsUnit ((W.ψ (c : ℕ)).evalEval xaP yaP) := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hc0 := zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
      (zsmul_eq_zero_of_evalEval_ψ_eq_zero W hnsaP c h0)
    rw [← haP, ← mul_zsmul] at hc0
    have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hc0; rw [hordP] at hd
    exact not_dvd_mul_of_coprime hcL haL hd
  have hnorm_θ := congrArg Units.val (katoTheta_mulByInt_norm W (by norm_num)
    (by exact_mod_cast hℓΩ) (hc.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_left ℓ L)))
    hcΩ Tℓ hTℓ hnsa₀ hnsaP hℓaR₀ hψ_Q hψP)
  apply Units.ext; apply (algebraMap FL Ω).injective
  rw [Algebra.coe_normUnits, Algebra.norm_eq_prod_embeddings FL Ω,
    y1SiegelUnitField_eval_algClosure φ L h4L c hcL a haL xaP yaP hnsaP haP hψP]
  let eAll : (FN →ₐ[FL] Ω) ≃ Tℓ :=
    ((y1DegeneracyEmbeddingsEquiv φ h4L (dvd_mul_right L ℓ) (Ω := Ω)).trans
      (y1WildTorsionEquiv hℓ hdvd hordP hR₀ Tℓ hTℓ)).trans (zsmulTorsionEquiv hℓ haℓ Tℓ hTℓ)
  have hlhs : (∏ σ : FN →ₐ[FL] Ω, σ (y1SiegelUnitField φ (L * ℓ) h4N c hc a haN : FN)) =
      ∏ Q : Tℓ, (katoTheta W c (Affine.Point.xCoord (.some xa₀ ya₀ hnsa₀ + Q.1))
        (Affine.Point.yCoord (.some xa₀ ya₀ hnsa₀ + Q.1)) W.isUnit_Δ (hψ_Q Q.1 Q.2) : Ω) := by
    refine Fintype.prod_equiv eAll _ _ fun σ ↦ ?_
    set R := y1DegeneracyEmbeddingsEquiv φ h4L (dvd_mul_right L ℓ) (Ω := Ω) σ
    have haR_eq : a • R.1 = .some xa₀ ya₀ hnsa₀ + (eAll σ).1 := by
      calc a • R.1 = a • (R₀ + (R.1 - R₀)) := congrArg (a • ·) (add_sub_cancel _ _).symm
        _ = a • R₀ + a • (R.1 - R₀) := smul_add a R₀ (R.1 - R₀)
        _ = .some xa₀ ya₀ hnsa₀ + (eAll σ).1 := by rw [haR₀]; rfl
    have hne : .some xa₀ ya₀ hnsa₀ + (eAll σ).1 ≠ 0 := by
      rw [← haR_eq]; intro h0; exact haN (R.2.2 ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0)
    obtain ⟨xσ, yσ, hnsσ, hσeq⟩ := Affine.Point.exists_eq_some_of_ne_zero hne
    have hψσ : IsUnit ((W.ψ (c : ℕ)).evalEval xσ yσ) := by
      have h := hψ_Q (eAll σ).1 (eAll σ).2
      rwa [hσeq, Affine.Point.xCoord_some, Affine.Point.yCoord_some] at h
    rw [y1DegeneracyEmbeddingsEquiv_eval_siegelUnit φ h4L (dvd_mul_right L ℓ) σ c hc a haN
      xσ yσ hnsσ (haR_eq.trans hσeq) hψσ]
    simp only [hσeq, Affine.Point.xCoord_some, Affine.Point.yCoord_some]; rfl
  rw [hlhs, ← hnorm_θ]
  change _ = Units.coeHom Ω _
  rw [map_prod]; rfl

/-- **Universal Tame Degeneracy Norm Law for Algebraic Siegel Units** (Kato, Prop. 2.4):
for a prime `ℓ ∤ L`, `gcd(c, 6 L ℓ) = 1`, `ℓ ∤ a`, `L ∤ a`, and `u_ℓ = ℓ⁻¹ ∈ (ZMod L)ˣ`,
`N_{K(Y₁(Lℓ))/K(Y₁(L))}({}_c g_{Lℓ, a}) = {}_c g_{L, a} · (⟨ℓ⟩⁻¹^*({}_c g_{L, a}))⁻¹`. -/
theorem y1SiegelUnitField_degeneracy_norm_tame {K : Type} [Field K] (φ : K →+* ℂ) {L ℓ : ℕ}
    [NeZero L] (h4L : 4 ≤ L) (hℓ : ℓ.Prime) (hnd : ¬(ℓ ∣ L))
    (c : ℕ) (hc : Nat.Coprime c (6 * (L * ℓ))) (a : ℤ) (haℓ : ¬((ℓ : ℤ) ∣ a))
    (haL : ¬((L : ℤ) ∣ a)) :
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let _ : NeZero (L * ℓ) := ⟨mul_ne_zero (NeZero.ne L) hℓ.ne_zero⟩
    let h4N : 4 ≤ L * ℓ := le_trans h4L (Nat.le_mul_of_pos_right L hℓ.pos)
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let _ : IsDomain (Y1CoordRing K (L * ℓ)) :=
      isDomain_y1CoordRing_of_ringHom_complex φ (L * ℓ) h4N
    let _ : Algebra (Y1FunctionField K L) (Y1FunctionField K (L * ℓ)) :=
      (y1FunctionFieldDegeneracyHom φ h4L (dvd_mul_right L ℓ)).toRingHom.toAlgebra
    let uℓ : (ZMod L)ˣ := (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hnd))⁻¹
    have haN : ¬(((L * ℓ : ℕ) : ℤ) ∣ a) :=
      fun h ↦ haL (dvd_trans (by exact_mod_cast dvd_mul_right L ℓ) h)
    have hcL : Nat.Coprime c (6 * L) :=
      hc.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
    Algebra.normUnits (Y1FunctionField K L) (y1SiegelUnitField φ (L * ℓ) h4N c hc a haN) =
      y1SiegelUnitField φ L h4L c hcL a haL *
        (Units.map ((y1FunctionFieldDiamondAut φ L h4L uℓ).toRingHom :
          Y1FunctionField K L →* Y1FunctionField K L)
          (y1SiegelUnitField φ L h4L c hcL a haL))⁻¹ := by
  classical
  let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let _ : NeZero (L * ℓ) := ⟨mul_ne_zero (NeZero.ne L) hℓ.ne_zero⟩
  have h4N : 4 ≤ L * ℓ := le_trans h4L (Nat.le_mul_of_pos_right L hℓ.pos)
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ (L * ℓ) h4N
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
  set FL := Y1FunctionField K L; set FN := Y1FunctionField K (L * ℓ)
  let _ := (y1FunctionFieldDegeneracyHom φ h4L (dvd_mul_right L ℓ)).toRingHom.toAlgebra
  have _ : FiniteDimensional FL FN :=
    finiteDimensional_y1FunctionField_degeneracy φ h4L (dvd_mul_right L ℓ)
  have _ : Algebra.IsAlgebraic FL FN := Algebra.IsAlgebraic.of_finite FL FN
  have _ : CharZero FL := charZero_y1FunctionField φ L h4L
  have hcop : Nat.Coprime ℓ L := hℓ.coprime_iff_not_dvd.mpr hnd
  let uℓ : (ZMod L)ˣ := (ZMod.unitOfCoprime ℓ hcop)⁻¹
  have haN : ¬(((L * ℓ : ℕ) : ℤ) ∣ a) :=
    fun h ↦ haL (dvd_trans (by exact_mod_cast dvd_mul_right L ℓ) h)
  have hcL : Nat.Coprime c (6 * L) := hc.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
  dsimp only
  set Ω := AlgebraicClosure FL
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap FL Ω).injective
  set W := y1CurveOver φ L h4L (Ω := Ω)
  have _ : W.IsElliptic := isElliptic_y1CurveOver φ L h4L
  have hℓΩ : ((ℓ : ℤ) : Ω) ≠ 0 := by
    have : (ℓ : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero; exact_mod_cast this
  have hcΩ : (c : Ω) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hc; have := hℓ.pos; omega
  set Tℓ := (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W.toAffine hℓΩ) 0).toFinset
  have hTℓ : ∀ Q, Q ∈ Tℓ ↔ (ℓ : ℤ) • Q = 0 := fun _ ↦ Set.Finite.mem_toFinset _
  have hordP : addOrderOf (y1PointOver φ L h4L (Ω := Ω)) = L := y1PointOver_addOrderOf φ L h4L
  let R₀ : W.toAffine.Point := (uℓ.val.val : ℤ) • y1PointOver φ L h4L
  have hR₀ : (ℓ : ℤ) • R₀ = y1PointOver φ L h4L := by
    dsimp only [R₀]; rw [← mul_zsmul]
    have hmod : ((ℓ : ZMod L) * (uℓ : ZMod L)) = 1 := by simp [uℓ]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((ℓ : ℤ) * (uℓ.val.val : ℤ) - 1) L).mp
      (by push_cast; simp only [ZMod.natCast_zmod_val, hmod, sub_self])
    have heq : (ℓ : ℤ) * (uℓ.val.val : ℤ) = 1 + k * (L : ℤ) := by linarith
    have hLP0 : L • y1PointOver φ L h4L (Ω := Ω) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp hordP.dvd
    rw [heq, add_zsmul, one_zsmul, mul_zsmul, natCast_zsmul, hLP0, zsmul_zero, add_zero]
  have hauL : ¬((L : ℤ) ∣ (uℓ.val.val : ℤ) * a) := fun h ↦ haL
    (((Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime uℓ.val.val L).mp
      (by simp))).symm).dvd_of_dvd_mul_left h)
  obtain ⟨xa₀, ya₀, hnsa₀, haR₀⟩ := Affine.Point.exists_eq_some_of_ne_zero (by
    intro h0; dsimp only [R₀] at h0; rw [← mul_zsmul, mul_comm] at h0
    have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0
    rw [hordP] at hd; exact hauL hd : a • R₀ ≠ 0)
  obtain ⟨xaP, yaP, hnsaP, haP⟩ := Affine.Point.exists_eq_some_of_ne_zero (by
    intro h0; have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0; rw [hordP] at hd; exact haL hd :
      a • y1PointOver φ L h4L (Ω := Ω) ≠ 0)
  have hℓaR₀ : (ℓ : ℤ) • Affine.Point.some (W' := W.toAffine) xa₀ ya₀ hnsa₀ =
      .some xaP yaP hnsaP := by rw [← haR₀, ← mul_zsmul, mul_comm, mul_zsmul, hR₀, haP]
  have hψ_Q : ∀ Q ∈ Tℓ, IsUnit ((W.ψ (c : ℕ)).evalEval
      (Affine.Point.xCoord (.some xa₀ ya₀ hnsa₀ + Q))
      (Affine.Point.yCoord (.some xa₀ ya₀ hnsa₀ + Q))) := fun Q hQ ↦
    isUnit_evalEval_ψ_translate hcL haL hordP haP hℓaR₀ ((hTℓ Q).mp hQ)
  have hψP : IsUnit ((W.ψ (c : ℕ)).evalEval xaP yaP) := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hc0 := zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
      (zsmul_eq_zero_of_evalEval_ψ_eq_zero W hnsaP c h0)
    rw [← haP, ← mul_zsmul] at hc0
    have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hc0; rw [hordP] at hd
    exact not_dvd_mul_of_coprime hcL haL hd
  have h0T : (0 : W.toAffine.Point) ∈ Tℓ := (hTℓ 0).mpr (smul_zero _)
  have hψ₀ : IsUnit ((W.ψ (c : ℕ)).evalEval xa₀ ya₀) := by
    have h := hψ_Q 0 h0T; rwa [add_zero, Affine.Point.xCoord_some, Affine.Point.yCoord_some] at h
  have hnorm_θ := congrArg Units.val (katoTheta_mulByInt_norm W (by norm_num)
    (by exact_mod_cast hℓΩ) (hc.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_left ℓ L)))
    hcΩ Tℓ hTℓ hnsa₀ hnsaP hℓaR₀ hψ_Q hψP)
  rw [eq_mul_inv_iff_mul_eq]; apply Units.ext; apply (algebraMap FL Ω).injective
  rw [Units.val_mul, map_mul, Algebra.coe_normUnits, Algebra.norm_eq_prod_embeddings FL Ω,
    y1SiegelUnitField_diamond_pullback φ L h4L uℓ c hcL a haL]
  let ePerm := zsmulTorsionEquiv hℓ haℓ Tℓ hTℓ
  have hperm0 : ∀ Q : Tℓ, (ePerm Q).1 = 0 ↔ Q.1 = 0 := fun Q ↦
    ⟨fun h0 ↦ by
      have := congrArg Subtype.val (ePerm.left_inv Q)
      rw [← this]; change _ • (ePerm Q).1 = 0; rw [h0, zsmul_zero],
     fun h0 ↦ by change a • Q.1 = 0; rw [h0, zsmul_zero]⟩
  let eErase : Tℓ.erase 0 ≃ Tℓ.erase 0 :=
    { toFun := fun Q ↦ ⟨(ePerm ⟨Q.1, Finset.mem_of_mem_erase Q.2⟩).1,
        Finset.mem_erase.mpr ⟨fun h0 ↦ (Finset.mem_erase.mp Q.2).1 ((hperm0 _).mp h0),
          (ePerm _).2⟩⟩
      invFun := fun Q ↦ ⟨(ePerm.symm ⟨Q.1, Finset.mem_of_mem_erase Q.2⟩).1,
        Finset.mem_erase.mpr ⟨fun h0 ↦ (Finset.mem_erase.mp Q.2).1 (by
          have h1 := (hperm0 (ePerm.symm ⟨Q.1, Finset.mem_of_mem_erase Q.2⟩)).mpr h0
          simpa using h1), (ePerm.symm _).2⟩⟩
      left_inv := fun Q ↦ Subtype.ext (by
        dsimp only
        exact congrArg Subtype.val (ePerm.left_inv ⟨Q.1, Finset.mem_of_mem_erase Q.2⟩))
      right_inv := fun Q ↦ Subtype.ext (by
        dsimp only
        exact congrArg Subtype.val (ePerm.right_inv ⟨Q.1, Finset.mem_of_mem_erase Q.2⟩)) }
  let eAll : (FN →ₐ[FL] Ω) ≃ Tℓ.erase 0 :=
    ((y1DegeneracyEmbeddingsEquiv φ h4L (dvd_mul_right L ℓ) (Ω := Ω)).trans
      (y1TameTorsionEquiv hℓ hnd hordP Tℓ hTℓ)).trans eErase
  have hlhs : (∏ σ : FN →ₐ[FL] Ω, σ (y1SiegelUnitField φ (L * ℓ) h4N c hc a haN : FN)) =
      ∏ Q : Tℓ.erase 0, (katoTheta W c (Affine.Point.xCoord (.some xa₀ ya₀ hnsa₀ + Q.1))
        (Affine.Point.yCoord (.some xa₀ ya₀ hnsa₀ + Q.1)) W.isUnit_Δ
        (hψ_Q Q.1 (Finset.mem_of_mem_erase Q.2)) : Ω) := by
    refine Fintype.prod_equiv eAll _ _ fun σ ↦ ?_
    set R := y1DegeneracyEmbeddingsEquiv φ h4L (dvd_mul_right L ℓ) (Ω := Ω) σ
    have haR_eq : a • R.1 = .some xa₀ ya₀ hnsa₀ + (eAll σ).1 := by
      calc a • R.1 = a • (R₀ + (R.1 - R₀)) := congrArg (a • ·) (add_sub_cancel _ _).symm
        _ = a • R₀ + a • (R.1 - R₀) := smul_add a R₀ (R.1 - R₀)
        _ = .some xa₀ ya₀ hnsa₀ + (eAll σ).1 := by rw [haR₀]; rfl
    have hne : .some xa₀ ya₀ hnsa₀ + (eAll σ).1 ≠ 0 := by
      rw [← haR_eq]; intro h0; exact haN (R.2.2 ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0)
    obtain ⟨xσ, yσ, hnsσ, hσeq⟩ := Affine.Point.exists_eq_some_of_ne_zero hne
    have hψσ : IsUnit ((W.ψ (c : ℕ)).evalEval xσ yσ) := by
      have h := hψ_Q (eAll σ).1 (Finset.mem_of_mem_erase (eAll σ).2)
      rwa [hσeq, Affine.Point.xCoord_some, Affine.Point.yCoord_some] at h
    rw [y1DegeneracyEmbeddingsEquiv_eval_siegelUnit φ h4L (dvd_mul_right L ℓ) σ c hc a haN
      xσ yσ hnsσ (haR_eq.trans hσeq) hψσ]
    simp only [hσeq, Affine.Point.xCoord_some, Affine.Point.yCoord_some]; rfl
  have hdiag : ((uℓ.val.val : ℤ) * a) • y1PointOver φ L h4L (Ω := Ω) = .some xa₀ ya₀ hnsa₀ := by
    rw [mul_comm, mul_zsmul]; exact haR₀
  rw [hlhs, y1SiegelUnitField_eval_algClosure φ L h4L c hcL _ hauL xa₀ ya₀ hnsa₀ hdiag hψ₀,
    y1SiegelUnitField_eval_algClosure φ L h4L c hcL a haL xaP yaP hnsaP haP hψP, ← hnorm_θ]
  change _ = Units.coeHom Ω _
  rw [map_prod]
  simp only [Units.coeHom_apply]
  let g : Tℓ → Ω := fun Q ↦ (katoTheta W c (Affine.Point.xCoord (.some xa₀ ya₀ hnsa₀ + Q.1))
    (Affine.Point.yCoord (.some xa₀ ya₀ hnsa₀ + Q.1)) W.isUnit_Δ (hψ_Q Q.1 Q.2) : Ω)
  have hprod_split : (∏ Q : Tℓ, g Q) =
      (katoTheta W c xa₀ ya₀ W.isUnit_Δ hψ₀ : Ω) *
        ∏ Q : Tℓ.erase 0, (katoTheta W c (Affine.Point.xCoord (.some xa₀ ya₀ hnsa₀ + Q.1))
          (Affine.Point.yCoord (.some xa₀ ya₀ hnsa₀ + Q.1)) W.isUnit_Δ
          (hψ_Q Q.1 (Finset.mem_of_mem_erase Q.2)) : Ω) := by
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ ⟨0, h0T⟩)]
    congr 1
    · simp only [g, add_zero, Affine.Point.xCoord_some, Affine.Point.yCoord_some]
    · refine Finset.prod_bij (fun Q _ ↦ ⟨Q.1, Finset.mem_erase.mpr
          ⟨fun h0 ↦ (Finset.mem_erase.mp ‹_›).1 (Subtype.ext h0), Q.2⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun Q _ ↦ ⟨⟨Q.1, Finset.mem_of_mem_erase Q.2⟩,
          Finset.mem_erase.mpr ⟨fun h0 ↦ (Finset.mem_erase.mp Q.2).1 (congrArg Subtype.val h0),
            Finset.mem_univ _⟩, by ext; rfl⟩) (fun _ _ ↦ rfl)
  rw [show (∏ Q : Tℓ, (katoTheta W c (Affine.Point.xCoord (.some xa₀ ya₀ hnsa₀ + Q.1))
      (Affine.Point.yCoord (.some xa₀ ya₀ hnsa₀ + Q.1)) W.isUnit_Δ (hψ_Q Q.1 Q.2) : Ω)) =
    ∏ Q : Tℓ, g Q from rfl, hprod_split, mul_comm]

end WildAndTameNorms

/-! ### 3. Vélu Cyclic-`ℓ`-Isogeny Hecke Correspondence and Raabe Cusp Compatibility -/

section VeluHeckeAndCuspOrder

/-- Finite set of all `ℓ + 1` cyclic subgroups of order `ℓ` on the universal elliptic curve
`y1CurveOver φ L h4L` over `AlgebraicClosure (Y1FunctionField K L)`. -/
@[expose] def y1VeluHeckeSubgroups {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4L : 4 ≤ L) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let Ω := AlgebraicClosure (Y1FunctionField K L)
    let _ : DecidableEq Ω := Classical.decEq Ω
    Finset (AddSubgroup ((y1CurveOver φ L h4L (Ω := Ω))⁄Ω).toAffine.Point) := by
  classical
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
  set FL := Y1FunctionField K L; set Ω := AlgebraicClosure FL
  let _ : DecidableEq Ω := Classical.decEq Ω
  set W := y1CurveOver φ L h4L (Ω := Ω)
  have _ : CharZero FL := charZero_y1FunctionField φ L h4L
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap FL Ω).injective
  have _ : W.IsElliptic := isElliptic_y1CurveOver φ L h4L
  have hℓΩ : ((ℓ : ℤ) : Ω) ≠ 0 := by
    have : (ℓ : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero; exact_mod_cast this
  set Tℓ := (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W.toAffine hℓΩ) 0).toFinset
  exact (Tℓ.erase 0).image (fun Q ↦ AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf _ Q))

/-- Every nonzero `ℓ`-torsion point `Q ∈ W[ℓ]` generates a cyclic order-`ℓ` subgroup belonging to
`y1VeluHeckeSubgroups φ L h4L hℓ`. -/
theorem mem_y1VeluHeckeSubgroups_of_zsmul {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ)
    [NeZero L] (h4L : 4 ≤ L) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let Ω := AlgebraicClosure (Y1FunctionField K L)
    let _ : DecidableEq Ω := Classical.decEq Ω
    let W := y1CurveOver φ L h4L (Ω := Ω)
    ∀ Q : W.toAffine.Point, Q ≠ 0 → (ℓ : ℤ) • Q = 0 →
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q) ∈
        y1VeluHeckeSubgroups φ L h4L hℓ := by
  classical
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
  set Ω := AlgebraicClosure (Y1FunctionField K L)
  let _ : DecidableEq Ω := Classical.decEq Ω
  dsimp only; intro Q hQne hQ0
  exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hQne, (Set.Finite.mem_toFinset _).mpr hQ0⟩)

private lemma zmultiples_props_of_prime_zsmul {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) {ℓ : ℕ} (hℓ : ℓ.Prime) {Q : G} (hQne : Q ≠ 0) (hQ0 : (ℓ : ℤ) • Q = 0) :
    Finite (AddSubgroup.zmultiples (e Q)) ∧
      Nat.card (AddSubgroup.zmultiples (e Q)) = ℓ ∧
      ∀ X ∈ AddSubgroup.zmultiples (e Q), (ℓ : ℤ) • e.symm X = 0 := by
  have hordQ : addOrderOf Q = ℓ := by
    have hdvd : addOrderOf Q ∣ ℓ := addOrderOf_dvd_of_nsmul_eq_zero (by rwa [← natCast_zsmul])
    rcases hℓ.eq_one_or_self_of_dvd _ hdvd with h1 | hself
    · exact absurd (by rw [← one_nsmul Q, ← h1, addOrderOf_nsmul_eq_zero]) hQne
    · exact hself
  have hord_eQ : addOrderOf (e Q) = ℓ := by
    rw [← AddEquiv.coe_toAddMonoidHom, addOrderOf_injective _ e.injective, hordQ]
  have hfin : Finite (AddSubgroup.zmultiples (e Q)) :=
    (Nat.card_pos_iff.mp (by rw [Nat.card_zmultiples, hord_eQ]; exact hℓ.pos)).2
  refine ⟨hfin, by rw [Nat.card_zmultiples, hord_eQ], fun X hX ↦ ?_⟩
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hX
  rw [map_zsmul, AddEquiv.symm_apply_apply, ← mul_zsmul, mul_comm, mul_zsmul, hQ0, zsmul_zero]

/-- Every subgroup `H ∈ y1VeluHeckeSubgroups φ L h4L hℓ` is finite of cardinality `ℓ` and consists
of `ℓ`-torsion points of `y1CurveOver φ L h4L`. -/
theorem mem_y1VeluHeckeSubgroups_props {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4L : 4 ≤ L) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let Ω := AlgebraicClosure (Y1FunctionField K L)
    let _ : DecidableEq Ω := Classical.decEq Ω
    let W := y1CurveOver φ L h4L (Ω := Ω)
    ∀ H ∈ y1VeluHeckeSubgroups φ L h4L hℓ,
      Finite H ∧ Nat.card H = ℓ ∧
        ∀ Q ∈ H, (ℓ : ℤ) • (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q = 0 := by
  intro _ _ _ W H hH
  classical
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hH
  obtain ⟨hQne, hQmem⟩ := Finset.mem_erase.mp hQ
  exact zmultiples_props_of_prime_zsmul (Affine.Point.equivBaseChangeSelf W.toAffine) hℓ hQne
    ((Set.Finite.mem_toFinset _).mp hQmem)

private lemma zmultiples_eq_of_prime_card {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) {ℓ : ℕ} (hℓ : ℓ.Prime) {K : AddSubgroup H} [Finite K] (hcard : Nat.card K = ℓ)
    {X : K} (hXne : X ≠ 0) (hX0 : (ℓ : ℤ) • e.symm X.1 = 0) :
    AddSubgroup.zmultiples (e (e.symm X.1)) = K := by
  have hle : AddSubgroup.zmultiples (e (e.symm X.1)) ≤ K := by
    rw [AddEquiv.apply_symm_apply]; exact AddSubgroup.zmultiples_le.mpr X.2
  have hordX : addOrderOf (e (e.symm X.1)) = ℓ := by
    rw [AddEquiv.apply_symm_apply]
    have hd : addOrderOf X.1 ∣ ℓ := addOrderOf_dvd_of_nsmul_eq_zero (by
      apply e.symm.injective; rw [map_nsmul, ← natCast_zsmul, hX0, map_zero])
    rcases hℓ.eq_one_or_self_of_dvd _ hd with h1 | hs
    · exact absurd (Subtype.ext (by
        rw [← one_nsmul X.1, ← h1, addOrderOf_nsmul_eq_zero]; rfl)) hXne
    · exact hs
  have _ : Finite (AddSubgroup.zmultiples (e (e.symm X.1))) :=
    (Nat.card_pos_iff.mp (by rw [Nat.card_zmultiples, hordX]; exact hℓ.pos)).2
  exact AddSubgroup.eq_of_le_of_card_ge hle (by rw [hcard, Nat.card_zmultiples, hordX])

/-- **Exact Membership Characterization of `y1VeluHeckeSubgroups`**: a subgroup `H` belongs to
`y1VeluHeckeSubgroups φ L h4L hℓ` if and only if it is a finite subgroup of `W[ℓ]` of prime
cardinality `ℓ` (equivalently, a cyclic order-`ℓ` subgroup of `W[ℓ]`). -/
theorem mem_y1VeluHeckeSubgroups_iff {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4L : 4 ≤ L) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let Ω := AlgebraicClosure (Y1FunctionField K L)
    let _ : DecidableEq Ω := Classical.decEq Ω
    let W := y1CurveOver φ L h4L (Ω := Ω)
    ∀ H : AddSubgroup (W⁄Ω).toAffine.Point,
      H ∈ y1VeluHeckeSubgroups φ L h4L hℓ ↔
        Finite H ∧ Nat.card H = ℓ ∧
          ∀ Q ∈ H, (ℓ : ℤ) • (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q = 0 := by
  classical
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
  set FL := Y1FunctionField K L; set Ω := AlgebraicClosure FL
  let _ : DecidableEq Ω := Classical.decEq Ω
  set W := y1CurveOver φ L h4L (Ω := Ω)
  set e := Affine.Point.equivBaseChangeSelf W.toAffine
  dsimp only; intro H
  refine ⟨mem_y1VeluHeckeSubgroups_props φ L h4L hℓ H, fun ⟨hfin, hcard, hkill⟩ ↦ ?_⟩
  let _ : Fintype H := Fintype.ofFinite H
  have hcardF : Fintype.card H = ℓ := by rwa [← Nat.card_eq_fintype_card]
  have _ : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.mp (hcardF.symm ▸ hℓ.one_lt)
  obtain ⟨X, hXne⟩ := exists_ne (0 : H)
  have hXe : e.symm X.1 ≠ 0 := fun h0 ↦
    hXne (Subtype.ext (e.symm.injective (by simpa using h0)))
  have hX0 : (ℓ : ℤ) • e.symm X.1 = 0 := hkill X.1 X.2
  rw [← zmultiples_eq_of_prime_card e hℓ hcard hXne hX0]
  exact mem_y1VeluHeckeSubgroups_of_zsmul φ L h4L hℓ (e.symm X.1) hXe hX0

/-- **Exact Cardinality of the Cyclic `ℓ`-Isogeny Hecke Family**: there are `ℓ + 1` cyclic
subgroups of order `ℓ` on `y1CurveOver φ L h4L`. -/
theorem card_y1VeluHeckeSubgroups {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4L : 4 ≤ L) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (y1VeluHeckeSubgroups φ L h4L hℓ).card = ℓ + 1 := by
  classical
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
  set FL := Y1FunctionField K L; set Ω := AlgebraicClosure FL
  let _ : DecidableEq Ω := Classical.decEq Ω
  set W := y1CurveOver φ L h4L (Ω := Ω)
  have _ : W.IsElliptic := isElliptic_y1CurveOver φ L h4L
  have _ : CharZero FL := charZero_y1FunctionField φ L h4L
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap FL Ω).injective
  have hℓΩ : ((ℓ : ℤ) : Ω) ≠ 0 := by
    have : (ℓ : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero; exact_mod_cast this
  set Tℓ := (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W.toAffine hℓΩ) 0).toFinset
  set e := Affine.Point.equivBaseChangeSelf W.toAffine
  set 𝒞 := y1VeluHeckeSubgroups φ L h4L hℓ
  have hfiber : ∀ H ∈ 𝒞, ((Tℓ.erase 0).filter
      fun Q ↦ AddSubgroup.zmultiples (e Q) = H).card = ℓ - 1 := fun H hH ↦ by
    obtain ⟨hfin, hcard, hkill⟩ := mem_y1VeluHeckeSubgroups_props φ L h4L hℓ H hH
    let _ : Fintype H := Fintype.ofFinite H
    have hcardF : Fintype.card H = ℓ := by rwa [← Nat.card_eq_fintype_card]
    have hfilt : (Tℓ.erase 0).filter (fun Q ↦ AddSubgroup.zmultiples (e Q) = H) =
        (Finset.univ.erase (0 : H)).image (fun X : H ↦ e.symm X.1) := by
      ext Q; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
        and_true, ne_eq]
      constructor
      · rintro ⟨⟨hQne, _⟩, hEq⟩
        have hmem : e Q ∈ H := by rw [← hEq]; exact AddSubgroup.mem_zmultiples (e Q)
        exact ⟨⟨e Q, hmem⟩, fun h0 ↦ hQne (e.injective (by
          simpa using congrArg Subtype.val h0)), by simp⟩
      · rintro ⟨X, hXne, rfl⟩
        have hXe : e.symm X.1 ≠ 0 := fun h0 ↦
          hXne (Subtype.ext (e.symm.injective (by simpa using h0)))
        have hX0 : (ℓ : ℤ) • e.symm X.1 = 0 := hkill X.1 X.2
        refine ⟨⟨hXe, (Set.Finite.mem_toFinset _).mpr hX0⟩,
          zmultiples_eq_of_prime_card e hℓ hcard hXne hX0⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (e.symm.injective h)),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardF]
  have hsum : (Tℓ.erase 0).card = ∑ H ∈ 𝒞,
      ((Tℓ.erase 0).filter fun Q ↦ AddSubgroup.zmultiples (e Q) = H).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext Q; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hQ ↦ ⟨AddSubgroup.zmultiples (e Q),
          mem_y1VeluHeckeSubgroups_of_zsmul φ L h4L hℓ Q (Finset.mem_erase.mp hQ).1
            ((Set.Finite.mem_toFinset _).mp (Finset.mem_erase.mp hQ).2), hQ, rfl⟩,
        fun ⟨_, _, hQ, _⟩ ↦ hQ⟩
    · intro H₁ _ H₂ _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem ((Set.Finite.mem_toFinset _).mpr (smul_zero _)),
    ← Nat.card_eq_card_finite_toFinset, W.toAffine.natCard_setOf_zsmul_eq_zero hℓΩ,
    Int.natAbs_natCast] at hsum
  have hfact : ℓ ^ 2 - 1 = (ℓ + 1) * (ℓ - 1) := by
    have := hℓ.one_lt; zify [show 1 ≤ ℓ ^ 2 by nlinarith, hℓ.one_le]; ring
  rw [hfact] at hsum
  exact (Nat.mul_right_cancel (by have := hℓ.one_lt; omega : 0 < ℓ - 1) hsum).symm

/-- **Vélu Cyclic-`ℓ`-Isogeny Hecke Point** `Y1CoordRing Ω L →ₐ[Ω] Ω` classifying the quotient
pointed curve `(W/H, φ_H(P))` for `H ∈ y1VeluHeckeSubgroups φ L h4L hℓ` (`ℓ ∤ L`). -/
@[expose] def y1VeluHeckeEval {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L] (h4L : 4 ≤ L)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hnd : ¬(ℓ ∣ L)) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let Ω := AlgebraicClosure (Y1FunctionField K L)
    y1VeluHeckeSubgroups φ L h4L hℓ → (Y1CoordRing Ω L →ₐ[Ω] Ω) := by
  classical
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
  set FL := Y1FunctionField K L; set Ω := AlgebraicClosure FL
  let _ : DecidableEq Ω := Classical.decEq Ω
  have _ : CharZero FL := charZero_y1FunctionField φ L h4L
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap FL Ω).injective
  set W := y1CurveOver φ L h4L (Ω := Ω)
  have _ : W.IsElliptic := isElliptic_y1CurveOver φ L h4L
  dsimp only; intro H
  have hprops := mem_y1VeluHeckeSubgroups_props φ L h4L hℓ H.1 H.2
  let _ : Finite H.1 := hprops.1
  have hordH : addOrderOf (veluImagePoint W H.1 (y1PointOver φ L h4L)) = L :=
    addOrderOf_veluImagePoint_of_coprime W H.1 (y1PointOver_addOrderOf φ L h4L)
      (by rw [hprops.2.1]; exact (hℓ.coprime_iff_not_dvd.mpr hnd).symm)
  have hmem : (⟨Affine.veluCurve W.toAffine H.1, veluImagePoint W H.1 (y1PointOver φ L h4L)⟩ :
      PointedWeierstrassCurve Ω).tateNormalFormCoeffs ∈
      PointedWeierstrassCurve.tateNormalFormExactOrder Ω L := by
    have hX : (⟨Affine.veluCurve W.toAffine H.1, veluImagePoint W H.1 (y1PointOver φ L h4L)⟩ :
        PointedWeierstrassCurve Ω) ∈ PointedWeierstrassCurve.exactOrder Ω L :=
      (PointedWeierstrassCurve.mem_exactOrder_iff _).mpr ⟨inferInstance, hordH⟩
    exact PointedWeierstrassCurve.tateNormalFormCoeffs_mem_tateNormalFormExactOrder h4L hX
  have hLΩ : IsUnit (L : Ω) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  exact (existsUnique_y1CoordRing_algHom_of_tateNormalFormExactOrder Ω L h4L hLΩ hmem).choose

/-- **Tate-Coefficient Characterization of `y1VeluHeckeEval`**: `y1VeluHeckeEval ... H` maps
`(y1CoordA, y1CoordB)` to `tateNormalFormCoeffs` of the Vélu quotient `(W / H, φ_H(P))`. -/
theorem y1VeluHeckeEval_tateCoeffs {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4L : 4 ≤ L) {ℓ : ℕ} (hℓ : ℓ.Prime) (hnd : ¬(ℓ ∣ L)) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let Ω := AlgebraicClosure (Y1FunctionField K L)
    let _ : DecidableEq Ω := Classical.decEq Ω
    let W := y1CurveOver φ L h4L (Ω := Ω)
    ∀ H : y1VeluHeckeSubgroups φ L h4L hℓ,
      let _ : Finite H.1 := (mem_y1VeluHeckeSubgroups_props φ L h4L hℓ H.1 H.2).1
      let _ : W.IsElliptic := isElliptic_y1CurveOver φ L h4L
      y1VeluHeckeEval φ L h4L hℓ hnd H (y1CoordA Ω L h4L) =
          (⟨Affine.veluCurve W.toAffine H.1,
            veluImagePoint W H.1 (y1PointOver φ L h4L)⟩ :
            PointedWeierstrassCurve Ω).tateNormalFormCoeffs.1 ∧
        y1VeluHeckeEval φ L h4L hℓ hnd H (y1CoordB Ω L h4L) =
          (⟨Affine.veluCurve W.toAffine H.1,
            veluImagePoint W H.1 (y1PointOver φ L h4L)⟩ :
            PointedWeierstrassCurve Ω).tateNormalFormCoeffs.2 := by
  classical
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
  set FL := Y1FunctionField K L
  have _ : CharZero FL := charZero_y1FunctionField φ L h4L
  set Ω := AlgebraicClosure FL
  let _ : DecidableEq Ω := Classical.decEq Ω
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap FL Ω).injective
  set W := y1CurveOver φ L h4L (Ω := Ω)
  have _ : W.IsElliptic := isElliptic_y1CurveOver φ L h4L
  dsimp only; intro H
  have hprops := mem_y1VeluHeckeSubgroups_props φ L h4L hℓ H.1 H.2
  let _ : Finite H.1 := hprops.1
  have hordH : addOrderOf (veluImagePoint W H.1 (y1PointOver φ L h4L)) = L :=
    addOrderOf_veluImagePoint_of_coprime W H.1 (y1PointOver_addOrderOf φ L h4L)
      (by rw [hprops.2.1]; exact (hℓ.coprime_iff_not_dvd.mpr hnd).symm)
  have hmem : (⟨Affine.veluCurve W.toAffine H.1, veluImagePoint W H.1 (y1PointOver φ L h4L)⟩ :
      PointedWeierstrassCurve Ω).tateNormalFormCoeffs ∈
      PointedWeierstrassCurve.tateNormalFormExactOrder Ω L := by
    have hX : (⟨Affine.veluCurve W.toAffine H.1, veluImagePoint W H.1 (y1PointOver φ L h4L)⟩ :
        PointedWeierstrassCurve Ω) ∈ PointedWeierstrassCurve.exactOrder Ω L :=
      (PointedWeierstrassCurve.mem_exactOrder_iff _).mpr ⟨inferInstance, hordH⟩
    exact PointedWeierstrassCurve.tateNormalFormCoeffs_mem_tateNormalFormExactOrder h4L hX
  have hLΩ : IsUnit (L : Ω) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  exact (existsUnique_y1CoordRing_algHom_of_tateNormalFormExactOrder Ω L h4L hLΩ hmem).choose_spec.1

private lemma cast_point_addOrderOf {F : Type} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) (P : W₁.toAffine.Point) :
    addOrderOf (cast (congrArg (fun V : WeierstrassCurve F ↦ V.toAffine.Point) h) P) =
      addOrderOf P := by subst h; rfl

private lemma cast_point_zsmul {F : Type} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) (a : ℤ) (P : W₁.toAffine.Point) :
    cast (congrArg (fun V : WeierstrassCurve F ↦ V.toAffine.Point) h) (a • P) =
      a • cast (congrArg (fun V : WeierstrassCurve F ↦ V.toAffine.Point) h) P := by subst h; rfl

private lemma cast_point_of_pointed_eq {F : Type} [Field F] {X Y : PointedWeierstrassCurve F}
    (h : X = Y) :
    cast (congrArg (fun V : WeierstrassCurve F ↦ V.toAffine.Point)
      (congrArg PointedWeierstrassCurve.curve h)) X.point = Y.point := by subst h; rfl

private lemma tateNormalForm_pointed_congr {F : Type} [Field F] {a₁ b₁ a₂ b₂ : F}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    PointedWeierstrassCurve.tateNormalForm a₁ hb₁ =
      PointedWeierstrassCurve.tateNormalForm a₂ hb₂ := by subst ha hb; rfl

private lemma eval_y1SiegelUnit_of_tateCoeffs {F : Type} [Field F] [DecidableEq F]
    {L : ℕ} [NeZero L] (h4L : 4 ≤ L) (hLF : IsUnit (L : F))
    (WH : WeierstrassCurve F) [WH.IsElliptic] (PH : WH.toAffine.Point) (hordH : addOrderOf PH = L)
    (ψH : Y1CoordRing F L →ₐ[F] F)
    (hψAB : ψH (y1CoordA F L h4L) =
        (⟨WH, PH⟩ : PointedWeierstrassCurve F).tateNormalFormCoeffs.1 ∧
      ψH (y1CoordB F L h4L) =
        (⟨WH, PH⟩ : PointedWeierstrassCurve F).tateNormalFormCoeffs.2)
    (c : ℕ) (hcL : Nat.Coprime c (6 * L)) (a : ℤ) (haL : ¬((L : ℤ) ∣ a))
    {xH yH : F} (hnsH : WH.toAffine.Nonsingular xH yH) (haPH : a • PH = .some xH yH hnsH)
    (hψH : IsUnit ((WH.ψ (c : ℕ)).evalEval xH yH)) :
    Units.map (ψH : Y1CoordRing F L →* F) (y1SiegelUnit F L h4L hLF c hcL a haL) =
      katoTheta WH c xH yH WH.isUnit_Δ hψH := by
  obtain ⟨hbH, CH, hCH⟩ := PointedWeierstrassCurve.exists_smul_eq_tateNormalForm ⟨WH, PH⟩
    (nsmul_ne_zero_of_lt_addOrderOf two_ne_zero (by rw [hordH]; omega))
    (nsmul_ne_zero_of_lt_addOrderOf three_ne_zero (by rw [hordH]; omega))
  set W' := WeierstrassCurve.tateNormalForm (ψH (y1CoordA F L h4L)) (ψH (y1CoordB F L h4L))
  have hb' : ψH (y1CoordB F L h4L) ≠ 0 := ((isUnit_y1CoordB F L h4L).map ψH).ne_zero
  set P' : W'.toAffine.Point := .some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero _ hb')
  have hCH' : CH • (⟨WH, PH⟩ : PointedWeierstrassCurve F) = ⟨W', P'⟩ := by
    have h1 := hCH.trans (tateNormalForm_pointed_congr hbH hb' hψAB.1.symm hψAB.2.symm)
    rwa [PointedWeierstrassCurve.tateNormalForm_def] at h1
  have hΔ' : IsUnit W'.Δ := by
    have h1 := (isUnit_tateNormalForm_y1Coord_Δ F L h4L).map ψH.toRingHom
    rwa [← WeierstrassCurve.map_Δ, WeierstrassCurve.map_tateNormalForm] at h1
  have _ : W'.IsElliptic := ⟨hΔ'⟩
  have hcW : CH • WH = W' := congrArg PointedWeierstrassCurve.curve hCH'
  have hpt : cast (congrArg (fun V : WeierstrassCurve F ↦ V.toAffine.Point) hcW)
      ((Affine.Point.equivVariableChange WH CH).symm PH) = P' :=
    cast_point_of_pointed_eq hCH'
  have hord' : addOrderOf P' = L := by
    rw [← hpt, cast_point_addOrderOf hcW, ← Affine.Point.coe_addEquivVariableChange_symm,
      ← AddEquiv.coe_toAddMonoidHom,
      addOrderOf_injective _ (Affine.Point.addEquivVariableChange WH CH).symm.injective, hordH]
  obtain ⟨xa', ya', hnsa', haP'⟩ := Affine.Point.exists_eq_some_of_ne_zero (by
    intro h0; exact haL (hord' ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0) : a • P' ≠ 0)
  have hψa' : IsUnit ((W'.ψ (c : ℕ)).evalEval xa' ya') := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hc0 := zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
      (zsmul_eq_zero_of_evalEval_ψ_eq_zero W' hnsa' c h0)
    rw [← haP', ← mul_zsmul] at hc0
    exact not_dvd_mul_of_coprime hcL haL (hord' ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr hc0)
  have hCaH : CH • (⟨WH, .some xH yH hnsH⟩ : PointedWeierstrassCurve F) =
      ⟨W', .some xa' ya' hnsa'⟩ := by
    apply PointedWeierstrassCurve.ext_cast hcW
    rw [PointedWeierstrassCurve.smul_point, ← haPH, ← haP',
      ← Affine.Point.coe_addEquivVariableChange_symm, map_zsmul,
      Affine.Point.coe_addEquivVariableChange_symm, cast_point_zsmul hcW, hpt]
  apply Units.ext
  change ψH (y1SiegelUnit F L h4L hLF c hcL a haL : Y1CoordRing F L) = _
  rw [eval_y1SiegelUnit_eq_katoTheta L h4L hLF ψH c hcL a haL xa' ya' hnsa' haP' hΔ' hψa']
  exact congrArg Units.val (katoTheta_eq_of_pointed_smul CH hnsH hnsa' hCaH
    (hcL.coprime_dvd_right (dvd_mul_right 6 L)) hψH hψa')

/-- **Single-Subgroup Vélu Hecke Siegel-Unit Evaluation**: for `H ∈ y1VeluHeckeSubgroups φ L h4L hℓ`
(`ℓ ∤ L`), `gcd(c, 6 L) = 1`, and `L ∤ a`, evaluating `y1SiegelUnit Ω L ... c a` along
`y1VeluHeckeEval ... H` equals `katoTheta` on the Vélu quotient curve `W / H` at `a • φ_H(P)`. -/
theorem y1VeluHeckeEval_siegelUnit {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4L : 4 ≤ L) {ℓ : ℕ} (hℓ : ℓ.Prime) (hnd : ¬(ℓ ∣ L)) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let FL := Y1FunctionField K L
    let _ : CharZero FL := charZero_y1FunctionField φ L h4L
    let Ω := AlgebraicClosure FL
    let _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap FL Ω).injective
    let _ : DecidableEq Ω := Classical.decEq Ω
    let W := y1CurveOver φ L h4L (Ω := Ω)
    have hLΩ : IsUnit (L : Ω) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
    ∀ (H : y1VeluHeckeSubgroups φ L h4L hℓ) (c : ℕ) (hcL : Nat.Coprime c (6 * L))
      (a : ℤ) (haL : ¬((L : ℤ) ∣ a)),
      let _ : Finite H.1 := (mem_y1VeluHeckeSubgroups_props φ L h4L hℓ H.1 H.2).1
      let _ : W.IsElliptic := isElliptic_y1CurveOver φ L h4L
      let WH := Affine.veluCurve W.toAffine H.1
      let PH := veluImagePoint W H.1 (y1PointOver φ L h4L)
      ∀ (xH yH : Ω) (hnsH : WH.toAffine.Nonsingular xH yH),
        a • PH = .some xH yH hnsH →
        ∀ (hψH : IsUnit ((WH.ψ (c : ℕ)).evalEval xH yH)),
          Units.map (y1VeluHeckeEval φ L h4L hℓ hnd H : Y1CoordRing Ω L →* Ω)
              (y1SiegelUnit Ω L h4L hLΩ c hcL a haL) =
            katoTheta WH c xH yH WH.isUnit_Δ hψH := by
  intro _ _ _ _ _ _ W hLΩ H c hcL a haL _ _ WH PH xH yH hnsH haPH hψH
  have hprops := mem_y1VeluHeckeSubgroups_props φ L h4L hℓ H.1 H.2
  have hordH : addOrderOf PH = L :=
    addOrderOf_veluImagePoint_of_coprime W H.1 (y1PointOver_addOrderOf φ L h4L)
      (by rw [hprops.2.1]; exact (hℓ.coprime_iff_not_dvd.mpr hnd).symm)
  exact eval_y1SiegelUnit_of_tateCoeffs h4L hLΩ WH PH hordH (y1VeluHeckeEval φ L h4L hℓ hnd H)
    (y1VeluHeckeEval_tateCoeffs φ L h4L hℓ hnd H) c hcL a haL hnsH haPH hψH

private lemma veluQuotient_eval_y1SiegelUnit_eq_prod_katoTheta {F : Type} [Field F] [IsAlgClosed F]
    [DecidableEq F] [CharZero F] {L ℓ : ℕ} [NeZero L] (h4L : 4 ≤ L) (hLF : IsUnit (L : F))
    (hcop : Nat.Coprime ℓ L) (c : ℕ) (hc : Nat.Coprime c (6 * (L * ℓ))) (hcF : (c : F) ≠ 0)
    (a : ℤ) (haL : ¬((L : ℤ) ∣ a)) (W : WeierstrassCurve F) [W.IsElliptic]
    (P : W.toAffine.Point) (hordP : addOrderOf P = L) {xa ya : F}
    (hnsa : W.toAffine.Nonsingular xa ya) (haP : a • P = .some xa ya hnsa)
    (H : AddSubgroup (W⁄F).toAffine.Point) [Finite H] (hcard : Nat.card H = ℓ)
    (hkill : ∀ Q ∈ H, (ℓ : ℤ) • (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q = 0)
    (ψH : Y1CoordRing F L →ₐ[F] F)
    (hψAB : ψH (y1CoordA F L h4L) =
        (⟨Affine.veluCurve W.toAffine H, veluImagePoint W H P⟩ :
          PointedWeierstrassCurve F).tateNormalFormCoeffs.1 ∧
      ψH (y1CoordB F L h4L) =
        (⟨Affine.veluCurve W.toAffine H, veluImagePoint W H P⟩ :
          PointedWeierstrassCurve F).tateNormalFormCoeffs.2)
    (hψ_Q : ∀ Q : W.toAffine.Point, (ℓ : ℤ) • Q = 0 →
      IsUnit ((W.ψ (c : ℕ)).evalEval (Affine.Point.xCoord (.some xa ya hnsa + Q))
        (Affine.Point.yCoord (.some xa ya hnsa + Q)))) :
    let _ : Fintype H := Fintype.ofFinite H
    have hcL : Nat.Coprime c (6 * L) :=
      hc.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
    Units.map (ψH : Y1CoordRing F L →* F) (y1SiegelUnit F L h4L hLF c hcL a haL) =
      ∏ Q : H, katoTheta W c
        (Affine.Point.xCoord (.some xa ya hnsa +
          (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q.1))
        (Affine.Point.yCoord (.some xa ya hnsa +
          (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q.1))
        W.isUnit_Δ (hψ_Q _ (hkill Q.1 Q.2)) := by
  let _ : Fintype H := Fintype.ofFinite H
  have hcL : Nat.Coprime c (6 * L) := hc.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
  dsimp only
  set e := Affine.Point.equivBaseChangeSelf W.toAffine
  have hnot : e (.some xa ya hnsa) ∉ H := fun hmem ↦ by
    have h0 : ((ℓ : ℤ) * a) • P = 0 := by
      rw [mul_zsmul, haP]; have := hkill _ hmem; rwa [AddEquiv.symm_apply_apply] at this
    have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0; rw [hordP] at hd
    exact haL ((Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_left hd)
  set WH := Affine.veluCurve W.toAffine H
  set PH := veluImagePoint W H P
  have hordH : addOrderOf PH = L := addOrderOf_veluImagePoint_of_coprime W H hordP
    (by rw [hcard]; exact hcop.symm)
  have haPH_eq : a • PH = .some (veluImageX W.toAffine H (.some xa ya hnsa))
      (veluImageY W.toAffine H (.some xa ya hnsa))
      (nonsingular_veluImage W.toAffine H hnsa hnot) := by
    dsimp only [PH]; rw [← map_zsmul, haP]
    exact (veluImagePoint_eq_toPointHom W H (.some xa ya hnsa)).trans
      (veluIsogeny_toPointHom_some W.toAffine H hnsa hnot)
  have hψH : IsUnit ((WH.ψ (c : ℕ)).evalEval (veluImageX W.toAffine H (.some xa ya hnsa))
      (veluImageY W.toAffine H (.some xa ya hnsa))) := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hc0 := zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
      (zsmul_eq_zero_of_evalEval_ψ_eq_zero WH (nonsingular_veluImage W.toAffine H hnsa hnot) c h0)
    rw [← haPH_eq, ← mul_zsmul] at hc0
    have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hc0; rw [hordH] at hd
    exact not_dvd_mul_of_coprime hcL haL hd
  have hθH := katoTheta_veluIsogeny_norm W H (by norm_num)
    (by rw [hcard]; exact hc.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_left ℓ L)))
    hcF hnsa hnot (fun Q ↦ hψ_Q (e.symm Q.1) (hkill Q.1 Q.2)) hψH
  rw [hθH]
  exact eval_y1SiegelUnit_of_tateCoeffs h4L hLF WH PH hordH ψH hψAB c hcL a haL
    (nonsingular_veluImage W.toAffine H hnsa hnot) haPH_eq hψH

private lemma prod_cyclicSubgroups_velu {G H M : Type*} [AddCommGroup G] [AddCommGroup H]
    [CommMonoid M] [DecidableEq G] (e : G ≃+ H) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (Tℓ : Finset G) (hTℓ : ∀ Q, Q ∈ Tℓ ↔ (ℓ : ℤ) • Q = 0)
    (𝒞 : Finset (AddSubgroup H))
    (hmem_𝒞 : ∀ Q ∈ Tℓ.erase 0, AddSubgroup.zmultiples (e Q) ∈ 𝒞)
    (h𝒞_props : ∀ K ∈ 𝒞, Finite K ∧ Nat.card K = ℓ ∧ ∀ X ∈ K, (ℓ : ℤ) • e.symm X = 0)
    (f : G → M) (g : 𝒞 → M)
    (hg : ∀ K : 𝒞, let _ : Fintype K.1 := @Fintype.ofFinite K.1 (h𝒞_props K.1 K.2).1
      g K = ∏ X : K.1, f (e.symm X.1)) :
    ∏ K : 𝒞, g K = (f 0) ^ 𝒞.card * ∏ Q ∈ Tℓ.erase 0, f Q := by
  classical
  have h1 : ∀ K : 𝒞, g K =
      f 0 * ∏ Q ∈ (Tℓ.erase 0).filter (fun Q ↦ AddSubgroup.zmultiples (e Q) = K.1), f Q := by
    intro K
    have hpr := h𝒞_props K.1 K.2
    let _ : Fintype K.1 := @Fintype.ofFinite K.1 hpr.1
    rw [hg K, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : K.1))]
    congr 1
    · simp only [ZeroMemClass.coe_zero, map_zero]
    · refine Finset.prod_bij (fun X _ ↦ e.symm X.1) (fun X hX ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext (e.symm.injective h)) (fun Q hQ ↦ ?_) (fun _ _ ↦ rfl)
      · have hXne : X ≠ 0 := (Finset.mem_erase.mp hX).1
        have hXe : e.symm X.1 ≠ 0 := fun h0 ↦
          hXne (Subtype.ext (e.symm.injective (by simpa using h0)))
        have hX0 := hpr.2.2 X.1 X.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hXe, (hTℓ _).mpr hX0⟩,
          zmultiples_eq_of_prime_card e hℓ hpr.2.1 hXne hX0⟩
      · obtain ⟨hQer, hQeq⟩ := Finset.mem_filter.mp hQ
        have hQne := (Finset.mem_erase.mp hQer).1
        have hmem : e Q ∈ K.1 := by rw [← hQeq]; exact AddSubgroup.mem_zmultiples (e Q)
        exact ⟨⟨e Q, hmem⟩, Finset.mem_erase.mpr ⟨fun h0 ↦ hQne (e.injective (by
          simpa using congrArg Subtype.val h0)), Finset.mem_univ _⟩, by simp⟩
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  congr 1
  rw [Finset.prod_coe_sort 𝒞
    (fun K ↦ ∏ Q ∈ (Tℓ.erase 0).filter (fun Q ↦ AddSubgroup.zmultiples (e Q) = K), f Q),
    ← Finset.prod_biUnion]
  · congr 1; ext Q; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hQ, _⟩ ↦ hQ, fun hQ ↦ ⟨AddSubgroup.zmultiples (e Q), hmem_𝒞 Q hQ, hQ, rfl⟩⟩
  · intro H₁ _ H₂ _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)

private lemma veluHecke_siegelUnit_prod_abstract {F : Type} [Field F] [IsAlgClosed F]
    [DecidableEq F] [CharZero F] {L ℓ : ℕ} [NeZero L] (h4L : 4 ≤ L) (hLF : IsUnit (L : F))
    (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L) (c : ℕ) (hc : Nat.Coprime c (6 * (L * ℓ)))
    (hcL : Nat.Coprime c (6 * L)) (a : ℤ) (haL : ¬((L : ℤ) ∣ a))
    (W : WeierstrassCurve F) [W.IsElliptic] (P : W.toAffine.Point) (hordP : addOrderOf P = L)
    {xa ya xℓa yℓa : F} (hnsa : W.toAffine.Nonsingular xa ya) (haP : a • P = .some xa ya hnsa)
    (hnsℓa : W.toAffine.Nonsingular xℓa yℓa) (hℓaP : ((ℓ : ℤ) * a) • P = .some xℓa yℓa hnsℓa)
    (𝒞 : Finset (AddSubgroup (W⁄F).toAffine.Point)) (h𝒞_card : 𝒞.card = ℓ + 1)
    (hmem_𝒞 : ∀ Q : W.toAffine.Point, Q ≠ 0 → (ℓ : ℤ) • Q = 0 →
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q) ∈ 𝒞)
    (h𝒞_props : ∀ H ∈ 𝒞, Finite H ∧ Nat.card H = ℓ ∧
      ∀ Q ∈ H, (ℓ : ℤ) • (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q = 0)
    (ev : 𝒞 → (Y1CoordRing F L →ₐ[F] F))
    (hev_tate : ∀ H : 𝒞,
      let _ : Finite H.1 := (h𝒞_props H.1 H.2).1
      ev H (y1CoordA F L h4L) =
          (⟨Affine.veluCurve W.toAffine H.1, veluImagePoint W H.1 P⟩ :
            PointedWeierstrassCurve F).tateNormalFormCoeffs.1 ∧
        ev H (y1CoordB F L h4L) =
          (⟨Affine.veluCurve W.toAffine H.1, veluImagePoint W H.1 P⟩ :
            PointedWeierstrassCurve F).tateNormalFormCoeffs.2) :
    ∃ (hψa : IsUnit ((W.ψ (c : ℕ)).evalEval xa ya))
      (hψℓa : IsUnit ((W.ψ (c : ℕ)).evalEval xℓa yℓa)),
      ∏ H : 𝒞, Units.map (ev H : Y1CoordRing F L →* F)
          (y1SiegelUnit F L h4L hLF c hcL a haL) =
        (katoTheta W c xa ya W.isUnit_Δ hψa) ^ ℓ * katoTheta W c xℓa yℓa W.isUnit_Δ hψℓa := by
  classical
  have hℓF : ((ℓ : ℤ) : F) ≠ 0 := by
    have : (ℓ : F) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero; exact_mod_cast this
  have hcF : (c : F) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hc; have := hℓ.pos; omega
  set Tℓ := (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W.toAffine hℓF) 0).toFinset
  have hTℓ : ∀ Q, Q ∈ Tℓ ↔ (ℓ : ℤ) • Q = 0 := fun _ ↦ Set.Finite.mem_toFinset _
  set e := Affine.Point.equivBaseChangeSelf W.toAffine
  have hℓa_not : ¬((L : ℤ) ∣ (ℓ : ℤ) * a) := fun h ↦ haL
    ((Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_left h)
  have hℓ_smul : (ℓ : ℤ) • Affine.Point.some (W' := W.toAffine) xa ya hnsa =
      .some xℓa yℓa hnsℓa := by rw [← haP, ← mul_zsmul, hℓaP]
  have hψ_Q' : ∀ Q : W.toAffine.Point, (ℓ : ℤ) • Q = 0 → IsUnit ((W.ψ (c : ℕ)).evalEval
      (Affine.Point.xCoord (.some xa ya hnsa + Q))
      (Affine.Point.yCoord (.some xa ya hnsa + Q))) := fun Q hQ ↦
    isUnit_evalEval_ψ_translate hcL hℓa_not hordP hℓaP hℓ_smul hQ
  have hψ_Q : ∀ Q ∈ Tℓ, IsUnit ((W.ψ (c : ℕ)).evalEval
      (Affine.Point.xCoord (.some xa ya hnsa + Q))
      (Affine.Point.yCoord (.some xa ya hnsa + Q))) := fun Q hQ ↦ hψ_Q' Q ((hTℓ Q).mp hQ)
  have h0T : (0 : W.toAffine.Point) ∈ Tℓ := (hTℓ 0).mpr (smul_zero _)
  have hψa : IsUnit ((W.ψ (c : ℕ)).evalEval xa ya) := by
    have h := hψ_Q 0 h0T; rwa [add_zero, Affine.Point.xCoord_some, Affine.Point.yCoord_some] at h
  have hψℓa : IsUnit ((W.ψ (c : ℕ)).evalEval xℓa yℓa) := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hc0 := zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
      (zsmul_eq_zero_of_evalEval_ψ_eq_zero W hnsℓa c h0)
    rw [← hℓaP, ← mul_zsmul] at hc0
    have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hc0; rw [hordP] at hd
    exact not_dvd_mul_of_coprime hcL hℓa_not hd
  let f : W.toAffine.Point → Fˣ := fun Q ↦ if hQ : Q ∈ Tℓ then
    katoTheta W c (Affine.Point.xCoord (.some xa ya hnsa + Q))
      (Affine.Point.yCoord (.some xa ya hnsa + Q)) W.isUnit_Δ (hψ_Q Q hQ) else 1
  have hf0 : f 0 = katoTheta W c xa ya W.isUnit_Δ hψa := by
    simp only [f, h0T, ↓reduceDIte, add_zero, Affine.Point.xCoord_some, Affine.Point.yCoord_some]
  have hprod_eq := prod_cyclicSubgroups_velu e hℓ Tℓ hTℓ 𝒞
    (fun Q hQ ↦ hmem_𝒞 Q (Finset.mem_erase.mp hQ).1 ((hTℓ Q).mp (Finset.mem_erase.mp hQ).2))
    h𝒞_props f
    (fun H ↦ Units.map (ev H : Y1CoordRing F L →* F) (y1SiegelUnit F L h4L hLF c hcL a haL))
    (fun H ↦ by
      have hpr := h𝒞_props H.1 H.2
      let _ : Finite H.1 := hpr.1
      rw [veluQuotient_eval_y1SiegelUnit_eq_prod_katoTheta h4L hLF hcop c hc hcF a haL W P
        hordP hnsa haP H.1 hpr.2.1 hpr.2.2 (ev H) (hev_tate H) hψ_Q']
      refine Finset.prod_congr rfl fun Q _ ↦ ?_
      have hmemT : e.symm Q.1 ∈ Tℓ := (hTℓ _).mpr (hpr.2.2 Q.1 Q.2)
      simp only [f, hmemT, ↓reduceDIte]; rfl)
  have hTℓ_prod : ∏ Q ∈ Tℓ, f Q = katoTheta W c xℓa yℓa W.isUnit_Δ hψℓa := by
    rw [← katoTheta_mulByInt_norm W (by norm_num) (by exact_mod_cast hℓF)
      (hc.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_left ℓ L))) hcF Tℓ hTℓ hnsa hnsℓa hℓ_smul
      hψ_Q hψℓa, ← Finset.prod_coe_sort]
    exact Finset.prod_congr rfl fun Q _ ↦ by simp only [f, Q.2, ↓reduceDIte]
  refine ⟨hψa, hψℓa, ?_⟩
  rw [hprod_eq, h𝒞_card, pow_succ, mul_assoc, Finset.mul_prod_erase Tℓ f h0T, hTℓ_prod, hf0]

/-- **Vélu Cyclic-`ℓ`-Isogeny Hecke Correspondence Product for Algebraic Siegel Units**
(Kato, Prop. 2.4 & §3): for `ℓ` prime, `ℓ ∤ L`, `gcd(c, 6 L ℓ) = 1`, `L ∤ a`, and
`v_ℓ = ℓ ∈ (ZMod L)ˣ`,
`∏_{H ∈ 𝒞_ℓ} ev_H({}_c g_{L, a}) = ι({}_c g_{L, a})^ℓ · ι(⟨ℓ⟩^*({}_c g_{L, a}))` in `Ωˣ`. -/
theorem y1VeluHeckeEval_siegelUnit_prod {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4L : 4 ≤ L) {ℓ : ℕ} (hℓ : ℓ.Prime) (hnd : ¬(ℓ ∣ L))
    (c : ℕ) (hc : Nat.Coprime c (6 * (L * ℓ))) (a : ℤ) (haL : ¬((L : ℤ) ∣ a)) :
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    let _ : CharZero (Y1FunctionField K L) := charZero_y1FunctionField φ L h4L
    let Ω := AlgebraicClosure (Y1FunctionField K L)
    let _ : CharZero Ω := charZero_of_injective_algebraMap
      (algebraMap (Y1FunctionField K L) Ω).injective
    have hLΩ : IsUnit (L : Ω) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
    have hcL : Nat.Coprime c (6 * L) :=
      hc.coprime_dvd_right (mul_dvd_mul_left 6 (dvd_mul_right L ℓ))
    let vℓ : (ZMod L)ˣ := ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hnd)
    ∏ H : y1VeluHeckeSubgroups φ L h4L hℓ,
        Units.map (y1VeluHeckeEval φ L h4L hℓ hnd H : Y1CoordRing Ω L →* Ω)
          (y1SiegelUnit Ω L h4L hLΩ c hcL a haL) =
      (Units.map (algebraMap (Y1FunctionField K L) Ω : Y1FunctionField K L →* Ω)
          (y1SiegelUnitField φ L h4L c hcL a haL)) ^ ℓ *
        Units.map (algebraMap (Y1FunctionField K L) Ω : Y1FunctionField K L →* Ω)
          (Units.map ((y1FunctionFieldDiamondAut φ L h4L vℓ).toRingHom :
              Y1FunctionField K L →* Y1FunctionField K L)
            (y1SiegelUnitField φ L h4L c hcL a haL)) := by
  intro _ _ Ω _ hLΩ hcL vℓ
  let _ : DecidableEq Ω := Classical.decEq Ω
  let W := y1CurveOver φ L h4L (Ω := Ω)
  let P := y1PointOver φ L h4L (Ω := Ω)
  have _ : W.IsElliptic := isElliptic_y1CurveOver φ L h4L
  have hordP : addOrderOf P = L := y1PointOver_addOrderOf φ L h4L
  have hLP0 : L • P = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hordP.dvd
  have hcop : Nat.Coprime ℓ L := hℓ.coprime_iff_not_dvd.mpr hnd
  have hℓa_not : ¬((L : ℤ) ∣ (ℓ : ℤ) * a) := fun h ↦ haL
    ((Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_left h)
  obtain ⟨xa, ya, hnsa, haP⟩ := Affine.Point.exists_eq_some_of_ne_zero (by
    intro h0; have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0; rw [hordP] at hd; exact haL hd :
      a • P ≠ 0)
  obtain ⟨xℓa, yℓa, hnsℓa, hℓaP⟩ := Affine.Point.exists_eq_some_of_ne_zero (by
    intro h0; have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0; rw [hordP] at hd
    exact hℓa_not hd : ((ℓ : ℤ) * a) • P ≠ 0)
  have hvℓ_pt : ((vℓ.val.val : ℤ) * a) • P = .some xℓa yℓa hnsℓa := by
    have hdiv := Nat.div_add_mod ℓ L
    have hmod : (vℓ.val.val : ℤ) = ((ℓ % L : ℕ) : ℤ) := by simp [vℓ, ZMod.val_natCast]
    have heq : ((ℓ : ℤ) * a) = (vℓ.val.val : ℤ) * a + (((ℓ / L : ℕ) : ℤ) * a) * (L : ℤ) := by
      rw [hmod]; have hcast : (L : ℤ) * ((ℓ / L : ℕ) : ℤ) + ((ℓ % L : ℕ) : ℤ) = (ℓ : ℤ) := by
        exact_mod_cast hdiv
      linear_combination -a * hcast
    have hzero : ((((ℓ / L : ℕ) : ℤ) * a) * (L : ℤ)) • P = 0 := by
      rw [mul_zsmul, natCast_zsmul, hLP0, zsmul_zero]
    rw [← hℓaP, heq, add_zsmul, hzero, add_zero]
  obtain ⟨hψa, hψℓa, hprod⟩ := veluHecke_siegelUnit_prod_abstract h4L hLΩ hℓ hcop c hc hcL a haL
    W P hordP hnsa haP hnsℓa hℓaP (y1VeluHeckeSubgroups φ L h4L hℓ)
    (card_y1VeluHeckeSubgroups φ L h4L hℓ)
    (fun Q hQne hQ0 ↦ mem_y1VeluHeckeSubgroups_of_zsmul φ L h4L hℓ Q hQne hQ0)
    (fun H hH ↦ mem_y1VeluHeckeSubgroups_props φ L h4L hℓ H hH)
    (y1VeluHeckeEval φ L h4L hℓ hnd)
    (fun H ↦ y1VeluHeckeEval_tateCoeffs φ L h4L hℓ hnd H)
  rw [hprod]; apply Units.ext
  rw [y1SiegelUnitField_diamond_pullback φ L h4L vℓ c hcL a haL]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_ofClass]
  rw [y1SiegelUnitField_eval_algClosure φ L h4L c hcL a haL xa ya hnsa haP hψa,
    y1SiegelUnitField_eval_algClosure φ L h4L c hcL _ _ xℓa yℓa hnsℓa hvℓ_pt hψℓa]

private lemma smoothedCuspOrder_eq (L c : ℕ) (a : ℤ) :
    smoothedCuspOrder L c a =
      (L : ℝ) * (((c : ℝ) ^ 2 * periodicBernoulliQuad ((a : ℝ) / (L : ℝ)) -
        periodicBernoulliQuad (((c : ℤ) * a : ℤ) / (L : ℝ))) / 2) := rfl

/-- **Raabe Wild Cusp-Order Norm Compatibility** (`SiegelUnitDistribution`): for `L ≥ 1`, `m ≥ 1`,
and `gcd(c, m) = 1`, `∑_{r < m} smoothedCuspOrder (L * m) c (a + r L) = smoothedCuspOrder L c a`. -/
theorem smoothedCuspOrder_raabe_wild {L m c : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m)
    (hcm : Nat.Coprime c m) (a : ℤ) :
    ∑ r ∈ Finset.range m, smoothedCuspOrder (L * m) c (a + (r : ℤ) * (L : ℤ)) =
      smoothedCuspOrder L c a := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hsum1 : ∑ r ∈ Finset.range m,
      periodicBernoulliQuad (((a + (r : ℤ) * (L : ℤ) : ℤ) : ℝ) / ((L * m : ℕ) : ℝ)) =
      periodicBernoulliQuad ((a : ℝ) / (L : ℝ)) / (m : ℝ) := by
    rw [← periodicBernoulliQuad_raabe hm ((a : ℝ) / (L : ℝ))]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg periodicBernoulliQuad ?_
    push_cast; field_simp [hL0, hm0]
  have hsum2 : ∑ r ∈ Finset.range m,
      periodicBernoulliQuad ((((c : ℤ) * (a + (r : ℤ) * (L : ℤ)) : ℤ) : ℝ) / ((L * m : ℕ) : ℝ)) =
      periodicBernoulliQuad ((((c : ℤ) * a : ℤ) : ℝ) / (L : ℝ)) / (m : ℝ) := by
    let _ : NeZero m := ⟨by omega⟩
    let u : (ZMod m)ˣ := ZMod.unitOfCoprime c hcm
    have hperm : ∑ r ∈ Finset.range m,
        periodicBernoulliQuad ((((c : ℤ) * a : ℤ) / (L : ℝ) + ((c * r : ℕ) : ℝ)) / (m : ℝ)) =
        ∑ r ∈ Finset.range m,
          periodicBernoulliQuad ((((c : ℤ) * a : ℤ) / (L : ℝ) + (r : ℝ)) / (m : ℝ)) := by
      refine Finset.sum_bij (fun r _ ↦ (c * r) % m)
        (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
        (fun r₁ hr₁ r₂ hr₂ h ↦ by
          have hz : ((u : ZMod m) * (r₁ : ZMod m)) = (u : ZMod m) * (r₂ : ZMod m) := by
            have := congrArg (Nat.cast (R := ZMod m)) h
            simpa [u, ZMod.natCast_mod, Nat.cast_mul] using this
          have := congrArg ZMod.val (u.isUnit.mul_left_cancel hz)
          rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₁),
            ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₂)] at this)
        (fun s hs ↦ ⟨((u⁻¹ : (ZMod m)ˣ).val * (s : ZMod m)).val,
          Finset.mem_range.mpr (ZMod.val_lt _), by
          have h1 : (((c * ((u⁻¹ : (ZMod m)ˣ).val * (s : ZMod m)).val) % m : ℕ) : ZMod m) =
              (s : ZMod m) := by
            rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc]
            have : (c : ZMod m) * (u⁻¹ : (ZMod m)ˣ).val = 1 := by simp [u]
            rw [this, one_mul]
          have := congrArg ZMod.val h1
          rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
            ZMod.val_natCast_of_lt (Finset.mem_range.mp hs)] at this⟩)
        (fun r _ ↦ by
          have hdiv := Nat.div_add_mod (c * r) m
          have hsh : ((((c : ℤ) * a : ℤ) : ℝ) / (L : ℝ) + ((c * r : ℕ) : ℝ)) / (m : ℝ) =
              ((((c : ℤ) * a : ℤ) : ℝ) / (L : ℝ) + (((c * r) % m : ℕ) : ℝ)) / (m : ℝ) +
                (((c * r / m : ℕ) : ℤ) : ℝ) := by
            have hc : (c : ℝ) * (r : ℝ) = (m : ℝ) * ((c * r / m : ℕ) : ℝ) +
                (((c * r) % m : ℕ) : ℝ) := by exact_mod_cast hdiv.symm
            rw [Int.cast_natCast, Nat.cast_mul, hc]; field_simp [hm0]; ring
          rw [hsh, periodicBernoulliQuad_add_int])
    rw [← periodicBernoulliQuad_raabe hm ((((c : ℤ) * a : ℤ) : ℝ) / (L : ℝ)), ← hperm]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg periodicBernoulliQuad ?_
    push_cast; field_simp [hL0, hm0]
  simp only [smoothedCuspOrder_eq, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib,
    hsum1, hsum2]
  push_cast; field_simp [hm0]

/-- **Raabe Tame Cusp-Order Norm Compatibility** (`SiegelUnitDistribution`): for `ℓ` prime,
`ℓ ∤ L`, `gcd(c, ℓ) = 1`, splitting off the unique `r₀ < ℓ` with `ℓ ∣ a + r₀ L` leaves
`smoothedCuspOrder L c a - ℓ * smoothedCuspOrder L c ((a + r₀ L) / ℓ)`. -/
theorem smoothedCuspOrder_raabe_tame {L ℓ c : ℕ} (hL : 1 ≤ L) (hℓ : ℓ.Prime)
    (hnd : ¬(ℓ ∣ L)) (hcℓ : Nat.Coprime c ℓ) (a : ℤ) :
    ∃ r₀ ∈ Finset.range ℓ,
      ((ℓ : ℤ) ∣ a + (r₀ : ℤ) * (L : ℤ)) ∧
      ∑ r ∈ (Finset.range ℓ).erase r₀, smoothedCuspOrder (L * ℓ) c (a + (r : ℤ) * (L : ℤ)) =
        smoothedCuspOrder L c a -
          (ℓ : ℝ) * smoothedCuspOrder L c ((a + (r₀ : ℤ) * (L : ℤ)) / (ℓ : ℤ)) := by
  let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let uL : (ZMod ℓ)ˣ := ZMod.unitOfCoprime L (hℓ.coprime_iff_not_dvd.mpr hnd).symm
  set r₀ : ℕ := (-(a : ZMod ℓ) * (uL⁻¹ : (ZMod ℓ)ˣ).val).val
  have hr₀ : r₀ ∈ Finset.range ℓ := Finset.mem_range.mpr (ZMod.val_lt _)
  have hdvd : (ℓ : ℤ) ∣ a + (r₀ : ℤ) * (L : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [show (r₀ : ZMod ℓ) = -(a : ZMod ℓ) * (uL⁻¹ : (ZMod ℓ)ˣ).val from ZMod.natCast_zmod_val _,
      mul_assoc, show (uL⁻¹ : (ZMod ℓ)ˣ).val * (L : ZMod ℓ) = 1 by simp [uL],
      mul_one, add_neg_cancel]
  refine ⟨r₀, hr₀, hdvd, ?_⟩
  have hwild := smoothedCuspOrder_raabe_wild hL hℓ.one_le hcℓ a
  rw [← Finset.add_sum_erase _ _ hr₀] at hwild
  have hterm : smoothedCuspOrder (L * ℓ) c (a + (r₀ : ℤ) * (L : ℤ)) =
      (ℓ : ℝ) * smoothedCuspOrder L c ((a + (r₀ : ℤ) * (L : ℤ)) / (ℓ : ℤ)) := by
    obtain ⟨b, hb⟩ := hdvd
    have hdiv_eq : (a + (r₀ : ℤ) * (L : ℤ)) / (ℓ : ℤ) = b := by
      rw [hb, Int.mul_ediv_cancel_left _ (by exact_mod_cast hℓ.ne_zero)]
    have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
    rw [hdiv_eq, hb]; simp only [smoothedCuspOrder_eq]
    have h1 : (((ℓ : ℤ) * b : ℤ) : ℝ) / ((L * ℓ : ℕ) : ℝ) = (b : ℝ) / (L : ℝ) := by
      push_cast; field_simp [hL0, hℓ0]
    have h2 : (((c : ℤ) * ((ℓ : ℤ) * b) : ℤ) : ℝ) / ((L * ℓ : ℕ) : ℝ) =
        (((c : ℤ) * b : ℤ) : ℝ) / (L : ℝ) := by
      push_cast; field_simp [hL0, hℓ0]
    rw [h1, h2]; push_cast; ring
  linarith

/-- **Smoothing-Factor Compatibility on `smoothedCuspOrder`**: matches
`y1SiegelUnit_smoothing_compat` at the cusp-order level. -/
theorem smoothedCuspOrder_smoothing_compat (L c₁ c₂ : ℕ) (a : ℤ) :
    (c₂ : ℝ) ^ 2 * smoothedCuspOrder L c₁ a - smoothedCuspOrder L c₁ ((c₂ : ℤ) * a) =
      (c₁ : ℝ) ^ 2 * smoothedCuspOrder L c₂ a - smoothedCuspOrder L c₂ ((c₁ : ℤ) * a) := by
  simp only [smoothedCuspOrder_eq,
    show (c₁ : ℤ) * ((c₂ : ℤ) * a) = (c₂ : ℤ) * ((c₁ : ℤ) * a) by ring]
  ring

end VeluHeckeAndCuspOrder

end PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

end
