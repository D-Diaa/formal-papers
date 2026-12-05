/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.Algebra.Module.FormalGroupsModules.FrobeniusSeries
public import PaperLib.NumberTheory.UnitaryShimura.SerreTateCompletion.HasseDivisibility
public import PaperLib.NumberTheory.UnitaryShimura.SerreTateCompletion.PrimitiveSeriesNorm
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.Existence
public import TauCeti.NumberTheory.Padics.AlgebraicClosure
public import TauCeti.RingTheory.FormalGroup.Logarithm.Basic

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LocalField.ResidueCorrespondence
import TauCeti.RingTheory.FormalGroup.NSMul.BaseChange
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.HasseDeriv.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Height-2 Supersingular Lubin–Tate Cartier Jump and Odd-Frobenius Derivation Valuations

Differential calculus of the height-$2$ supersingular Lubin–Tate formal group law $F_{p, 2}$ over
$\mathcal{O}_{K_p}$ ($K_p / \mathbb{Q}_p$ unramified quadratic) and general height-$2$ Lubin–Tate
base rings: (1) unramified quadratic uniformizers and $F_{p, 2}$; (2) invariant derivation
functional equation, mod-$p$ trivialization, and `lubinTate_heightTwo_cartier_jump`; (3) odd/even
Frobenius sums and exponential integrality; (4) `HasLogJetOrder` and
`iteratedDerivation_oddFrobenius_valuation` for `w ≤ p + 1`; (5) `p = 5` evaluations and sharpness.

## References
* J. Lubin and J. Tate, Ann. of Math. (2) **81** (1965), 380–387, doi:10.2307/1970622, MR0172878.
* N. M. Katz, *Serre–Tate local moduli*, LNM **868**, 1981, pp. 138–202, ISBN 3-540-10842-4.
* B. H. Gross and M. J. Hopkins, Contemp. Math. **158**, 1994, pp. 23–88, ISBN 0-8218-5165-9.
* M. Hazewinkel, *Formal Groups and Applications*, 1978, ISBN 0-12-335150-2, MR506881.
-/

public section
open scoped nonZeroDivisors ValuativeRel Nat
open Finset
open PowerSeries (HasSubst coeff coeff_X_pow coeff_monomial coeff_mul coeff_smul
  coeff_subst_eq_sum_range coeff_zero_eq_constantCoeff_apply constantCoeff derivative monomial
  rescale smul_eq_C_mul subst)
open PaperLib (IsLubinTateUniformizer FrobeniusSeries)
open TauCeti (normalizedValuation FormalGroupHom)
open UnitaryShimura.SerreTateCompletion.PrimitiveSeriesNorm
open UnitaryShimura.SerreTateCompletion.HasseDivisibility
namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.SerreTateCompletion.LubinTateJump

/-! ### 1. Unramified Quadratic Uniformizers and the Height-2 Lubin–Tate Formal Group -/
section UnramifiedQuadraticLubinTate
noncomputable section
/-- The canonical unramified quadratic extension $K_p$ of `ℚ_[p]` inside `PadicAlgCl p`. -/
abbrev unramifiedQuadField (p : ℕ) [Fact p.Prime] : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  TauCeti.unramifiedExtension ℚ_[p] (PadicAlgCl p) 2
section LocalFieldSetup
variable (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
  [TauCeti.IsUnramified ℚ_[p] L]
/-- In `𝒪[L]` for an unramified extension `L / ℚ_[p]`, `(p : 𝒪[L])` is irreducible. -/
theorem irreducible_prime_unramifiedQuadInt : Irreducible (p : 𝒪[L]) := by
  simpa only [map_natCast] using TauCeti.IsUnramified.irreducible_algebraMap (K := ℚ_[p]) (L := L)
    (TauCeti.Padic.irreducible_natCast_self (p := p))
variable [Algebra.IsQuadraticExtension ℚ_[p] L]
/-- For any unramified quadratic extension `L / ℚ_[p]`, `Nat.card 𝓀[L] = p ^ 2`. -/
theorem natCard_residueField_unramifiedQuad : Nat.card 𝓀[L] = p ^ 2 := by
  have : FiniteDimensional ℚ_[p] L :=
    Module.finite_of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; omega)
  have hfin : Module.finrank 𝓀[ℚ_[p]] 𝓀[L] = 2 := by
    rw [← TauCeti.inertiaDegree_def,
      (TauCeti.isUnramified_iff_inertiaDegree_eq_finrank ℚ_[p] L).mp inferInstance,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  let : Fintype 𝓀[ℚ_[p]] := Fintype.ofFinite 𝓀[ℚ_[p]]; let : Fintype 𝓀[L] := Fintype.ofFinite 𝓀[L]
  rw [Nat.card_eq_fintype_card (α := 𝓀[L]), Module.card_eq_pow_finrank (K := 𝓀[ℚ_[p]]) (V := 𝓀[L]),
    ← Nat.card_eq_fintype_card (α := 𝓀[ℚ_[p]]), hfin, Padic.natCard_residueField]

/-- In `𝒪[L]` for an unramified quadratic `L / ℚ_[p]`, `p` is a height-$2$ uniformizer. -/
theorem isLubinTateUniformizer_unramifiedQuad : IsLubinTateUniformizer p 2 (p : 𝒪[L]) := by
  have hirr := irreducible_prime_unramifiedQuadInt p L
  have hmax : IsLocalRing.maximalIdeal 𝒪[L] = Ideal.span {(p : 𝒪[L])} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (p : 𝒪[L])).mp hirr
  refine IsLubinTateUniformizer.ofIsLocalRing (dvd_refl _) (fun a ↦ ?_)
    (mem_nonZeroDivisors_of_ne_zero hirr.ne_zero) (hmax ▸ Ideal.subset_span (Set.mem_singleton _))
  rw [← Ideal.mem_span_singleton, ← hmax, ← IsLocalRing.residue_eq_zero_iff]
  let : Fintype 𝓀[L] := Fintype.ofFinite 𝓀[L]
  have hpow := FiniteField.pow_card (IsLocalRing.residue 𝒪[L] a)
  rw [← Nat.card_eq_fintype_card (α := 𝓀[L]), natCard_residueField_unramifiedQuad p L] at hpow
  rw [map_sub, map_pow, hpow, sub_self]
end LocalFieldSetup
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
/-- The canonical height-$2$ Lubin–Tate polynomial Frobenius series `f(T) = p T + T^{p^2}`. -/
def lubinTateFrobSeries : FrobeniusSeries p 2 (p : A) :=
  FrobeniusSeries.polynomial p 2 (by decide) (p : A)
variable [IsLubinTateUniformizer p 2 (p : A)]
/-- The bivariate supersingular height-$2$ Lubin–Tate formal group law `F_{p, 2}(X, Y)`. -/
def lubinTateHeightTwoFormalGroup : FormalGroup A := (lubinTateFrobSeries p A).formalGroup

/-- Multiplication by `p` on `lubinTateHeightTwoFormalGroup p A` is `p • X + X ^ (p ^ 2)`. -/
@[simp] theorem lubinTateHeightTwo_nsmulSeries :
    (lubinTateHeightTwoFormalGroup p A).nsmulSeries p =
      (p : A) • PowerSeries.X + PowerSeries.X ^ (p ^ 2) := by
  rw [lubinTateHeightTwoFormalGroup, FrobeniusSeries.nsmulSeries_formalGroup,
    FrobeniusSeries.intertwineHom_pi, lubinTateFrobSeries, FrobeniusSeries.polynomial_toPowerSeries]

/-- The residue-field reduction of `lubinTateHeightTwoFormalGroup p A` has exact height `2`. -/
theorem lubinTateHeightTwo_height_residue [IsLocalRing A]
    (hmax : IsLocalRing.maximalIdeal A = Ideal.span {(p : A)})
    [CharP (IsLocalRing.ResidueField A) p] :
    ((lubinTateHeightTwoFormalGroup p A).map (IsLocalRing.residue A)).height p = 2 := by
  simpa [lubinTateHeightTwoFormalGroup] using FrobeniusSeries.height_map_residue_formalGroup
    (A := A) (p := p) (r := 2) (e := 1) (π := (p : A)) (u := (1 : A))
    hmax isUnit_one (by simp) (lubinTateFrobSeries p A)

/-- Supersingular Hasse vanishing: `[T^p]([p]_F(T) mod p) = 0`. -/
theorem lubinTateHeightTwo_hasseCoeff_zero :
    coeff p (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : A)}))
      ((lubinTateHeightTwoFormalGroup p A).nsmulSeries p)) = 0 := by
  have hp : p.Prime := Fact.out
  have hπp : Ideal.Quotient.mk (Ideal.span {(p : A)}) (p : A) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (p : A))
  rw [lubinTateHeightTwo_nsmulSeries, smul_eq_C_mul, map_add, map_mul, PowerSeries.map_C, hπp,
    map_zero, zero_mul, zero_add, map_pow, PowerSeries.map_X, coeff_X_pow]
  simp [(by have := hp.one_lt; nlinarith : p ≠ p ^ 2)]
end
end UnramifiedQuadraticLubinTate

/-! ### 2. Invariant Derivation, Functional Equation, and Sharp Cartier–Hasse Jump -/
section CartierJump
noncomputable section
/-- The normalized invariant derivation coefficient `u_F(T) := F_X(0, T)`. -/
def invariantDerivCoeff {A : Type*} [CommRing A] (F : FormalGroup A) : PowerSeries A :=
  MvPowerSeries.subst ![(0 : PowerSeries A), PowerSeries.X] (MvPowerSeries.pderiv 0 F.toPowerSeries)

private lemma constantCoeff_invariantDerivCoeff {A : Type*} [CommRing A] (F : FormalGroup A) :
    constantCoeff (invariantDerivCoeff F) = 1 := by
  have h := congrArg constantCoeff F.invariantDifferential_mul_subst_pderiv
  rw [map_mul, FormalGroup.constantCoeff_invariantDifferential, one_mul, map_one] at h; exact h

/-- The invariant derivation coefficient `u_F(T)` is an ordinary Hasse unit power series. -/
theorem isOrdinaryHasseSeries_invariantDerivCoeff {A : Type*} [CommRing A] (F : FormalGroup A) :
    IsOrdinaryHasseSeries (invariantDerivCoeff F) :=
  isOrdinaryHasseSeries_of_constantCoeff_eq_one (constantCoeff_invariantDerivCoeff F)

private lemma pderiv_hom_at_zero {A : Type*} [CommRing A] {F G : FormalGroup A}
    (hom : FormalGroupHom F G) :
    derivative hom.toPowerSeries * invariantDerivCoeff F =
      subst hom.toPowerSeries (invariantDerivCoeff G) *
        PowerSeries.C (coeff 1 hom.toPowerSeries) := by
  have hF := HasSubst.of_constantCoeff_zero F.zero_constantCoeff
  have ha : MvPowerSeries.HasSubst (![(0 : PowerSeries A), PowerSeries.X]) := .zero_X
  have hd := congrArg (MvPowerSeries.pderiv (R := A) 0) hom.hom
  rw [PowerSeries.pderiv_subst hF,
    MvPowerSeries.pderiv_subst (.toMvPowerSeries hom.zero_constantCoeff), Fin.sum_univ_two] at hd
  have h := congrArg (MvPowerSeries.subst (![(0 : PowerSeries A), PowerSeries.X])) hd
  rw [MvPowerSeries.subst_mul ha, MvPowerSeries.subst_powerSeriesSubst ha hF,
    F.zero_add HasSubst.X', PowerSeries.X_subst, MvPowerSeries.subst_add ha,
    MvPowerSeries.subst_mul ha, MvPowerSeries.subst_mul ha,
    MvPowerSeries.subst_comp_subst_apply (.toMvPowerSeries hom.zero_constantCoeff) ha,
    MvPowerSeries.subst_comp_subst_apply (.toMvPowerSeries hom.zero_constantCoeff) ha] at h
  simp only [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.pderiv_subst (HasSubst.X _),
    MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    mul_one, mul_zero] at h
  have hsub0 : MvPowerSeries.subst (![(0 : PowerSeries A), PowerSeries.X])
      (0 : MvPowerSeries _ A) = 0 := by
    simpa [MvPowerSeries.substAlgHom_apply] using map_zero (MvPowerSeries.substAlgHom (R := A) ha)
  rw [hsub0, mul_zero, add_zero, MvPowerSeries.subst_powerSeriesSubst ha (HasSubst.X 0),
    MvPowerSeries.subst_X ha, Matrix.cons_val_zero, PowerSeries.subst_zero_eq_C_constantCoeff] at h
  have hvec : (fun i : Fin 2 ↦ MvPowerSeries.subst (![(0 : PowerSeries A), PowerSeries.X])
      (subst (MvPowerSeries.X (R := A) i) hom.toPowerSeries)) = ![0, hom.toPowerSeries] := by
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, MvPowerSeries.subst_X ha,
        MvPowerSeries.subst_powerSeriesSubst ha (HasSubst.X 0)]
      rw [PowerSeries.subst_zero_eq_C_constantCoeff, hom.zero_constantCoeff, map_zero, map_zero]
    · simp [MvPowerSeries.subst_powerSeriesSubst ha (HasSubst.X 1), MvPowerSeries.subst_X ha,
        PowerSeries.X_subst]
  have hsubst_G : MvPowerSeries.subst (![0, hom.toPowerSeries] : Fin 2 → PowerSeries A)
      (MvPowerSeries.pderiv 0 G.toPowerSeries) =
      subst hom.toPowerSeries (invariantDerivCoeff G) := by
    have hs := HasSubst.of_constantCoeff_zero' hom.zero_constantCoeff
    rw [invariantDerivCoeff, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply ha hs.const]
    congr 1; funext s; fin_cases s
    · symm; simpa using map_zero (MvPowerSeries.substAlgHom (R := A) hs.const)
    · simp [← PowerSeries.subst_def, PowerSeries.subst_X hs]
  rw [hvec, hsubst_G] at h
  simpa only [invariantDerivCoeff, Algebra.algebraMap_self, RingHom.id_apply,
    ← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative, Nat.cast_zero, zero_add,
    mul_one, MvPowerSeries.map_id, PowerSeries.C_apply] using h

private lemma coeff_subst_X_pow_eq {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (g : PowerSeries R) (n : ℕ) :
    coeff n (subst (PowerSeries.X ^ d) g) = if d ∣ n then coeff (n / d) g else 0 := by
  rw [coeff_subst_eq_sum_range g
    (by rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)])]
  split_ifs with hdvd
  · rw [sum_eq_single (n / d) (fun k _ hkne ↦ by
        rw [← pow_mul, coeff_X_pow]
        simp [show n ≠ d * k from fun h ↦ hkne (by rw [h, Nat.mul_div_cancel_left k (by omega)])])
      (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self n d))) hnot),
      ← pow_mul, Nat.mul_div_cancel' hdvd, coeff_X_pow]; simp
  · exact sum_eq_zero fun k _ ↦ by
      rw [← pow_mul, coeff_X_pow]; simp [show n ≠ d * k from fun h ↦ hdvd ⟨k, h⟩]

section CartierJumpBase
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [IsLubinTateUniformizer p 2 (p : A)]
/-- Integral functional equation `(1 + p X^{p^2 - 1}) u_F(X) = u_F(p X + X^{p^2})`. -/
theorem invariantDerivCoeff_functional_eq :
    (1 + (p : A) • PowerSeries.X ^ (p ^ 2 - 1)) *
        invariantDerivCoeff (lubinTateHeightTwoFormalGroup p A) =
      subst ((p : A) • PowerSeries.X + PowerSeries.X ^ (p ^ 2))
        (invariantDerivCoeff (lubinTateHeightTwoFormalGroup p A)) := by
  have hp : p.Prime := Fact.out
  have hhom := pderiv_hom_at_zero
    ((lubinTateFrobSeries p A).intertwineHom (lubinTateFrobSeries p A) (p : A))
  rw [FrobeniusSeries.intertwineHom_pi, lubinTateFrobSeries,
    FrobeniusSeries.polynomial_toPowerSeries] at hhom
  have hc1 : coeff 1 ((p : A) • PowerSeries.X + PowerSeries.X ^ (p ^ 2)) = (p : A) := by
    simp [coeff_X_pow, (Nat.one_lt_pow (by decide : 2 ≠ 0) hp.one_lt).ne]
  have hderiv : derivative ((p : A) • PowerSeries.X + PowerSeries.X ^ (p ^ 2)) =
      PowerSeries.C (p : A) * (1 + (p : A) • PowerSeries.X ^ (p ^ 2 - 1)) := by
    rw [map_add, Derivation.map_smul, PowerSeries.derivative_X, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, mul_one, smul_eq_C_mul, smul_eq_C_mul,
      ← map_natCast PowerSeries.C (p ^ 2), Nat.cast_pow, sq, map_mul]; ring
  rw [hc1, hderiv, mul_assoc, mul_comm _ (PowerSeries.C (p : A))] at hhom
  ext n; have hn := congrArg (coeff n) hhom
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hn
  exact PaperLib.mul_left_cancel_of_isLubinTateUniformizer p 2 hn

/-- Mod-$p$ trivialization: `u_F ≡ 1 (mod (p))`. -/
theorem invariantDerivCoeff_congruent_one_mod_prime :
    SeriesCongruentMod (Ideal.span {(p : A)})
      (invariantDerivCoeff (lubinTateHeightTwoFormalGroup p A)) 1 := by
  have hp : p.Prime := Fact.out; set π : A →+* A ⧸ Ideal.span {(p : A)} := Ideal.Quotient.mk _
  set u := invariantDerivCoeff (lubinTateHeightTwoFormalGroup p A)
  rw [← map_quotient_eq_iff_seriesCongruentMod]; change PowerSeries.map π u = PowerSeries.map π 1
  have hfe := congrArg (PowerSeries.map π) (invariantDerivCoeff_functional_eq p A)
  have hπp : π (p : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hhs := HasSubst.of_constantCoeff_zero' (show constantCoeff
      (PowerSeries.C (p : A) * PowerSeries.X + PowerSeries.X ^ (p ^ 2)) = 0 by
    simp [zero_pow (pow_ne_zero 2 hp.ne_zero)])
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_add, map_one, map_mul, PowerSeries.map_C, hπp,
    map_zero, zero_mul, add_zero, one_mul] at hfe
  change PowerSeries.map π u = MvPowerSeries.map π (subst _ u) at hfe
  rw [PowerSeries.map_subst hhs] at hfe
  change PowerSeries.map π u = subst (PowerSeries.map π _) (PowerSeries.map π u) at hfe
  rw [map_add, map_mul, PowerSeries.map_C, hπp, map_zero, zero_mul, zero_add, map_pow,
    PowerSeries.map_X] at hfe
  have hzero : ∀ n : ℕ, 1 ≤ n → coeff n (PowerSeries.map π u) = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn; have hcn := congrArg (coeff n) hfe
      rw [coeff_subst_X_pow_eq (pow_pos hp.pos 2)] at hcn; split_ifs at hcn with hdvd
      · obtain ⟨m, rfl⟩ := hdvd
        have hm : 1 ≤ m := by rcases Nat.eq_zero_or_pos m with rfl | hm <;> [simp at hn; exact hm]
        rw [Nat.mul_div_cancel_left m (pow_pos hp.pos 2)] at hcn
        rw [hcn, ih m (lt_mul_of_one_lt_left hm (Nat.one_lt_pow (by decide) hp.one_lt)) hm]
      · exact hcn
  ext n; rw [map_one, PowerSeries.coeff_one]; rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply,
      show constantCoeff u = 1 from constantCoeff_invariantDerivCoeff _, map_one]; simp
  · simp [hn.ne', hzero n hn]

/-- Every `k`-th iterate of `D_F` agrees with `(d / dT)^[k]` modulo `(p)`. -/
theorem iteratedInvariantDerivation_congruent_iteratedDerivative (k : ℕ) (g : PowerSeries A) :
    SeriesCongruentMod (Ideal.span {(p : A)})
      ((lubinTateHeightTwoFormalGroup p A).invariantDerivation^[k] g) (derivative^[k] g) := by
  induction k with
  | zero => exact SeriesCongruentMod.refl _ g
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set h := (lubinTateHeightTwoFormalGroup p A).invariantDerivation^[k] g
    refine ((by
      have hm := (invariantDerivCoeff_congruent_one_mod_prime p A).mul_right (derivative h)
      rw [one_mul, invariantDerivCoeff] at hm
      simpa only [FormalGroup.invariantDerivation_apply] using hm) :
      SeriesCongruentMod (Ideal.span {(p : A)})
        ((lubinTateHeightTwoFormalGroup p A).invariantDerivation h) (derivative h)).trans ?_
    rw [← map_quotient_eq_iff_seriesCongruentMod] at ih ⊢
    change PowerSeries.map _ (derivative _) = PowerSeries.map _ (derivative _)
    rw [← PowerSeries.derivative_map, ← PowerSeries.derivative_map]; exact congrArg derivative ih
end CartierJumpBase
/-- Strict isomorphism equivariance of iterated invariant derivations across Frobenius series. -/
theorem invariantDerivation_intertwine_strictIso {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    [IsLubinTateUniformizer p 2 (p : A)] (f₁ f₂ : FrobeniusSeries p 2 (p : A)) (k : ℕ)
    (g : PowerSeries A) :
    (f₁.formalGroup.invariantDerivation^[k]) (subst (f₂.strictIso f₁).toHom.toPowerSeries g) =
      subst (f₂.strictIso f₁).toHom.toPowerSeries ((f₂.formalGroup.invariantDerivation^[k]) g) := by
  set hom := (f₂.strictIso f₁).toHom
  have hs := HasSubst.of_constantCoeff_zero' hom.zero_constantCoeff
  have heq := pderiv_hom_at_zero hom
  rw [TauCeti.FormalGroupIso.IsStrict.coeff_one (f := f₂.strictIso f₁), map_one, mul_one] at heq
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      FormalGroup.invariantDerivation_apply, FormalGroup.invariantDerivation_apply,
      PowerSeries.derivative_subst hs, PowerSeries.subst_mul hs]
    change invariantDerivCoeff f₁.formalGroup * (subst hom.toPowerSeries (derivative _) *
      derivative hom.toPowerSeries) = subst hom.toPowerSeries (invariantDerivCoeff f₂.formalGroup) *
      subst hom.toPowerSeries (derivative _); rw [← heq]; ring

/-- **Sharp Cartier–Hasse jump for height-$2$ Lubin–Tate formal groups**:
`f.formalGroup.invariantDerivation^[p] g ≡ 0 (mod p)` for every Frobenius series `f`. -/
theorem lubinTate_heightTwo_cartier_jump (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [IsLubinTateUniformizer p 2 (p : A)] (f : FrobeniusSeries p 2 (p : A)) (g : PowerSeries A) :
    SeriesCongruentMod (Ideal.span {(p : A)}) (f.formalGroup.invariantDerivation^[p] g) 0 := by
  have hp : p.Prime := Fact.out; set f₀ := lubinTateFrobSeries p A; set iso := f.strictIso f₀
  set π : A →+* A ⧸ Ideal.span {(p : A)} := Ideal.Quotient.mk _
  have h1s := HasSubst.of_constantCoeff_zero' iso.toHom.zero_constantCoeff
  have h2s := HasSubst.of_constantCoeff_zero' iso.invHom.zero_constantCoeff
  have hzero : SeriesCongruentMod (Ideal.span {(p : A)})
      (f₀.formalGroup.invariantDerivation^[p] (subst iso.toHom.toPowerSeries g)) 0 :=
    (iteratedInvariantDerivation_congruent_iteratedDerivative p A p _).trans <| by
      rw [seriesCongruentMod_zero_right]; intro ν
      have hfac := congrArg (MvPowerSeries.coeff ν)
        (PowerSeries.factorial_smul_hasseDeriv p (subst iso.toHom.toPowerSeries g))
      rw [map_nsmul, nsmul_eq_mul] at hfac; rw [← hfac, Ideal.mem_span_singleton]
      exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast (Nat.dvd_factorial hp.pos le_rfl)) _
  rw [invariantDerivation_intertwine_strictIso f₀ f p g,
    ← map_quotient_eq_iff_seriesCongruentMod, map_zero] at hzero
  rw [← map_quotient_eq_iff_seriesCongruentMod, map_zero,
    ← show subst iso.invHom.toPowerSeries
        (subst iso.toHom.toPowerSeries (f.formalGroup.invariantDerivation^[p] g)) =
        f.formalGroup.invariantDerivation^[p] g by
      rw [PowerSeries.subst_comp_subst_apply h1s h2s, ← FormalGroupHom.comp_toPowerSeries,
        iso.toHom_comp_invHom, FormalGroupHom.id_toPowerSeries, PowerSeries.X_subst],
    PowerSeries.map_subst h2s]
  change subst (PowerSeries.map π iso.invHom.toPowerSeries) (MvPowerSeries.map π
    (subst iso.toHom.toPowerSeries (f.formalGroup.invariantDerivation^[p] g))) = 0
  rw [hzero, PowerSeries.subst_zero]

/-- Cartier–Hasse jump specialized to `𝒪[L]` for an unramified quadratic `L / ℚ_[p]`. -/
theorem lubinTate_heightTwo_cartier_jump_unramifiedQuad (p : ℕ) [Fact p.Prime]
    (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] [Algebra.IsQuadraticExtension ℚ_[p] L]
    [TauCeti.IsUnramified ℚ_[p] L] (g : PowerSeries 𝒪[L]) :
    let _ : IsLubinTateUniformizer p 2 (p : 𝒪[L]) := isLubinTateUniformizer_unramifiedQuad p L
    SeriesCongruentMod (Ideal.span {(p : 𝒪[L])})
      ((lubinTateHeightTwoFormalGroup p 𝒪[L]).invariantDerivation^[p] g) 0 := by
  let : IsLubinTateUniformizer p 2 (p : 𝒪[L]) := isLubinTateUniformizer_unramifiedQuad p L
  exact lubinTate_heightTwo_cartier_jump p (lubinTateFrobSeries p 𝒪[L]) g
end
end CartierJump
/-! ### 3. Odd-Power Frobenius Sums, Exponential Integrality, and Exact Integral Bounds -/
section OddFrobeniusAndExponential
private lemma sum_exists_eq_mul_map {A K α : Type*} [CommRing A] [CommRing K] (ι : A →+* K)
    (s : Finset α) (a : K) (f : α → K) (hf : ∀ x ∈ s, ∃ c : A, f x = a * ι c) :
    ∃ c : A, ∑ x ∈ s, f x = a * ι c := by
  choose cf hcf using hf
  exact ⟨∑ x ∈ s.attach, cf x.1 x.2, by
    rw [map_sum, mul_sum, ← sum_attach s]; exact sum_congr rfl fun x _ ↦ hcf x.1 x.2⟩

private lemma rat_inv_pow_mul_cancel {K : Type*} [CommRing K] [Algebra ℚ K] {p : ℕ}
    (hp : p ≠ 0) (e : ℕ) (x : K) : (((p : ℚ) ^ e)⁻¹ : ℚ) • ((p : K) ^ e * x) = x := by
  rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ K), ← map_pow, ← map_mul,
    inv_mul_cancel₀ (pow_ne_zero e (Nat.cast_ne_zero.mpr hp)), map_one, one_mul]

private lemma exists_mem_of_p_mul_one_sub_pow_mul {p : ℕ} [Fact p.Prime] {A K : Type*} [CommRing A]
    [IsLubinTateUniformizer p 2 (p : A)] [CommRing K] [Algebra ℚ K] (ι : A →+* K)
    {k : ℕ} (hk : 1 ≤ k) {x : K} {c : A}
    (h : (p : K) * ((1 - (p : K) ^ k) * x) = (p : K) * ι c) : ∃ b : A, x = ι b := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu⟩ := IsLubinTateUniformizer.isUnit_one_sub_pow (p := p) (r := 2) (π := (p : A)) k
    (by omega)
  have hcancel := congrArg (((p : ℚ)⁻¹ : ℚ) • ·) h
  have h1 (y : K) := by simpa using rat_inv_pow_mul_cancel hp.ne_zero 1 y
  rw [h1, h1] at hcancel
  have hinv : ι (↑u⁻¹ : A) * (1 - (p : K) ^ k) = 1 := by
    have : ι (↑u⁻¹ : A) * ι (1 - (p : A) ^ k) = 1 := by rw [← map_mul, ← hu, Units.inv_mul, map_one]
    simpa [map_sub, map_one, map_pow, map_natCast] using this
  exact ⟨(↑u⁻¹ : A) * c, by rw [← one_mul x, ← hinv, mul_assoc, hcancel, map_mul]⟩

/-- The odd-power Frobenius valuation sum `∑_{1 ≤ i ≤ a, i odd} max(⌊a / p^i⌋ - w, 0)`. -/
@[expose] def oddFrobeniusValuationSum (p a w : ℕ) : ℕ :=
  ∑ i ∈ Icc 1 a, if Odd i then a / p ^ i - w else 0

/-- The even-power Frobenius valuation sum `∑_{1 ≤ i ≤ a, i even} ⌊a / p^i⌋`. -/
@[expose] def evenFrobeniusValuationSum (p a : ℕ) : ℕ :=
  ∑ i ∈ Icc 1 a, if Even i then a / p ^ i else 0

/-- Cutoff invariance: for `2 ≤ p` and `Nat.log p a ≤ N`, `oddFrobeniusValuationSum` sums to `N`. -/
theorem oddFrobeniusValuationSum_eq_sum_Icc {p : ℕ} (hp : 2 ≤ p) {a N : ℕ}
    (hN : Nat.log p a ≤ N) (w : ℕ) :
    oddFrobeniusValuationSum p a w = ∑ i ∈ Icc 1 N, if Odd i then a / p ^ i - w else 0 := by
  have hle : Nat.log p a ≤ a := by
    rcases eq_or_ne a 0 with rfl | ha0; · simp
    have := (Nat.log_lt_iff_lt_pow (by omega) ha0).mpr
      (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp a)); omega
  have hsub (M : ℕ) (hM : Nat.log p a ≤ M) :
      (∑ i ∈ Icc 1 M, if Odd i then a / p ^ i - w else 0) =
        ∑ i ∈ Icc 1 (Nat.log p a), if Odd i then a / p ^ i - w else 0 :=
    (sum_subset (Icc_subset_Icc_right hM) fun i hi hnot ↦ by
      rw [mem_Icc] at hi hnot
      simp [Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega) a)
        (Nat.pow_le_pow_right (by omega) (by omega : Nat.log p a + 1 ≤ i)))]).symm
  rw [oddFrobeniusValuationSum, hsub a hle, hsub N hN]

/-- Legendre parity splitting: `multiplicity p a! = O_p(a, 0) + E_p(a)`. -/
theorem multiplicity_factorial_eq_odd_add_even (p : ℕ) [Fact p.Prime] (a : ℕ) :
    multiplicity p a.factorial =
      oddFrobeniusValuationSum p a 0 + evenFrobeniusValuationSum p a := by
  have hp : p.Prime := Fact.out
  rw [multiplicity_factorial (p := p) (n := a) (b := a + 1) (by
    rcases eq_or_ne a 0 with rfl | ha0; · simp
    rw [Nat.log_lt_iff_lt_pow hp.one_lt ha0]
    exact lt_of_lt_of_le ((Nat.lt_succ_self a).trans Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left hp.two_le _)),
    oddFrobeniusValuationSum, evenFrobeniusValuationSum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by by_cases hi : Even i <;> simp [hi, Nat.not_odd_iff_even]

private lemma evenFrobeniusValuationSum_eq_sum_Icc {p : ℕ} (hp : 2 ≤ p) {a N : ℕ} (hN : a ≤ N) :
    evenFrobeniusValuationSum p a = ∑ i ∈ Icc 1 N, if Even i then a / p ^ i else 0 :=
  sum_subset (Icc_subset_Icc_right hN) fun i hi hnot ↦ by
    rw [mem_Icc] at hi hnot
    simp [Nat.div_eq_of_lt (lt_of_lt_of_le (lt_trans (by omega : a < i) Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left hp i))]

private lemma evenFrobeniusValuationSum_add_le {p : ℕ} (hp : 2 ≤ p) (a b : ℕ) :
    evenFrobeniusValuationSum p a + evenFrobeniusValuationSum p b ≤
      evenFrobeniusValuationSum p (a + b) := by
  rw [evenFrobeniusValuationSum_eq_sum_Icc hp (Nat.le_add_right a b),
    evenFrobeniusValuationSum_eq_sum_Icc hp (Nat.le_add_left b a),
    evenFrobeniusValuationSum, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ by split_ifs <;> [exact Nat.div_add_div_le_add_div; simp]

private lemma mul_evenFrobeniusValuationSum_le {p : ℕ} (hp : 2 ≤ p) (m a : ℕ) :
    m * evenFrobeniusValuationSum p a ≤ evenFrobeniusValuationSum p (m * a) := by
  induction m with
  | zero => simp [evenFrobeniusValuationSum]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (Nat.add_le_add_right ih _).trans (evenFrobeniusValuationSum_add_le hp (m * a) a)

private lemma evenFrobeniusValuationSum_eq_div_add {p : ℕ} (hp : 2 ≤ p) (r : ℕ) :
    evenFrobeniusValuationSum p r = r / p ^ 2 + evenFrobeniusValuationSum p (r / p ^ 2) := by
  rw [evenFrobeniusValuationSum_eq_sum_Icc hp (N := r + 2) (by omega),
    evenFrobeniusValuationSum_eq_sum_Icc hp (N := r) (Nat.div_le_self r _),
    show Icc 1 (r + 2) = ({1, 2} : Finset ℕ) ∪ Icc 3 (r + 2) by ext; simp; omega,
    sum_union (disjoint_left.mpr fun _ hx hy ↦ by simp at hx hy; omega),
    sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp only [show ¬ Even (1 : ℕ) by decide, show Even (2 : ℕ) by decide, ↓reduceIte, zero_add]
  congr 1; refine sum_bij (fun i _ ↦ i - 2) (fun _ h ↦ by rw [mem_Icc] at h ⊢; omega)
    (fun _ h₁ _ h₂ _ ↦ by rw [mem_Icc] at h₁ h₂; omega)
    (fun j h ↦ ⟨j + 2, by rw [mem_Icc] at h ⊢; omega, by omega⟩) fun i h ↦ ?_
  rw [mem_Icc] at h; obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  rw [pow_add, mul_comm (p ^ j) (p ^ 2), ← Nat.div_div_eq_div_mul]; simp [Nat.even_add]

private lemma evenFrobeniusValuationSum_eq_zero_of_lt_sq {p r : ℕ} (hp : 2 ≤ p) (hr : r < p ^ 2) :
    evenFrobeniusValuationSum p r = 0 := sum_eq_zero fun i hi ↦ by
  split_ifs with hev
  · obtain ⟨k, _⟩ := hev; rw [mem_Icc] at hi
    exact Nat.div_eq_of_lt (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega)))
  · rfl

private lemma sq_mul_evenFrobeniusValuationSum_lt {p : ℕ} (hp : 2 ≤ p) {r : ℕ} (hr : 1 ≤ r) :
    p ^ 2 * evenFrobeniusValuationSum p r + 1 ≤ evenFrobeniusValuationSum p (p ^ 2 * r) := by
  rw [evenFrobeniusValuationSum_eq_div_add hp (p ^ 2 * r),
    Nat.mul_div_cancel_left r (pow_pos (by omega) 2)]
  have h1 : 1 ≤ p ^ 2 := by nlinarith
  have hsub (x : ℕ) : (p ^ 2 - 1) * x + x = p ^ 2 * x := by zify [h1]; ring
  suffices h : (p ^ 2 - 1) * evenFrobeniusValuationSum p r < r by
    have := hsub (evenFrobeniusValuationSum p r); omega
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hlt : r < p ^ 2
    · rw [evenFrobeniusValuationSum_eq_zero_of_lt_sq hp hlt, mul_zero]; exact hr
    · push Not at hlt
      have hih := ih (r / p ^ 2) (Nat.div_lt_self hr (by nlinarith))
        (Nat.div_pos hlt (pow_pos (by omega : 0 < p) 2))
      have := Nat.mul_div_le r (p ^ 2); have := hsub (r / p ^ 2)
      rw [evenFrobeniusValuationSum_eq_div_add hp r, mul_add]; omega

noncomputable section
section ExpBase
variable (p : ℕ) [Fact p.Prime] {A K : Type*} [CommRing A] [IsLubinTateUniformizer p 2 (p : A)]
  [CommRing K] [Algebra ℚ K] (ι : A →+* K)
private lemma lubinTateHeightTwo_log_functional_eq :
    let F_K := (lubinTateHeightTwoFormalGroup p A).map ι
    subst ((p : K) • PowerSeries.X + PowerSeries.X ^ (p ^ 2)) F_K.log = (p : K) • F_K.log := by
  set F := lubinTateHeightTwoFormalGroup p A
  have : F.IsComm := FrobeniusSeries.instIsCommFormalGroup (lubinTateFrobSeries p A)
  set F_K := F.map ι
  have hns : F_K.nsmulSeries p = (p : K) • PowerSeries.X + PowerSeries.X ^ (p ^ 2) := by
    rw [← F.map_nsmulSeries ι p, lubinTateHeightTwo_nsmulSeries, smul_eq_C_mul, map_add, map_mul,
      PowerSeries.map_C, map_natCast, PowerSeries.map_X, map_pow, PowerSeries.map_X, smul_eq_C_mul]
  have heq := (F_K.logHom.comp (F_K.nsmulHom p)).toPowerSeries_eq_coeff_one_smul_log
  rw [FormalGroupHom.comp_toPowerSeries, F_K.logHom_toPowerSeries, F_K.nsmulHom_toPowerSeries,
    PowerSeries.coeff_one_subst (F_K.constantCoeff_nsmulSeries p), F_K.coeff_one_log,
    F_K.coeff_one_nsmulSeries] at heq; simpa [Algebra.algebraMap_self, hns] using heq

/-- Exponential functional equation: `p • exp_F + exp_F ^ (p ^ 2) = rescale p exp_F`. -/
theorem lubinTateHeightTwo_exp_functional_eq :
    let F_K := (lubinTateHeightTwoFormalGroup p A).map ι
    (p : K) • F_K.exp + F_K.exp ^ (p ^ 2) = rescale (p : K) F_K.exp := by
  have hp : p.Prime := Fact.out; dsimp only; set F_K := (lubinTateHeightTwoFormalGroup p A).map ι
  set f_K : PowerSeries K := (p : K) • PowerSeries.X + PowerSeries.X ^ (p ^ 2)
  have hf_0 : constantCoeff f_K = 0 := by
    simp [f_K, smul_eq_C_mul, zero_pow (pow_ne_zero 2 hp.ne_zero)]
  have hexp_s := HasSubst.of_constantCoeff_zero' F_K.constantCoeff_exp
  have hsubst_log : subst (subst F_K.exp f_K) F_K.log = (p : K) • PowerSeries.X := by
    rw [← PowerSeries.subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hf_0) hexp_s,
      lubinTateHeightTwo_log_functional_eq p ι, PowerSeries.subst_smul hexp_s, F_K.subst_exp_log]
  have hns_s := HasSubst.of_constantCoeff_zero' (show constantCoeff (subst F_K.exp f_K) = 0 by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum_range f_K F_K.constantCoeff_exp 0]
    simp [hf_0])
  have hsubst_exp := congrArg (subst · F_K.exp) hsubst_log
  rw [F_K.subst_subst_log_exp hns_s, PowerSeries.subst_add hexp_s, PowerSeries.subst_smul hexp_s,
    PowerSeries.subst_pow hexp_s, PowerSeries.subst_X hexp_s] at hsubst_exp
  rw [hsubst_exp]; ext n
  rw [coeff_subst_eq_sum_range F_K.exp (by simp [smul_eq_C_mul]) n, PowerSeries.coeff_rescale,
    sum_eq_single n (fun k _ hkn ↦ by simp [smul_pow, coeff_X_pow, hkn.symm])
      (fun hn ↦ absurd (mem_range.mpr (Nat.lt_succ_self n)) hn)]
  simp [smul_pow, coeff_X_pow, mul_comm]
end ExpBase
section EvenPowIntegral
variable {A K : Type*} [CommRing A] [CommRing K] (ι : A →+* K)
private def IsEvenPowIntegral (p : ℕ) (h : PowerSeries K) : Prop :=
  constantCoeff h = 0 ∧ ∀ n : ℕ, ∃ c : A, (p : K) ^ evenFrobeniusValuationSum p n * coeff n h = ι c

private lemma isEvenPowIntegral_add {p : ℕ} {h₁ h₂ : PowerSeries K}
    (hh₁ : IsEvenPowIntegral ι p h₁) (hh₂ : IsEvenPowIntegral ι p h₂) :
    IsEvenPowIntegral ι p (h₁ + h₂) :=
  ⟨by rw [map_add, hh₁.1, hh₂.1, add_zero], fun n ↦
    let ⟨c₁, hc₁⟩ := hh₁.2 n; let ⟨c₂, hc₂⟩ := hh₂.2 n
    ⟨c₁ + c₂, by rw [map_add, mul_add, hc₁, hc₂, map_add]⟩⟩

private lemma isEvenPowIntegral_nsmul {p : ℕ} (k : ℕ) {h : PowerSeries K}
    (hh : IsEvenPowIntegral ι p h) : IsEvenPowIntegral ι p (k • h) :=
  ⟨by rw [map_nsmul, hh.1, smul_zero], fun n ↦ let ⟨c, hc⟩ := hh.2 n
    ⟨k • c, by rw [map_nsmul, nsmul_eq_mul, nsmul_eq_mul, mul_left_comm, hc, map_mul,
      map_natCast]⟩⟩

private lemma isEvenPowIntegral_sum {α : Type*} {p : ℕ} (s : Finset α) (f : α → PowerSeries K)
    (hf : ∀ i ∈ s, IsEvenPowIntegral ι p (f i)) : IsEvenPowIntegral ι p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun _ ↦ ⟨0, by simp⟩⟩
  | insert a s ha ih =>
    rw [sum_insert ha]; exact isEvenPowIntegral_add ι (hf a (mem_insert_self a s))
      (ih fun i h ↦ hf i (mem_insert_of_mem h))

private lemma isEvenPowIntegral_mul {p : ℕ} (hp : 2 ≤ p) {h₁ h₂ : PowerSeries K}
    (hh₁ : IsEvenPowIntegral ι p h₁) (hh₂ : IsEvenPowIntegral ι p h₂) :
    IsEvenPowIntegral ι p (h₁ * h₂) := by
  refine ⟨by rw [map_mul, hh₁.1, zero_mul], fun n ↦ ?_⟩; rw [coeff_mul, mul_sum]
  simpa only [one_mul] using sum_exists_eq_mul_map ι (antidiagonal n) 1 _ fun x hx ↦ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (mem_antidiagonal.mp hx ▸
      evenFrobeniusValuationSum_add_le hp x.1 x.2)
    obtain ⟨c₁, hc₁⟩ := hh₁.2 x.1; obtain ⟨c₂, hc₂⟩ := hh₂.2 x.2
    exact ⟨(p : A) ^ d * (c₁ * c₂), by
      rw [hd, pow_add, pow_add, one_mul, map_mul, map_mul, map_pow, map_natCast, ← hc₁, ← hc₂]
      ring⟩

private lemma isEvenPowIntegral_pow {p : ℕ} (hp : 2 ≤ p) {h : PowerSeries K}
    (hh : IsEvenPowIntegral ι p h) {k : ℕ} (hk : 1 ≤ k) : IsEvenPowIntegral ι p (h ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk; rw [add_comm 1 m]
  induction m with
  | zero => simpa using hh
  | succ m ih => rw [pow_succ]; exact isEvenPowIntegral_mul ι hp ih hh

private lemma isEvenPowIntegral_monomial {p r : ℕ} (hr : 1 ≤ r) {a : K}
    (ha : ∃ c : A, (p : K) ^ evenFrobeniusValuationSum p r * a = ι c) :
    IsEvenPowIntegral ι p (monomial r a) :=
  ⟨by rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial]; simp [show (0 : ℕ) ≠ r by omega],
   fun n ↦ by rw [coeff_monomial]; split_ifs with h <;> [subst h; exact ⟨0, by simp⟩]; exact ha⟩

private lemma add_pow_prime_sub {p : ℕ} [Fact p.Prime] {x y : PowerSeries K}
    (hx : IsEvenPowIntegral ι p x) (hy : IsEvenPowIntegral ι p y) :
    ∃ z : PowerSeries K, IsEvenPowIntegral ι p z ∧ (x + y) ^ p = x ^ p + y ^ p + (p : K) • z := by
  have hp : p.Prime := Fact.out
  choose df hdf using fun j (hj : j ∈ Ico 1 p) ↦
    hp.dvd_choose_self (by rw [mem_Ico] at hj; omega) (mem_Ico.mp hj).2
  refine ⟨∑ j ∈ (Ico 1 p).attach, df j.1 j.2 • (x ^ j.1 * y ^ (p - j.1)),
    isEvenPowIntegral_sum ι _ _ fun j _ ↦ isEvenPowIntegral_nsmul ι _
      (isEvenPowIntegral_mul ι hp.two_le (isEvenPowIntegral_pow ι hp.two_le hx (mem_Ico.mp j.2).1)
        (isEvenPowIntegral_pow ι hp.two_le hy (by have := (mem_Ico.mp j.2).2; omega))), ?_⟩
  rw [add_pow, sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
    mul_one, show range p = insert 0 (Ico 1 p) by ext j; have := hp.pos; simp; omega,
    sum_insert (by simp), smul_sum, ← sum_attach (Ico 1 p)]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [show ∑ j ∈ (Ico 1 p).attach, (p : K) • (df j.1 j.2 • (x ^ j.1 * y ^ (p - j.1))) =
      ∑ j ∈ (Ico 1 p).attach, x ^ j.1 * y ^ (p - j.1) * (p.choose j.1 : PowerSeries K) from
    sum_congr rfl fun j _ ↦ by
      rw [Nat.cast_smul_eq_nsmul K p, ← mul_smul, ← hdf j.1 j.2, nsmul_eq_mul, mul_comm]]
  abel

private lemma sum_pow_prime_sub {α : Type*} {p : ℕ} [Fact p.Prime] (s : Finset α)
    (f : α → PowerSeries K) (hf : ∀ i ∈ s, IsEvenPowIntegral ι p (f i)) :
    ∃ z : PowerSeries K, IsEvenPowIntegral ι p z ∧
      (∑ i ∈ s, f i) ^ p = (∑ i ∈ s, f i ^ p) + (p : K) • z := by
  classical
  have hp : p.Prime := Fact.out
  induction s using Finset.induction_on with
  | empty => exact ⟨0, ⟨map_zero _, fun _ ↦ ⟨0, by simp⟩⟩, by
      rw [sum_empty, sum_empty, zero_pow hp.ne_zero, smul_zero, add_zero]⟩
  | insert a s ha ih =>
    obtain ⟨z₁, hz₁, heq₁⟩ := ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    obtain ⟨z₂, hz₂, hadd⟩ := add_pow_prime_sub ι (hf a (mem_insert_self a s))
      (isEvenPowIntegral_sum ι s f fun i hi ↦ hf i (mem_insert_of_mem hi))
    exact ⟨z₁ + z₂, isEvenPowIntegral_add ι hz₁ hz₂, by
      rw [sum_insert ha, sum_insert ha, hadd, heq₁, smul_add]; abel⟩
end EvenPowIntegral
private lemma coeff_pow_eq_trunc_pow {K : Type*} [CommRing K] {h : PowerSeries K}
    (hh0 : constantCoeff h = 0) {N q : ℕ} (hq : 2 ≤ q) :
    coeff N (h ^ q) = coeff N ((∑ r ∈ Ico 1 N, monomial r (coeff r h)) ^ q) := by
  set h_tr : PowerSeries K := ∑ r ∈ Ico 1 N, monomial r (coeff r h)
  have htr0 : constantCoeff h_tr = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, map_sum]
    exact sum_eq_zero fun r hr ↦ by rw [coeff_monomial]; simp [Nat.ne_of_lt (mem_Ico.mp hr).1]
  have htr_lt : ∀ k < N, coeff k h_tr = coeff k h := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [coeff_zero_eq_constantCoeff_apply, hh0, htr0]
    · rw [map_sum, sum_eq_single k (fun r _ hrk ↦ by rw [coeff_monomial]; simp [hrk.symm])
        (fun hnot ↦ absurd (mem_Ico.mpr ⟨hkpos, hk⟩) hnot)]; simp
  have hgen : ∀ m k, k ≤ N → (m = 1 → k < N) → coeff k (h ^ m) = coeff k (h_tr ^ m) := fun m ↦ by
    induction m with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      intro k hk hm1; rcases eq_or_ne m 0 with rfl | hm0
      · rw [pow_one, pow_one]; exact (htr_lt k (hm1 rfl)).symm
      · rw [pow_succ, pow_succ, coeff_mul, coeff_mul]; refine sum_congr rfl fun x hx ↦ ?_
        have := mem_antidiagonal.mp hx
        by_cases hx2 : x.2 = 0
        · simp only [hx2, coeff_zero_eq_constantCoeff_apply, hh0, htr0, mul_zero]
        · by_cases hx1 : x.1 = 0
          · simp only [hx1, coeff_zero_eq_constantCoeff_apply, map_pow, hh0, htr0, zero_pow hm0,
              zero_mul]
          · rw [ih x.1 (by omega) (fun _ ↦ by omega), htr_lt x.2 (by omega)]
  exact hgen q N le_rfl (by omega)

private lemma isEvenPowIntegral_pow_prime_sq_div {A K : Type*} [CommRing A] [CommRing K]
    (ι : A →+* K) {p : ℕ} [Fact p.Prime] {h : PowerSeries K} (hh : IsEvenPowIntegral ι p h)
    (n : ℕ) :
    ∃ c : A, (p : K) ^ evenFrobeniusValuationSum p n * coeff n (h ^ (p ^ 2)) = (p : K) * ι c := by
  have hp : p.Prime := Fact.out; have hq2 : 2 ≤ p ^ 2 := by have := hp.two_le; nlinarith
  set f : ℕ → PowerSeries K := fun r ↦ monomial r (coeff r h)
  have hf_int : ∀ r ∈ Ico 1 n, IsEvenPowIntegral ι p (f r) := fun r hr ↦
    isEvenPowIntegral_monomial ι (mem_Ico.mp hr).1 (hh.2 r)
  have hfp_int : ∀ r ∈ Ico 1 n, IsEvenPowIntegral ι p (f r ^ p) := fun r hr ↦ by
    rw [PowerSeries.monomial_pow]
    refine isEvenPowIntegral_monomial ι (Nat.mul_pos hp.pos (mem_Ico.mp hr).1) ?_
    obtain ⟨c, hc⟩ := hh.2 r
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (mul_evenFrobeniusValuationSum_le hp.two_le p r)
    exact ⟨(p : A) ^ d * c ^ p, by
      rw [hd, pow_add, mul_comm ((p : K) ^ _), mul_assoc, mul_comm p, pow_mul, ← mul_pow, hc,
        map_mul, map_pow, map_pow, map_natCast]⟩
  obtain ⟨z₁, hz₁, hp1⟩ := sum_pow_prime_sub ι (Ico 1 n) f hf_int
  obtain ⟨z₂, hz₂, hp2⟩ := add_pow_prime_sub ι
    (isEvenPowIntegral_sum ι (Ico 1 n) (fun r ↦ f r ^ p) hfp_int)
    (show IsEvenPowIntegral ι p ((p : K) • z₁) by
      rw [Nat.cast_smul_eq_nsmul K p]; exact isEvenPowIntegral_nsmul ι p hz₁)
  obtain ⟨z₃, hz₃, hp3⟩ := sum_pow_prime_sub ι (Ico 1 n) (fun r ↦ f r ^ p) hfp_int
  have hmain_eq : (∑ r ∈ Ico 1 n, f r) ^ (p ^ 2) =
      (∑ r ∈ Ico 1 n, monomial (p ^ 2 * r) (coeff r h ^ (p ^ 2))) +
        (p : K) • (z₃ + z₂ + (p : K) ^ (p - 1) • z₁ ^ p) := by
    conv_lhs =>
      rw [sq, pow_mul, hp1, hp2, hp3, show ((p : K) • z₁) ^ p =
        (p : K) • ((p : K) ^ (p - 1) • z₁ ^ p) by
          rw [smul_pow, smul_smul, ← pow_succ', Nat.sub_add_cancel hp.one_lt.le]]
    rw [smul_add, smul_add]
    simp only [show ∀ r, (f r ^ p) ^ p = monomial (p ^ 2 * r) (coeff r h ^ (p ^ 2)) from
      fun r ↦ by rw [← pow_mul, ← sq, PowerSeries.monomial_pow]]; abel
  rw [coeff_pow_eq_trunc_pow hh.1 hq2, hmain_eq, map_add, coeff_smul, smul_eq_mul, mul_add]
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : A, (p : K) ^ evenFrobeniusValuationSum p n *
      coeff n (∑ r ∈ Ico 1 n, monomial (p ^ 2 * r) (coeff r h ^ (p ^ 2))) = (p : K) * ι c₁ := by
    rw [map_sum, mul_sum]; refine sum_exists_eq_mul_map ι (Ico 1 n) (p : K) _ fun r hr ↦ ?_
    rw [coeff_monomial]; split_ifs with hnr
    · subst hnr; obtain ⟨c, hc⟩ := hh.2 r
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
        (sq_mul_evenFrobeniusValuationSum_lt hp.two_le (mem_Ico.mp hr).1)
      exact ⟨(p : A) ^ d * c ^ (p ^ 2), by
        rw [hd, pow_add, pow_add, pow_one, mul_comm (p ^ 2), pow_mul, map_mul, map_pow, map_pow,
          map_natCast, ← hc, mul_pow]; ring⟩
    · exact ⟨0, by simp⟩
  obtain ⟨c₂, hc₂⟩ := (isEvenPowIntegral_add ι (isEvenPowIntegral_add ι hz₃ hz₂)
    (show IsEvenPowIntegral ι p ((p : K) ^ (p - 1) • z₁ ^ p) by
      rw [show ((p : K) ^ (p - 1)) • z₁ ^ p = (p ^ (p - 1) : ℕ) • z₁ ^ p by
        rw [← Nat.cast_smul_eq_nsmul K, Nat.cast_pow]]
      exact isEvenPowIntegral_nsmul ι _ (isEvenPowIntegral_pow ι hp.two_le hz₁ hp.pos))).2 n
  exact ⟨c₁ + c₂, by rw [hc₁, mul_left_comm, hc₂, map_add, mul_add]⟩

section ExpBounds
variable (p : ℕ) [Fact p.Prime] {A K : Type*} [CommRing A] [IsLubinTateUniformizer p 2 (p : A)]
  [CommRing K] [Algebra ℚ K] (ι : A →+* K)
/-- **Even-power denominator bound for `exp_F`**: `p ^ E_p(n) * [z^n] exp_F(z) ∈ ι(A)`. -/
theorem pow_evenFrobenius_mul_coeff_exp_mem (n : ℕ) :
    let F_K := (lubinTateHeightTwoFormalGroup p A).map ι
    (p : K) ^ evenFrobeniusValuationSum p n * coeff n F_K.exp ∈ Set.range ι := by
  have hp : p.Prime := Fact.out; have hq2 : 2 ≤ p ^ 2 := by have := hp.two_le; nlinarith
  set F_K := (lubinTateHeightTwoFormalGroup p A).map ι
  suffices h : ∀ N, ∃ c : A, (p : K) ^ evenFrobeniusValuationSum p N * coeff N F_K.exp = ι c from
    let ⟨c, hc⟩ := h n; ⟨c, hc.symm⟩
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases eq_or_ne N 0 with rfl | hN0; · exact ⟨0, by simp [F_K.constantCoeff_exp]⟩
    rcases eq_or_ne N 1 with rfl | hN1
    · exact ⟨1, by simp [evenFrobeniusValuationSum, F_K.coeff_one_exp]⟩
    have htr_int : IsEvenPowIntegral ι p (∑ r ∈ Ico 1 N, monomial r (coeff r F_K.exp)) :=
      isEvenPowIntegral_sum ι (Ico 1 N) _ fun r hr ↦
        isEvenPowIntegral_monomial ι (mem_Ico.mp hr).1 (ih r (mem_Ico.mp hr).2)
    have hfe := congrArg (coeff N) (lubinTateHeightTwo_exp_functional_eq p ι)
    rw [map_add, coeff_smul, smul_eq_mul, PowerSeries.coeff_rescale] at hfe
    obtain ⟨c, hc⟩ := isEvenPowIntegral_pow_prime_sq_div ι htr_int N
    rw [← coeff_pow_eq_trunc_pow F_K.constantCoeff_exp hq2] at hc
    refine exists_mem_of_p_mul_one_sub_pow_mul (p := p) ι (k := N - 1) (by omega) (c := -c) ?_
    rw [map_neg, mul_neg, ← hc, show coeff N (F_K.exp ^ (p ^ 2)) =
        ((p : K) ^ N - (p : K)) * coeff N F_K.exp by linear_combination hfe,
      show (p : K) ^ N = (p : K) * (p : K) ^ (N - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; ring

/-- **Sharp even-power exponential-power bound**:
`p ^ E_p(n) * [z^n] (exp_F(z) ^ m) = p ^ E_p(m) * ι c`. -/
theorem pow_evenFrobenius_sub_mul_coeff_exp_pow_mem (m n : ℕ) :
    let F_K := (lubinTateHeightTwoFormalGroup p A).map ι
    ∃ c : A, (p : K) ^ evenFrobeniusValuationSum p n * coeff n (F_K.exp ^ m) =
      (p : K) ^ evenFrobeniusValuationSum p m * ι c := by
  have hp : p.Prime := Fact.out; set F_K := (lubinTateHeightTwoFormalGroup p A).map ι
  have hmain : ∀ m : ℕ, ∀ h : PowerSeries K, IsEvenPowIntegral ι p h →
      ∃ h' : PowerSeries K, IsEvenPowIntegral ι p h' ∧
        (m = 0 ∨ h ^ m = (p : K) ^ evenFrobeniusValuationSum p m • h') := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro h hh; rcases eq_or_ne m 0 with rfl | hm0
      · exact ⟨0, ⟨map_zero _, fun _ ↦ ⟨0, by simp⟩⟩, Or.inl rfl⟩
      by_cases hlt : m < p ^ 2
      · exact ⟨h ^ m, isEvenPowIntegral_pow ι hp.two_le hh (Nat.pos_of_ne_zero hm0), Or.inr (by
          rw [evenFrobeniusValuationSum_eq_zero_of_lt_sq hp.two_le hlt, pow_zero, one_smul])⟩
      push Not at hlt; set q := m / p ^ 2; set r := m % p ^ 2
      have hq_pos : 1 ≤ q := Nat.div_pos hlt (pow_pos hp.pos 2)
      let h₁ : PowerSeries K := PowerSeries.mk fun j ↦ ((p : ℚ)⁻¹ : ℚ) • coeff j (h ^ (p ^ 2))
      have hh₁ : IsEvenPowIntegral ι p h₁ :=
        ⟨by rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
            coeff_zero_eq_constantCoeff_apply, map_pow, hh.1,
            zero_pow (pow_ne_zero 2 hp.ne_zero), smul_zero],
         fun j ↦ let ⟨c, hc⟩ := isEvenPowIntegral_pow_prime_sq_div ι hh j
          ⟨c, by rw [PowerSeries.coeff_mk, mul_smul_comm, hc]
                 simpa using rat_inv_pow_mul_cancel hp.ne_zero 1 (ι c)⟩⟩
      have hpow1 : h ^ (p ^ 2) = (p : K) • h₁ := by
        ext j; rw [coeff_smul, smul_eq_mul, PowerSeries.coeff_mk, Algebra.smul_def, ← mul_assoc,
          ← map_natCast (algebraMap ℚ K), ← map_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), map_one, one_mul]
      obtain ⟨h₂, hh₂, hor₂⟩ := ih q (Nat.div_lt_self (Nat.pos_of_ne_zero hm0)
        (Nat.one_lt_pow (by decide) hp.one_lt)) h₁ hh₁
      have hpowq : h ^ (p ^ 2 * q) = (p : K) ^ evenFrobeniusValuationSum p m • h₂ := by
        rw [pow_mul, hpow1, smul_pow, hor₂.resolve_left (by omega), smul_smul, ← pow_add,
          ← evenFrobeniusValuationSum_eq_div_add hp.two_le m]
      have hdecomp : m = p ^ 2 * q + r := (Nat.div_add_mod m (p ^ 2)).symm
      rcases eq_or_ne r 0 with hr0 | hr_ne
      · exact ⟨h₂, hh₂, Or.inr (by conv_lhs => rw [hdecomp, hr0, add_zero]; exact hpowq)⟩
      · refine ⟨h₂ * h ^ r, isEvenPowIntegral_mul ι hp.two_le hh₂
          (isEvenPowIntegral_pow ι hp.two_le hh (Nat.pos_of_ne_zero hr_ne)), Or.inr ?_⟩
        conv_lhs => rw [hdecomp]; rw [pow_add, hpowq, smul_mul_assoc]
  dsimp only; rcases eq_or_ne m 0 with rfl | hm0
  · simp only [pow_zero, show evenFrobeniusValuationSum p 0 = 0 by simp [evenFrobeniusValuationSum],
      one_mul, PowerSeries.coeff_one]
    split_ifs with hn
    · exact ⟨1, by subst hn; simp [evenFrobeniusValuationSum]⟩
    · exact ⟨0, by simp⟩
  · obtain ⟨h, hh, hor⟩ := hmain m F_K.exp ⟨F_K.constantCoeff_exp, fun k ↦
      let ⟨c, hc⟩ := pow_evenFrobenius_mul_coeff_exp_mem p ι k; ⟨c, hc.symm⟩⟩
    obtain ⟨c, hc⟩ := hh.2 n
    exact ⟨c, by rw [hor.resolve_left hm0, coeff_smul, smul_eq_mul, mul_left_comm, hc]⟩
end ExpBounds
/-- **Origin Taylor identification**: `(D_F^[a] g)(0) = a! * [z^a](g(exp_F(z)))`. -/
theorem constantCoeff_iteratedInvariantDerivation_eq_factorial_mul_coeff_exp
    {K : Type*} [CommRing K] [Algebra ℚ K] (F : FormalGroup K) (a : ℕ) (g : PowerSeries K) :
    constantCoeff (F.invariantDerivation^[a] g) = (a.factorial : K) * coeff a (subst F.exp g) := by
  have hexp_s := HasSubst.of_constantCoeff_zero' F.constantCoeff_exp
  have hiter : ∀ k, subst F.exp (F.invariantDerivation^[k] g) = derivative^[k] (subst F.exp g) :=
    fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
          FormalGroup.invariantDerivation_apply, PowerSeries.subst_mul hexp_s,
          PowerSeries.derivative_subst hexp_s, F.derivative_exp, mul_comm]
  have h0 := congrArg constantCoeff (hiter a)
  rw [show constantCoeff (subst F.exp (F.invariantDerivation^[a] g)) =
      constantCoeff (F.invariantDerivation^[a] g) by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum_range _ F.constantCoeff_exp 0]
    simp [coeff_zero_eq_constantCoeff_apply]] at h0
  rw [h0, ← PowerSeries.factorial_smul_hasseDeriv, map_nsmul, ← coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_hasseDeriv, zero_add, Nat.choose_self, Nat.cast_one, one_mul, nsmul_eq_mul]

private lemma map_iteratedInvariantDerivation {A K : Type*} [CommRing A] [CommRing K]
    (F : FormalGroup A) (ι : A →+* K) (k : ℕ) (h : PowerSeries A) :
    PowerSeries.map ι (F.invariantDerivation^[k] h) =
      (F.map ι).invariantDerivation^[k] (PowerSeries.map ι h) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', F.map_invariantDerivation ι, ih]
end
end OddFrobeniusAndExponential

/-! ### 4. Bounded Logarithmic Jet Order and Odd-Frobenius Valuation Bounds -/
section BoundedLogJetOrder
section JetOrderAlgebra
variable {A K : Type*} [CommRing A] [CommRing K] (ι : A →+* K)
/-- **Bounded logarithmic jet order `w`**: `p ^ (w * ⌊log_{p^2}(n)⌋) * [T^n] g ∈ ι(A)`. -/
def HasLogJetOrder (p w : ℕ) (g : PowerSeries K) : Prop :=
  ∀ n : ℕ, ∃ c : A, (p : K) ^ (w * Nat.log (p ^ 2) n) * coeff n g = ι c

/-- Logarithmic jet order `0` is integrality (`g ∈ ι(A)⟦T⟧`). -/
theorem hasLogJetOrder_zero_iff (p : ℕ) (g : PowerSeries K) :
    HasLogJetOrder ι p 0 g ↔ ∀ n : ℕ, coeff n g ∈ Set.range ι := by
  simp only [HasLogJetOrder, zero_mul, pow_zero, one_mul, Set.mem_range, eq_comm]

/-- Monotonicity of `HasLogJetOrder` in `w`. -/
theorem hasLogJetOrder_mono {p w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) {g : PowerSeries K}
    (hg : HasLogJetOrder ι p w₁ g) : HasLogJetOrder ι p w₂ g := fun n ↦ by
  obtain ⟨c, hc⟩ := hg n
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_right (Nat.log (p ^ 2) n) hw)
  exact ⟨(p : A) ^ d * c, by rw [hd, pow_add, mul_comm ((p : K) ^ _), mul_assoc, hc, map_mul,
    map_pow, map_natCast]⟩

/-- Additive closure of `HasLogJetOrder`. -/
theorem hasLogJetOrder_add {p w : ℕ} {g₁ g₂ : PowerSeries K} (hg₁ : HasLogJetOrder ι p w g₁)
    (hg₂ : HasLogJetOrder ι p w g₂) : HasLogJetOrder ι p w (g₁ + g₂) := fun n ↦ by
  obtain ⟨c₁, hc₁⟩ := hg₁ n; obtain ⟨c₂, hc₂⟩ := hg₂ n
  exact ⟨c₁ + c₂, by rw [map_add, mul_add, hc₁, hc₂, map_add]⟩

/-- Multiplicative filtration property of `HasLogJetOrder`: products add jet orders. -/
theorem hasLogJetOrder_mul {p w₁ w₂ : ℕ} {g₁ g₂ : PowerSeries K} (hg₁ : HasLogJetOrder ι p w₁ g₁)
    (hg₂ : HasLogJetOrder ι p w₂ g₂) : HasLogJetOrder ι p (w₁ + w₂) (g₁ * g₂) := fun n ↦ by
  rw [coeff_mul, mul_sum]
  simpa only [one_mul] using sum_exists_eq_mul_map ι (antidiagonal n) 1 _ fun x hx ↦ by
    have := mem_antidiagonal.mp hx
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show w₁ * Nat.log (p ^ 2) x.1 +
        w₂ * Nat.log (p ^ 2) x.2 ≤ (w₁ + w₂) * Nat.log (p ^ 2) n by
      rw [add_mul]; exact Nat.add_le_add (Nat.mul_le_mul_left w₁ (Nat.log_mono_right (by omega)))
        (Nat.mul_le_mul_left w₂ (Nat.log_mono_right (by omega))))
    obtain ⟨c₁, hc₁⟩ := hg₁ x.1; obtain ⟨c₂, hc₂⟩ := hg₂ x.2
    exact ⟨(p : A) ^ d * (c₁ * c₂), by
      rw [hd, pow_add, pow_add, one_mul, map_mul, map_mul, map_pow, map_natCast, ← hc₁, ← hc₂]
      ring⟩
end JetOrderAlgebra

/-- **Core odd-vs-even Frobenius arithmetic inequality**: for `2 ≤ p`, `w ≤ p + 1`, and `m ≤ a`,
`O_p(a, w) + w * ⌊log_{p^2}(m)⌋ ≤ O_p(a, 0) + E_p(m)`. -/
theorem oddFrobeniusValuationSum_add_log_le {p : ℕ} (hp : 2 ≤ p) {a m w : ℕ}
    (hw : w ≤ p + 1) (hma : m ≤ a) :
    oddFrobeniusValuationSum p a w + w * Nat.log (p ^ 2) m ≤
      oddFrobeniusValuationSum p a 0 + evenFrobeniusValuationSum p m := by
  set k := Nat.log (p ^ 2) m; rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0, mul_zero, add_zero]
    exact (sum_le_sum fun i _ ↦ by split_ifs <;> [exact Nat.sub_le _ _; exact le_rfl]).trans
      (Nat.le_add_right _ _)
  have hm_ne : m ≠ 0 := fun h ↦ by subst h; simp [k] at hkpos
  have hpow_le_m : p ^ (2 * k) ≤ m := by rw [pow_mul]; exact Nat.pow_log_le_self (p ^ 2) hm_ne
  have h2k_lt : 2 * k < p ^ (2 * k) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp (2 * k))
  have hE_ge : k ≤ evenFrobeniusValuationSum p m := calc
    k = ∑ _r ∈ Icc 1 k, (1 : ℕ) := by simp
    _ ≤ ∑ r ∈ Icc 1 k, (if Even (2 * r) then m / p ^ (2 * r) else 0) := sum_le_sum fun r hr ↦ by
        simp only [show Even (2 * r) from ⟨r, by omega⟩, ↓reduceIte]; have := (mem_Icc.mp hr).2
        exact Nat.div_pos (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hpow_le_m)
          (pow_pos (by omega) _)
    _ = ∑ i ∈ image (fun r ↦ 2 * r) (Icc 1 k), (if Even i then m / p ^ i else 0) := by
        rw [sum_image (fun _ _ _ _ h ↦ by omega)]
    _ ≤ evenFrobeniusValuationSum p m := sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
        rcases mem_image.mp hx with ⟨r, hr, rfl⟩; rw [mem_Icc] at hr ⊢; omega) fun _ _ _ ↦ by omega
  have hO_diff : k * min p w + oddFrobeniusValuationSum p a w ≤ oddFrobeniusValuationSum p a 0 := by
    have hsplit : oddFrobeniusValuationSum p a 0 = oddFrobeniusValuationSum p a w +
        ∑ i ∈ Icc 1 a, if Odd i then min (a / p ^ i) w else 0 := by
      unfold oddFrobeniusValuationSum; rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by
        split_ifs
        · by_cases hle : w ≤ a / p ^ i
          · rw [min_eq_right hle]; omega
          · rw [Nat.sub_zero, min_eq_left (by omega), Nat.sub_eq_zero_of_le (by omega), zero_add]
        · simp
    rw [hsplit, add_comm]; refine Nat.add_le_add_left ?_ _
    calc k * min p w = ∑ _r ∈ Icc 1 k, min p w := by simp
      _ ≤ ∑ r ∈ Icc 1 k, (if Odd (2 * r - 1) then min (a / p ^ (2 * r - 1)) w else 0) :=
          sum_le_sum fun r hr ↦ by
            rw [mem_Icc] at hr; simp only [show Odd (2 * r - 1) from ⟨r - 1, by omega⟩, ↓reduceIte]
            refine min_le_min_right w ((Nat.le_div_iff_mul_le (pow_pos (by omega) _)).mpr ?_)
            rw [mul_comm, ← pow_succ]
            exact (Nat.pow_le_pow_right (by omega) (by omega : 2 * r - 1 + 1 ≤ 2 * k)).trans
              (by omega)
      _ = ∑ i ∈ image (fun r ↦ 2 * r - 1) (Icc 1 k), (if Odd i then min (a / p ^ i) w else 0) := by
          rw [sum_image (fun _ hx _ hy h ↦ by rw [mem_coe, mem_Icc] at hx hy; omega)]
      _ ≤ ∑ i ∈ Icc 1 a, if Odd i then min (a / p ^ i) w else 0 :=
          sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
            rcases mem_image.mp hx with ⟨r, hr, rfl⟩; rw [mem_Icc] at hr ⊢; omega)
            fun _ _ _ ↦ by omega
  have hkw : w * k ≤ k * min p w + k := by
    have := Nat.mul_le_mul_left k (show w ≤ min p w + 1 by omega); rw [mul_add, mul_one] at this
    linarith [mul_comm w k]
  omega

noncomputable section
private lemma frob_pow_expand {K : Type*} [CommRing K] {p : ℕ} (hq : 1 ≤ p ^ 2) (k : ℕ) :
    ((p : K) • PowerSeries.X + PowerSeries.X ^ (p ^ 2) : PowerSeries K) ^ k =
      ∑ j ∈ range (k + 1),
        (k.choose j : ℕ) • ((p : K) ^ (k - j) • PowerSeries.X ^ (k + (p ^ 2 - 1) * j)) := by
  rw [add_comm, add_pow]; refine sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hexp : p ^ 2 * j + (k - j) = k + (p ^ 2 - 1) * j := by zify [hjk, hq]; ring
  rw [← pow_mul, smul_pow, mul_smul_comm, ← pow_add, hexp, mul_comm _ (k.choose j : PowerSeries K),
    ← nsmul_eq_mul]

section JetOrderValuationBase
variable (p : ℕ) [Fact p.Prime] {A K : Type*} [CommRing A] [IsLubinTateUniformizer p 2 (p : A)]
  [CommRing K] [Algebra ℚ K] (ι : A →+* K)
/-- The formal logarithm `F_K.log` has logarithmic jet order `1`. -/
theorem hasLogJetOrder_one_lubinTateLog :
    HasLogJetOrder ι p 1 ((lubinTateHeightTwoFormalGroup p A).map ι).log := by
  have hp : p.Prime := Fact.out; have hq : 1 < p ^ 2 := Nat.one_lt_pow (by decide) hp.one_lt
  set F_K := (lubinTateHeightTwoFormalGroup p A).map ι
  set f_K : PowerSeries K := (p : K) • PowerSeries.X + PowerSeries.X ^ (p ^ 2)
  have hf_0 : constantCoeff f_K = 0 := by
    simp [f_K, smul_eq_C_mul, zero_pow (pow_ne_zero 2 hp.ne_zero)]
  intro n; simp only [one_mul]; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0; · exact ⟨0, by simp [F_K.constantCoeff_log]⟩
    rcases eq_or_ne n 1 with rfl | hn1; · exact ⟨1, by simp [F_K.coeff_one_log]⟩
    have hfe := congrArg (coeff n) (lubinTateHeightTwo_log_functional_eq p ι)
    rw [coeff_subst_eq_sum_range F_K.log hf_0 n, sum_range_succ, coeff_smul, smul_eq_mul] at hfe
    have hdiag_f : coeff n (f_K ^ n) = (p : K) ^ n := by
      rw [frob_pow_expand hq.le n, map_sum, sum_eq_single 0 (fun j _ hj0 ↦ by
            rw [map_nsmul, coeff_smul, coeff_X_pow]; simp [Nat.sub_ne_zero_of_lt hq, hj0])
          (fun h0 ↦ absurd (mem_range.mpr (Nat.succ_pos n)) h0)]; simp [coeff_X_pow]
    rw [hdiag_f, smul_eq_mul] at hfe
    obtain ⟨c, hc⟩ : ∃ c : A, (p : K) ^ Nat.log (p ^ 2) n *
        (∑ k ∈ range n, coeff k F_K.log • coeff n (f_K ^ k)) = (p : K) * ι c := by
      rw [mul_sum]; refine sum_exists_eq_mul_map ι (range n) (p : K) _ fun k hk ↦ ?_
      have hkn : k < n := mem_range.mp hk
      rcases eq_or_ne k 0 with rfl | hk0; · exact ⟨0, by simp [F_K.constantCoeff_log]⟩
      rw [frob_pow_expand hq.le k, map_sum, smul_eq_mul, mul_sum, mul_sum]
      refine sum_exists_eq_mul_map ι (range (k + 1)) (p : K) _ fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [map_nsmul, coeff_smul, smul_eq_mul, coeff_X_pow]; split_ifs with hdeg
      · have hineq : Nat.log (p ^ 2) k + 1 ≤ Nat.log (p ^ 2) n + (k - j) := by
          rcases eq_or_lt_of_le hjk with rfl | hlt_jk
          · rw [show n = j * p ^ 2 by zify [hq.le] at hdeg ⊢; linarith, Nat.log_mul_base hq hk0]
            omega
          · have := Nat.log_mono_right (b := p ^ 2) (le_of_lt hkn); omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hineq; obtain ⟨ck, hck⟩ := ih k hkn
        have hpow_eq : (p : K) ^ Nat.log (p ^ 2) n * (p : K) ^ (k - j) =
            (p : K) * ((p : K) ^ d * (p : K) ^ Nat.log (p ^ 2) k) := by
          rw [← pow_add, hd, pow_add, pow_add, pow_one]; ring
        refine ⟨(k.choose j : A) * (p : A) ^ d * ck, ?_⟩
        rw [nsmul_eq_mul, map_mul, map_mul, map_pow, map_natCast, map_natCast, ← hck]
        linear_combination (k.choose j : K) * coeff k F_K.log * hpow_eq
      · exact ⟨0, by simp⟩
    refine exists_mem_of_p_mul_one_sub_pow_mul (p := p) ι (k := n - 1) (by omega) (c := c) ?_
    rw [← hc, show ∑ k ∈ range n, coeff k F_K.log • coeff n (f_K ^ k) =
        ((p : K) - (p : K) ^ n) * coeff n F_K.log by linear_combination hfe,
      show (p : K) ^ n = (p : K) * (p : K) ^ (n - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; ring

/-- The `w`-th power of `F_K.log` has logarithmic jet order `w`. -/
theorem hasLogJetOrder_pow_lubinTateLog (w : ℕ) :
    HasLogJetOrder ι p w (((lubinTateHeightTwoFormalGroup p A).map ι).log ^ w) := by
  induction w with
  | zero =>
    rw [pow_zero, hasLogJetOrder_zero_iff]; intro n; rw [PowerSeries.coeff_one]
    split_ifs <;> [exact ⟨1, map_one ι⟩; exact ⟨0, map_zero ι⟩]
  | succ w ih => rw [pow_succ]; exact hasLogJetOrder_mul ι ih (hasLogJetOrder_one_lubinTateLog p ι)

/-- **Integral divisibility under bounded logarithmic jet order**: for `w ≤ p + 1` and `g` of
logarithmic jet order `w`, `(D_{F_K}^[a] g)(0) = p ^ O_p(a, w) * ι c`. -/
theorem iteratedDerivation_oddFrobenius_divisibility {a w : ℕ} (hw : w ≤ p + 1)
    {g : PowerSeries K} (hg : HasLogJetOrder ι p w g) :
    let F_K := (lubinTateHeightTwoFormalGroup p A).map ι
    ∃ c : A, constantCoeff (F_K.invariantDerivation^[a] g) =
      (p : K) ^ oddFrobeniusValuationSum p a w * ι c := by
  have hp : p.Prime := Fact.out; dsimp only; set F_K := (lubinTateHeightTwoFormalGroup p A).map ι
  rw [constantCoeff_iteratedInvariantDerivation_eq_factorial_mul_coeff_exp,
    coeff_subst_eq_sum_range g F_K.constantCoeff_exp a, mul_sum]
  obtain ⟨q, hq⟩ : p ^ (oddFrobeniusValuationSum p a 0 + evenFrobeniusValuationSum p a) ∣
      a.factorial := (multiplicity_factorial_eq_odd_add_even p a) ▸ pow_multiplicity_dvd _ _
  refine sum_exists_eq_mul_map ι (range (a + 1)) ((p : K) ^ oddFrobeniusValuationSum p a w) _
    fun m hm ↦ ?_
  obtain ⟨cm, hcm⟩ := hg m; obtain ⟨ce, hce⟩ := pow_evenFrobenius_sub_mul_coeff_exp_pow_mem p ι m a
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
    (oddFrobeniusValuationSum_add_log_le hp.two_le hw (Nat.lt_succ_iff.mp (mem_range.mp hm)))
  refine ⟨(q : A) * (p : A) ^ d * (cm * ce), ?_⟩
  have hmul : (p : K) ^ (w * Nat.log (p ^ 2) m) *
      ((a.factorial : K) * (coeff m g • coeff a (F_K.exp ^ m))) =
      (p : K) ^ (w * Nat.log (p ^ 2) m) *
        ((p : K) ^ oddFrobeniusValuationSum p a w * ι ((q : A) * (p : A) ^ d * (cm * ce))) := by
    rw [smul_eq_mul, hq, Nat.cast_mul, Nat.cast_pow, pow_add, map_mul, map_mul, map_mul,
      map_pow ι, map_natCast, map_natCast, ← hcm]
    have hpow_d : (p : K) ^ oddFrobeniusValuationSum p a 0 *
        (p : K) ^ evenFrobeniusValuationSum p m = (p : K) ^ oddFrobeniusValuationSum p a w *
          (p : K) ^ (w * Nat.log (p ^ 2) m) * (p : K) ^ d := by rw [← pow_add, hd, pow_add, pow_add]
    linear_combination (p : K) ^ oddFrobeniusValuationSum p a 0 * (q : K) *
        ((p : K) ^ (w * Nat.log (p ^ 2) m) * coeff m g) * hce +
      (q : K) * ((p : K) ^ (w * Nat.log (p ^ 2) m) * coeff m g) * ι ce * hpow_d
  have := congrArg ((((p : ℚ) ^ (w * Nat.log (p ^ 2) m))⁻¹ : ℚ) • ·) hmul
  rwa [rat_inv_pow_mul_cancel hp.ne_zero, rat_inv_pow_mul_cancel hp.ne_zero] at this
end JetOrderValuationBase
/-- **Odd-Frobenius valuation lower bound for iterated invariant derivations**:
for `w ≤ p + 1` and `g` of logarithmic jet order `w` over `𝒪[L]`, `(D_{F_L}^[a] g)(0)` lies in
`p ^ O_p(a, w) • 𝒪[L]` and, when nonzero, has valuation `≥ ∑_{i odd} max(⌊a / p^i⌋ - w, 0)`. -/
theorem iteratedDerivation_oddFrobenius_valuation (p : ℕ) [Fact p.Prime]
    (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] [Algebra.IsQuadraticExtension ℚ_[p] L]
    [TauCeti.IsUnramified ℚ_[p] L] {a w : ℕ} (hw : w ≤ p + 1) {g : PowerSeries L}
    (hg : HasLogJetOrder (algebraMap 𝒪[L] L) p w g) :
    let _ : IsLubinTateUniformizer p 2 (p : 𝒪[L]) := isLubinTateUniformizer_unramifiedQuad p L
    let F_L := (lubinTateHeightTwoFormalGroup p 𝒪[L]).map (algebraMap 𝒪[L] L)
    (∃ c : 𝒪[L], constantCoeff (F_L.invariantDerivation^[a] g) =
        (p : L) ^ oddFrobeniusValuationSum p a w * (c : L)) ∧
      ∀ h_nz : constantCoeff (F_L.invariantDerivation^[a] g) ≠ 0,
        (oddFrobeniusValuationSum p a w : ℤ) ≤
          (normalizedValuation L (Units.mk0 _ h_nz)).toAdd := by
  let : IsLubinTateUniformizer p 2 (p : 𝒪[L]) := isLubinTateUniformizer_unramifiedQuad p L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  let : Algebra ℚ L := DivisionRing.toRatAlgebra
  have hdiv := iteratedDerivation_oddFrobenius_divisibility p (algebraMap 𝒪[L] L) (a := a) hw hg
  refine ⟨hdiv, fun h_nz ↦ ?_⟩; obtain ⟨c, hc⟩ := hdiv
  change constantCoeff _ = (p : L) ^ oddFrobeniusValuationSum p a w * (c : L) at hc
  have hirr := irreducible_prime_unramifiedQuadInt p L
  have hp_ne : ((p : 𝒪[L]) : L) ≠ 0 := fun h ↦ hirr.ne_zero (Subtype.ext h)
  have hc_ne : (c : L) ≠ 0 := fun h0 ↦ h_nz (by rw [hc, h0, mul_zero])
  rw [show Units.mk0 _ h_nz = Units.mk0 ((p : 𝒪[L]) : L) hp_ne ^ oddFrobeniusValuationSum p a w *
      Units.mk0 (c : L) hc_ne by ext; simpa using hc,
    map_mul, map_pow, toAdd_mul, toAdd_pow, TauCeti.normalizedValuation_irreducible hirr,
    toAdd_ofAdd, nsmul_eq_mul, mul_one]
  have := (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg
    (Units.mk0 (c : L) hc_ne)).mp c.2; linarith
end
end BoundedLogJetOrder

/-! ### 5. Ground Evaluations at `p = 5` and Drop-One Sharpness Counterexamples -/
section GroundEvaluationsAndSharpness
/-- Closed `0`-binder evaluation of `oddFrobeniusValuationSum` at `p = 5`. -/
theorem oddFrobeniusValuationSum_five_eval :
    oddFrobeniusValuationSum 5 5 0 = 1 ∧ oddFrobeniusValuationSum 5 25 0 = 5 ∧
      oddFrobeniusValuationSum 5 25 1 = 4 ∧ oddFrobeniusValuationSum 5 25 6 = 0 ∧
      oddFrobeniusValuationSum 5 125 1 = 24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [oddFrobeniusValuationSum_eq_sum_Icc (by decide) (N := 3) (by decide)]; decide)
noncomputable section
private lemma coeff_exp_pow_self {K : Type*} [CommRing K] [Algebra ℚ K] (F : FormalGroup K)
    (n : ℕ) : coeff n (F.exp ^ n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, coeff_mul, sum_eq_single (n, 1) (fun x hx hne ↦ by
        have := mem_antidiagonal.mp hx; rcases lt_trichotomy x.1 n with hlt | heq | hgt
        · rw [PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (Nat.cast_lt.mpr hlt)
            (PowerSeries.le_order_pow_of_constantCoeff_eq_zero n F.constantCoeff_exp)), zero_mul]
        · exact absurd (Prod.ext heq (by omega)) hne
        · rw [show x.2 = 0 by omega, coeff_zero_eq_constantCoeff_apply, F.constantCoeff_exp,
            mul_zero])
      (fun hnot ↦ absurd (mem_antidiagonal.mpr (rfl : n + 1 = n + 1)) hnot),
      ih, F.coeff_one_exp, mul_one]

private lemma constantCoeff_iteratedDerivation_smul_X_pow {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : FormalGroup K) (c : K) (n : ℕ) :
    constantCoeff (F.invariantDerivation^[n] (c • PowerSeries.X ^ n)) = c * (n.factorial : K) := by
  have hlin : ∀ k, F.invariantDerivation^[k] (c • PowerSeries.X ^ n) =
      c • (F.invariantDerivation^[k] (PowerSeries.X ^ n)) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        Derivation.map_smul]
  have hs := HasSubst.of_constantCoeff_zero' F.constantCoeff_exp
  rw [hlin n, smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C,
    constantCoeff_iteratedInvariantDerivation_eq_factorial_mul_coeff_exp, PowerSeries.subst_pow hs,
    PowerSeries.subst_X hs, coeff_exp_pow_self, mul_one]

private lemma multiplicity_factorial_sq (p : ℕ) [Fact p.Prime] :
    multiplicity p (p ^ 2).factorial = p + 1 := by
  have hp : p.Prime := Fact.out
  rw [multiplicity_factorial (p := p) (n := p ^ 2) (b := 3) (by
    rw [Nat.log_lt_iff_lt_pow hp.one_lt (pow_ne_zero 2 hp.ne_zero)]
    exact Nat.pow_lt_pow_right hp.one_lt (by decide)),
    show Ico 1 3 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2), pow_one, sq,
    Nat.mul_div_cancel p hp.pos, Nat.div_self (mul_pos hp.pos hp.pos)]

private lemma hasLogJetOrder_inv_pow_smul_X_pow_sq (p : ℕ) [Fact p.Prime] (L : Type*) [Field L]
    [ValuativeRel L] [Algebra ℚ_[p] L] (w : ℕ) :
    HasLogJetOrder (algebraMap 𝒪[L] L) p w (((p : L) ^ w)⁻¹ • PowerSeries.X ^ (p ^ 2)) := by
  have hp : p.Prime := Fact.out
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  intro n; rw [coeff_smul, smul_eq_mul, coeff_X_pow]; split_ifs with hn
  · subst hn; rw [show Nat.log (p ^ 2) (p ^ 2) = 1 by
        simpa using Nat.log_pow (Nat.one_lt_pow (by decide) hp.one_lt) 1,
      mul_one, mul_one, mul_inv_cancel₀ (pow_ne_zero w (Nat.cast_ne_zero.mpr hp.ne_zero))]
    exact ⟨1, (map_one _).symm⟩
  · exact ⟨0, by simp⟩
section SharpnessOverUnramifiedQuad
variable (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
  [TauCeti.IsUnramified ℚ_[p] L]
private lemma toAdd_normalizedValuation_natCast_unramifiedQuad (n : ℕ) (hn : (n : L) ≠ 0) :
    (normalizedValuation L (Units.mk0 (n : L) hn)).toAdd = (multiplicity p n : ℤ) := by
  have hn_qp : (n : ℚ_[p]) ≠ 0 := fun h0 ↦
    hn (by simpa [map_natCast] using congrArg (algebraMap ℚ_[p] L) h0)
  rw [← show Units.map (algebraMap ℚ_[p] L : ℚ_[p] →* L) (Units.mk0 (n : ℚ_[p]) hn_qp) =
      Units.mk0 (n : L) hn by ext; simp,
    TauCeti.IsUnramified.normalizedValuation_algebraMap (K := ℚ_[p]) (L := L),
    Padic.toAdd_normalizedValuation_eq_valuation, Units.val_mk0, Padic.valuation_natCast]

/-- **Drop-one counterexample (drop height `2`)**: `FormalGroup.𝔾ₘ` fails `D^p ≡ 0 (mod p)`. -/
theorem not_cartier_jump_multiplicative :
    ¬ SeriesCongruentMod (Ideal.span {(p : 𝒪[L])})
        ((FormalGroup.𝔾ₘ (R := 𝒪[L])).invariantDerivation^[p] PowerSeries.X) 0 := by
  have hp : p.Prime := Fact.out
  have hu : invariantDerivCoeff (FormalGroup.𝔾ₘ (R := 𝒪[L])) = 1 + PowerSeries.X := by
    have hP := (FormalGroup.𝔾ₘ (R := 𝒪[L])).invariantDifferential_mul_subst_pderiv
    rw [FormalGroup.invariantDifferential_𝔾ₘ] at hP
    exact (left_inv_eq_right_inv
      (mul_comm (PowerSeries.mk fun n ↦ (-1 : 𝒪[L]) ^ n) (1 + PowerSeries.X) ▸
        PowerSeries.mk_neg_one_pow_mul_one_add_eq_one (S := 𝒪[L])) hP).symm
  have hstep : ∀ m : ℕ, (FormalGroup.𝔾ₘ (R := 𝒪[L])).invariantDerivation^[m + 1] PowerSeries.X =
      1 + PowerSeries.X := fun m ↦ by
    induction m with
    | zero =>
      change (FormalGroup.𝔾ₘ (R := 𝒪[L])).invariantDerivation PowerSeries.X = _
      rw [FormalGroup.invariantDerivation_apply, PowerSeries.derivative_X, mul_one]; exact hu
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, FormalGroup.invariantDerivation_apply, map_add,
        PowerSeries.derivative_one, PowerSeries.derivative_X, zero_add, mul_one]; exact hu
  intro hcong; rw [seriesCongruentMod_zero_right] at hcong; have h0 := hcong 0
  have hp_step : (FormalGroup.𝔾ₘ (R := 𝒪[L])).invariantDerivation^[p] PowerSeries.X =
      1 + PowerSeries.X := by rw [← Nat.sub_add_cancel hp.pos]; exact hstep (p - 1)
  rw [hp_step, Ideal.mem_span_singleton, MvPowerSeries.coeff_zero_eq_constantCoeff] at h0
  change (p : 𝒪[L]) ∣ constantCoeff (1 + PowerSeries.X) at h0
  rw [map_add, map_one, PowerSeries.constantCoeff_X, add_zero] at h0
  exact (irreducible_prime_unramifiedQuadInt p L).not_isUnit (isUnit_of_dvd_one h0)
variable [Algebra.IsQuadraticExtension ℚ_[p] L]
private lemma not_cartier_jump_X_pow_aux {k e : ℕ} (hlt : multiplicity p k.factorial < e) :
    let _ : IsLubinTateUniformizer p 2 (p : 𝒪[L]) := isLubinTateUniformizer_unramifiedQuad p L
    ¬ SeriesCongruentMod (Ideal.span {(p : 𝒪[L]) ^ e})
        ((lubinTateHeightTwoFormalGroup p 𝒪[L]).invariantDerivation^[k] (PowerSeries.X ^ k)) 0 := by
  let : IsLubinTateUniformizer p 2 (p : 𝒪[L]) := isLubinTateUniformizer_unramifiedQuad p L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  let : Algebra ℚ L := DivisionRing.toRatAlgebra
  dsimp only; intro hcong; rw [seriesCongruentMod_zero_right] at hcong; have h0 := hcong 0
  rw [Ideal.mem_span_singleton, MvPowerSeries.coeff_zero_eq_constantCoeff] at h0
  obtain ⟨c, hc⟩ : (p : 𝒪[L]) ^ e ∣ constantCoeff
      ((lubinTateHeightTwoFormalGroup p 𝒪[L]).invariantDerivation^[k] (PowerSeries.X ^ k)) := h0
  have hc0 := congrArg (coeff 0) (map_iteratedInvariantDerivation
    (lubinTateHeightTwoFormalGroup p 𝒪[L]) (algebraMap 𝒪[L] L) k (PowerSeries.X ^ k))
  rw [PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply] at hc0
  have h1 := constantCoeff_iteratedDerivation_smul_X_pow
    ((lubinTateHeightTwoFormalGroup p 𝒪[L]).map (algebraMap 𝒪[L] L)) (1 : L) k
  rw [one_smul, one_mul] at h1
  have hval : (k.factorial : L) = (p : L) ^ e * (c : L) := by
    have h := congrArg (algebraMap 𝒪[L] L) hc; rw [map_mul, map_pow, map_natCast] at h
    change _ = (p : L) ^ e * (c : L) at h
    rw [← h, hc0, coeff_zero_eq_constantCoeff_apply, map_pow, PowerSeries.map_X, h1]
  have hm_ne : (k.factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hc_ne : (c : L) ≠ 0 := fun h0 ↦ hm_ne (by rw [hval, h0, mul_zero])
  have hp_ne : ((p : 𝒪[L]) : L) ≠ 0 := fun h ↦
    (irreducible_prime_unramifiedQuadInt p L).ne_zero (Subtype.ext h)
  have hv := congrArg (fun u ↦ (normalizedValuation L u).toAdd)
    (show Units.mk0 (k.factorial : L) hm_ne =
        Units.mk0 ((p : 𝒪[L]) : L) hp_ne ^ e * Units.mk0 (c : L) hc_ne by ext; simpa using hval)
  rw [toAdd_normalizedValuation_natCast_unramifiedQuad p L k.factorial hm_ne, map_mul, map_pow,
    toAdd_mul, toAdd_pow, TauCeti.normalizedValuation_irreducible
      (irreducible_prime_unramifiedQuadInt p L), toAdd_ofAdd, nsmul_eq_mul, mul_one] at hv
  have := (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg
    (Units.mk0 (c : L) hc_ne)).mp c.2; omega

private lemma valuation_iteratedDerivation_inv_pow_X_pow_sq (e : ℕ) :
    let _ : IsLubinTateUniformizer p 2 (p : 𝒪[L]) := isLubinTateUniformizer_unramifiedQuad p L
    let F_L := (lubinTateHeightTwoFormalGroup p 𝒪[L]).map (algebraMap 𝒪[L] L)
    ∃ h_nz : constantCoeff (F_L.invariantDerivation^[p ^ 2]
        (((p : L) ^ e)⁻¹ • PowerSeries.X ^ (p ^ 2))) ≠ 0,
      (normalizedValuation L (Units.mk0 _ h_nz)).toAdd = (p + 1 : ℤ) - (e : ℤ) := by
  have hp : p.Prime := Fact.out; dsimp only
  let : IsLubinTateUniformizer p 2 (p : 𝒪[L]) := isLubinTateUniformizer_unramifiedQuad p L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  let : Algebra ℚ L := DivisionRing.toRatAlgebra
  have hval := constantCoeff_iteratedDerivation_smul_X_pow
    ((lubinTateHeightTwoFormalGroup p 𝒪[L]).map (algebraMap 𝒪[L] L)) (((p : L) ^ e)⁻¹) (p ^ 2)
  have hp_ne : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hfac_ne : (((p ^ 2).factorial : ℕ) : L) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p ^ 2))
  refine ⟨by rw [hval]; exact mul_ne_zero (inv_ne_zero (pow_ne_zero e hp_ne)) hfac_ne, ?_⟩
  rw [show Units.mk0 _ _ = (Units.mk0 (p : L) hp_ne ^ e)⁻¹ *
      Units.mk0 (((p ^ 2).factorial : ℕ) : L) hfac_ne by ext; simpa using hval,
    map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow,
    toAdd_normalizedValuation_natCast_unramifiedQuad p L p hp_ne,
    toAdd_normalizedValuation_natCast_unramifiedQuad p L (p ^ 2).factorial hfac_ne,
    Nat.multiplicity_self hp.one_lt, multiplicity_factorial_sq p, Nat.cast_add, Nat.cast_one,
    nsmul_eq_mul, mul_one]; ring

/-- **Drop-one counterexample (drop order `p`)**: for `k < p`, `D_F^[k] (X ^ k) ≢ 0 (mod p)`. -/
theorem not_cartier_jump_of_lt_prime {k : ℕ} (hk : k < p) :
    let _ : IsLubinTateUniformizer p 2 (p : 𝒪[L]) := isLubinTateUniformizer_unramifiedQuad p L
    ¬ SeriesCongruentMod (Ideal.span {(p : 𝒪[L])})
        ((lubinTateHeightTwoFormalGroup p 𝒪[L]).invariantDerivation^[k] (PowerSeries.X ^ k)) 0 := by
  have hp : p.Prime := Fact.out
  simpa only [pow_one] using not_cartier_jump_X_pow_aux p L (k := k) (e := 1) (by
    rw [multiplicity_eq_zero_of_not_dvd (by rw [hp.dvd_factorial]; omega)]; decide)

/-- **Drop-one counterexample (drop modulus `(p)`)**: `D_F^[p] (X ^ p) ≢ 0 (mod p ^ 2)`. -/
theorem not_cartier_jump_mod_prime_sq :
    let _ : IsLubinTateUniformizer p 2 (p : 𝒪[L]) := isLubinTateUniformizer_unramifiedQuad p L
    ¬ SeriesCongruentMod (Ideal.span {(p : 𝒪[L]) ^ 2})
        ((lubinTateHeightTwoFormalGroup p 𝒪[L]).invariantDerivation^[p] (PowerSeries.X ^ p)) 0 := by
  have hp : p.Prime := Fact.out
  refine not_cartier_jump_X_pow_aux p L (k := p) (e := 2) ?_
  rw [multiplicity_factorial (p := p) (n := p) (b := 2) (by
    rw [Nat.log_lt_iff_lt_pow hp.one_lt hp.ne_zero]; exact lt_self_pow₀ hp.one_lt (by decide)),
    show Ico 1 2 = {1} by decide, sum_singleton, pow_one, Nat.div_self hp.pos]; decide

/-- **Drop-one counterexample (drop odd-Frobenius restriction)**: at `a = p ^ 2` on `g = X`,
`(D_{F_L}^[p^2] X)(0)` has exact valuation `p = O_p(p^2, 0) < p + 1 = multiplicity p (p^2)!`. -/
theorem exact_valuation_even_drop_at_prime_sq :
    let _ : IsLubinTateUniformizer p 2 (p : 𝒪[L]) := isLubinTateUniformizer_unramifiedQuad p L
    let F_L := (lubinTateHeightTwoFormalGroup p 𝒪[L]).map (algebraMap 𝒪[L] L)
    ∃ h_nz : constantCoeff (F_L.invariantDerivation^[p ^ 2] PowerSeries.X) ≠ 0,
      (normalizedValuation L (Units.mk0 _ h_nz)).toAdd = p ∧
      (p : ℤ) < (multiplicity p (p ^ 2).factorial : ℤ) := by
  have hp : p.Prime := Fact.out; dsimp only
  let : IsLubinTateUniformizer p 2 (p : 𝒪[L]) := isLubinTateUniformizer_unramifiedQuad p L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  let : Algebra ℚ L := DivisionRing.toRatAlgebra
  set F_L := (lubinTateHeightTwoFormalGroup p 𝒪[L]).map (algebraMap 𝒪[L] L)
  have hfe := congrArg (coeff (p ^ 2)) (lubinTateHeightTwo_exp_functional_eq p (algebraMap 𝒪[L] L))
  rw [map_add, coeff_smul, smul_eq_mul, PowerSeries.coeff_rescale, coeff_exp_pow_self] at hfe
  have h1lt : 1 < p ^ 2 := Nat.one_lt_pow (by decide) hp.one_lt
  obtain ⟨u, hu⟩ := IsLubinTateUniformizer.isUnit_one_sub_pow (p := p) (r := 2) (π := (p : 𝒪[L]))
    (p ^ 2 - 1) (by omega)
  have hrel : ((p : L) * ((p : L) ^ (p ^ 2 - 1) - 1)) *
      constantCoeff (F_L.invariantDerivation^[p ^ 2] PowerSeries.X) = ((p ^ 2).factorial : L) := by
    have hp2 : (p : L) ^ (p ^ 2) = (p : L) * (p : L) ^ (p ^ 2 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h1lt.le]
    have he1 : ((p : L) * ((p : L) ^ (p ^ 2 - 1) - 1)) * coeff (p ^ 2) F_L.exp = 1 := by
      linear_combination -hfe - coeff (p ^ 2) F_L.exp * hp2
    rw [constantCoeff_iteratedInvariantDerivation_eq_factorial_mul_coeff_exp,
      PowerSeries.subst_X (HasSubst.of_constantCoeff_zero' F_L.constantCoeff_exp), ← mul_assoc,
      mul_comm ((p : L) * _), mul_assoc, he1, mul_one]
  have hfac_ne : (((p ^ 2).factorial : ℕ) : L) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p ^ 2))
  have hnz : constantCoeff (F_L.invariantDerivation^[p ^ 2] PowerSeries.X) ≠ 0 :=
    fun h0 ↦ hfac_ne (by rw [← hrel, h0, mul_zero])
  have hp_ne : ((p : 𝒪[L]) : L) ≠ 0 := fun h ↦
    (irreducible_prime_unramifiedQuadInt p L).ne_zero (Subtype.ext h)
  have huL_eq : ((p : L) ^ (p ^ 2 - 1) - 1) = -((u : 𝒪[L]) : L) := by
    have hmap := congrArg (algebraMap 𝒪[L] L) hu
    change ((u : 𝒪[L]) : L) = 1 - (p : L) ^ (p ^ 2 - 1) at hmap; rw [hmap]; ring
  have hu_ne : ((p : L) ^ (p ^ 2 - 1) - 1) ≠ 0 := by
    rw [huL_eq, neg_ne_zero]; exact fun h ↦ u.ne_zero (Subtype.ext h)
  refine ⟨hnz, ?_, by rw [multiplicity_factorial_sq p]; omega⟩
  have hv_u : (normalizedValuation L (Units.mk0 ((p : L) ^ (p ^ 2 - 1) - 1) hu_ne)).toAdd = 0 := by
    rw [show Units.mk0 ((p : L) ^ (p ^ 2 - 1) - 1) hu_ne =
        -(Units.map (algebraMap 𝒪[L] L : 𝒪[L] →* L) u) by
        ext; change _ = -((u : 𝒪[L]) : L); exact huL_eq,
      TauCeti.normalizedValuation_neg, (TauCeti.normalizedValuation_eq_one_iff _).mpr
        ((Valuation.Integers.isUnit_iff_valuation_eq_one
          (Valuation.integer.integers (ValuativeRel.valuation L))).mp u.isUnit), toAdd_one]
  have hv := congrArg (fun x ↦ (normalizedValuation L x).toAdd)
    (show Units.mk0 ((p : 𝒪[L]) : L) hp_ne * Units.mk0 ((p : L) ^ (p ^ 2 - 1) - 1) hu_ne *
        Units.mk0 _ hnz = Units.mk0 (((p ^ 2).factorial : ℕ) : L) hfac_ne by ext; simpa using hrel)
  rw [map_mul (normalizedValuation L), map_mul (normalizedValuation L), toAdd_mul, toAdd_mul,
    TauCeti.normalizedValuation_irreducible (irreducible_prime_unramifiedQuadInt p L), toAdd_ofAdd,
    hv_u, add_zero, toAdd_normalizedValuation_natCast_unramifiedQuad p L (p ^ 2).factorial hfac_ne,
    multiplicity_factorial_sq p] at hv; omega

/-- **Drop-one counterexample (drop `HasLogJetOrder`)**: at `w = 1, a = p ^ 2`,
`p ^ (-3) • X ^ (p ^ 2)` fails `HasLogJetOrder` and attains valuation `p - 2 < O_p(p^2, 1)`. -/
theorem not_valuation_bound_of_drop_logJetOrder :
    let _ : IsLubinTateUniformizer p 2 (p : 𝒪[L]) := isLubinTateUniformizer_unramifiedQuad p L
    let F_L := (lubinTateHeightTwoFormalGroup p 𝒪[L]).map (algebraMap 𝒪[L] L)
    let g : PowerSeries L := ((p : L) ^ 3)⁻¹ • PowerSeries.X ^ (p ^ 2)
    ¬ HasLogJetOrder (algebraMap 𝒪[L] L) p 1 g ∧
      ∃ h_nz : constantCoeff (F_L.invariantDerivation^[p ^ 2] g) ≠ 0,
        (normalizedValuation L (Units.mk0 _ h_nz)).toAdd <
          (oddFrobeniusValuationSum p (p ^ 2) 1 : ℤ) := by
  have hp : p.Prime := Fact.out
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  have hp_ne : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨hnz, hv⟩ := valuation_iteratedDerivation_inv_pow_X_pow_sq p L 3
  refine ⟨fun hjet ↦ ?_, hnz, ?_⟩
  · obtain ⟨c, hc⟩ := hjet (p ^ 2)
    rw [show Nat.log (p ^ 2) (p ^ 2) = 1 by
        simpa using Nat.log_pow (Nat.one_lt_pow (by decide) hp.one_lt) 1,
      mul_one, pow_one, coeff_smul, smul_eq_mul, coeff_X_pow] at hc
    simp only [↓reduceIte, mul_one] at hc
    have hval : ((p : L) ^ 2)⁻¹ = (c : L) := by
      change (p : L) * ((p : L) ^ 3)⁻¹ = (c : L) at hc; rw [← hc]; field_simp [hp_ne]
    have hc_ne : (c : L) ≠ 0 := hval ▸ inv_ne_zero (pow_ne_zero 2 hp_ne)
    have hnonneg := (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg
      (Units.mk0 (c : L) hc_ne)).mp c.2
    rw [show Units.mk0 (c : L) hc_ne = (Units.mk0 (p : L) hp_ne ^ 2)⁻¹ by
        ext; simpa using hval.symm,
      map_inv, map_pow, toAdd_inv, toAdd_pow,
      toAdd_normalizedValuation_natCast_unramifiedQuad p L p hp_ne,
      Nat.multiplicity_self hp.one_lt] at hnonneg; norm_num at hnonneg
  · have hO1 : oddFrobeniusValuationSum p (p ^ 2) 1 = p - 1 := by
      rw [oddFrobeniusValuationSum_eq_sum_Icc hp.two_le (N := 2) (by rw [Nat.log_pow hp.one_lt 2]),
        show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)]
      simp [show Odd (1 : ℕ) by decide, show ¬ Odd (2 : ℕ) by decide, sq,
        Nat.mul_div_cancel p hp.pos]
    rw [hv, hO1]; have hp2 : 2 ≤ p := hp.two_le; omega

/-- **Exact tightness at `w = p + 1`**: `p ^ (-(p + 1)) • X ^ (p ^ 2)` attains valuation `0`. -/
theorem exact_attainment_at_threshold_prime_add_one :
    let _ : IsLubinTateUniformizer p 2 (p : 𝒪[L]) := isLubinTateUniformizer_unramifiedQuad p L
    let F_L := (lubinTateHeightTwoFormalGroup p 𝒪[L]).map (algebraMap 𝒪[L] L)
    let g : PowerSeries L := ((p : L) ^ (p + 1))⁻¹ • PowerSeries.X ^ (p ^ 2)
    HasLogJetOrder (algebraMap 𝒪[L] L) p (p + 1) g ∧
      oddFrobeniusValuationSum p (p ^ 2) (p + 1) = 0 ∧
      ∃ h_nz : constantCoeff (F_L.invariantDerivation^[p ^ 2] g) ≠ 0,
        (normalizedValuation L (Units.mk0 _ h_nz)).toAdd = 0 := by
  have hp : p.Prime := Fact.out
  have hO0 : oddFrobeniusValuationSum p (p ^ 2) (p + 1) = 0 := sum_eq_zero fun i hi ↦ by
    split_ifs
    · have hp_le : p ≤ p ^ i := le_trans (by simp) (Nat.pow_le_pow_right hp.pos (mem_Icc.mp hi).1)
      have : p ^ 2 / p ^ i ≤ p :=
        (Nat.div_le_iff_le_mul_add_pred (pow_pos hp.pos i)).mpr (by nlinarith); omega
    · rfl
  obtain ⟨hnz, hv⟩ := valuation_iteratedDerivation_inv_pow_X_pow_sq p L (p + 1)
  exact ⟨hasLogJetOrder_inv_pow_smul_X_pow_sq p L (p + 1), hO0, hnz, by rw [hv]; simp⟩

/-- **Drop-one counterexample (drop `w ≤ p + 1`)**: at `w = p + 2`, `p ^ (-(p + 2)) • X ^ (p ^ 2)`
satisfies `HasLogJetOrder` yet attains valuation `-1 < O_p(p^2, p + 2)`. -/
theorem not_valuation_bound_of_drop_jetOrder_threshold :
    let _ : IsLubinTateUniformizer p 2 (p : 𝒪[L]) := isLubinTateUniformizer_unramifiedQuad p L
    let F_L := (lubinTateHeightTwoFormalGroup p 𝒪[L]).map (algebraMap 𝒪[L] L)
    let g : PowerSeries L := ((p : L) ^ (p + 2))⁻¹ • PowerSeries.X ^ (p ^ 2)
    HasLogJetOrder (algebraMap 𝒪[L] L) p (p + 2) g ∧
      ∃ h_nz : constantCoeff (F_L.invariantDerivation^[p ^ 2] g) ≠ 0,
        (normalizedValuation L (Units.mk0 _ h_nz)).toAdd = -1 ∧
          (normalizedValuation L (Units.mk0 _ h_nz)).toAdd <
            (oddFrobeniusValuationSum p (p ^ 2) (p + 2) : ℤ) := by
  obtain ⟨hnz, hv⟩ := valuation_iteratedDerivation_inv_pow_X_pow_sq p L (p + 2)
  have hv1 : (normalizedValuation L (Units.mk0 _ hnz)).toAdd = -1 := by rw [hv]; push_cast; omega
  exact ⟨hasLogJetOrder_inv_pow_smul_X_pow_sq p L (p + 2), hnz, hv1, by
    rw [hv1]; have : (0 : ℤ) ≤ oddFrobeniusValuationSum p (p ^ 2) (p + 2) :=
      Int.natCast_nonneg _; omega⟩
end SharpnessOverUnramifiedQuad

/-- Closed `0`-binder ground evaluation over `unramifiedQuadField 5`: verifies residue cardinality
`25`, exact residue height `2`, the mod-`5` Cartier–Hasse jump on `X ^ 5 + X`, and exact normalized
`5`-adic valuation `5 = O_5(25, 0)` of `(D_{F_L}^[25] X)(0)`. -/
theorem lubinTate_five_ground_exact_eval :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let E := unramifiedQuadField 5
    let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[5] (PadicAlgCl 5) E
    let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[5] (PadicAlgCl 5) E
    let _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[5] (PadicAlgCl 5) E
    let _ := TauCeti.finiteIntermediateField_valuativeExtension ℚ_[5] (PadicAlgCl 5) E
    let _ : TauCeti.IsUnramified ℚ_[5] E := TauCeti.isUnramified_unramifiedExtension
    let _ : Algebra.IsQuadraticExtension ℚ_[5] E :=
      ⟨TauCeti.finrank_unramifiedExtension (by decide)⟩
    let _ : IsLubinTateUniformizer 5 2 (5 : 𝒪[E]) := isLubinTateUniformizer_unramifiedQuad 5 E
    let F := lubinTateHeightTwoFormalGroup 5 𝒪[E]
    let F_E := F.map (algebraMap 𝒪[E] E)
    Nat.card 𝓀[E] = 25 ∧ (F.map (IsLocalRing.residue 𝒪[E])).height 5 = 2 ∧
      SeriesCongruentMod (Ideal.span {(5 : 𝒪[E])})
        (F.invariantDerivation^[5] (PowerSeries.X ^ 5 + PowerSeries.X)) 0 ∧
      ∃ h_nz : constantCoeff (F_E.invariantDerivation^[25] PowerSeries.X) ≠ 0,
        (normalizedValuation E (Units.mk0 _ h_nz)).toAdd = 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have haux : ∀ (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
      [IsNonarchimedeanLocalField L] [Algebra ℚ_[5] L] [ValuativeExtension ℚ_[5] L]
      [TauCeti.IsUnramified ℚ_[5] L] [Algebra.IsQuadraticExtension ℚ_[5] L],
      let _ : IsLubinTateUniformizer 5 2 (5 : 𝒪[L]) := isLubinTateUniformizer_unramifiedQuad 5 L
      let F := lubinTateHeightTwoFormalGroup 5 𝒪[L]; let F_L := F.map (algebraMap 𝒪[L] L)
      Nat.card 𝓀[L] = 25 ∧ (F.map (IsLocalRing.residue 𝒪[L])).height 5 = 2 ∧
        SeriesCongruentMod (Ideal.span {(5 : 𝒪[L])})
          (F.invariantDerivation^[5] (PowerSeries.X ^ 5 + PowerSeries.X)) 0 ∧
        ∃ h_nz : constantCoeff (F_L.invariantDerivation^[25] PowerSeries.X) ≠ 0,
          (normalizedValuation L (Units.mk0 _ h_nz)).toAdd = 5 := fun L _ _ _ _ _ _ _ _ ↦ by
    let : IsLubinTateUniformizer 5 2 (5 : 𝒪[L]) := isLubinTateUniformizer_unramifiedQuad 5 L
    have hmax : IsLocalRing.maximalIdeal 𝒪[L] = Ideal.span {(5 : 𝒪[L])} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer (5 : 𝒪[L])).mp
        (irreducible_prime_unramifiedQuadInt 5 L)
    have h5 : ((5 : ℕ) : 𝓀[L]) = 0 := by
      rw [← map_natCast (IsLocalRing.residue 𝒪[L]), IsLocalRing.residue_eq_zero_iff, hmax]
      exact Ideal.mem_span_singleton_self _
    have : CharP 𝓀[L] 5 := ringChar.of_eq <|
      ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ (ringChar.dvd h5)).resolve_left fun h1 ↦
        (one_ne_zero : (1 : 𝓀[L]) ≠ 0) (by simpa [h1] using ringChar.Nat.cast_ringChar (R := 𝓀[L]))
    obtain ⟨hnz, hv, _⟩ := exact_valuation_even_drop_at_prime_sq 5 L
    exact ⟨by simpa using natCard_residueField_unramifiedQuad 5 L,
      lubinTateHeightTwo_height_residue 5 𝒪[L] hmax,
      lubinTate_heightTwo_cartier_jump_unramifiedQuad 5 L (PowerSeries.X ^ 5 + PowerSeries.X),
      hnz, by simpa using hv⟩
  let E := unramifiedQuadField 5
  let := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[5] (PadicAlgCl 5) E
  let := TauCeti.finiteIntermediateFieldTopology ℚ_[5] (PadicAlgCl 5) E
  let := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[5] (PadicAlgCl 5) E
  let := TauCeti.finiteIntermediateField_valuativeExtension ℚ_[5] (PadicAlgCl 5) E
  let : TauCeti.IsUnramified ℚ_[5] E := TauCeti.isUnramified_unramifiedExtension
  let : Algebra.IsQuadraticExtension ℚ_[5] E := ⟨TauCeti.finrank_unramifiedExtension (by decide)⟩
  exact haux E
end
end GroundEvaluationsAndSharpness
end PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.SerreTateCompletion.LubinTateJump
