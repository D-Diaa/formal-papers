/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Deformation.SerreTateCanonical
public import PaperLib.NumberTheory.AbelianVariety.SerreTate.KodairaSpencerLog
public import PaperLib.NumberTheory.LocalField.MessingCrystal.GrothendieckMessing
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Kaehler.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Katz's Crystalline Theorem: Kodaira–Spencer, Gauss–Manin, and Frobenius Splitting

Bridges `MessingCrystal` (Grothendieck–Messing divided-power crystals) with canonical Serre–Tate
coordinates (`SerreTateCanonical`, `PaperLib.SerreTate.KodairaSpencerLog`):
1. Universal PD-logarithm differentiation `pdDeriv_pdLogElem` (`D (log_γ(u - 1)) = u⁻¹ • D u`)
   and agreement with `PaperLib.SerreTate.dlogFormalGm`.
2. Bijection `serreTateHodgeFiltrationEquiv` between Serre–Tate coordinate matrices `q ∈ 1 + T.I`
   and admissible Hodge filtrations on `PDCrystal.ordinaryCrystal`, Katz's crystalline
   Kodaira–Spencer theorem (`crystalKodairaSpencer_single_eq_dlog`), and derivation of
   `PaperLib.SerreTate.gaussManinCovariantDeriv` by Hodge-frame conjugation (`hodgeFrameAut`).
3. Crystalline Frobenius `Φ_{p,φ}` and Verschiebung `V_{p,φ}`, Katz's Frobenius formula
   `Φ_{p,φ}(Fil¹_{q₁}) ⊆ Fil¹_{q₂} ↔ φ(q₁) = q₂^p`, universal formal torus Frobenius lift
   `φ^*(1 + t_s) = (1 + t_s)^p` lifting absolute Frobenius mod `p` on `W(k)[[t_s]]`, and
   uniqueness of the canonical-lift Frobenius splitting `𝒟_ord(T) = U_can ⊕ Fil¹_can`.
4. Three closed `0`-binder ground witnesses and sharpness counterexamples over `ZMod 9 ↠ ZMod 3`,
   `DualNumber (ZMod 3)`, and `DualNumber (ZMod 2)`.

## References

* N. M. Katz, *Serre–Tate local moduli*, LNM 868, Springer, 1981, pp. 138–202, §§3–4.
* P. Deligne, *Cristaux ordinaires et coordonnées canoniques*, LNM 868, Springer, 1981, pp. 80–137.
* W. Messing, *The Crystals Associated to Barsotti–Tate Groups*, LNM 264, Springer, 1972, Ch. IV–V.
-/

public section

noncomputable section

open CategoryTheory DividedPowers IsLocalRing MessingCrystal PaperLib
open TauCeti TauCeti.Deformation
open scoped DualNumber TensorProduct WittVector.ConstantCoeff

namespace PaperLib.AlgebraicGeometry.Deformation

universe u v w

/-! ### 1. Divided-Power Derivations and Logarithmic Differentiation -/

section PDDerivation

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
  {M : Type*} [AddCommGroup M] [Module S M] [Module R M]

/-- A derivation `D : Derivation R S M` is a divided-power derivation with respect to `(I, hI)`
if `D (γ_{n+1}(x)) = γ_n(x) • D x` for all `n : ℕ` and `x ∈ I`. -/
@[expose] def IsPDDerivation {I : Ideal S} (hI : DividedPowers I) (D : Derivation R S M) : Prop :=
  ∀ n : ℕ, ∀ x ∈ I, D (hI.dpow (n + 1) x) = hI.dpow n x • D x

private theorem one_add_mul_geom_sum_neg (y : S) :
    ∀ N : ℕ, (1 + y) * ∑ n ∈ Finset.range N, (-y) ^ n = 1 - (-y) ^ N
  | 0 => by simp
  | N + 1 => by rw [Finset.sum_range_succ, mul_add, one_add_mul_geom_sum_neg y N, pow_succ]; ring

/-- Every `R`-derivation into an `I`-torsion module on a PD ideal with `filtration 2 = ⊥` is a
divided-power derivation. -/
theorem isPDDerivation_of_filtration_two {I : Ideal S} (hI : DividedPowers I)
    (h2 : PaperLib.DividedPowers.filtration hI 2 = ⊥)
    (D : Derivation R S M) (hIM : ∀ a ∈ I, ∀ m : M, a • m = 0) : IsPDDerivation hI D := by
  rintro (_ | m) x hx
  · rw [zero_add, hI.dpow_one hx, hI.dpow_zero hx, one_smul]
  · have hz : hI.dpow (m + 2) x = 0 :=
      Ideal.mem_bot.mp (h2 ▸ PaperLib.DividedPowers.dpow_mem_filtration hI (by omega) hx)
    rw [hz, map_zero, hIM _ (hI.dpow_mem (Nat.succ_ne_zero m) hx)]

/-- On a square-zero PD ideal with `filtration 2 = ⊥`, a derivation `D` is a PD-derivation iff
`x • D x = 0` for every `x ∈ I`. -/
theorem isPDDerivation_iff_of_filtration_two {I : Ideal S} (hI : DividedPowers I)
    (h2 : PaperLib.DividedPowers.filtration hI 2 = ⊥) (D : Derivation R S M) :
    IsPDDerivation hI D ↔ ∀ x ∈ I, x • D x = 0 := by
  refine ⟨fun hD x hx ↦ ?_, fun hzero n x hx ↦ ?_⟩
  · have h1 := hD 1 x hx
    have hz : hI.dpow 2 x = 0 :=
      Ideal.mem_bot.mp (h2 ▸ PaperLib.DividedPowers.dpow_mem_filtration hI le_rfl hx)
    rw [hz, map_zero, hI.dpow_one hx] at h1; exact h1.symm
  · rcases n with _ | (_ | k)
    · rw [zero_add, hI.dpow_one hx, hI.dpow_zero hx, one_smul]
    · have hz : hI.dpow 2 x = 0 :=
        Ideal.mem_bot.mp (h2 ▸ PaperLib.DividedPowers.dpow_mem_filtration hI le_rfl hx)
      rw [hz, map_zero, zero_add, hI.dpow_one hx, hzero x hx]
    · have hz1 : hI.dpow (k + 3) x = 0 :=
        Ideal.mem_bot.mp (h2 ▸ PaperLib.DividedPowers.dpow_mem_filtration hI (by omega) hx)
      have hz2 : hI.dpow (k + 2) x = 0 :=
        Ideal.mem_bot.mp (h2 ▸ PaperLib.DividedPowers.dpow_mem_filtration hI (by omega) hx)
      rw [hz1, map_zero, hz2, zero_smul]

/-- **Universal Divided-Power Logarithmic Differentiation**: on any PD-nilpotent ideal `(I, hI)`
in any characteristic, every PD-derivation `D` satisfies `D (log_γ(u - 1)) = u⁻¹ • D u` for every
unit `u ∈ 1 + I`. -/
theorem pdDeriv_pdLogElem {I : Ideal S} (hI : DividedPowers I)
    [hNil : PaperLib.DividedPowers.IsNilpotent hI]
    {D : Derivation R S M} (hD : IsPDDerivation hI D) (u : Sˣ) (hu : (u : S) - 1 ∈ I) :
    D (pdLogElem hI ((u : S) - 1)) = ((u⁻¹ : Sˣ) : S) • D (u : S) := by
  obtain ⟨N, hN0, hN⟩ := (PaperLib.DividedPowers.isNilpotent_iff hI).mp hNil
  set y : S := (u : S) - 1
  have hy1 : 1 + y = (u : S) := add_sub_cancel 1 (u : S)
  have hDu : D (u : S) = D y := by rw [← hy1, map_add, Derivation.map_one_eq_zero, zero_add]
  have hDlog : D (pdLogElem hI y) = (∑ n ∈ Finset.range (N - 1), (-y) ^ n) • D y := by
    rw [pdLogElem_eq_trunc hI hN hu, pdLogTrunc_def, map_sum, Finset.sum_Ico_eq_sum_range,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_zsmul, add_comm 1 n, Nat.add_sub_cancel, hD n y hu, ← smul_assoc, zsmul_eq_mul,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, mul_assoc,
      hI.factorial_mul_dpow_eq_pow hu, ← mul_pow, neg_one_mul]
  have hdpN : hI.dpow N y = 0 :=
    Ideal.mem_bot.mp (hN ▸ PaperLib.DividedPowers.dpow_mem_filtration hI le_rfl hu)
  have hlast : hI.dpow (N - 1) y • D y = 0 := by
    have hstep := hD (N - 1) y hu
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hN0), hdpN, map_zero] at hstep; exact hstep.symm
  have hkill : (-y) ^ (N - 1) • D y = 0 := by
    rw [show (-y) ^ (N - 1) =
        ((-1 : S) ^ (N - 1) * ((N - 1).factorial : S)) * hI.dpow (N - 1) y by
      rw [mul_assoc, hI.factorial_mul_dpow_eq_pow hu, ← mul_pow, neg_one_mul],
      mul_smul, hlast, smul_zero]
  have hmul : (u : S) • D (pdLogElem hI y) = D (u : S) := by
    calc (u : S) • D (pdLogElem hI y)
        = (1 + y) • ((∑ n ∈ Finset.range (N - 1), (-y) ^ n) • D y) := by rw [hy1, hDlog]
      _ = ((1 + y) * ∑ n ∈ Finset.range (N - 1), (-y) ^ n) • D y := (mul_smul _ _ _).symm
      _ = D y := by rw [one_add_mul_geom_sum_neg, sub_smul, one_smul, hkill, sub_zero]
      _ = D (u : S) := hDu.symm
  rw [← one_smul S (D (pdLogElem hI y)), ← Units.inv_mul u, mul_smul, hmul]

/-- Bridge to Katz's Kähler logarithmic differential `PaperLib.SerreTate.dlogFormalGm`: on any
`A : ArtinLocalAlg Λ k` with a PD-nilpotent ideal `(I, hI)`, any PD-derivation `D` satisfies
`D (log_γ(u - 1)) = D.liftKaehlerDifferential (dlogFormalGm u)`. -/
theorem pdDeriv_pdLogElem_eq_liftKaehlerDifferential_dlog {Λ : Type*} [CommRing Λ]
    {k : Type v} [Field k] [Algebra Λ k] {A : ArtinLocalAlg Λ k}
    {I : Ideal A.obj.left} (hI : DividedPowers I) [PaperLib.DividedPowers.IsNilpotent hI]
    {M' : Type*} [AddCommGroup M'] [Module A.obj.left M'] [Module Λ M']
    [IsScalarTower Λ A.obj.left M']
    {D : Derivation Λ A.obj.left M'} (hD : IsPDDerivation hI D)
    (u : PaperLib.SerreTate.FormalGm A) (hu : ((u.1 : (A.obj.left)ˣ) : A.obj.left) - 1 ∈ I) :
    D (pdLogElem hI (((u.1 : (A.obj.left)ˣ) : A.obj.left) - 1)) =
      D.liftKaehlerDifferential (PaperLib.SerreTate.dlogFormalGm u) := by
  rw [PaperLib.SerreTate.liftKaehlerDifferential_dlogFormalGm]
  exact pdDeriv_pdLogElem hI hD u.1 hu

end PDDerivation

/-! ### 2. Grothendieck–Messing Hodge Filtrations and Crystalline Kodaira–Spencer -/

section CrystallineHodgeAndKodairaSpencer

variable {A : Type u} [CommRing A] {J : Ideal A} (hJ : DividedPowers J)
  (S₀ : Type w) [CommRing S₀] [Algebra A S₀]

/-- The multiplicative subgroup `1 + T.I ≤ T.Sˣ` attached to a fixed-base PD thickening `T`. -/
abbrev fixedBaseOneAdd (T : FixedBasePDThickening.{u, v, w} hJ S₀) : Subgroup T.Sˣ :=
  oneAddKerSubgroup T.q.toRingHom

theorem mem_fixedBaseOneAdd_iff {T : FixedBasePDThickening.{u, v, w} hJ S₀} {u : T.Sˣ} :
    u ∈ fixedBaseOneAdd hJ S₀ T ↔ (u : T.S) - 1 ∈ T.I := by
  rw [fixedBaseOneAdd, mem_oneAddKerSubgroup_iff, T.ker_q]

/-- Divided-power logarithm `u ↦ log_γ(u - 1) ∈ T.I` on `fixedBaseOneAdd hJ S₀ T`. -/
@[expose] def fixedBasePdLog (T : FixedBasePDThickening.{u, v, w} hJ S₀)
    [PaperLib.DividedPowers.IsNilpotent T.dpow] (u : fixedBaseOneAdd hJ S₀ T) : T.S :=
  pdLogElem T.dpow (((u : T.Sˣ) : T.S) - 1)

theorem fixedBasePdLog_mem (T : FixedBasePDThickening.{u, v, w} hJ S₀)
    [PaperLib.DividedPowers.IsNilpotent T.dpow] (u : fixedBaseOneAdd hJ S₀ T) :
    fixedBasePdLog hJ S₀ T u ∈ T.I :=
  pdLogElem_mem T.dpow ((mem_fixedBaseOneAdd_iff hJ S₀).mp u.2)

@[simp]
theorem fixedBasePdLog_one (T : FixedBasePDThickening.{u, v, w} hJ S₀)
    [PaperLib.DividedPowers.IsNilpotent T.dpow] : fixedBasePdLog hJ S₀ T 1 = 0 := by
  simp [fixedBasePdLog]

theorem fixedBasePdLog_mul (T : FixedBasePDThickening.{u, v, w} hJ S₀)
    [PaperLib.DividedPowers.IsNilpotent T.dpow] (u v : fixedBaseOneAdd hJ S₀ T) :
    fixedBasePdLog hJ S₀ T (u * v) = fixedBasePdLog hJ S₀ T u + fixedBasePdLog hJ S₀ T v := by
  unfold fixedBasePdLog
  rw [show (((u * v : fixedBaseOneAdd hJ S₀ T) : T.Sˣ) : T.S) - 1 =
      (1 + (((u : T.Sˣ) : T.S) - 1)) * (1 + (((v : T.Sˣ) : T.S) - 1)) - 1 by
    simp only [Subgroup.coe_mul, Units.val_mul, add_sub_cancel],
    pdLogElem_mul T.dpow ((mem_fixedBaseOneAdd_iff hJ S₀).mp u.2)
      ((mem_fixedBaseOneAdd_iff hJ S₀).mp v.2)]

theorem fixedBasePdLog_pow (T : FixedBasePDThickening.{u, v, w} hJ S₀)
    [PaperLib.DividedPowers.IsNilpotent T.dpow] (u : fixedBaseOneAdd hJ S₀ T) (n : ℕ) :
    fixedBasePdLog hJ S₀ T (u ^ n) = (n : T.S) * fixedBasePdLog hJ S₀ T u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, fixedBasePdLog_mul, ih, Nat.cast_succ, add_mul, one_mul]

theorem fixedBasePdLog_injective (T : FixedBasePDThickening.{u, v, w} hJ S₀)
    [PaperLib.DividedPowers.IsNilpotent T.dpow] : Function.Injective (fixedBasePdLog hJ S₀ T) := by
  intro u v huv
  have hexp := congrArg (pdExpElem T.dpow) huv
  dsimp only [fixedBasePdLog] at hexp
  rw [pdExpElem_pdLogElem T.dpow ((mem_fixedBaseOneAdd_iff hJ S₀).mp u.2),
    pdExpElem_pdLogElem T.dpow ((mem_fixedBaseOneAdd_iff hJ S₀).mp v.2),
    add_sub_cancel, add_sub_cancel] at hexp
  exact Subtype.ext (Units.ext hexp)

/-- Divided-power exponential `x ↦ exp_γ(x) ∈ 1 + T.I` on `T.I`. -/
@[expose] def fixedBasePdExp (T : FixedBasePDThickening.{u, v, w} hJ S₀)
    [PaperLib.DividedPowers.IsNilpotent T.dpow] (x : T.I) : fixedBaseOneAdd hJ S₀ T :=
  ⟨(isUnit_pdExpElem T.dpow x.2).unit,
    (mem_fixedBaseOneAdd_iff hJ S₀).mpr (by simpa using pdExpElem_sub_one_mem T.dpow x.2)⟩

@[simp]
theorem fixedBasePdLog_fixedBasePdExp (T : FixedBasePDThickening.{u, v, w} hJ S₀)
    [PaperLib.DividedPowers.IsNilpotent T.dpow] (x : T.I) :
    fixedBasePdLog hJ S₀ T (fixedBasePdExp hJ S₀ T x) = (x : T.S) := by
  unfold fixedBasePdLog fixedBasePdExp; simpa using pdLogElem_pdExpElem T.dpow x.2

@[simp]
theorem fixedBasePdExp_fixedBasePdLog (T : FixedBasePDThickening.{u, v, w} hJ S₀)
    [PaperLib.DividedPowers.IsNilpotent T.dpow] (u : fixedBaseOneAdd hJ S₀ T) :
    fixedBasePdExp hJ S₀ T ⟨fixedBasePdLog hJ S₀ T u, fixedBasePdLog_mem hJ S₀ T u⟩ = u :=
  fixedBasePdLog_injective hJ S₀ T (fixedBasePdLog_fixedBasePdExp hJ S₀ T _)

variable (d c : ℕ) (T : FixedBasePDThickening.{u, v, w} hJ S₀)

/-- The canonical unit-root (slope-`0`) submodule `T.S^d × {0}` inside `𝒟_ord(T)`. -/
def canonicalUnitRootSubmodule :
    Submodule T.S ((PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T) :=
  ((⊤ : Submodule T.S (Fin d → T.S)).prod (⊥ : Submodule T.S (Fin c → T.S))).comap
    (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T).toLinearMap

@[simp]
theorem mem_canonicalUnitRootSubmodule_iff
    (x : (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T) :
    x ∈ canonicalUnitRootSubmodule hJ S₀ d c T ↔
      (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).2 = 0 := by
  simp [canonicalUnitRootSubmodule, Submodule.mem_prod]

private lemma isCompl_canonicalHodge_unitRoot_aux :
    IsCompl (((⊥ : Submodule T.S (Fin d → T.S)).prod (⊤ : Submodule T.S (Fin c → T.S))).comap
        (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T).toLinearMap)
      (canonicalUnitRootSubmodule hJ S₀ d c T) := by
  set e := PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  refine ⟨fun x ⟨hxF, hxU⟩ ↦ by
      change x = 0; apply e.injective; rw [map_zero]
      exact Prod.ext hxF.1 ((mem_canonicalUnitRootSubmodule_iff hJ S₀ d c T x).mp hxU),
    fun x _ ↦ ?_⟩
  rw [show x = e.symm (0, (e x).2) + e.symm ((e x).1, 0) by apply e.injective; simp]
  exact Submodule.add_mem_sup (by simp [Submodule.mem_prod, e])
    ((mem_canonicalUnitRootSubmodule_iff hJ S₀ d c T _).mpr (by
      change (e (e.symm ((e x).1, 0))).2 = 0; simp))

/-- The canonical admissible lift `Fil¹_can = {0} × T.S^c` of `ordinaryHodgeFiltration` to `T`,
corresponding to Serre–Tate parameter `q = 1`. -/
def canonicalHodgeFiltration :
    AdmissibleFiltration (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c) T
      (ordinaryHodgeFiltration hJ S₀ d c T) where
  filT := ((⊥ : Submodule T.S (Fin d → T.S)).prod (⊤ : Submodule T.S (Fin c → T.S))).comap
    (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T).toLinearMap
  isDirectSummand := ⟨canonicalUnitRootSubmodule hJ S₀ d c T,
    isCompl_canonicalHodge_unitRoot_aux hJ S₀ d c T⟩
  baseChange_eq := by
    let 𝒟 := PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c
    let eEval := PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T
    let eBase := ordinaryBaseEvalEquiv hJ S₀ d c T
    refine le_antisymm (Submodule.span_le.mpr ?_) fun z hz ↦ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, mem_ordinaryHodgeFiltration_iff, ordinaryBaseEvalEquiv_baseEvalMap]
      ext i; dsimp only; rw [show (eEval x).1 = 0 from hx.1, Pi.zero_apply, map_zero]; rfl
    · have hz1 : (eBase z).1 = 0 := (mem_ordinaryHodgeFiltration_iff hJ S₀ d c T z).mp hz
      let w : 𝒟.eval T := eEval.symm (0, fun j ↦ Function.surjInv T.q_surjective ((eBase z).2 j))
      have hbw : 𝒟.baseEvalMap T w = z := eBase.injective <| by
        rw [ordinaryBaseEvalEquiv_baseEvalMap]
        refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
        · change T.q ((eEval (eEval.symm _)).1 i) = (eBase z).1 i; simp [hz1]
        · change T.q ((eEval (eEval.symm _)).2 j) = (eBase z).2 j
          simp [Function.surjInv_eq T.q_surjective]
      exact hbw ▸ Submodule.subset_span ⟨w, by simp [w, eEval], rfl⟩

@[simp]
theorem mem_canonicalHodgeFiltration_iff
    (x : (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T) :
    x ∈ (canonicalHodgeFiltration hJ S₀ d c T).filT ↔
      (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).1 = 0 := by
  simp [canonicalHodgeFiltration, Submodule.mem_prod]

/-- Direct-sum complementarity `Fil¹_can ⊕ U_can = 𝒟_ord(T)` in the ordinary Messing crystal. -/
theorem isCompl_canonicalHodge_unitRoot :
    IsCompl (canonicalHodgeFiltration hJ S₀ d c T).filT
      (canonicalUnitRootSubmodule hJ S₀ d c T) :=
  isCompl_canonicalHodge_unitRoot_aux hJ S₀ d c T

variable {hJ S₀ d c T}

private lemma mem_smul_unitRoot_of_entries (v : Fin d → T.S) (hv : ∀ i, v i ∈ T.I) :
    (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T).symm (v, 0) ∈
      T.I • canonicalUnitRootSubmodule hJ S₀ d c T := by
  set eEval := PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T
  rw [show eEval.symm (v, 0) = ∑ i : Fin d, v i • eEval.symm (Pi.single i (1 : T.S), 0) from
    eEval.injective <| by
      rw [LinearEquiv.apply_symm_apply, map_sum]
      exact Prod.ext (by ext i; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply])
        (by ext j; simp [Prod.snd_sum])]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hv i) ?_
  rw [mem_canonicalUnitRootSubmodule_iff]
  change (eEval (eEval.symm (Pi.single i (1 : T.S), 0))).2 = 0; simp

private lemma fst_apply_mem_ideal_of_mem_smul_unitRoot
    {x : (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T}
    (hx : x ∈ T.I • canonicalUnitRootSubmodule hJ S₀ d c T) (i : Fin d) :
    (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).1 i ∈ T.I :=
  Submodule.smul_induction_on hx
    (fun a ha _ _ ↦ by
      simp only [map_smul, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_right _ T.I ha)
    (fun _ _ hu hv ↦ by simp only [map_add, Prod.fst_add, Pi.add_apply]; exact T.I.add_mem hu hv)

private lemma snd_eq_zero_of_mem_smul_unitRoot
    {x : (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T}
    (hx : x ∈ T.I • canonicalUnitRootSubmodule hJ S₀ d c T) :
    (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).2 = 0 :=
  (mem_canonicalUnitRootSubmodule_iff hJ S₀ d c T x).mp <|
    (Submodule.smul_le.mpr fun a _ _ hy ↦
      (canonicalUnitRootSubmodule hJ S₀ d c T).smul_mem a hy) hx

/-- The `T.S`-linear Hodge shift `Fil¹_can →ₗ[T.S] T.I • U_can` induced by `(log_γ(q_{i,j}))`. -/
@[expose] def serreTateHodgeShift [PaperLib.DividedPowers.IsNilpotent T.dpow]
    (q : Fin d → Fin c → fixedBaseOneAdd hJ S₀ T) :
    (canonicalHodgeFiltration hJ S₀ d c T).filT →ₗ[T.S]
      ↥(T.I • canonicalUnitRootSubmodule hJ S₀ d c T) where
  toFun v :=
    let eEval := PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T
    ⟨eEval.symm (fun i ↦ ∑ j : Fin c, fixedBasePdLog hJ S₀ T (q i j) * (eEval v.1).2 j, 0),
      by exact mem_smul_unitRoot_of_entries _ fun i ↦ Ideal.sum_mem T.I fun j _ ↦
        Ideal.mul_mem_right _ T.I (fixedBasePdLog_mem hJ S₀ T (q i j))⟩
  map_add' v₁ v₂ := Subtype.ext <| (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T).injective <| by
    simp only [Submodule.coe_add, map_add, LinearEquiv.apply_symm_apply]
    exact Prod.ext (funext fun i ↦ by simp [mul_add, Finset.sum_add_distrib]) (by simp)
  map_smul' r v := Subtype.ext <| (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T).injective <| by
    simp only [RingHom.id_apply, Submodule.coe_smul, map_smul, LinearEquiv.apply_symm_apply]
    exact Prod.ext (funext fun i ↦ by
      simp only [Prod.smul_fst, Pi.smul_apply, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring) (by simp)

/-- The **Serre–Tate Hodge Filtration** `Fil¹_q` on `PDCrystal.ordinaryCrystal` attached to a
coordinate matrix `q : Fin d → Fin c → 1 + T.I` over a PD-nilpotent thickening `T`, defined as
the Grothendieck–Messing graph submodule `{(log_γ(q) · v, v)}`. -/
def serreTateHodgeFiltration [PaperLib.DividedPowers.IsNilpotent T.dpow]
    (q : Fin d → Fin c → fixedBaseOneAdd hJ S₀ T) :
    AdmissibleFiltration (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c) T
      (ordinaryHodgeFiltration hJ S₀ d c T) :=
  let hle : T.I • canonicalUnitRootSubmodule hJ S₀ d c T ≤
      canonicalUnitRootSubmodule hJ S₀ d c T :=
    Submodule.smul_le.mpr fun a _ _ hy ↦ (canonicalUnitRootSubmodule hJ S₀ d c T).smul_mem a hy
  let δC := (Submodule.inclusion hle).comp (serreTateHodgeShift q)
  { filT := graphSubmodule (canonicalHodgeFiltration hJ S₀ d c T).filT
      (canonicalUnitRootSubmodule hJ S₀ d c T) δC
    isDirectSummand := ⟨canonicalUnitRootSubmodule hJ S₀ d c T,
      isCompl_graphSubmodule (isCompl_canonicalHodge_unitRoot hJ S₀ d c T) δC⟩
    baseChange_eq := by
      let 𝒟 := PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c
      let eBase := ordinaryBaseEvalEquiv hJ S₀ d c T
      have hδ0 : ∀ v : (canonicalHodgeFiltration hJ S₀ d c T).filT,
          𝒟.baseEvalMap T ((δC v : canonicalUnitRootSubmodule hJ S₀ d c T) : 𝒟.eval T) = 0 := by
        intro v; apply eBase.injective; rw [ordinaryBaseEvalEquiv_baseEvalMap, map_zero]
        refine Prod.ext (funext fun i ↦ RingHom.mem_ker.mp <| T.ker_q.symm ▸
            fst_apply_mem_ideal_of_mem_smul_unitRoot (serreTateHodgeShift q v).2 i)
          (funext fun j ↦ by
            change T.q ((PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T
              (serreTateHodgeShift q v).1).2 j) = 0
            rw [snd_eq_zero_of_mem_smul_unitRoot (serreTateHodgeShift q v).2, Pi.zero_apply,
              map_zero])
      refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨v, rfl⟩ := (mem_graphSubmodule_iff _ _ _ _).mp hx
        change 𝒟.baseEvalMap T ((v : 𝒟.eval T) + (δC v : 𝒟.eval T)) ∈ _
        rw [map_add, hδ0 v, add_zero, ← (canonicalHodgeFiltration hJ S₀ d c T).baseChange_eq]
        exact Submodule.subset_span ⟨(v : 𝒟.eval T), v.2, rfl⟩
      · rw [← (canonicalHodgeFiltration hJ S₀ d c T).baseChange_eq, Submodule.span_le]
        rintro _ ⟨v, hv, rfl⟩
        rw [show 𝒟.baseEvalMap T v = 𝒟.baseEvalMap T (v + (δC ⟨v, hv⟩ : 𝒟.eval T)) by
          rw [map_add, hδ0 ⟨v, hv⟩, add_zero]]
        exact Submodule.subset_span ⟨_, (mem_graphSubmodule_iff _ _ _ _).mpr ⟨⟨v, hv⟩, rfl⟩, rfl⟩ }

/-- Explicit membership equation for the Serre–Tate Hodge filtration: `x = (u, v) ∈ Fil¹_q` iff
`u_i = ∑_j log_γ(q_{i,j}) · v_j` for all `i`. -/
theorem mem_serreTateHodgeFiltration_iff [PaperLib.DividedPowers.IsNilpotent T.dpow]
    (q : Fin d → Fin c → fixedBaseOneAdd hJ S₀ T)
    (x : (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T) :
    x ∈ (serreTateHodgeFiltration q).filT ↔
      ∀ i : Fin d, (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).1 i =
        ∑ j : Fin c, fixedBasePdLog hJ S₀ T (q i j) *
          (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).2 j := by
  set eEval := PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T
  change x ∈ graphSubmodule _ _ _ ↔ _; rw [mem_graphSubmodule_iff]
  refine ⟨fun ⟨v, hv⟩ i ↦ ?_, fun hx ↦ ?_⟩
  · subst hv
    have hv1 : (eEval v.1).1 = 0 := (mem_canonicalHodgeFiltration_iff hJ S₀ d c T v.1).mp v.2
    simp only [LinearMap.comp_apply, Submodule.coe_inclusion, map_add, Prod.fst_add, Pi.add_apply,
      hv1, Pi.zero_apply, zero_add, Prod.snd_add]
    change (eEval (serreTateHodgeShift q v).1).1 i = ∑ j : Fin c,
      fixedBasePdLog hJ S₀ T (q i j) * ((eEval v.1).2 j + (eEval (serreTateHodgeShift q v).1).2 j)
    simp [serreTateHodgeShift, eEval]
  · let v : (canonicalHodgeFiltration hJ S₀ d c T).filT :=
      ⟨eEval.symm (0, (eEval x).2),
        (mem_canonicalHodgeFiltration_iff hJ S₀ d c T _).mpr (by
          change (eEval (eEval.symm (0, (eEval x).2))).1 = 0; simp)⟩
    refine ⟨v, eEval.injective <| Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)⟩
    · simp only [LinearMap.comp_apply, Submodule.coe_inclusion, map_add, Prod.fst_add, Pi.add_apply,
        v, LinearEquiv.apply_symm_apply, Pi.zero_apply, zero_add]
      change (eEval (serreTateHodgeShift q v).1).1 i = (eEval x).1 i
      simp [serreTateHodgeShift, v, eEval, hx i]
    · simp only [LinearMap.comp_apply, Submodule.coe_inclusion, map_add, Prod.snd_add, Pi.add_apply,
        v, LinearEquiv.apply_symm_apply]
      change (eEval x).2 j + (eEval (serreTateHodgeShift q v).1).2 j = (eEval x).2 j
      simp [serreTateHodgeShift, eEval]

/-- The trivial Serre–Tate parameter `q = 1` produces the canonical Hodge filtration `Fil¹_can`. -/
@[simp]
theorem serreTateHodgeFiltration_one [PaperLib.DividedPowers.IsNilpotent T.dpow] :
    serreTateHodgeFiltration (hJ := hJ) (S₀ := S₀) (d := d) (c := c) (T := T)
      (fun _ _ ↦ 1) = canonicalHodgeFiltration hJ S₀ d c T := by
  ext x; rw [mem_serreTateHodgeFiltration_iff, mem_canonicalHodgeFiltration_iff]; simp [funext_iff]

/-- Compatibility of `serreTateHodgeFiltration` with `MessingCrystal.admissibleFiltrationEquiv`. -/
theorem admissibleFiltrationEquiv_symm_serreTateHodgeShift
    [PaperLib.DividedPowers.IsNilpotent T.dpow] {n : ℕ} (hn1 : 1 ≤ n) (hn : T.I ^ n = ⊥)
    (q : Fin d → Fin c → fixedBaseOneAdd hJ S₀ T) :
    (admissibleFiltrationEquiv T hn1 hn (canonicalHodgeFiltration hJ S₀ d c T)
      (isCompl_canonicalHodge_unitRoot hJ S₀ d c T)).symm (serreTateHodgeShift q) =
      serreTateHodgeFiltration q := by
  apply AdmissibleFiltration.ext; rw [admissibleFiltrationEquiv_symm_filT]; rfl

/-- **Grothendieck–Messing Bijection in Serre–Tate Coordinates**: over any PD-nilpotent fixed-base
thickening `T`, `q ↦ Fil¹_q` is a bijection between `Fin d → Fin c → (1 + T.I)` and
`AdmissibleFiltration (ordinaryCrystal hJ S₀ d c) T F₀`. -/
def serreTateHodgeFiltrationEquiv [hNil : PaperLib.DividedPowers.IsNilpotent T.dpow] :
    (Fin d → Fin c → fixedBaseOneAdd hJ S₀ T) ≃
      AdmissibleFiltration (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c) T
        (ordinaryHodgeFiltration hJ S₀ d c T) := by
  have hnil : ∃ m : ℕ, 1 ≤ m ∧ T.I ^ m = ⊥ := by
    obtain ⟨m, hm0, hm⟩ := (PaperLib.DividedPowers.isNilpotent_iff T.dpow).mp hNil
    exact ⟨m, Nat.pos_of_ne_zero hm0,
      le_bot_iff.mp ((ideal_pow_le_filtration T.dpow m).trans hm.le)⟩
  let eEval := PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T
  let ej : Fin c → (canonicalHodgeFiltration hJ S₀ d c T).filT := fun j ↦
    ⟨eEval.symm (0, Pi.single j 1),
      (mem_canonicalHodgeFiltration_iff hJ S₀ d c T _).mpr (by
        change (eEval (eEval.symm (0, Pi.single j 1))).1 = 0; simp)⟩
  let eMat : (Fin d → Fin c → fixedBaseOneAdd hJ S₀ T) ≃
      ((canonicalHodgeFiltration hJ S₀ d c T).filT →ₗ[T.S]
        ↥(T.I • canonicalUnitRootSubmodule hJ S₀ d c T)) :=
    { toFun := serreTateHodgeShift
      invFun := fun δ i j ↦ fixedBasePdExp hJ S₀ T
        ⟨(eEval (δ (ej j)).1).1 i, fst_apply_mem_ideal_of_mem_smul_unitRoot (δ (ej j)).2 i⟩
      left_inv := fun q ↦ by
        funext i j
        have hval : (eEval (serreTateHodgeShift q (ej j)).1).1 i =
            fixedBasePdLog hJ S₀ T (q i j) := by
          change (eEval (eEval.symm _)).1 i = _
          rw [LinearEquiv.apply_symm_apply]; dsimp only [ej, eEval]
          rw [LinearEquiv.apply_symm_apply,
            Finset.sum_eq_single j (fun l _ hlj ↦ by simp [Pi.single_eq_of_ne hlj])
              (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
          dsimp only; rw [Pi.single_eq_same, mul_one]
        have hsub : (⟨(eEval (serreTateHodgeShift q (ej j)).1).1 i,
            fst_apply_mem_ideal_of_mem_smul_unitRoot (serreTateHodgeShift q (ej j)).2 i⟩ : T.I) =
            ⟨fixedBasePdLog hJ S₀ T (q i j), fixedBasePdLog_mem hJ S₀ T (q i j)⟩ := Subtype.ext hval
        dsimp only; rw [hsub, fixedBasePdExp_fixedBasePdLog]
      right_inv := fun δ ↦ by
        apply LinearMap.ext; intro v; apply Subtype.ext; apply eEval.injective
        have hv_eq : v = ∑ j : Fin c, (eEval v.1).2 j • ej j := Subtype.ext <| eEval.injective <| by
          rw [Submodule.coe_sum, map_sum]
          exact Prod.ext (funext fun i ↦ by
              simp [(mem_canonicalHodgeFiltration_iff hJ S₀ d c T v.1).mp v.2,
                Prod.fst_sum, ej, eEval])
            (funext fun j ↦ by simp [Prod.snd_sum, ej, eEval, Finset.sum_apply, Pi.single_apply])
        refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
        · conv_rhs => rw [hv_eq, map_sum]
          change (eEval (eEval.symm _)).1 i = _; rw [LinearEquiv.apply_symm_apply]
          simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Prod.fst_sum,
            Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            fixedBasePdLog_fixedBasePdExp]
          exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        · change (eEval (eEval.symm _)).2 j = (eEval (δ v).1).2 j
          rw [LinearEquiv.apply_symm_apply, snd_eq_zero_of_mem_smul_unitRoot (δ v).2] }
  exact eMat.trans (admissibleFiltrationEquiv T hnil.choose_spec.1 hnil.choose_spec.2
    (canonicalHodgeFiltration hJ S₀ d c T) (isCompl_canonicalHodge_unitRoot hJ S₀ d c T)).symm

@[simp]
theorem serreTateHodgeFiltrationEquiv_apply [PaperLib.DividedPowers.IsNilpotent T.dpow]
    (q : Fin d → Fin c → fixedBaseOneAdd hJ S₀ T) :
    serreTateHodgeFiltrationEquiv (hJ := hJ) (S₀ := S₀) (d := d) (c := c) (T := T) q =
      serreTateHodgeFiltration q := by
  dsimp [serreTateHodgeFiltrationEquiv]
  exact admissibleFiltrationEquiv_symm_serreTateHodgeShift _ _ q

/-- Injectivity of `q ↦ Fil¹_q`: distinct Serre–Tate coordinate matrices yield distinct admissible
Hodge filtrations on `PDCrystal.ordinaryCrystal`. -/
theorem serreTateHodgeFiltration_injective [PaperLib.DividedPowers.IsNilpotent T.dpow] :
    Function.Injective
      (serreTateHodgeFiltration (hJ := hJ) (S₀ := S₀) (d := d) (c := c) (T := T)) := fun _ _ h ↦
  (serreTateHodgeFiltrationEquiv (hJ := hJ) (S₀ := S₀) (d := d) (c := c) (T := T)).injective
    (by simpa using h)

/-- Flat horizontal crystalline covariant derivative `∇^{crys}_D(u, v) = (D ∘ u, D ∘ v)` on the
ordinary Messing crystal along an `A`-derivation `D : Derivation A T.S M`. -/
def crystalHorizontalDeriv {M : Type*} [AddCommGroup M] [Module T.S M] [Module A M]
    (D : Derivation A T.S M) :
    (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T →+ ((Fin d → M) × (Fin c → M)) where
  toFun x :=
    let p := PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x
    (fun i ↦ D (p.1 i), fun j ↦ D (p.2 j))
  map_zero' := by apply Prod.ext <;> (ext k; simp [map_zero])
  map_add' x y := by apply Prod.ext <;> (ext k; simp [map_add])

@[simp]
theorem crystalHorizontalDeriv_apply {M : Type*} [AddCommGroup M] [Module T.S M] [Module A M]
    (D : Derivation A T.S M) (x : (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T) :
    crystalHorizontalDeriv (hJ := hJ) (S₀ := S₀) (d := d) (c := c) (T := T) D x =
      (fun i ↦ D ((PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).1 i),
       fun j ↦ D ((PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).2 j)) := by rfl

/-- Leibniz rule for the flat horizontal crystalline connection `∇^{crys}_D`. -/
theorem crystalHorizontalDeriv_smul {M : Type*} [AddCommGroup M] [Module T.S M] [Module A M]
    (D : Derivation A T.S M) (s : T.S)
    (x : (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T) :
    crystalHorizontalDeriv (hJ := hJ) (S₀ := S₀) (d := d) (c := c) (T := T) D (s • x) =
      s • crystalHorizontalDeriv (hJ := hJ) (S₀ := S₀) (d := d) (c := c) (T := T) D x +
        (fun i ↦ (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).1 i • D s,
         fun j ↦ (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).2 j • D s) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · simp only [crystalHorizontalDeriv_apply, map_smul, Prod.smul_fst, Prod.fst_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]; exact Derivation.leibniz D s _
  · simp only [crystalHorizontalDeriv_apply, map_smul, Prod.smul_snd, Prod.snd_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]; exact Derivation.leibniz D s _

/-- Unipotent Hodge-frame automorphism `U_q(u, v) = (u + log_γ(q) · v, v)` of `𝒟_ord(T)` sending
`Fil¹_can = {0} × T.S^c` onto `Fil¹_q` while fixing `U_can = T.S^d × {0}`. -/
def hodgeFrameAut [PaperLib.DividedPowers.IsNilpotent T.dpow]
    (q : Fin d → Fin c → fixedBaseOneAdd hJ S₀ T) :
    (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T ≃ₗ[T.S]
      (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T :=
  let eEval := PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T
  let fwd : ((Fin d → T.S) × (Fin c → T.S)) ≃ₗ[T.S] ((Fin d → T.S) × (Fin c → T.S)) :=
    { toFun := fun uv ↦
        (fun i ↦ uv.1 i + ∑ j : Fin c, fixedBasePdLog hJ S₀ T (q i j) * uv.2 j, uv.2)
      invFun := fun uv ↦
        (fun i ↦ uv.1 i - ∑ j : Fin c, fixedBasePdLog hJ S₀ T (q i j) * uv.2 j, uv.2)
      left_inv := fun uv ↦ Prod.ext (funext fun i ↦ add_sub_cancel_right _ _) rfl
      right_inv := fun uv ↦ Prod.ext (funext fun i ↦ sub_add_cancel _ _) rfl
      map_add' := fun uv₁ uv₂ ↦ Prod.ext (funext fun i ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        abel) rfl
      map_smul' := fun r uv ↦ Prod.ext (funext fun i ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_add, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring) rfl }
  eEval.trans (fwd.trans eEval.symm)

@[simp]
theorem ordinaryCrystalEvalEquiv_hodgeFrameAut [PaperLib.DividedPowers.IsNilpotent T.dpow]
    (q : Fin d → Fin c → fixedBaseOneAdd hJ S₀ T)
    (x : (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T) :
    PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T (hodgeFrameAut q x) =
      (fun i ↦ (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).1 i +
          ∑ j : Fin c, fixedBasePdLog hJ S₀ T (q i j) *
            (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).2 j,
       (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).2) :=
  (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T).apply_symm_apply _

@[simp]
theorem ordinaryCrystalEvalEquiv_hodgeFrameAut_symm [PaperLib.DividedPowers.IsNilpotent T.dpow]
    (q : Fin d → Fin c → fixedBaseOneAdd hJ S₀ T)
    (x : (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T) :
    PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T ((hodgeFrameAut q).symm x) =
      (fun i ↦ (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).1 i -
          ∑ j : Fin c, fixedBasePdLog hJ S₀ T (q i j) *
            (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).2 j,
       (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).2) :=
  (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T).apply_symm_apply _

/-- `hodgeFrameAut q` maps `Fil¹_can` onto `Fil¹_q`. -/
theorem hodgeFrameAut_map_canonicalHodge [PaperLib.DividedPowers.IsNilpotent T.dpow]
    (q : Fin d → Fin c → fixedBaseOneAdd hJ S₀ T) :
    (canonicalHodgeFiltration hJ S₀ d c T).filT.map (hodgeFrameAut q).toLinearMap =
      (serreTateHodgeFiltration q).filT := by
  set eEval := PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T
  ext x; rw [Submodule.mem_map, mem_serreTateHodgeFiltration_iff]
  refine ⟨fun ⟨y, hy, hxy⟩ i ↦ ?_, fun hx ↦ ?_⟩
  · subst hxy
    have hy1 : (eEval y).1 = 0 := (mem_canonicalHodgeFiltration_iff hJ S₀ d c T y).mp hy
    change (eEval (hodgeFrameAut q y)).1 i = _
    rw [ordinaryCrystalEvalEquiv_hodgeFrameAut]; simp [hy1, eEval]
  · refine ⟨eEval.symm (0, (eEval x).2), (mem_canonicalHodgeFiltration_iff hJ S₀ d c T _).mpr
      (by change (eEval (eEval.symm (0, (eEval x).2))).1 = 0; simp), eEval.injective <| ?_⟩
    change eEval (hodgeFrameAut q (eEval.symm (0, (eEval x).2))) = eEval x
    rw [ordinaryCrystalEvalEquiv_hodgeFrameAut]
    exact Prod.ext (funext fun i ↦ by simp [eEval, hx i]) (funext fun j ↦ by simp [eEval])

/-- **Genuine Crystalline Kodaira–Spencer Map**
`KS^{crys}_{q, D} = π_q ∘ ∇^{crys}_D ∘ ι_q : (Fin c → T.S) →ₗ[T.S] (Fin d → M)` along a derivation
`D`, differentiating sections `(log_γ(q) · v, v) ∈ Fil¹_q` via `∇^{crys}_D` and projecting
modulo `Fil¹_q` via `(α, β) ↦ α - log_γ(q) · β`. -/
def crystalKodairaSpencer [PaperLib.DividedPowers.IsNilpotent T.dpow]
    (q : Fin d → Fin c → fixedBaseOneAdd hJ S₀ T)
    {M : Type*} [AddCommGroup M] [Module T.S M] [Module A M]
    (D : Derivation A T.S M) :
    (Fin c → T.S) →ₗ[T.S] (Fin d → M) where
  toFun v :=
    let eEval := PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T
    let ds := crystalHorizontalDeriv (hJ := hJ) (S₀ := S₀) (d := d) (c := c) (T := T) D
      (hodgeFrameAut q (eEval.symm (0, v)))
    fun i ↦ ds.1 i - ∑ j : Fin c, fixedBasePdLog hJ S₀ T (q i j) • ds.2 j
  map_add' v₁ v₂ := by
    ext i
    simp only [Pi.add_apply, crystalHorizontalDeriv_apply, ordinaryCrystalEvalEquiv_hodgeFrameAut,
      LinearEquiv.apply_symm_apply, Pi.zero_apply, zero_add, map_sum, Derivation.leibniz,
      Finset.sum_add_distrib, add_sub_cancel_left, add_smul]
  map_smul' r v := by
    ext i
    simp only [crystalHorizontalDeriv_apply, ordinaryCrystalEvalEquiv_hodgeFrameAut,
      LinearEquiv.apply_symm_apply, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, map_sum, Derivation.leibniz, Finset.sum_add_distrib, add_sub_cancel_left,
      Finset.smul_sum, mul_smul]

/-- **Katz's Crystalline Kodaira–Spencer Theorem**: for any PD-derivation `D` on a PD-nilpotent
thickening `T`, `KS^{crys}_{q, D}(v)_i = ∑_j v_j • (q_{i,j}⁻¹ • D(q_{i,j}))`. -/
theorem crystalKodairaSpencer_apply [PaperLib.DividedPowers.IsNilpotent T.dpow]
    (q : Fin d → Fin c → fixedBaseOneAdd hJ S₀ T)
    {M : Type*} [AddCommGroup M] [Module T.S M] [Module A M]
    {D : Derivation A T.S M} (hD : IsPDDerivation T.dpow D) (v : Fin c → T.S) (i : Fin d) :
    crystalKodairaSpencer (hJ := hJ) (S₀ := S₀) (d := d) (c := c) (T := T) q D v i =
      ∑ j : Fin c, v j • ((((q i j : T.Sˣ)⁻¹ : T.Sˣ) : T.S) • D ((q i j : T.Sˣ) : T.S)) := by
  simp only [crystalKodairaSpencer, LinearMap.coe_mk, AddHom.coe_mk, crystalHorizontalDeriv_apply,
    ordinaryCrystalEvalEquiv_hodgeFrameAut, LinearEquiv.apply_symm_apply, Pi.zero_apply, zero_add]
  rw [map_sum]
  simp_rw [Derivation.leibniz D, Finset.sum_add_distrib, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fixedBasePdLog, pdDeriv_pdLogElem T.dpow hD (q i j).1
    ((mem_fixedBaseOneAdd_iff hJ S₀).mp (q i j).2)]

/-- **Basis Evaluation of Katz's Crystalline Kodaira–Spencer Theorem**: on the `j`-th Hodge basis
vector `e_j`, `KS^{crys}_{q, D}(e_j)_i = q_{i,j}⁻¹ • D(q_{i,j}) = ⟨dlog q_{i,j}, D⟩`. -/
@[simp]
theorem crystalKodairaSpencer_single_eq_dlog [PaperLib.DividedPowers.IsNilpotent T.dpow]
    (q : Fin d → Fin c → fixedBaseOneAdd hJ S₀ T)
    {M : Type*} [AddCommGroup M] [Module T.S M] [Module A M]
    {D : Derivation A T.S M} (hD : IsPDDerivation T.dpow D) (i : Fin d) (j : Fin c) :
    crystalKodairaSpencer (hJ := hJ) (S₀ := S₀) (d := d) (c := c) (T := T) q D
        (Pi.single j 1) i =
      (((q i j : T.Sˣ)⁻¹ : T.Sˣ) : T.S) • D ((q i j : T.Sˣ) : T.S) := by
  rw [crystalKodairaSpencer_apply q hD, Finset.sum_eq_single j
    (fun l _ hlj ↦ by simp [Pi.single_eq_of_ne hlj])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
  simp

/-- For the canonical lift `q = 1`, the crystalline Kodaira–Spencer map vanishes identically for
every `A`-derivation `D` (without requiring `IsPDDerivation`). -/
@[simp]
theorem crystalKodairaSpencer_one [PaperLib.DividedPowers.IsNilpotent T.dpow]
    {M : Type*} [AddCommGroup M] [Module T.S M] [Module A M]
    (D : Derivation A T.S M) :
    crystalKodairaSpencer (hJ := hJ) (S₀ := S₀) (d := d) (c := c) (T := T)
      (fun _ _ ↦ 1) D = 0 := by
  apply LinearMap.ext; intro v; ext i; simp [crystalKodairaSpencer]

/-- **Derivation of the Gauss–Manin Connection in the Hodge Frame**: conjugating the flat
horizontal connection `∇^{crys}_D` on `𝒟_ord(T)` by `U_q` yields the Gauss–Manin covariant
derivative `(u, v) ↦ (D u + ∑_j v_j · q_{i,j}⁻¹ D(q_{i,j}),\; D v)`. -/
theorem hodgeFrame_gaussManin_eq [PaperLib.DividedPowers.IsNilpotent T.dpow]
    (q : Fin d → Fin c → fixedBaseOneAdd hJ S₀ T)
    {D : Derivation A T.S T.S} (hD : IsPDDerivation T.dpow D)
    (u : Fin d → T.S) (v : Fin c → T.S) :
    let eEval := PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T
    let nablaD := crystalHorizontalDeriv (hJ := hJ) (S₀ := S₀) (d := d) (c := c) (T := T) D
    eEval ((hodgeFrameAut q).symm (eEval.symm (nablaD (hodgeFrameAut q (eEval.symm (u, v)))))) =
      (fun i ↦ D (u i) + ∑ j : Fin c,
          v j * (((q i j : T.Sˣ)⁻¹ : T.Sˣ) : T.S) * D ((q i j : T.Sˣ) : T.S),
       fun j ↦ D (v j)) := by
  dsimp only
  simp only [ordinaryCrystalEvalEquiv_hodgeFrameAut_symm, LinearEquiv.apply_symm_apply,
    crystalHorizontalDeriv_apply, ordinaryCrystalEvalEquiv_hodgeFrameAut]
  refine Prod.ext (funext fun i ↦ ?_) rfl
  dsimp only; rw [map_add, map_sum]
  simp_rw [Derivation.leibniz D, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm (∑ x : Fin c, fixedBasePdLog hJ S₀ T (q i x) * D (v x)), ← add_assoc,
    add_sub_cancel_right]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fixedBasePdLog, pdDeriv_pdLogElem T.dpow hD (q i j).1
    ((mem_fixedBaseOneAdd_iff hJ S₀).mp (q i j).2), smul_eq_mul, mul_assoc]

/-- **Exact Agreement with `PaperLib.SerreTate.gaussManinCovariantDeriv`**: when `T.S = B.obj.left`
for an `ArtinLocalAlg Λ k` and `q i j` comes from `qPairing G (b₁ i) (b₂ j)` (reducing to `1` mod
`I`), the Hodge-frame conjugate of `∇^{crys}_D` matches `SerreTate.gaussManinCovariantDeriv`
under `(v, u) ↔ (u, v)`. -/
theorem hodgeFrame_gaussManin_eq_serreTate {p : ℕ} [Fact p.Prime]
    {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k] [CharP k p]
    {G₀ : PaperLib.SerreTate.OrdinaryBTGroup.{w} p}
    (b₁ : Module.Basis (Fin d) ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis (Fin c) ℤ_[p] G₀.DualEtaleTate)
    {B : ArtinLocalAlg Λ k} (G : PaperLib.SerreTate.DeformationClass G₀ B)
    {I : Ideal B.obj.left} (hI : DividedPowers I) [hNil : PaperLib.DividedPowers.IsNilpotent hI]
    (hqI : ∀ i j, ((PaperLib.SerreTate.qPairing G (b₁ i) (b₂ j)).1 : B.obj.left) - 1 ∈ I)
    {D : Derivation Λ B.obj.left B.obj.left} (hD : IsPDDerivation hI D)
    (v : Fin c → B.obj.left) (u : Fin d → B.obj.left) :
    let hbase : (dividedPowersBot Λ).IsDPMorphism hI (algebraMap Λ B.obj.left) := by
      rw [DividedPowers.isDPMorphism_iff]
      refine ⟨by simp, fun n hn a ha ↦ ?_⟩
      rw [Ideal.mem_bot.mp ha, map_zero, (dividedPowersBot Λ).dpow_eval_zero hn,
        hI.dpow_eval_zero hn, map_zero]
    let T_B : FixedBasePDThickening (dividedPowersBot Λ) (B.obj.left ⧸ I) :=
      { S := B.obj.left
        q := Ideal.Quotient.mkₐ Λ I
        q_surjective := Ideal.Quotient.mk_surjective
        I := I
        ker_q := Ideal.mk_ker
        dpow := hI
        base_compat := hbase
        nilpotent := by
          obtain ⟨N, _, hN⟩ := (PaperLib.DividedPowers.isNilpotent_iff hI).mp hNil
          exact ⟨N, le_bot_iff.mp ((ideal_pow_le_filtration hI N).trans hN.le)⟩ }
    let q : Fin d → Fin c → fixedBaseOneAdd (dividedPowersBot Λ) (B.obj.left ⧸ I) T_B :=
      fun i j ↦ ⟨(PaperLib.SerreTate.qPairing G (b₁ i) (b₂ j)).1,
        (mem_fixedBaseOneAdd_iff (dividedPowersBot Λ) (B.obj.left ⧸ I)).mpr (hqI i j)⟩
    let eEval := PDCrystal.ordinaryCrystalEvalEquiv (dividedPowersBot Λ) (B.obj.left ⧸ I) d c T_B
    let nablaD := crystalHorizontalDeriv (hJ := dividedPowersBot Λ) (S₀ := B.obj.left ⧸ I)
      (d := d) (c := c) (T := T_B) D
    Prod.swap (eEval ((hodgeFrameAut q).symm
        (eEval.symm (nablaD (hodgeFrameAut q (eEval.symm (u, v))))))) =
      PaperLib.SerreTate.gaussManinCovariantDeriv b₁ b₂ G D (v, u) := by
  intro hbase T_B q eEval nablaD
  rw [hodgeFrame_gaussManin_eq q hD u v, PaperLib.SerreTate.gaussManinCovariantDeriv_apply]
  rfl

end CrystallineHodgeAndKodairaSpencer

/-! ### 3. Crystalline Frobenius Action, Universal Lift, and Canonical-Lift Splitting -/

section CrystallineFrobenius

variable {A : Type u} [CommRing A] {J : Ideal A} (hJ : DividedPowers J)
  (S₀ : Type w) [CommRing S₀] [Algebra A S₀] (d c : ℕ)
  (T : FixedBasePDThickening.{u, v, w} hJ S₀)

/-- The crystalline Frobenius `Φ_{p,φ}(u, v) = (φ ∘ u, p · (φ ∘ v))` on `𝒟_ord(T)` (slope `0`
on `U_can = T.S^d × {0}`, slope `1` on `Fil¹_can = {0} × T.S^c`). -/
def ordinaryCrystalFrob (p : ℕ) (φ : T.S →+* T.S) :
    (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T →ₛₗ[φ]
      (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T :=
  let eEval := PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T
  { toFun := fun x ↦ eEval.symm (fun i ↦ φ ((eEval x).1 i), fun j ↦ (p : T.S) * φ ((eEval x).2 j))
    map_add' := fun x y ↦ eEval.injective <| Prod.ext (by ext i; simp [map_add])
      (by ext j; simp [map_add, mul_add])
    map_smul' := fun r x ↦ eEval.injective <| Prod.ext (by ext i; simp [map_mul])
      (by ext j; simp [map_mul]; ring) }

/-- When `φ` is a ring automorphism `e : T.S ≃+* T.S`, the crystalline Verschiebung
`V_{p,e}(u, v) = (p · (e⁻¹ ∘ u), e⁻¹ ∘ v)` on `𝒟_ord(T)`. -/
def ordinaryCrystalVerschiebung (p : ℕ) (e : T.S ≃+* T.S) :
    (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T →ₛₗ[e.symm.toRingHom]
      (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T :=
  let eEval := PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T
  { toFun := fun x ↦ eEval.symm
      (fun i ↦ (p : T.S) * e.symm ((eEval x).1 i), fun j ↦ e.symm ((eEval x).2 j))
    map_add' := fun x y ↦ eEval.injective <| Prod.ext (by ext i; simp [map_add, mul_add])
      (by ext j; simp [map_add])
    map_smul' := fun r x ↦ eEval.injective <| Prod.ext (by ext i; simp [map_mul]; ring)
      (by ext j; simp [map_mul]) }

@[simp]
theorem ordinaryCrystalEvalEquiv_frob (p : ℕ) (φ : T.S →+* T.S)
    (x : (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T) :
    PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T (ordinaryCrystalFrob hJ S₀ d c T p φ x) =
      (fun i ↦ φ ((PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).1 i),
       fun j ↦ (p : T.S) * φ ((PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).2 j)) :=
  (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T).apply_symm_apply _

@[simp]
theorem ordinaryCrystalEvalEquiv_verschiebung (p : ℕ) (e : T.S ≃+* T.S)
    (x : (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T) :
    PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T
        (ordinaryCrystalVerschiebung hJ S₀ d c T p e x) =
      (fun i ↦ (p : T.S) * e.symm ((PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).1 i),
       fun j ↦ e.symm ((PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).2 j)) :=
  (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T).apply_symm_apply _

/-- Dieudonné relation `Φ ∘ V = p` on `𝒟_ord(T)`. -/
theorem ordinaryCrystalFrob_verschiebung (p : ℕ) (e : T.S ≃+* T.S)
    (x : (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T) :
    ordinaryCrystalFrob hJ S₀ d c T p e.toRingHom
        (ordinaryCrystalVerschiebung hJ S₀ d c T p e x) = (p : T.S) • x := by
  apply (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T).injective
  rw [ordinaryCrystalEvalEquiv_frob, ordinaryCrystalEvalEquiv_verschiebung, map_smul]
  apply Prod.ext <;> (ext k; simp [map_mul, map_natCast])

/-- Dieudonné relation `V ∘ Φ = p` on `𝒟_ord(T)`. -/
theorem ordinaryCrystalVerschiebung_frob (p : ℕ) (e : T.S ≃+* T.S)
    (x : (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T) :
    ordinaryCrystalVerschiebung hJ S₀ d c T p e
        (ordinaryCrystalFrob hJ S₀ d c T p e.toRingHom x) = (p : T.S) • x := by
  apply (PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T).injective
  rw [ordinaryCrystalEvalEquiv_verschiebung, ordinaryCrystalEvalEquiv_frob, map_smul]
  apply Prod.ext <;> (ext k; simp [map_mul, map_natCast])

/-- Stability predicate: a submodule `F ≤ 𝒟_ord(T)` is stable under crystalline Frobenius
`Φ_{p,φ}` if `Φ_{p,φ}(F) ⊆ F`. -/
@[expose] def IsCrystalFrobStable (p : ℕ) (φ : T.S →+* T.S)
    (F : Submodule T.S ((PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T)) : Prop :=
  ∀ x ∈ F, ordinaryCrystalFrob hJ S₀ d c T p φ x ∈ F

/-- The canonical unit-root submodule `U_can` is stable under `Φ_{p,φ}` for every `p` and `φ`. -/
theorem isCrystalFrobStable_canonicalUnitRoot (p : ℕ) (φ : T.S →+* T.S) :
    IsCrystalFrobStable hJ S₀ d c T p φ (canonicalUnitRootSubmodule hJ S₀ d c T) := fun x hx ↦ by
  rw [mem_canonicalUnitRootSubmodule_iff] at hx ⊢; ext j; simp [hx]

/-- The canonical Hodge filtration `Fil¹_can` is stable under `Φ_{p,φ}` for every `p` and `φ`. -/
theorem isCrystalFrobStable_canonicalHodge (p : ℕ) (φ : T.S →+* T.S) :
    IsCrystalFrobStable hJ S₀ d c T p φ (canonicalHodgeFiltration hJ S₀ d c T).filT := fun x hx ↦ by
  rw [mem_canonicalHodgeFiltration_iff] at hx ⊢; ext i; simp [hx]

variable {hJ S₀ d c T}

/-- Induced multiplicative endomorphism of `1 + T.I` from a divided-power endomorphism `φ` of
`T.S`. -/
def pdEndoOneAddSubgroup {φ : T.S →+* T.S} (hφ : T.dpow.IsDPMorphism T.dpow φ) :
    fixedBaseOneAdd hJ S₀ T →* fixedBaseOneAdd hJ S₀ T where
  toFun u :=
    ⟨Units.map φ.toMonoidHom u.1,
      (mem_fixedBaseOneAdd_iff hJ S₀).mpr (by
        change φ (u.1 : T.S) - 1 ∈ T.I
        rw [← map_one φ, ← map_sub]
        exact hφ.1 (Ideal.mem_map_of_mem φ ((mem_fixedBaseOneAdd_iff hJ S₀).mp u.2)))⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' u v := Subtype.ext (map_mul _ _ _)

@[simp]
theorem pdEndoOneAddSubgroup_val {φ : T.S →+* T.S} (hφ : T.dpow.IsDPMorphism T.dpow φ)
    (u : fixedBaseOneAdd hJ S₀ T) :
    ((pdEndoOneAddSubgroup hφ u : T.Sˣ) : T.S) = φ ((u : T.Sˣ) : T.S) := by rfl

theorem fixedBasePdLog_pdEndoOneAddSubgroup [PaperLib.DividedPowers.IsNilpotent T.dpow]
    {φ : T.S →+* T.S} (hφ : T.dpow.IsDPMorphism T.dpow φ) (u : fixedBaseOneAdd hJ S₀ T) :
    fixedBasePdLog hJ S₀ T (pdEndoOneAddSubgroup hφ u) = φ (fixedBasePdLog hJ S₀ T u) := by
  unfold fixedBasePdLog
  rw [show ((pdEndoOneAddSubgroup hφ u : T.Sˣ) : T.S) - 1 = φ (((u : T.Sˣ) : T.S) - 1) by
    rw [pdEndoOneAddSubgroup_val, map_sub, map_one]]
  exact (map_pdLogElem T.dpow T.dpow hφ ((mem_fixedBaseOneAdd_iff hJ S₀).mp u.2)).symm

/-- **Katz's Crystalline Frobenius Formula**: for any PD-endomorphism `φ` of `T.S` and Serre–Tate
coordinate matrices `q₁, q₂`, crystalline Frobenius `Φ_{p,φ}` maps `Fil¹_{q₁}` into `Fil¹_{q₂}`
if and only if `φ(q₁ i j) = (q₂ i j) ^ p` for all `i, j`. -/
theorem frobenius_maps_serreTateHodgeFiltration_iff [PaperLib.DividedPowers.IsNilpotent T.dpow]
    (p : ℕ) {φ : T.S →+* T.S} (hφ : T.dpow.IsDPMorphism T.dpow φ)
    (q₁ q₂ : Fin d → Fin c → fixedBaseOneAdd hJ S₀ T) :
    (∀ x ∈ (serreTateHodgeFiltration q₁).filT,
      ordinaryCrystalFrob hJ S₀ d c T p φ x ∈ (serreTateHodgeFiltration q₂).filT) ↔
      ∀ i j, pdEndoOneAddSubgroup hφ (q₁ i j) = (q₂ i j) ^ p := by
  set eEval := PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T
  refine ⟨fun hstab i j ↦ ?_, fun hq x hx ↦ ?_⟩
  · let x := eEval.symm (fun k ↦ fixedBasePdLog hJ S₀ T (q₁ k j), Pi.single j 1)
    have hx : x ∈ (serreTateHodgeFiltration q₁).filT :=
      (mem_serreTateHodgeFiltration_iff q₁ x).mpr fun k ↦ by
        change (eEval (eEval.symm _)).1 k = ∑ l, _ * (eEval (eEval.symm _)).2 l
        simp [Pi.single_apply]
    have hfx := (mem_serreTateHodgeFiltration_iff q₂ _).mp (hstab x hx) i
    have hphi_s : ∀ l : Fin c, φ ((Pi.single (M := fun _ ↦ T.S) j (1 : T.S)) l) =
        (Pi.single (M := fun _ ↦ T.S) j (1 : T.S)) l := fun l ↦ by
      by_cases hlj : l = j <;> simp [hlj]
    apply fixedBasePdLog_injective hJ S₀ T
    rw [fixedBasePdLog_pdEndoOneAddSubgroup hφ, fixedBasePdLog_pow]
    rw [ordinaryCrystalEvalEquiv_frob] at hfx
    simp only [x, eEval, LinearEquiv.apply_symm_apply, hphi_s] at hfx
    rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [Pi.single_eq_of_ne hlj])
      (fun hj ↦ False.elim (hj (Finset.mem_univ j)))] at hfx
    simpa [mul_comm] using hfx
  · rw [mem_serreTateHodgeFiltration_iff] at hx ⊢; intro i
    rw [ordinaryCrystalEvalEquiv_frob]; dsimp only; rw [hx i, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, ← fixedBasePdLog_pdEndoOneAddSubgroup hφ, hq i j, fixedBasePdLog_pow]; ring

/-- **Frobenius Stability Criterion for Serre–Tate Hodge Filtrations**: `Fil¹_q` is stable under
`Φ_{p,φ}` if and only if `φ(q_{i,j}) = q_{i,j} ^ p` for all `i, j`. -/
theorem isCrystalFrobStable_serreTateHodgeFiltration_iff
    [PaperLib.DividedPowers.IsNilpotent T.dpow]
    (p : ℕ) {φ : T.S →+* T.S} (hφ : T.dpow.IsDPMorphism T.dpow φ)
    (q : Fin d → Fin c → fixedBaseOneAdd hJ S₀ T) :
    IsCrystalFrobStable hJ S₀ d c T p φ (serreTateHodgeFiltration q).filT ↔
      ∀ i j, pdEndoOneAddSubgroup hφ (q i j) = (q i j) ^ p :=
  frobenius_maps_serreTateHodgeFiltration_iff p hφ q q

/-- **Canonical-Lift Frobenius Stability Uniqueness**: when `φ` is an injective PD-endomorphism
and `1 + T.I` is uniformly `p`-power torsion, `Fil¹_can` (`q = 1`) is the unique `Φ_{p,φ}`-stable
admissible lift of the ordinary Hodge filtration (and hence, with the canonical unit-root
submodule `U_can` fixed, yields the unique `Φ_{p,φ}`-stable admissible lift in the splitting
`𝒟_ord(T) = Fil¹_can ⊕ U_can`). -/
theorem canonicalLift_frobenius_splitting_unique [PaperLib.DividedPowers.IsNilpotent T.dpow]
    (p : ℕ) {φ : T.S →+* T.S} (hφ : T.dpow.IsDPMorphism T.dpow φ)
    (hφ_inj : Function.Injective φ)
    (hptors : ∃ N : ℕ, ∀ u : fixedBaseOneAdd hJ S₀ T, u ^ (p ^ N) = 1)
    (F : AdmissibleFiltration (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c) T
      (ordinaryHodgeFiltration hJ S₀ d c T)) :
    IsCrystalFrobStable hJ S₀ d c T p φ F.filT ↔ F = canonicalHodgeFiltration hJ S₀ d c T := by
  refine ⟨fun hstab ↦ ?_, fun hF ↦ hF ▸ isCrystalFrobStable_canonicalHodge hJ S₀ d c T p φ⟩
  let eQ := serreTateHodgeFiltrationEquiv (hJ := hJ) (S₀ := S₀) (d := d) (c := c) (T := T)
  let q := eQ.symm F
  have hFq : serreTateHodgeFiltration q = F := by
    rw [← serreTateHodgeFiltrationEquiv_apply q]; exact eQ.apply_symm_apply F
  rw [← hFq] at hstab ⊢
  have hq := (isCrystalFrobStable_serreTateHodgeFiltration_iff p hφ q).mp hstab
  let fEnd : fixedBaseOneAdd hJ S₀ T →* fixedBaseOneAdd hJ S₀ T := pdEndoOneAddSubgroup hφ
  have hf_inj : Function.Injective fEnd := fun u v huv ↦ Subtype.ext <| Units.ext <| hφ_inj <|
    congrArg (fun w : fixedBaseOneAdd hJ S₀ T ↦ ((w : T.Sˣ) : T.S)) huv
  obtain ⟨N, hN⟩ := hptors
  have hq_one : q = fun _ _ ↦ 1 := by
    funext i j
    have hiter : ∀ m : ℕ, fEnd^[m] (q i j) = (q i j) ^ (p ^ m) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, map_pow, hq i j, ← pow_mul, pow_succ']
    have hone : ∀ m : ℕ, fEnd^[m] (1 : fixedBaseOneAdd hJ S₀ T) = 1 := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, map_one]
    exact hf_inj.iterate N (by rw [hiter N, hN (q i j), hone N])
  rw [hq_one, serreTateHodgeFiltration_one]

end CrystallineFrobenius

/-! ### 4. Universal Formal Torus Frobenius Lift `φ^*(q) = q^p` -/

section UniversalFrobeniusLift

/-- The universal formal torus Frobenius endomorphism `φ^* : Λ[[t_s]] →ₐ[Λ] Λ[[t_s]]` determined
by `t_s ↦ (1 + t_s) ^ p - 1`, i.e. `φ^*(q_s) = q_s ^ p` for `q_s = 1 + t_s`. -/
def univSerreTateFrobAlgHom (Λ : Type u) [CommRing Λ] (σ : Type w) [Finite σ]
    (p : ℕ) : MvPowerSeries σ Λ →ₐ[Λ] MvPowerSeries σ Λ :=
  MvPowerSeries.substAlgHom
    (MvPowerSeries.hasSubst_of_constantCoeff_zero
      (a := fun s : σ ↦ (1 + MvPowerSeries.X s : MvPowerSeries σ Λ) ^ p - 1) fun s ↦ by simp)

@[simp]
theorem univSerreTateFrobAlgHom_X (Λ : Type u) [CommRing Λ] (σ : Type w) [Finite σ]
    (p : ℕ) (s : σ) :
    univSerreTateFrobAlgHom Λ σ p (MvPowerSeries.X s) =
      (1 + MvPowerSeries.X s : MvPowerSeries σ Λ) ^ p - 1 :=
  MvPowerSeries.substAlgHom_X _ s

/-- **Universal Frobenius $p$-Power Law**: `univSerreTateFrobAlgHom` maps every universal
Serre–Tate coordinate unit `q^{univ}_s = 1 + t_s` to `(q^{univ}_s)^p`. -/
theorem univSerreTateFrobAlgHom_coord (Λ : Type u) [CommRing Λ] (σ : Type w) [Finite σ]
    (p : ℕ) (s : σ) :
    univSerreTateFrobAlgHom Λ σ p
        (PaperLib.SerreTate.univSerreTateCoord Λ σ s : MvPowerSeries σ Λ) =
      (PaperLib.SerreTate.univSerreTateCoord Λ σ s : MvPowerSeries σ Λ) ^ p := by
  rw [PaperLib.SerreTate.univSerreTateCoord_val, map_add, map_one, univSerreTateFrobAlgHom_X,
    add_sub_cancel]

/-- Pullback of augmented power series homomorphisms `Spf Λ[[t_{i,j}]](A)` along
`univSerreTateFrobAlgHom` corresponds under `serreTateProRepNatIso` to the canonical Frobenius
quotient `q ↦ q^p`. -/
theorem serreTateProRep_comp_univFrob {p : ℕ} [Fact p.Prime]
    {Λ : Type v} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k] [CharP k p]
    {G₀ : PaperLib.SerreTate.OrdinaryBTGroup.{u} p}
    {ι₁ ι₂ : Type u} [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis ι₂ ℤ_[p] G₀.DualEtaleTate)
    (A : ArtinLocalAlg Λ k)
    (f : PaperLib.SerreTate.AugmentedPowerSeriesHom Λ k (ι₁ × ι₂) A) :
    let fFrob : PaperLib.SerreTate.AugmentedPowerSeriesHom Λ k (ι₁ × ι₂) A :=
      { toAlgHom := f.toAlgHom.comp (univSerreTateFrobAlgHom Λ (ι₁ × ι₂) p)
        augmentation_comp := by
          have hmax : IsLocalRing.maximalIdeal k ^ 1 = ⊥ := by
            simp [IsLocalRing.maximalIdeal_eq_bot]
          have h0 : ∀ _ : ι₁ × ι₂, (0 : k) ∈ IsLocalRing.maximalIdeal k := fun _ ↦ zero_mem _
          refine (PaperLib.SerreTate.evalOfNilpotent_unique hmax (fun _ ↦ 0) h0 _ fun s ↦ ?_).trans
            (PaperLib.SerreTate.evalOfNilpotent_unique hmax (fun _ ↦ 0) h0 _ fun s ↦
              PaperLib.SerreTate.formalTorusAugmentation_X (ι₁ × ι₂) s).symm
          have hfs : A.augmentation (f.toAlgHom (MvPowerSeries.X s)) = 0 := by
            simpa using AlgHom.congr_fun f.augmentation_comp (MvPowerSeries.X s)
          simp [AlgHom.comp_apply, univSerreTateFrobAlgHom_X, hfs] }
    (PaperLib.SerreTate.serreTateProRepNatIso Λ k b₁ b₂).hom.app A fFrob =
      PaperLib.SerreTate.frobeniusQuotient
        ((PaperLib.SerreTate.serreTateProRepNatIso Λ k b₁ b₂).hom.app A f) := by
  intro fFrob
  let G₁ : PaperLib.SerreTate.DeformationClass G₀ A :=
    (PaperLib.SerreTate.serreTateProRepNatIso Λ k b₁ b₂).hom.app A fFrob
  let G₂ : PaperLib.SerreTate.DeformationClass G₀ A :=
    (PaperLib.SerreTate.serreTateProRepNatIso Λ k b₁ b₂).hom.app A f
  change G₁ = PaperLib.SerreTate.frobeniusQuotient G₂
  apply (PaperLib.SerreTate.serreTateCoordEquiv b₁ b₂ A).injective
  funext ⟨i, j⟩
  rw [PaperLib.SerreTate.serreTateCoordEquiv_apply, PaperLib.SerreTate.serreTateCoordEquiv_apply,
    PaperLib.SerreTate.qPairing_frobeniusQuotient]
  apply Subtype.ext; apply Units.ext
  have hL := PaperLib.SerreTate.qPairing_serreTateProRepNatIso b₁ b₂ A fFrob i j
  have hR := PaperLib.SerreTate.qPairing_serreTateProRepNatIso b₁ b₂ A f i j
  rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, hL, hR]
  change f.toAlgHom (univSerreTateFrobAlgHom Λ (ι₁ × ι₂) p
      (PaperLib.SerreTate.univSerreTateCoord Λ (ι₁ × ι₂) (i, j) :
        MvPowerSeries (ι₁ × ι₂) Λ)) = _
  rw [univSerreTateFrobAlgHom_coord, map_pow]

/-- The Witt-semilinear universal Frobenius lift on `W(k)[[t_s]]` acting as Witt Frobenius `σ` on
coefficients `W(k)` and `1 + t_s ↦ (1 + t_s)^p` on universal Serre–Tate coordinates. -/
def wittSerreTateFrobLift (p : ℕ) [Fact p.Prime] (k : Type v) [Field k] [CharP k p]
    [PerfectRing k p] (σ : Type w) [Finite σ] :
    MvPowerSeries σ (WittVector p k) →+* MvPowerSeries σ (WittVector p k) :=
  (univSerreTateFrobAlgHom (WittVector p k) σ p).toRingHom.comp
    (MvPowerSeries.map (WittVector.frobeniusEquiv p k).toRingHom)

@[simp]
theorem wittSerreTateFrobLift_C (p : ℕ) [Fact p.Prime] (k : Type v) [Field k] [CharP k p]
    [PerfectRing k p] (σ : Type w) [Finite σ] (w : WittVector p k) :
    wittSerreTateFrobLift p k σ (MvPowerSeries.C w) =
      MvPowerSeries.C (WittVector.frobeniusEquiv p k w) := by
  simp only [wittSerreTateFrobLift, RingHom.comp_apply, MvPowerSeries.map_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact (univSerreTateFrobAlgHom (WittVector p k) σ p).commutes _

@[simp]
theorem wittSerreTateFrobLift_X (p : ℕ) [Fact p.Prime] (k : Type v) [Field k] [CharP k p]
    [PerfectRing k p] (σ : Type w) [Finite σ] (s : σ) :
    wittSerreTateFrobLift p k σ (MvPowerSeries.X s) =
      (1 + MvPowerSeries.X s : MvPowerSeries σ (WittVector p k)) ^ p - 1 := by
  simp only [wittSerreTateFrobLift, RingHom.comp_apply, MvPowerSeries.map_X,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, univSerreTateFrobAlgHom_X]

/-- `wittSerreTateFrobLift` satisfies Katz's formula `φ^*(q_s) = q_s^p` on universal Serre–Tate
coordinates `q_s = 1 + t_s`. -/
theorem wittSerreTateFrobLift_coord (p : ℕ) [Fact p.Prime] (k : Type v) [Field k] [CharP k p]
    [PerfectRing k p] (σ : Type w) [Finite σ] (s : σ) :
    wittSerreTateFrobLift p k σ
        (PaperLib.SerreTate.univSerreTateCoord (WittVector p k) σ s :
          MvPowerSeries σ (WittVector p k)) =
      (PaperLib.SerreTate.univSerreTateCoord (WittVector p k) σ s :
        MvPowerSeries σ (WittVector p k)) ^ p := by
  rw [PaperLib.SerreTate.univSerreTateCoord_val, map_add, map_one, wittSerreTateFrobLift_X,
    add_sub_cancel]

private theorem ideal_map_pow_le_of_le {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (g : R₁ →+* R₂) {I : Ideal R₁} {J : Ideal R₂} (h : I.map g ≤ J) :
    ∀ N : ℕ, (I ^ N).map g ≤ J ^ N
  | 0 => by simp
  | N + 1 => by
    rw [pow_succ, pow_succ, Ideal.map_mul]
    exact Ideal.mul_mono (ideal_map_pow_le_of_le g h N) h

/-- **Mod-`p` Frobenius Lift Theorem**: reducing `wittSerreTateFrobLift p k σ` modulo `p` (via
`WittVector.constantCoeff`) recovers the absolute Frobenius `f ↦ f^p` on `k[[t_s]]`. -/
theorem wittSerreTateFrobLift_mod_p (p : ℕ) [Fact p.Prime] (k : Type v) [Field k] [CharP k p]
    [PerfectRing k p] (σ : Type w) [Finite σ] (f : MvPowerSeries σ (WittVector p k)) :
    MvPowerSeries.map (WittVector.constantCoeff (p := p)) (wittSerreTateFrobLift p k σ f) =
      (MvPowerSeries.map (WittVector.constantCoeff (p := p)) f) ^ p := by
  have _ : Fintype σ := Fintype.ofFinite σ
  have _ : CharP (MvPowerSeries σ k) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := σ) (R := k)) p
  let Φ₁ : MvPowerSeries σ (WittVector p k) →+* MvPowerSeries σ k :=
    (MvPowerSeries.map (WittVector.constantCoeff (p := p))).comp (wittSerreTateFrobLift p k σ)
  let Φ₂ : MvPowerSeries σ (WittVector p k) →+* MvPowerSeries σ k :=
    (frobenius (MvPowerSeries σ k) p).comp (MvPowerSeries.map (WittVector.constantCoeff (p := p)))
  have hC : ∀ w : WittVector p k, Φ₁ (MvPowerSeries.C w) = Φ₂ (MvPowerSeries.C w) := fun w ↦ by
    simp only [Φ₁, Φ₂, RingHom.comp_apply, wittSerreTateFrobLift_C, MvPowerSeries.map_C,
      frobenius_def, ← map_pow MvPowerSeries.C]
    exact congrArg MvPowerSeries.C (WittVector.coeff_frobenius_charP p w 0)
  have hX : ∀ s : σ, Φ₁ (MvPowerSeries.X s) = Φ₂ (MvPowerSeries.X s) := fun s ↦ by
    simp only [Φ₁, Φ₂, RingHom.comp_apply, wittSerreTateFrobLift_X, map_sub, map_pow, map_add,
      map_one, MvPowerSeries.map_X, frobenius_def, add_pow_char, one_pow, add_sub_cancel_left]
  have hpoly : ∀ P : MvPolynomial σ (WittVector p k),
      Φ₁ (P : MvPowerSeries σ (WittVector p k)) = Φ₂ (P : MvPowerSeries σ (WittVector p k)) :=
    RingHom.congr_fun
      (f := Φ₁.comp (MvPolynomial.coeToMvPowerSeries.ringHom (R := WittVector p k) (σ := σ)))
      (g := Φ₂.comp (MvPolynomial.coeToMvPowerSeries.ringHom (R := WittVector p k) (σ := σ)))
      (MvPolynomial.ringHom_ext (fun w ↦ by simpa using hC w) (fun s ↦ by simpa using hX s))
  have hmap2 : (MvPowerSeries.varsIdeal σ (WittVector p k)).map Φ₂ ≤
      MvPowerSeries.varsIdeal σ k := by
    rw [MvPowerSeries.varsIdeal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    simp only [Φ₂, RingHom.comp_apply, MvPowerSeries.map_X, frobenius_def]
    exact Ideal.pow_mem_of_mem _ (MvPowerSeries.X_mem_varsIdeal s) p (Fact.out : p.Prime).pos
  have hmap1 : (MvPowerSeries.varsIdeal σ (WittVector p k)).map Φ₁ ≤
      MvPowerSeries.varsIdeal σ k := by
    rw [MvPowerSeries.varsIdeal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    rw [hX s]; simp only [Φ₂, RingHom.comp_apply, MvPowerSeries.map_X, frobenius_def]
    exact Ideal.pow_mem_of_mem _ (MvPowerSeries.X_mem_varsIdeal s) p (Fact.out : p.Prime).pos
  ext e
  set N : ℕ := e.degree + 1
  have hsub := MvPowerSeries.sub_truncTotal_mem_varsIdeal_pow f N
  have h1 := MvPowerSeries.coeff_eq_zero_of_mem_varsIdeal_pow
    (ideal_map_pow_le_of_le Φ₁ hmap1 N (Ideal.mem_map_of_mem Φ₁ hsub)) e (Nat.lt_succ_self _)
  have h2 := MvPowerSeries.coeff_eq_zero_of_mem_varsIdeal_pow
    (ideal_map_pow_le_of_le Φ₂ hmap2 N (Ideal.mem_map_of_mem Φ₂ hsub)) e (Nat.lt_succ_self _)
  rw [map_sub, map_sub, sub_eq_zero] at h1 h2
  change MvPowerSeries.coeff e (Φ₁ f) = MvPowerSeries.coeff e (Φ₂ f)
  rw [h1, h2, hpoly (f.truncTotal N)]

end UniversalFrobeniusLift

/-! ### 5. Concrete Ground Witnesses and Sharpness Counterexamples -/

section ConcreteGroundExamples

/-- Explicit fixed-base PD-nilpotent thickening `ZMod 9 ↠ ZMod 3` over `(ℤ, ⊥, dividedPowersBot ℤ)`
equipped with `zmodSqDividedPowers 3` on `(3) ⊆ ZMod 9`. -/
@[expose]
def zmodNineFixedBasePDThickening :
    FixedBasePDThickening.{0, 0, 0} (dividedPowersBot ℤ) (ZMod 3) :=
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  { S := ZMod 9
    q :=
      { toRingHom := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
        commutes' := fun n ↦ by simp }
    q_surjective := ZMod.ringHom_surjective _
    I := Ideal.span {(3 : ZMod 9)}
    ker_q := by
      ext x
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.mem_span_singleton]
      change ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) x = 0 ↔ ∃ c : ZMod 9, x = 3 * c
      revert x; decide
    dpow := zmodSqDividedPowers 3
    base_compat := by
      rw [DividedPowers.isDPMorphism_iff]
      refine ⟨by simp, fun n hn a ha ↦ ?_⟩
      rw [Ideal.mem_bot.mp ha, map_zero, (dividedPowersBot ℤ).dpow_eval_zero hn,
        (zmodSqDividedPowers 3).dpow_eval_zero hn, map_zero]
    nilpotent := ⟨2, by rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]; decide⟩ }

/-- **Ground Example 1 (Crystalline Frobenius Stability & Non-Canonical Obstruction over
`ℤ/9ℤ ↠ 𝔽₃`)**: over the `p = 3` PD-nilpotent thickening `ZMod 9 ↠ ZMod 3` with `φ = id` and
`d = c = 1`, `Fil¹_can` is the unique `Φ`-stable admissible Hodge lift (with `U_can` fixed, giving
the `Φ`-stable splitting `Fil¹_can ⊕ U_can`), while `q = 4 = 1 + 3` has `q ≠ 1`, `q^3 = 1`,
`log_γ(4) ≠ 0`, `Fil¹_4 ≠ Fil¹_can`, and fails Frobenius stability. -/
theorem exists_zmodNine_crystal_canonical_splitting_and_noncanonical_obstruction :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let T := zmodNineFixedBasePDThickening
    let : PaperLib.DividedPowers.IsNilpotent T.dpow :=
      isNilpotent_zmodSqDividedPowers 3 (by decide)
    let 𝒟 := PDCrystal.ordinaryCrystal (dividedPowersBot ℤ) (ZMod 3) 1 1
    let F₀ := ordinaryHodgeFiltration (dividedPowersBot ℤ) (ZMod 3) 1 1 T
    IsCompl (canonicalHodgeFiltration _ _ 1 1 T).filT (canonicalUnitRootSubmodule _ _ 1 1 T) ∧
      IsCrystalFrobStable _ _ 1 1 T 3 (RingHom.id T.S)
        (canonicalHodgeFiltration _ _ 1 1 T).filT ∧
      IsCrystalFrobStable _ _ 1 1 T 3 (RingHom.id T.S)
        (canonicalUnitRootSubmodule _ _ 1 1 T) ∧
      (∀ F : AdmissibleFiltration 𝒟 T F₀,
        IsCrystalFrobStable _ _ 1 1 T 3 (RingHom.id T.S) F.filT ↔
          F = canonicalHodgeFiltration _ _ 1 1 T) ∧
      ∃ q : Fin 1 → Fin 1 → fixedBaseOneAdd (dividedPowersBot ℤ) (ZMod 3) T,
        ((q 0 0 : T.Sˣ) : T.S) = (4 : ZMod 9) ∧
        q 0 0 ≠ 1 ∧ (q 0 0) ^ 3 = 1 ∧
        fixedBasePdLog _ _ T (q 0 0) ≠ 0 ∧
        serreTateHodgeFiltration q ≠ canonicalHodgeFiltration _ _ 1 1 T ∧
        ¬ IsCrystalFrobStable _ _ 1 1 T 3 (RingHom.id T.S)
            (serreTateHodgeFiltration q).filT := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let T := zmodNineFixedBasePDThickening
  let : PaperLib.DividedPowers.IsNilpotent T.dpow := isNilpotent_zmodSqDividedPowers 3 (by decide)
  have hdp_id : T.dpow.IsDPMorphism T.dpow (RingHom.id T.S) := (DPMorphism.id T.dpow).isDPMorphism
  have hptors : ∃ N : ℕ,
      ∀ u : fixedBaseOneAdd (dividedPowersBot ℤ) (ZMod 3) T, u ^ (3 ^ N) = 1 := by
    refine ⟨1, fun u ↦ Subtype.ext <| Units.ext ?_⟩
    let x : ZMod 9 := u.1.val
    have hx : x - 1 ∈ Ideal.span {(3 : ZMod 9)} :=
      (mem_fixedBaseOneAdd_iff (dividedPowersBot ℤ) (ZMod 3)).mp u.2
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hx
    have hval : x = 1 + 3 * c := by rw [← hc]; ring
    have h3 : ∀ y : ZMod 9, (1 + 3 * y) ^ 3 = 1 := by decide
    change x ^ (3 ^ 1) = 1; rw [pow_one, hval]; exact h3 c
  let u4z : (ZMod 9)ˣ := ⟨4, 7, by decide, by decide⟩
  have hu4z : (u4z : ZMod 9) - 1 ∈ Ideal.span {(3 : ZMod 9)} := by
    change (4 : ZMod 9) - 1 ∈ Ideal.span {(3 : ZMod 9)}
    rw [show (4 : ZMod 9) - 1 = 3 by decide]; exact Ideal.subset_span rfl
  let u4 : fixedBaseOneAdd (dividedPowersBot ℤ) (ZMod 3) T :=
    ⟨u4z, (mem_fixedBaseOneAdd_iff (dividedPowersBot ℤ) (ZMod 3)).mpr hu4z⟩
  let q : Fin 1 → Fin 1 → fixedBaseOneAdd (dividedPowersBot ℤ) (ZMod 3) T := fun _ _ ↦ u4
  have hq_ne1 : q 0 0 ≠ 1 := fun h ↦ by
    have h41 : (4 : ZMod 9) = 1 :=
      congrArg (fun w : fixedBaseOneAdd _ _ T ↦ (w.1.val : ZMod 9)) h
    exact absurd h41 (by decide)
  have hq_pow3 : (q 0 0) ^ 3 = 1 :=
    Subtype.ext <| Units.ext (by change (4 : ZMod 9) ^ 3 = 1; decide)
  have hlog_ne : fixedBasePdLog _ _ T (q 0 0) ≠ 0 := fun h ↦ hq_ne1 <|
    fixedBasePdLog_injective _ _ T <|
      h.trans (fixedBasePdLog_one (dividedPowersBot ℤ) (ZMod 3) T).symm
  have hfil_ne : serreTateHodgeFiltration q ≠ canonicalHodgeFiltration _ _ 1 1 T := fun h ↦ by
    rw [← serreTateHodgeFiltration_one (hJ := dividedPowersBot ℤ)
      (S₀ := ZMod 3) (d := 1) (c := 1) (T := T)] at h
    exact hq_ne1 (congrFun (congrFun (serreTateHodgeFiltration_injective h) 0) 0)
  have hnot_stab : ¬ IsCrystalFrobStable _ _ 1 1 T 3 (RingHom.id T.S)
      (serreTateHodgeFiltration q).filT := by
    rw [isCrystalFrobStable_serreTateHodgeFiltration_iff 3 hdp_id q]; intro h
    have h0 := h 0 0
    rw [show pdEndoOneAddSubgroup hdp_id (q 0 0) = q 0 0 from Subtype.ext (Units.ext rfl),
      hq_pow3] at h0
    exact hq_ne1 h0
  exact ⟨isCompl_canonicalHodge_unitRoot _ _ 1 1 T,
    isCrystalFrobStable_canonicalHodge _ _ 1 1 T 3 (RingHom.id T.S),
    isCrystalFrobStable_canonicalUnitRoot _ _ 1 1 T 3 (RingHom.id T.S),
    fun F ↦ canonicalLift_frobenius_splitting_unique 3 hdp_id Function.injective_id hptors F,
    ⟨q, rfl, hq_ne1, hq_pow3, hlog_ne, hfil_ne, hnot_stab⟩⟩

/-- **Ground Example 2 (Explicit Crystalline Kodaira–Spencer = `dlog` over `𝔽₃[ε] ↠ 𝔽₃`)**:
over `T := dualNumberFixedBasePDThickening (ZMod 3)` (`d = c = 1`), `q = 1 + ε` has
`log_γ(1 + ε) = ε`, `Fil¹_{1+ε} ≠ Fil¹_can`, and the tangent PD-derivation `D_ε` evaluates
`KS^{crys}_{q, D_ε}(1) = (1 + ε)⁻¹ D_ε(1 + ε) = 1 ≠ 0` while `KS^{crys}_{1, D_ε} = 0`. -/
theorem exists_dualNumbers_zmod3_crystal_kodairaSpencer_eq_dlog :
    let T := dualNumberFixedBasePDThickening (ZMod 3)
    let : PaperLib.DividedPowers.IsNilpotent T.dpow := isNilpotent_dualNumberDividedPowers (ZMod 3)
    let _ : Module T.S (ZMod 3) := Module.compHom (ZMod 3) T.q.toRingHom
    ∃ (q : Fin 1 → Fin 1 → fixedBaseOneAdd (dividedPowersBot (ZMod 3)) (ZMod 3) T)
      (D : Derivation (ZMod 3) T.S (ZMod 3)),
      IsPDDerivation T.dpow D ∧
      ((q 0 0 : T.Sˣ) : T.S) = 1 + DualNumber.eps ∧
      fixedBasePdLog _ _ T (q 0 0) = DualNumber.eps ∧
      serreTateHodgeFiltration q ≠ canonicalHodgeFiltration _ _ 1 1 T ∧
      crystalKodairaSpencer (d := 1) (c := 1) q D (Pi.single 0 1) 0 = 1 ∧
      crystalKodairaSpencer (d := 1) (c := 1) (fun _ _ ↦ 1) D (Pi.single 0 1) 0 = 0 := by
  let T := dualNumberFixedBasePDThickening (ZMod 3)
  let : PaperLib.DividedPowers.IsNilpotent T.dpow := isNilpotent_dualNumberDividedPowers (ZMod 3)
  let _ : Module T.S (ZMod 3) := Module.compHom (ZMod 3) T.q.toRingHom
  have hm1 : (1 + DualNumber.eps : DualNumber (ZMod 3)) * (1 - DualNumber.eps) = 1 :=
    TrivSqZeroExt.ext (by simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one, DualNumber.fst_eps, add_zero, sub_zero,
        mul_one])
      (by simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sub,
        TrivSqZeroExt.fst_one, DualNumber.fst_eps, add_zero, sub_zero, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_one, DualNumber.snd_eps, zero_add, zero_sub,
        smul_eq_mul, op_smul_eq_mul, mul_neg, mul_one, neg_add_cancel])
  let uz : (DualNumber (ZMod 3))ˣ :=
    ⟨1 + DualNumber.eps, 1 - DualNumber.eps, hm1, (mul_comm _ _).trans hm1⟩
  have huz : (uz : DualNumber (ZMod 3)) - 1 ∈ TrivSqZeroExt.kerIdeal (ZMod 3) (ZMod 3) := by
    change (1 + DualNumber.eps : DualNumber (ZMod 3)) - 1 ∈ TrivSqZeroExt.kerIdeal (ZMod 3) (ZMod 3)
    rw [add_sub_cancel_left, TrivSqZeroExt.mem_kerIdeal_iff_inr]; rfl
  let u : fixedBaseOneAdd (dividedPowersBot (ZMod 3)) (ZMod 3) T :=
    ⟨uz, (mem_fixedBaseOneAdd_iff (dividedPowersBot (ZMod 3)) (ZMod 3)).mpr huz⟩
  let q : Fin 1 → Fin 1 → fixedBaseOneAdd (dividedPowersBot (ZMod 3)) (ZMod 3) T := fun _ _ ↦ u
  let D : Derivation (ZMod 3) T.S (ZMod 3) :=
    { toFun := fun a ↦ (a : DualNumber (ZMod 3)).snd
      map_add' := fun a b ↦ TrivSqZeroExt.snd_add (a : DualNumber (ZMod 3)) b
      map_smul' := fun r a ↦ TrivSqZeroExt.snd_smul r (a : DualNumber (ZMod 3))
      map_one_eq_zero' := TrivSqZeroExt.snd_one (R := ZMod 3) (M := ZMod 3)
      leibniz' := fun a b ↦ by
        let a' : DualNumber (ZMod 3) := a; let b' : DualNumber (ZMod 3) := b
        change (a' * b').snd = a'.fst * b'.snd + b'.fst * a'.snd
        rw [TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul, mul_comm b'.fst] }
  have hD : IsPDDerivation T.dpow D :=
    isPDDerivation_of_filtration_two T.dpow (filtration_dualNumberDividedPowers_two (ZMod 3)) D
      fun a ha m ↦ by
        change T.q a * m = 0; rw [RingHom.mem_ker.mp (T.ker_q.symm ▸ ha), zero_mul]
  have hlog : fixedBasePdLog _ _ T (q 0 0) = DualNumber.eps := by
    let : PaperLib.DividedPowers.IsNilpotent (dualNumberDividedPowers (ZMod 3)) :=
      isNilpotent_dualNumberDividedPowers (ZMod 3)
    change pdLogElem (dualNumberDividedPowers (ZMod 3))
      ((1 + DualNumber.eps : DualNumber (ZMod 3)) - 1) = DualNumber.eps
    rw [add_sub_cancel_left]; simpa [one_smul] using dualNumber_pdLogElem (ZMod 3) 1
  have hfil_ne : serreTateHodgeFiltration q ≠ canonicalHodgeFiltration _ _ 1 1 T := fun h ↦ by
    rw [← serreTateHodgeFiltration_one (hJ := dividedPowersBot (ZMod 3)) (S₀ := ZMod 3)
      (d := 1) (c := 1) (T := T)] at h
    have hval := congrArg (fun w : fixedBaseOneAdd _ _ T ↦ (w.1.val : DualNumber (ZMod 3)).snd)
      (congrFun (congrFun (serreTateHodgeFiltration_injective h) 0) 0)
    simp only [q, u, uz, OneMemClass.coe_one, Units.val_one, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_one, DualNumber.snd_eps, zero_add] at hval
    exact one_ne_zero hval
  have hks1 : crystalKodairaSpencer (d := 1) (c := 1) q D (Pi.single 0 1) 0 = 1 := by
    rw [crystalKodairaSpencer_single_eq_dlog q hD 0 0]
    change (TrivSqZeroExt.fstHom (ZMod 3) (ZMod 3) (ZMod 3)
      (1 - DualNumber.eps : DualNumber (ZMod 3))) *
        (1 + DualNumber.eps : DualNumber (ZMod 3)).snd = 1
    simp only [TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one,
      DualNumber.fst_eps, sub_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one,
      DualNumber.snd_eps, zero_add, mul_one]
  exact ⟨q, D, hD, rfl, hlog, hfil_ne, hks1, by rw [crystalKodairaSpencer_one D]; rfl⟩

/-- **Ground Example 3 (Sharpness of `IsPDDerivation` over `𝔽₂[ε]`)**: in characteristic `2`, the
derivation `D : DualNumber (ZMod 2) → DualNumber (ZMod 2)` given by `a + b ε ↦ b` is a valid
`𝔽₂`-derivation yet fails `IsPDDerivation` and breaks `D (log_γ(u - 1)) = u⁻¹ • D u` on `u = 1 + ε`
since `D (log_γ(ε)) = 1 ≠ 1 + ε = (1 + ε)⁻¹ • D(1 + ε)`. -/
theorem exists_dualNumbers_zmod2_nonPDDerivation_sharpness :
    let hI := dualNumberDividedPowers (ZMod 2)
    let : PaperLib.DividedPowers.IsNilpotent hI := isNilpotent_dualNumberDividedPowers (ZMod 2)
    ∃ (D : Derivation (ZMod 2) (DualNumber (ZMod 2)) (DualNumber (ZMod 2)))
      (u : (DualNumber (ZMod 2))ˣ),
      (u : DualNumber (ZMod 2)) - 1 ∈ TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2) ∧
      ¬ IsPDDerivation hI D ∧
      D (pdLogElem hI ((u : DualNumber (ZMod 2)) - 1)) ≠
        ((u⁻¹ : (DualNumber (ZMod 2))ˣ) : DualNumber (ZMod 2)) • D (u : DualNumber (ZMod 2)) := by
  let hI := dualNumberDividedPowers (ZMod 2)
  let : PaperLib.DividedPowers.IsNilpotent hI := isNilpotent_dualNumberDividedPowers (ZMod 2)
  let D : Derivation (ZMod 2) (DualNumber (ZMod 2)) (DualNumber (ZMod 2)) :=
    { toFun := fun a ↦ TrivSqZeroExt.inl a.snd
      map_add' := fun a b ↦ by rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.inl_add]
      map_smul' := fun r a ↦ by
        rw [TrivSqZeroExt.snd_smul, RingHom.id_apply, TrivSqZeroExt.inl_smul]
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ TrivSqZeroExt.ext (by simp [TrivSqZeroExt.snd_mul, mul_comm])
        (by have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
            simp [TrivSqZeroExt.snd_mul, mul_comm, h2]) }
  have heps_sq : (1 + DualNumber.eps : DualNumber (ZMod 2)) * (1 + DualNumber.eps) = 1 :=
    TrivSqZeroExt.ext (by simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_one, DualNumber.fst_eps, add_zero, mul_one])
      (by simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one,
        DualNumber.fst_eps, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one,
        DualNumber.snd_eps, zero_add, smul_eq_mul, op_smul_eq_mul, one_mul]; decide)
  let u : (DualNumber (ZMod 2))ˣ := ⟨1 + DualNumber.eps, 1 + DualNumber.eps, heps_sq, heps_sq⟩
  have hu_mem : (u : DualNumber (ZMod 2)) - 1 ∈ TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2) := by
    change (1 + DualNumber.eps : DualNumber (ZMod 2)) - 1 ∈
      TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2)
    rw [add_sub_cancel_left, TrivSqZeroExt.mem_kerIdeal_iff_inr]; rfl
  have hnot_pd : ¬ IsPDDerivation hI D := by
    rw [isPDDerivation_iff_of_filtration_two hI (filtration_dualNumberDividedPowers_two (ZMod 2))]
    intro h
    have h0 := congrArg TrivSqZeroExt.snd
      (h DualNumber.eps ((TrivSqZeroExt.mem_kerIdeal_iff_inr _ _ _).mpr rfl))
    change (DualNumber.eps * (TrivSqZeroExt.inl (1 : ZMod 2) : DualNumber (ZMod 2))).snd = 0 at h0
    rw [TrivSqZeroExt.inl_one, mul_one, DualNumber.snd_eps] at h0; exact one_ne_zero h0
  have hne : D (pdLogElem hI ((u : DualNumber (ZMod 2)) - 1)) ≠
      ((u⁻¹ : (DualNumber (ZMod 2))ˣ) : DualNumber (ZMod 2)) • D (u : DualNumber (ZMod 2)) := by
    have hlog : pdLogElem hI ((u : DualNumber (ZMod 2)) - 1) = DualNumber.eps := by
      rw [show (u : DualNumber (ZMod 2)) - 1 = (1 : ZMod 2) • DualNumber.eps by
        change (1 + DualNumber.eps : DualNumber (ZMod 2)) - 1 = _; simp]
      simpa using dualNumber_pdLogElem (ZMod 2) 1
    rw [hlog]; intro heq
    have hsnd := congrArg TrivSqZeroExt.snd heq
    change (TrivSqZeroExt.inl (DualNumber.eps : DualNumber (ZMod 2)).snd).snd =
      ((1 + DualNumber.eps : DualNumber (ZMod 2)) *
        TrivSqZeroExt.inl (1 + DualNumber.eps : DualNumber (ZMod 2)).snd).snd at hsnd
    rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, DualNumber.snd_eps, zero_add] at hsnd
    exact zero_ne_one hsnd
  exact ⟨D, u, hu_mem, hnot_pd, hne⟩

end ConcreteGroundExamples

end PaperLib.AlgebraicGeometry.Deformation
