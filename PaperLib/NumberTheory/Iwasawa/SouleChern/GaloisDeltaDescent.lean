/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.AdamsProjector.PadicWeightSplitting
public import PaperLib.NumberTheory.Iwasawa.SouleChern.KaroubiMooreChern
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Galois Descent on $\mathrm{GL}_\infty(\Delta^\bullet)$, $S_r$-Localization, and Tower Pullback

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0`
megatheorems) the maximal $S_r$-ramified Galois
action on Karoubi--Villamayor K-theory, localization away from $r$, Quillen residue-order
coprimality, Bézout coherent mod-$r^m$ tower pullback, and primitive-root Adams--Lagrange range
preservation:

1. **$G_{F_0, S_r}$-Action and Base-Field Invariance on $\mathrm{GL}_\infty(\Delta^\bullet)$**:
   constructs `galoisDeltaHom`, `galoisKEquiv`, and `galoisKFixed` over
   `unramifiedOutsideMaximalField F₀ (primesAboveSet F₀ r)`, proving group-action functoriality and
   pointwise Galois invariance on classes pushed forward from `F₀` and `𝓞 F₀`.
2. **$S_r$-Integer Localization `AwayPrimeInt F₀ r` and Moore Boundary Normality**:
   defines `AwayPrimeInt F₀ r := Localization.Away (r : 𝓞 F₀)` with canonical ring homomorphisms
   `intToAwayPrime` and `awayPrimeToField`, proving `(r : AwayPrimeInt F₀ r)` is a unit and its
   K-classes map into `galoisKFixed`.
3. **Quillen Residue-Order Coprimality and Bézout Coherent Mod-$r^m$ Tower Pullback**:
   defines `primeResidueOrder F₀ r k`, proves positivity and prime-to-$r$ coprimality, proves
   `Subsingleton (MinLocusModPowH2 F₀ r w 0)`, and pulls back any positive-level coherent
   mod-$r^{m+1}$ Chern family along a prime-to-$r$ cokernel map.
4. **Primitive-Root Adams–Lagrange Window Isolation**:
   combines `PadicWeightSplitting.exists_lt_primitiveRoot_multiplier` with
   `adams_lagrange_intertwine` to
   produce a primitive-root multiplier `k₀ < r` whose Lagrange factor on `Finset.range (W + 1)`
   (`W + 2 ≤ r`) is a unit in `ZMod (r ^ m)`, preserving target images under weight-$i$ projection.
-/

public noncomputable section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti TauCeti.ContCohomology PaperLib.NumberTheory.Iwasawa
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicNakayamaTower
open PaperLib.NumberTheory.Iwasawa.SouleChern.TwistCorestriction
open PaperLib.NumberTheory.Iwasawa.SouleChern.WeightTwoSymbol
open PaperLib.NumberTheory.Iwasawa.SouleChern.KaroubiMooreChern
open scoped BigOperators NumberField

open PaperLib

namespace PaperLib.NumberTheory.Iwasawa.SouleChern.GaloisDeltaDescent

universe u

/-! ### 1. $G_{F_0, S_r}$-Action and Invariance on `deltaGroup` and `AlgebraicK` -/

/-- Simplicial automorphism of `deltaGroup` over `unramifiedOutsideMaximalField F₀` induced by
`σ ∈ G_{F_0, S_r}` (`\label{def:sc-gdd-galois}`). -/
@[expose] def galoisDeltaHom (F₀ : Type u) [Field F₀] (r : ℕ)
    (σ : unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r)) :
    SimplicialGroupHom
      (deltaGroup ↥(unramifiedOutsideMaximalField F₀ (primesAboveSet F₀ r)))
      (deltaGroup ↥(unramifiedOutsideMaximalField F₀ (primesAboveSet F₀ r))) :=
  deltaGroupMap σ.toRingEquiv.toRingHom

/-- Additive automorphism of `AlgebraicK` over `unramifiedOutsideMaximalField F₀` induced by
`σ ∈ G_{F_0, S_r}` (`\label{def:sc-gdd-galois}`). -/
@[expose] def galoisKEquiv (F₀ : Type u) [Field F₀] (r : ℕ) (m : ℕ)
    (σ : unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r)) :
    AlgebraicK ↥(unramifiedOutsideMaximalField F₀ (primesAboveSet F₀ r)) m ≃+
      AlgebraicK ↥(unramifiedOutsideMaximalField F₀ (primesAboveSet F₀ r)) m :=
  algebraicKEquiv σ.toRingEquiv m

/-- Identity action `galoisKEquiv F₀ r m 1 x = x` (`\label{thm:sc-gdd-galois-fixed}`). -/
@[simp]
theorem galoisKEquiv_one (F₀ : Type u) [Field F₀] (r : ℕ) (m : ℕ)
    (x : AlgebraicK ↥(unramifiedOutsideMaximalField F₀ (primesAboveSet F₀ r)) m) :
    galoisKEquiv F₀ r m 1 x = x := by
  let e1 : unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r) := 1
  change algebraicKMap e1.toRingEquiv.toRingHom m x = x
  have hid : e1.toRingEquiv.toRingHom =
      RingHom.id ↥(unramifiedOutsideMaximalField F₀ (primesAboveSet F₀ r)) :=
    RingHom.ext fun _ ↦ rfl
  rw [hid, algebraicKMap_id, AddMonoidHom.id_apply]

/-- Multiplicativity of `galoisKEquiv F₀ r m` under group multiplication in `G_{F_0, S_r}`
(`\label{thm:sc-gdd-galois-fixed}`). -/
theorem galoisKEquiv_mul (F₀ : Type u) [Field F₀] (r : ℕ) (m : ℕ)
    (σ τ : unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r))
    (x : AlgebraicK ↥(unramifiedOutsideMaximalField F₀ (primesAboveSet F₀ r)) m) :
    galoisKEquiv F₀ r m (σ * τ) x = galoisKEquiv F₀ r m σ (galoisKEquiv F₀ r m τ x) := by
  change algebraicKMap (σ * τ).toRingEquiv.toRingHom m x =
    algebraicKMap σ.toRingEquiv.toRingHom m (algebraicKMap τ.toRingEquiv.toRingHom m x)
  have hmul : (σ * τ).toRingEquiv.toRingHom =
      σ.toRingEquiv.toRingHom.comp τ.toRingEquiv.toRingHom :=
    RingHom.ext fun _ ↦ rfl
  have hc := DFunLike.congr_fun
    (algebraicKMap_comp σ.toRingEquiv.toRingHom τ.toRingEquiv.toRingHom m) x
  dsimp only [AddMonoidHom.comp_apply] at hc
  rw [hmul, hc]

/-- Subgroup of `G_{F_0, S_r}`-invariant classes inside
`AlgebraicK ↥(unramifiedOutsideMaximalField F₀ (primesAboveSet F₀ r)) m`
(`\label{def:sc-gdd-galois}`). -/
@[expose] def galoisKFixed (F₀ : Type u) [Field F₀] (r : ℕ) (m : ℕ) :
    AddSubgroup (AlgebraicK ↥(unramifiedOutsideMaximalField F₀ (primesAboveSet F₀ r)) m) where
  carrier := {z | ∀ σ : unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r),
    galoisKEquiv F₀ r m σ z = z}
  zero_mem' σ := map_zero (galoisKEquiv F₀ r m σ)
  add_mem' ha hb σ := by rw [map_add, ha σ, hb σ]
  neg_mem' ha σ := by rw [map_neg, ha σ]

/-- Every class pushed forward from `AlgebraicK F₀ m` into
`AlgebraicK ↥(unramifiedOutsideMaximalField F₀ (primesAboveSet F₀ r)) m` is fixed pointwise by
`G_{F_0, S_r}` (`\label{thm:sc-gdd-galois-fixed}`). -/
theorem field_mem_galoisFix (F₀ : Type u) [Field F₀] (r : ℕ) (m : ℕ)
    (x : AlgebraicK F₀ m) :
    algebraicKMap (algebraMap F₀ ↥(unramifiedOutsideMaximalField F₀ (primesAboveSet F₀ r))) m x ∈
      galoisKFixed F₀ r m := fun σ ↦ by
  let ι := algebraMap F₀ ↥(unramifiedOutsideMaximalField F₀ (primesAboveSet F₀ r))
  change algebraicKMap σ.toRingEquiv.toRingHom m (algebraicKMap ι m x) = algebraicKMap ι m x
  have hc := DFunLike.congr_fun (algebraicKMap_comp σ.toRingEquiv.toRingHom ι m) x
  dsimp only [AddMonoidHom.comp_apply] at hc
  have hfix : σ.toRingEquiv.toRingHom.comp ι = ι := RingHom.ext σ.commutes
  rw [← hc, hfix]

/-! ### 2. $S_r$-Integer Localization `AwayPrimeInt F₀ r` and Moore Boundary Normality -/

/-- Ring of $S_r$-integers $\mathcal{O}_{F_0}[1/r]$ obtained by localizing `𝓞 F₀` away from
`(r : 𝓞 F₀)` (`\label{def:sc-gdd-away}`). -/
@[expose] def AwayPrimeInt (F₀ : Type u) [Field F₀] (r : ℕ) : Type u :=
  Localization.Away (r : 𝓞 F₀)

/-- Commutative ring structure on `AwayPrimeInt F₀ r` (`\label{def:sc-gdd-away}`). -/
instance instRingAwayPrime (F₀ : Type u) [Field F₀] (r : ℕ) :
    CommRing (AwayPrimeInt F₀ r) :=
  inferInstanceAs (CommRing (Localization.Away (r : 𝓞 F₀)))

/-- Canonical localization ring homomorphism `𝓞 F₀ →+* AwayPrimeInt F₀ r`
(`\label{def:sc-gdd-away}`). -/
@[expose] def intToAwayPrime (F₀ : Type u) [Field F₀] (r : ℕ) :
    𝓞 F₀ →+* AwayPrimeInt F₀ r :=
  algebraMap (𝓞 F₀) (Localization.Away (r : 𝓞 F₀))

/-- Invertibility of `(r : AwayPrimeInt F₀ r)` in `AwayPrimeInt F₀ r`
(`\label{prop:sc-gdd-away}`). -/
theorem isUnit_awayPrime (F₀ : Type u) [Field F₀] (r : ℕ) :
    IsUnit (r : AwayPrimeInt F₀ r) := by
  have hu : IsUnit (intToAwayPrime F₀ r (r : 𝓞 F₀)) :=
    IsLocalization.map_units (Localization.Away (r : 𝓞 F₀))
      ⟨(r : 𝓞 F₀), Submonoid.mem_powers (r : 𝓞 F₀)⟩
  rwa [map_natCast] at hu

/-- Canonical fraction-field embedding `AwayPrimeInt F₀ r →+* F₀` for `r` prime in characteristic
zero (`\label{def:sc-gdd-away}`). -/
@[expose]
def awayPrimeToField (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [hr : Fact r.Prime] :
    AwayPrimeInt F₀ r →+* F₀ :=
  IsLocalization.lift (M := Submonoid.powers (r : 𝓞 F₀)) (S := Localization.Away (r : 𝓞 F₀))
    (g := algebraMap (𝓞 F₀) F₀) (by
      rintro ⟨_, ⟨n, rfl⟩⟩
      rw [map_pow, map_natCast]
      exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hr.out.ne_zero)).pow n)

/-- Factorization `(awayPrimeToField F₀ r).comp (intToAwayPrime F₀ r) = algebraMap (𝓞 F₀) F₀` and
resulting factorization on `AlgebraicK` (`\label{prop:sc-gdd-away}`). -/
theorem awayPrime_comp_int (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (m : ℕ) :
    (awayPrimeToField F₀ r).comp (intToAwayPrime F₀ r) = algebraMap (𝓞 F₀) F₀ ∧
      (algebraicKMap (awayPrimeToField F₀ r) m).comp (algebraicKMap (intToAwayPrime F₀ r) m) =
        algebraicKMap (algebraMap (𝓞 F₀) F₀) m := by
  have hring : (awayPrimeToField F₀ r).comp (intToAwayPrime F₀ r) = algebraMap (𝓞 F₀) F₀ :=
    IsLocalization.lift_comp (S := Localization.Away (r : 𝓞 F₀)) _
  exact ⟨hring, (algebraicKMap_comp (awayPrimeToField F₀ r) (intToAwayPrime F₀ r) m).symm.trans
    (congrArg (fun φ ↦ algebraicKMap φ m) hring)⟩

/-- Every class in `AlgebraicK (AwayPrimeInt F₀ r) m` maps into `galoisKFixed F₀ r m`
(`\label{thm:sc-gdd-galois-fixed}`). -/
theorem away_mem_galoisFix (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (m : ℕ) (a : AlgebraicK (AwayPrimeInt F₀ r) m) :
    algebraicKMap
      ((algebraMap F₀ ↥(unramifiedOutsideMaximalField F₀ (primesAboveSet F₀ r))).comp
        (awayPrimeToField F₀ r)) m a ∈ galoisKFixed F₀ r m := by
  rw [algebraicKMap_comp]
  exact field_mem_galoisFix F₀ r m (algebraicKMap (awayPrimeToField F₀ r) m a)

/-- Identifies `mooreRels (deltaGroup (𝓞 F₀))` with `mooreBdry` via Moore boundary normality and
packages `algebraicKMap (intToAwayPrime F₀ r) (2 * i - 2)` (`\label{prop:sc-gdd-away}`). -/
theorem awayPrimeMap_and_mooreRels
    (F₀ : Type) [Field F₀] {i : ℕ} (_hi : 3 ≤ i) (r : ℕ) :
    mooreRels (deltaGroup (𝓞 F₀)) (2 * i - 4) = mooreBdry (deltaGroup (𝓞 F₀)) (2 * i - 4) ∧
      ∃ φ : AlgebraicK (𝓞 F₀) (2 * i - 2) →+ AlgebraicK (AwayPrimeInt F₀ r) (2 * i - 2),
        φ = algebraicKMap (intToAwayPrime F₀ r) (2 * i - 2) :=
  ⟨mooreRels_eq_mooreBdry (deltaGroup (𝓞 F₀)) (2 * i - 4),
    algebraicKMap (intToAwayPrime F₀ r) (2 * i - 2), rfl⟩

/-! ### 3. Quillen Residue-Order Coprimality and Bézout Coherent Mod-$r^m$ Tower Pullback -/

/-- Product $\prod_{v \mid r} \bigl(|\mathcal{O}_{F_0} / v|^k - 1\bigr)$ annihilating the Quillen
localization residue target $\bigoplus_{v \mid r} K_{2k-1}(\mathbb{F}_v)$
(`\label{def:sc-gdd-residue}`). -/
@[expose] def primeResidueOrder (F₀ : Type) [Field F₀] [NumberField F₀]
    (r : ℕ) [hr : Fact r.Prime] (k : ℕ) : ℕ :=
  ∏ v ∈ (Iwasawa.finite_primesAboveSet F₀ hr.out.ne_zero).toFinset,
    ((Nat.card (𝓞 F₀ ⧸ v.asIdeal)) ^ k - 1)

/-- Positivity and prime-to-$r$ coprimality of `primeResidueOrder F₀ r k` for `1 ≤ k`
(`\label{thm:sc-gdd-pullback}`). -/
theorem coprime_resOrder
    (F₀ : Type) [Field F₀] [NumberField F₀] (r : ℕ) [hr : Fact r.Prime] {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ primeResidueOrder F₀ r k ∧ Nat.Coprime (primeResidueOrder F₀ r k) r := by
  unfold primeResidueOrder
  refine Finset.prod_induction _ (fun n : ℕ ↦ 1 ≤ n ∧ Nat.Coprime n r)
    (fun a b ha hb ↦ ⟨Nat.mul_pos ha.1 hb.1, ha.2.mul_left hb.2⟩)
    ⟨le_rfl, Nat.coprime_one_left r⟩ fun v hv ↦ ?_
  exact residue_pow_sub_one_coprime F₀ r v
    ((Set.Finite.mem_toFinset _).mp hv) hk

/-- Unconditional vanishing `Subsingleton (MinLocusModPowH2 F₀ r w 0)` at level `m = 0`
(`\label{thm:sc-gdd-pullback}`). -/
theorem modPowH2_zero_sub (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) :
    Subsingleton (MinLocusModPowH2 F₀ r w 0) := by
  refine ⟨fun a b ↦ ?_⟩
  have ha : a = 0 := by
    simpa only [pow_zero, one_nsmul] using pow_nsmul_minLocusModPowH2_eq_zero F₀ r w 0 a
  have hb : b = 0 := by
    simpa only [pow_zero, one_nsmul] using pow_nsmul_minLocusModPowH2_eq_zero F₀ r w 0 b
  exact ha.trans hb.symm

/-- Coherent mod-$r^m$ tower `∀ m : ℕ, K₀ →+ MinLocusModPowH2 F₀ r w m` assembled from `0` at level
`0` and `(chPos m).comp ι` at positive levels `m + 1` (`\label{def:sc-gdd-residue}`). -/
@[expose] def pullbackModTower {K₀ K₁ : Type*} [AddCommGroup K₀] [AddCommGroup K₁]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (w : ℤ)
    (ι : K₀ →+ K₁) (chPos : ∀ m : ℕ, K₁ →+ MinLocusModPowH2 F₀ r w (m + 1)) :
    ∀ m : ℕ, K₀ →+ MinLocusModPowH2 F₀ r w m
  | 0 => 0
  | m + 1 => (chPos m).comp ι

/-- **Bézout Coherent Mod-$r^m$ Tower Pullback Along a Prime-to-$r$ Cokernel**:
if `ι : K₀ →+ K₁` hits `q • a` for every `a : K₁` with `Nat.Coprime q r`, and `chPos` is a coherent
positive-level family into `MinLocusModPowH2 F₀ r w (m + 1)` hitting `M! • y` at level `m + 1`,
then `pullbackModTower F₀ r w ι chPos` is a coherent tower on `K₀` hitting `M! • y` across all
levels `m : ℕ` without assuming `Finite K₁` (`\label{thm:sc-gdd-pullback}`). -/
theorem pullback_modTower {K₀ K₁ : Type*} [AddCommGroup K₀] [AddCommGroup K₁]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [hr : Fact r.Prime] (w : ℤ) (M : ℕ)
    {q : ℕ} (hcop : Nat.Coprime q r) (ι : K₀ →+ K₁) (hι : ∀ a : K₁, q • a ∈ ι.range)
    (chPos : ∀ m : ℕ, K₁ →+ MinLocusModPowH2 F₀ r w (m + 1))
    (hcohPos : ∀ (m : ℕ) (a : K₁),
      minLocusStep F₀ r w (Nat.le_succ (m + 1)) (chPos (m + 1) a) = chPos m a)
    (hcokerPos : ∀ (m : ℕ) (y : MinLocusModPowH2 F₀ r w (m + 1)),
      M.factorial • y ∈ (chPos m).range) :
    IsCoherentChernTower F₀ r w (pullbackModTower F₀ r w ι chPos) ∧
      ∀ (m : ℕ) (y : MinLocusModPowH2 F₀ r w m),
        M.factorial • y ∈ (pullbackModTower F₀ r w ι chPos m).range := by
  refine ⟨?_, ?_⟩
  · intro m x
    cases m with
    | zero => exact (modPowH2_zero_sub F₀ r w).elim _ _
    | succ m => exact hcohPos m (ι x)
  · intro m y
    cases m with
    | zero => exact ⟨0, (modPowH2_zero_sub F₀ r w).elim _ _⟩
    | succ m =>
      have hcop_pow : Nat.Coprime q (r ^ (m + 1)) := hcop.pow_right (m + 1)
      have _ : NeZero (r ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hr.out.ne_zero⟩
      let uMod : (ZMod (r ^ (m + 1)))ˣ := ZMod.unitOfCoprime q hcop_pow
      let invQ : ℕ := (uMod⁻¹ : (ZMod (r ^ (m + 1)))ˣ).val.val
      have hmodEq : Nat.ModEq (r ^ (m + 1)) (invQ * q) 1 := by
        refine (ZMod.natCast_eq_natCast_iff (invQ * q) 1 (r ^ (m + 1))).mp ?_
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime q hcop_pow, Nat.cast_one]
        exact Units.inv_mul uMod
      have hbez : invQ * q % (r ^ (m + 1)) = 1 :=
        Eq.trans hmodEq
          (Nat.mod_eq_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero m) hr.out.one_lt))
      let y' : MinLocusModPowH2 F₀ r w (m + 1) := invQ • y
      have hqy' : q • y' = y := by
        dsimp only [y']
        rw [← mul_nsmul', mul_comm q invQ]
        have hkill : (r ^ (m + 1)) • y = 0 :=
          pow_nsmul_minLocusModPowH2_eq_zero F₀ r w (m + 1) y
        conv_lhs => rw [← Nat.div_add_mod (invQ * q) (r ^ (m + 1))]
        rw [add_nsmul, mul_comm (r ^ (m + 1)) _, mul_nsmul', hkill, smul_zero, zero_add,
          hbez, one_nsmul]
      obtain ⟨a, ha⟩ := hcokerPos m y'
      obtain ⟨x, hx⟩ := hι a
      refine ⟨x, ?_⟩
      change chPos m (ι x) = M.factorial • y
      rw [hx, map_nsmul, ha, ← mul_nsmul', mul_comm q M.factorial, mul_nsmul', hqy']

/-- Specialization of `pullback_modTower` producing `HasModPowHigherChern F₀ i r` from Quillen
residue-order localization on `AwayPrimeInt F₀ r` (`\label{thm:sc-gdd-pullback}`). -/
theorem awayPrime_modChern
    (F₀ : Type) [Field F₀] [NumberField F₀] {i : ℕ} (hi : 3 ≤ i)
    (r : ℕ) [Fact r.Prime]
    (hloc : ∀ a : AlgebraicK (AwayPrimeInt F₀ r) (2 * i - 2),
      primeResidueOrder F₀ r (i - 1) • a ∈
        (algebraicKMap (intToAwayPrime F₀ r) (2 * i - 2)).range)
    (chPos : ∀ m : ℕ,
      AlgebraicK (AwayPrimeInt F₀ r) (2 * i - 2) →+ MinLocusModPowH2 F₀ r (i : ℤ) (m + 1))
    (hcohPos : ∀ (m : ℕ) (a : AlgebraicK (AwayPrimeInt F₀ r) (2 * i - 2)),
      minLocusStep F₀ r (i : ℤ) (Nat.le_succ (m + 1)) (chPos (m + 1) a) = chPos m a)
    (hcokerPos : ∀ (m : ℕ) (y : MinLocusModPowH2 F₀ r (i : ℤ) (m + 1)),
      (2 * i).factorial • y ∈ (chPos m).range) :
    HasModPowHigherChern F₀ i r := by
  have hcop := (coprime_resOrder F₀ r (by omega : 1 ≤ i - 1)).2
  let ιAway := algebraicKMap (intToAwayPrime F₀ r) (2 * i - 2)
  obtain ⟨hcoh, hcoker⟩ := pullback_modTower F₀ r (i : ℤ) (2 * i) hcop
    ιAway hloc chPos hcohPos hcokerPos
  exact ⟨pullbackModTower F₀ r (i : ℤ) ιAway chPos, hcoh, hcoker⟩

/-! ### 4. Primitive-Root Adams–Lagrange Window Unit and Range Preservation -/

/-- For every odd prime `r ≠ 2`, level `m : ℕ`, and weight window `i ≤ W` with `W + 2 ≤ r`, there
exists a primitive-root multiplier `2 ≤ k₀ < r` whose Lagrange denominator on
`(Finset.range (W + 1)).erase i` is a unit in `ZMod (r ^ m)` (`\label{thm:sc-gdd-adams}`). -/
theorem primRoot_lagrange (r : ℕ) [hr : Fact r.Prime] (hr2 : r ≠ 2)
    (m : ℕ) {W i : ℕ} (hiW : i ≤ W) (hWr : W + 2 ≤ r) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ k₀ < r ∧
      IsUnit (∏ w ∈ (Finset.range (W + 1)).erase i,
        ((k₀ : ZMod (r ^ m)) ^ i - (k₀ : ZMod (r ^ m)) ^ w)) := by
  have h2lt : 2 < r := by
    have h2 := hr.out.two_le
    omega
  obtain ⟨k₀, hklt, hk₀⟩ :=
    KTheory.AdamsProjector.PadicWeightSplitting.exists_lt_primitiveRoot_multiplier h2lt
  have hW : KTheory.AdamsProjector.PadicWeightSplitting.IsModIncongruentWindow r
      (Finset.range (W + 1)) := fun a ha b hb hab ↦
    KTheory.AdamsProjector.PadicWeightSplitting.pairwise_not_modEq_range r
      (Finset.mem_coe.mpr (Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp ha) (by omega))))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hb) (by omega))))
      hab
  have hi_mem : i ∈ Finset.range (W + 1) := Finset.mem_range.mpr (by omega)
  have hu_padic : IsUnit
      (∏ w ∈ (Finset.range (W + 1)).erase i, ((k₀ : ℤ_[r]) ^ i - (k₀ : ℤ_[r]) ^ w)) :=
    Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun _ hw ↦
      KTheory.AdamsProjector.PadicWeightSplitting.isUnit_pow_sub_pow_of_pairwise_not_modEq
        hk₀ hW (Finset.mem_erase.mp hw).2 hi_mem (Finset.mem_erase.mp hw).1
  have hu_mod := hu_padic.map (PadicInt.toZModPow m)
  refine ⟨k₀, hk₀.two_le, hklt, ?_⟩
  simpa only [map_prod, map_sub, map_pow, map_natCast] using hu_mod

/-- **Adams--Lagrange Eigenspace Projection Range Preservation**:
when the Lagrange denominator `∏_{w ≠ i} (k ^ i - k ^ w)` is a unit in `ZMod (r ^ m)`, the
Lagrange projector `P` maps `A` into the `(k ^ i)`-eigenspace of `ψ` and satisfies
`LinearMap.range (f.comp P) = LinearMap.range f` for any equivariant map `f : A →ₗ[ZMod (r ^ m)] B`
(`\label{thm:sc-gdd-adams}`). -/
theorem adams_range_eq {r m : ℕ} {A B : Type}
    [AddCommGroup A] [Module (ZMod (r ^ m)) A]
    [AddCommGroup B] [Module (ZMod (r ^ m)) B]
    (ψ : A →ₗ[ZMod (r ^ m)] A) (k : ZMod (r ^ m)) {W i : ℕ} (hiW : i ≤ W)
    (hu : IsUnit (∏ w ∈ (Finset.range (W + 1)).erase i, (k ^ i - k ^ w)))
    (hann : Polynomial.aeval ψ
      (∏ w ∈ Finset.range (W + 1), (Polynomial.X - Polynomial.C (k ^ w))) = 0)
    (f : A →ₗ[ZMod (r ^ m)] B)
    (hf : ∀ a : A, f (ψ a) = (k ^ i) • f a) :
    let P : A →ₗ[ZMod (r ^ m)] A :=
      Polynomial.aeval ψ
        (∏ w ∈ (Finset.range (W + 1)).erase i, (Polynomial.X - Polynomial.C (k ^ w)))
    (∀ a : A, ψ (P a) = (k ^ i) • P a) ∧
      LinearMap.range (f.comp P) = LinearMap.range f := by
  intro P
  obtain ⟨heig, hinter⟩ := adams_lagrange_intertwine ψ k W i hiW hann f hf
  refine ⟨heig, le_antisymm ?_ ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨P a, rfl⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨u, hu_eq⟩ := hu
    refine ⟨((u⁻¹ : (ZMod (r ^ m))ˣ) : ZMod (r ^ m)) • a, ?_⟩
    change f (P (((u⁻¹ : (ZMod (r ^ m))ˣ) : ZMod (r ^ m)) • a)) = f a
    rw [map_smul, map_smul, hinter a, ← hu_eq, ← mul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul]

/-! ### 5. Concrete Ground Producers over `ℚ` at `r = 7` -/

/-- Scoped primality instance for `7` (`\label{prop:sc-gdd-ground}`). -/
scoped instance instPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete ground verification over `ℚ` at `r = 7` exercising `isUnit_awayPrime`,
`modPowH2_zero_sub`, and `primRoot_lagrange` (`\label{prop:sc-gdd-ground}`). -/
theorem ground_galois_delta :
    IsUnit (7 : AwayPrimeInt ℚ 7) ∧
      Subsingleton (MinLocusModPowH2 ℚ 7 3 0) ∧
      ∃ k₀ : ℕ, 2 ≤ k₀ ∧ k₀ < 7 ∧
        IsUnit (∏ w ∈ (Finset.range 6).erase 3,
          ((k₀ : ZMod (7 ^ 2)) ^ 3 - (k₀ : ZMod (7 ^ 2)) ^ w)) :=
  ⟨isUnit_awayPrime ℚ 7,
    modPowH2_zero_sub ℚ 7 3,
    let _ := galoisDeltaHom ℚ 7 1
    let _ := galoisKFixed ℚ 7 4
    primRoot_lagrange 7 (by omega) 2 (W := 5) (i := 3) (by omega) (by omega)⟩

end PaperLib.NumberTheory.Iwasawa.SouleChern.GaloisDeltaDescent
