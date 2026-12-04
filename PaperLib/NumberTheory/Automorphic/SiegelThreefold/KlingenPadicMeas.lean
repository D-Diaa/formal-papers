/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.Padics.Measure.AmiceTransform
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.NumberTheory.Padics.Measure.Moments
public import TauCeti.NumberTheory.Padics.Measure.PhiPsi
public import TauCeti.NumberTheory.Padics.Measure.Units.Basic
public import TauCeti.RingTheory.PowerSeries.MahlerDerivation

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.Measure.FiniteProjection
import TauCeti.NumberTheory.Padics.Measure.TowerCoordinates
import TauCeti.NumberTheory.Padics.QuotientTower
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Mazur–Katz $p$-Adic Measures on $\mathbb{Z}_\ell^\times$ and the Mahler–Amice Transform

Textbook formalization of bounded $\ell$-adic measures on $\mathbb{Z}_\ell$ and
$\mathbb{Z}_\ell^\times$, explicit regularized Mazur–Bernoulli measures $E_{1, c}$, and their
Mahler–Amice power-series transforms, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Clopen Balls & Norm-Compatibility**: clopen balls $a + \ell^n \mathbb{Z}_\ell$, ball masses
   $\mu(a + \ell^n \mathbb{Z}_\ell)$, norm-compatibility $\sum_{j=0}^{\ell-1}
   \nu_{n+1}(a + j \ell^n) = \nu_n(a)$, unit-support restriction to $\mathbb{Z}_\ell^\times$,
   bijection with `D(ℤ_[ℓ], ℤ_[ℓ])`, and clopen-ball Riemann-sum convergence.
2. **Regularized Mazur–Bernoulli Measure $E_{1, c}$**: Raabe multiplication over $\mathbb{Q}$,
   integral floor formula $E_{1, c}(a + \ell^n \mathbb{Z}_\ell) = \frac{c - 1}{2} -
   \lfloor c \widetilde{c^{-1} a} / \ell^n \rfloor \in \mathbb{Z}_\ell$ ($\gcd(c, \ell) = 1$),
   exact norm-compatibility, and construction of $E_{1, c}$ and $E_{1, c}^*$.
3. **Mahler–Amice Power Series & Moments**: Mahler–Amice series $F_\mu(T) \in
   \mathbb{Z}_\ell\llbracket T \rrbracket$, moment integration via $\partial = (1 + T) d/dT$ and
   $(d/dT)^k (F_\mu(e^T - 1))|_{T=0}$, $\psi$-eigenvector law $\psi(E_{1, c}) = E_{1, c}$, exact
   moments on $\mathbb{Z}_\ell$ and $\mathbb{Z}_\ell^\times$, and the closed rational identity
   $Q_c(T) F_{E_{1, c}}(T) = R_c(T)$.
4. **Ground Realizations & Sharpness**: zero-hypothesis evaluations at $\ell = 11$ for $c = 2, 3$
   and sharpness checks for $c = 1$ (unregularized pole), $c = 11$ (non-coprime), compatibility
   failure, and plain derivative versus Mahler derivation.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapter 12.
* N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, 2nd ed., GTM **58**,
  Springer, 1984, Chapter II.
* P. Colmez, *Fonctions d'une variable $p$-adique*, Astérisque **330** (2010), 13–59, §II.
-/

public section

noncomputable section

open ContinuousMap Filter Finset PowerSeries Topology
open scoped AbstractMeasure BigOperators Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Clopen Balls, Finitely Additive Distributions, and Norm-Compatibility -/

section ClopenBallsAndDistributions

private lemma ultra_norm_sub_le_max {α : Type*} [SeminormedAddCommGroup α]
    [IsUltrametricDist α] (x y : α) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]; simpa [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private lemma ultra_norm_sum_le {ι α : Type*} [SeminormedAddCommGroup α] [IsUltrametricDist α]
    (s : Finset ι) (f : ι → α) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma finsupp_symm_apply {α M : Type*} [Finite α] [Zero M] (f : α → M) (a : α) :
    Finsupp.equivFunOnFinite.symm f a = f a :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) a

private def toZModPowCont (ℓ n : ℕ) [Fact ℓ.Prime] : C(ℤ_[ℓ], ZMod (ℓ ^ n)) :=
  ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩

private def multToAddCont (ℓ : ℕ) [Fact ℓ.Prime] : C(Multiplicative ℤ_[ℓ], ℤ_[ℓ]) :=
  ⟨Multiplicative.toAdd,
    by change Continuous (id : ℤ_[ℓ] → ℤ_[ℓ]); exact continuous_id⟩

private def multOfAddCont (ℓ : ℕ) [Fact ℓ.Prime] : C(ℤ_[ℓ], Multiplicative ℤ_[ℓ]) :=
  ⟨Multiplicative.ofAdd,
    by change Continuous (id : ℤ_[ℓ] → ℤ_[ℓ]); exact continuous_id⟩

private lemma multToAddCont_apply {ℓ : ℕ} [Fact ℓ.Prime] (x : Multiplicative ℤ_[ℓ]) :
    multToAddCont ℓ x = x.toAdd := rfl

private lemma multOfAddCont_apply {ℓ : ℕ} [Fact ℓ.Prime] (x : ℤ_[ℓ]) :
    multOfAddCont ℓ x = Multiplicative.ofAdd x := rfl

private lemma fiber_cast_eq_image {ℓ : ℕ} [Fact ℓ.Prime] (n : ℕ) (a : ZMod (ℓ ^ n)) :
    (Finset.univ.filter fun b : ZMod (ℓ ^ (n + 1)) ↦
      ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) b = a) =
      (Finset.range ℓ).image
        (fun j ↦ ((a.val + j * ℓ ^ n : ℕ) : ZMod (ℓ ^ (n + 1)))) := by
  have hℓn : 0 < ℓ ^ n := pow_pos (Fact.out : ℓ.Prime).pos n
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  refine ⟨fun hb ↦ ?_, fun ⟨j, _, h⟩ ↦ ?_⟩
  · have hmod : b.val % ℓ ^ n = a.val := by
      have h1 : ((b.val : ℕ) : ZMod (ℓ ^ n)) = a := by
        simpa [ZMod.castHom_apply, ZMod.natCast_zmod_val] using hb
      rw [← h1, ZMod.val_natCast]
    exact ⟨b.val / ℓ ^ n,
      by rw [Nat.div_lt_iff_lt_mul hℓn, ← pow_succ']; exact ZMod.val_lt b,
      by rw [← hmod, mul_comm, Nat.mod_add_div, ZMod.natCast_zmod_val]⟩
  · rw [← h, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
      ZMod.natCast_zmod_val]

private lemma fiberLift_lt {ℓ : ℕ} [Fact ℓ.Prime] (n : ℕ) (a : ZMod (ℓ ^ n))
    {j : ℕ} (hj : j ∈ Finset.range ℓ) : a.val + j * ℓ ^ n < ℓ ^ (n + 1) := by
  calc a.val + j * ℓ ^ n < ℓ ^ n + j * ℓ ^ n := Nat.add_lt_add_right (ZMod.val_lt a) _
    _ = (j + 1) * ℓ ^ n := by ring
    _ ≤ ℓ * ℓ ^ n := Nat.mul_le_mul_right _ (Finset.mem_range.mp hj)
    _ = ℓ ^ (n + 1) := by rw [pow_succ']

private lemma injOn_fiberLift {ℓ : ℕ} [Fact ℓ.Prime] (n : ℕ) (a : ZMod (ℓ ^ n)) :
    Set.InjOn (fun j : ℕ ↦ ((a.val + j * ℓ ^ n : ℕ) : ZMod (ℓ ^ (n + 1))))
      (Finset.range ℓ : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ heq
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (fiberLift_lt n a hj₁),
    ZMod.val_natCast_of_lt (fiberLift_lt n a hj₂)] at hval
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : ℓ.Prime).pos n) (Nat.add_left_cancel hval)

/-- The clopen ball $a + \ell^n \mathbb{Z}_\ell = \{x \in \mathbb{Z}_\ell :
x \equiv a \pmod{\ell^n}\}$ as an element of `TopologicalSpace.Clopens ℤ_[ℓ]`. -/
def padicMeasClopenBall (ℓ n : ℕ) [Fact ℓ.Prime] (a : ZMod (ℓ ^ n)) :
    TopologicalSpace.Clopens ℤ_[ℓ] :=
  ⟨PadicInt.toZModPow n ⁻¹' {a},
    (isClopen_discrete ({a} : Set (ZMod (ℓ ^ n)))).preimage (PadicInt.continuous_toZModPow n)⟩

/-- Membership characterization for the clopen ball $a + \ell^n \mathbb{Z}_\ell$. -/
theorem padicMeas_mem_clopenBall_iff {ℓ n : ℕ} [Fact ℓ.Prime] (a : ZMod (ℓ ^ n))
    (x : ℤ_[ℓ]) :
    (x ∈ padicMeasClopenBall ℓ n a ↔ PadicInt.toZModPow n x = a) ∧
      (x ∈ padicMeasClopenBall ℓ n a ↔
        (ℓ : ℤ_[ℓ]) ^ n ∣ x - (a.val : ℤ_[ℓ])) := by
  have h1 : x ∈ padicMeasClopenBall ℓ n a ↔ PadicInt.toZModPow n x = a := Iff.rfl
  refine ⟨h1, h1.trans ?_⟩
  rw [← PadicInt.toZModPow_eq_iff_dvd_sub, map_natCast, ZMod.natCast_zmod_val, eq_comm]

/-- The ball mass $\mu(a + \ell^n \mathbb{Z}_\ell)$ of an abstract measure
$\mu \in D(\mathbb{Z}_\ell, R)$. -/
def padicMeasBallMass {ℓ : ℕ} [Fact ℓ.Prime] {R : Type*}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (μ : D(ℤ_[ℓ], R)) (n : ℕ) (a : ZMod (ℓ ^ n)) : R :=
  μ ((toZModPowCont ℓ n).fiberIndicator a)

/-- Norm-compatibility (finite additivity on clopen balls):
$\sum_{j = 0}^{\ell - 1} \nu_{n + 1}(a + j \ell^n) = \nu_n(a)$. -/
@[expose] def padicMeasIsNormCompat (ℓ : ℕ) {R : Type*} [AddCommMonoid R]
    (ν : ∀ n, ZMod (ℓ ^ n) → R) : Prop :=
  ∀ (n : ℕ) (a : ZMod (ℓ ^ n)),
    ∑ j ∈ Finset.range ℓ,
      ν (n + 1) ((a.val + j * ℓ ^ n : ℕ) : ZMod (ℓ ^ (n + 1))) = ν n a

/-- Unit-support condition: every ball contained in $\ell \mathbb{Z}_\ell$ receives mass $0$. -/
@[expose] def padicMeasIsUnitSupported (ℓ : ℕ) {R : Type*} [Zero R]
    (ν : ∀ n, ZMod (ℓ ^ n) → R) : Prop :=
  ∀ (n : ℕ) (a : ZMod (ℓ ^ (n + 1))), ℓ ∣ a.val → ν (n + 1) a = 0

/-- Every abstract measure $\mu \in D(\mathbb{Z}_\ell, R)$ yields a norm-compatible family of
clopen-ball masses. -/
theorem padicMeas_ballMass_isNormCompat {ℓ : ℕ} [Fact ℓ.Prime] {R : Type*}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] (μ : D(ℤ_[ℓ], R)) :
    padicMeasIsNormCompat ℓ (padicMeasBallMass μ) := by
  intro n a
  have hsum :
      ∑ j ∈ Finset.range ℓ, (toZModPowCont ℓ (n + 1)).fiberIndicator (R := R)
          ((a.val + j * ℓ ^ n : ℕ) : ZMod (ℓ ^ (n + 1))) =
        (toZModPowCont ℓ n).fiberIndicator (R := R) a := by
    ext x; rw [ContinuousMap.coe_sum, Finset.sum_apply]; simp only [fiberIndicator_apply]
    let g : ZMod (ℓ ^ (n + 1)) → R :=
      fun b ↦ if PadicInt.toZModPow (n + 1) x = b then 1 else 0
    have hrew :
        ∑ j ∈ Finset.range ℓ, (if toZModPowCont ℓ (n + 1) x =
            ((a.val + j * ℓ ^ n : ℕ) : ZMod (ℓ ^ (n + 1))) then (1 : R) else 0) =
          ∑ b ∈ (Finset.range ℓ).image
            (fun j ↦ ((a.val + j * ℓ ^ n : ℕ) : ZMod (ℓ ^ (n + 1)))), g b := by
      rw [Finset.sum_image (injOn_fiberLift n a)]; rfl
    rw [hrew, ← fiber_cast_eq_image n a]
    have hite :
        ∑ b ∈ Finset.univ.filter (fun b : ZMod (ℓ ^ (n + 1)) ↦
          ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) b = a), g b =
          if ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))
              (PadicInt.toZModPow (n + 1) x) = a then 1 else 0 := by
      simp only [g, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hite, ZMod.castHom_apply, PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n) x]; rfl
  rw [show ∑ j ∈ Finset.range ℓ,
      padicMeasBallMass μ (n + 1) ((a.val + j * ℓ ^ n : ℕ) : ZMod (ℓ ^ (n + 1))) =
      μ (∑ j ∈ Finset.range ℓ, (toZModPowCont ℓ (n + 1)).fiberIndicator
        ((a.val + j * ℓ ^ n : ℕ) : ZMod (ℓ ^ (n + 1)))) from (map_sum μ _ _).symm, hsum]; rfl

/-- Summing all ball masses at level $n$ recovers the total mass $\mu(1)$. -/
@[simp]
theorem padicMeas_ballMass_sum_eq_totalMass {ℓ : ℕ} [Fact ℓ.Prime] {R : Type*}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (μ : D(ℤ_[ℓ], R)) (n : ℕ) :
    ∑ a : ZMod (ℓ ^ n), padicMeasBallMass μ n a = μ 1 := by
  have hsum : ∑ a : ZMod (ℓ ^ n), (toZModPowCont ℓ n).fiberIndicator (R := R) a = 1 := by
    ext x; rw [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.one_apply]
    simp [fiberIndicator_apply]
  rw [show ∑ a : ZMod (ℓ ^ n), padicMeasBallMass μ n a =
      μ (∑ a : ZMod (ℓ ^ n), (toZModPowCont ℓ n).fiberIndicator a)
      from (map_sum μ _ _).symm, hsum]

/-- Ball masses of the unit restriction `AbstractMeasure.unitRestriction μ`: balls inside
$\ell \mathbb{Z}_\ell$ receive mass $0$ while unit balls retain their mass from $\mu$. -/
theorem padicMeas_ballMass_unitRestriction {ℓ : ℕ} [Fact ℓ.Prime] {R : Type*}
    [NormedCommRing R] (μ : D(ℤ_[ℓ], R)) :
    (∀ (n : ℕ) (a : ZMod (ℓ ^ (n + 1))),
        padicMeasBallMass (AbstractMeasure.unitRestriction μ) (n + 1) a =
          if ℓ ∣ a.val then 0 else padicMeasBallMass μ (n + 1) a) ∧
      padicMeasIsUnitSupported ℓ (padicMeasBallMass (AbstractMeasure.unitRestriction μ)) ∧
      padicMeasIsNormCompat ℓ (padicMeasBallMass (AbstractMeasure.unitRestriction μ)) := by
  have hval : ∀ (n : ℕ) (a : ZMod (ℓ ^ (n + 1))),
      padicMeasBallMass (AbstractMeasure.unitRestriction μ) (n + 1) a =
        if ℓ ∣ a.val then 0 else padicMeasBallMass μ (n + 1) a := by
    intro n a
    have hℓ_dvd_iff : ∀ x : ℤ_[ℓ], PadicInt.toZModPow (n + 1) x = a →
        ((ℓ : ℤ_[ℓ]) ∣ x ↔ ℓ ∣ a.val) := fun x hx ↦ by
      have h1 : PadicInt.toZMod x = (a.val : ZMod ℓ) := by
        rw [← PadicInt.cast_toZModPow_eq_toZMod (Nat.succ_ne_zero n) x, hx]
        conv_lhs => rw [← ZMod.natCast_zmod_val a]
        exact ZMod.cast_natCast (R := ZMod ℓ) (dvd_pow_self ℓ (Nat.succ_ne_zero n)) a.val
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod, RingHom.mem_ker, h1]
      exact ZMod.natCast_eq_zero_iff a.val ℓ
    change AbstractMeasure.unitRestriction μ ((toZModPowCont ℓ (n + 1)).fiberIndicator a) = _
    rw [AbstractMeasure.unitRestriction_apply]
    by_cases hda : ℓ ∣ a.val
    · rw [ite_eq_left hda, show (1 - AbstractMeasure.pMultiplesIndicator ℓ R) *
          (toZModPowCont ℓ (n + 1)).fiberIndicator a = 0 by
        ext x; simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
          ContinuousMap.zero_apply, fiberIndicator_apply]
        by_cases hxe : toZModPowCont ℓ (n + 1) x = a
        · rw [AbstractMeasure.pMultiplesIndicator_eq_one ((hℓ_dvd_iff x hxe).mpr hda),
            sub_self, zero_mul]
        · rw [ite_eq_right hxe, mul_zero], map_zero]
    · rw [ite_eq_right hda, show (1 - AbstractMeasure.pMultiplesIndicator ℓ R) *
          (toZModPowCont ℓ (n + 1)).fiberIndicator a =
          (toZModPowCont ℓ (n + 1)).fiberIndicator a by
        ext x; simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
          fiberIndicator_apply]
        by_cases hxe : toZModPowCont ℓ (n + 1) x = a
        · rw [AbstractMeasure.pMultiplesIndicator_eq_zero
            (fun hdx ↦ hda ((hℓ_dvd_iff x hxe).mp hdx)), sub_zero, one_mul]
        · rw [ite_eq_right hxe, mul_zero]]; rfl
  exact ⟨hval, fun n a ha ↦ by rw [hval, ite_eq_left ha],
    padicMeas_ballMass_isNormCompat (AbstractMeasure.unitRestriction μ)⟩

private lemma normCompat_mapDomain {ℓ : ℕ} [Fact ℓ.Prime]
    {ν : ∀ n, ZMod (ℓ ^ n) → ℤ_[ℓ]} (hν : padicMeasIsNormCompat ℓ ν) :
    (fun n ↦ Finsupp.equivFunOnFinite.symm
        (fun a : Multiplicative (ZMod (ℓ ^ n)) ↦ ν n a.toAdd)) ∈
      (TauCeti.FiniteQuotientTower.padicTower ℓ).compatibleFamilies ℤ_[ℓ] := by
  let T := TauCeti.FiniteQuotientTower.padicTower ℓ
  rw [TauCeti.FiniteQuotientTower.mem_compatibleFamilies]
  intro m n hmn
  induction hmn with
  | refl =>
    refine Finsupp.ext fun a ↦ ?_
    rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have ht : ∀ z : Multiplicative (ZMod (ℓ ^ m)),
        (TauCeti.FiniteQuotientTower.padicTower ℓ).t le_rfl z = z := fun z ↦
      Multiplicative.toAdd.injective (by
        rw [TauCeti.FiniteQuotientTower.padicTower_t_apply, ZMod.cast_id])
    simp_rw [ht, finsupp_symm_apply, Finsupp.single_apply]; simp
  | @step k hmk ih =>
    have hstep : (Finsupp.equivFunOnFinite.symm (fun b : Multiplicative (ZMod (ℓ ^ (k + 1))) ↦
        ν (k + 1) b.toAdd)).mapDomain (T.t (Nat.le_succ k)) =
        Finsupp.equivFunOnFinite.symm
          (fun a : Multiplicative (ZMod (ℓ ^ k)) ↦ ν k a.toAdd) := by
      refine Finsupp.ext fun a ↦ ?_
      rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), finsupp_symm_apply]
      have hconv : ∑ b : Multiplicative (ZMod (ℓ ^ (k + 1))),
            Finsupp.single (T.t (Nat.le_succ k) b) (Finsupp.equivFunOnFinite.symm
              (fun c : Multiplicative (ZMod (ℓ ^ (k + 1))) ↦ ν (k + 1) c.toAdd) b) a =
          ∑ b ∈ Finset.univ.filter (fun b : ZMod (ℓ ^ (k + 1)) ↦
            ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ k)) (ZMod (ℓ ^ k)) b = a.toAdd),
            ν (k + 1) b := by
        rw [Finset.sum_filter]
        refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun b ↦ ?_
        rw [finsupp_symm_apply, Finsupp.single_apply]
        have heq : (T.t (Nat.le_succ k) b = a) ↔
            (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ k)) (ZMod (ℓ ^ k)) b.toAdd = a.toAdd) :=
          ⟨fun h ↦ by
              simpa [T, TauCeti.FiniteQuotientTower.padicTower_t_apply, ZMod.castHom_apply]
                using congrArg Multiplicative.toAdd h,
           fun h ↦ Multiplicative.toAdd.injective (by
              simpa [T, TauCeti.FiniteQuotientTower.padicTower_t_apply, ZMod.castHom_apply]
                using h)⟩
        by_cases h1 : T.t (Nat.le_succ k) b = a
        · rw [ite_eq_left h1, ite_eq_left (heq.mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (mt heq.mpr h1)]
      rw [hconv, fiber_cast_eq_image, Finset.sum_image (injOn_fiberLift k a.toAdd)]
      exact hν k a.toAdd
    have hcomp : T.t (Nat.le_succ_of_le hmk) = (T.t hmk).comp (T.t (Nat.le_succ k)) := by
      refine MonoidHom.ext fun x ↦ Multiplicative.toAdd.injective ?_
      simp only [T, MonoidHom.comp_apply, TauCeti.FiniteQuotientTower.padicTower_t_apply]
      have hc := RingHom.congr_fun
        (ZMod.castHom_comp (pow_dvd_pow ℓ hmk) (pow_dvd_pow ℓ (Nat.le_succ k))) x.toAdd
      simp only [RingHom.comp_apply, ZMod.castHom_apply] at hc; exact hc.symm
    rw [hcomp, MonoidHom.coe_comp, Finsupp.mapDomain_comp, hstep, ih]

/-- **Measure Construction from Norm-Compatible Clopen-Ball Distributions**: every norm-compatible
family $\nu_n : \mathbb{Z}/\ell^n\mathbb{Z} \to \mathbb{Z}_\ell$ defines a bounded $\ell$-adic
measure in `D(ℤ_[ℓ], ℤ_[ℓ])` whose ball masses equal $\nu$. -/
def padicMeasOfNormCompat {ℓ : ℕ} [Fact ℓ.Prime] {ν : ∀ n, ZMod (ℓ ^ n) → ℤ_[ℓ]}
    (hν : padicMeasIsNormCompat ℓ ν) : D(ℤ_[ℓ], ℤ_[ℓ]) :=
  AbstractMeasure.map (multToAddCont ℓ)
    ((AbstractMeasure.towerCoordinatesEquiv (TauCeti.FiniteQuotientTower.padicTower ℓ)).symm
      ⟨fun n ↦ Finsupp.equivFunOnFinite.symm
          (fun a : Multiplicative (ZMod (ℓ ^ n)) ↦ ν n a.toAdd),
        normCompat_mapDomain hν⟩)

/-- The clopen-ball masses of `padicMeasOfNormCompat hν` recover $\nu$ at every level $n$. -/
@[simp]
theorem padicMeas_ballMass_ofNormCompat {ℓ : ℕ} [Fact ℓ.Prime]
    {ν : ∀ n, ZMod (ℓ ^ n) → ℤ_[ℓ]} (hν : padicMeasIsNormCompat ℓ ν)
    (n : ℕ) (a : ZMod (ℓ ^ n)) :
    padicMeasBallMass (padicMeasOfNormCompat hν) n a = ν n a := by
  let T := TauCeti.FiniteQuotientTower.padicTower ℓ
  let c : T.compatibleFamilies ℤ_[ℓ] :=
    ⟨fun k ↦ Finsupp.equivFunOnFinite.symm
        (fun b : Multiplicative (ZMod (ℓ ^ k)) ↦ ν k b.toAdd), normCompat_mapDomain hν⟩
  have hval := congrArg (fun f : Multiplicative (ZMod (ℓ ^ n)) →₀ ℤ_[ℓ] ↦
    f (Multiplicative.ofAdd a)) (AbstractMeasure.finiteProjection_towerCoordinatesEquiv_symm T c n)
  rw [AbstractMeasure.finiteProjection_apply] at hval
  change ((AbstractMeasure.towerCoordinatesEquiv T).symm c)
      ((T.q n : C(Multiplicative ℤ_[ℓ], Multiplicative (ZMod (ℓ ^ n)))).fiberIndicator
        (Multiplicative.ofAdd a)) =
    Finsupp.equivFunOnFinite.symm (fun b : Multiplicative (ZMod (ℓ ^ n)) ↦ ν n b.toAdd)
      (Multiplicative.ofAdd a) at hval
  rw [finsupp_symm_apply, toAdd_ofAdd] at hval
  rw [← hval, padicMeasBallMass, padicMeasOfNormCompat, AbstractMeasure.map_apply]
  congr 1; refine ContinuousMap.ext fun x ↦ ?_
  rw [ContinuousMap.comp_apply, fiberIndicator_apply, fiberIndicator_apply, multToAddCont_apply]
  change (if PadicInt.toZModPow n x.toAdd = a then (1 : ℤ_[ℓ]) else 0) =
    if T.q n x = Multiplicative.ofAdd a then 1 else 0
  have heq : (PadicInt.toZModPow n x.toAdd = a) ↔ (T.q n x = Multiplicative.ofAdd a) :=
    ⟨fun h ↦ Multiplicative.toAdd.injective (by
        simpa [T, TauCeti.FiniteQuotientTower.padicTower_q_apply] using h),
     fun h ↦ by
        simpa [T, TauCeti.FiniteQuotientTower.padicTower_q_apply] using
          congrArg Multiplicative.toAdd h⟩
  by_cases h1 : PadicInt.toZModPow n x.toAdd = a
  · rw [ite_eq_left h1, ite_eq_left (heq.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt heq.mpr h1)]

/-- **Uniqueness from Clopen-Ball Masses**: two $\ell$-adic measures on $\mathbb{Z}_\ell$ with
identical masses on all clopen balls $a + \ell^n \mathbb{Z}_\ell$ are equal. -/
theorem padicMeas_ext_of_ballMass {ℓ : ℕ} [Fact ℓ.Prime]
    {μ₁ μ₂ : D(ℤ_[ℓ], ℤ_[ℓ])}
    (h : ∀ n a, padicMeasBallMass μ₁ n a = padicMeasBallMass μ₂ n a) : μ₁ = μ₂ := by
  let T := TauCeti.FiniteQuotientTower.padicTower ℓ
  have hmap : AbstractMeasure.map (multOfAddCont ℓ) μ₁ =
      AbstractMeasure.map (multOfAddCont ℓ) μ₂ := by
    apply AbstractMeasure.towerCoordinates_injective T
    refine Subtype.ext (funext fun n ↦ Finsupp.ext fun b ↦ ?_)
    simp only [AbstractMeasure.towerCoordinates_apply, AbstractMeasure.finiteProjection_apply,
      AbstractMeasure.map_apply]
    have hind :
        ((T.q n : C(Multiplicative ℤ_[ℓ], Multiplicative (ZMod (ℓ ^ n)))).fiberIndicator
            (R := ℤ_[ℓ]) b).comp (multOfAddCont ℓ) =
          (toZModPowCont ℓ n).fiberIndicator b.toAdd := by
      refine ContinuousMap.ext fun x ↦ ?_
      rw [ContinuousMap.comp_apply, fiberIndicator_apply, fiberIndicator_apply,
        multOfAddCont_apply]
      change (if T.q n (Multiplicative.ofAdd x) = b then (1 : ℤ_[ℓ]) else 0) =
        if PadicInt.toZModPow n x = b.toAdd then 1 else 0
      have heq : (T.q n (Multiplicative.ofAdd x) = b) ↔ (PadicInt.toZModPow n x = b.toAdd) :=
        ⟨fun hx ↦ by
            simpa [T, TauCeti.FiniteQuotientTower.padicTower_q_ofAdd] using
              congrArg Multiplicative.toAdd hx,
         fun hx ↦ Multiplicative.toAdd.injective (by
            simpa [T, TauCeti.FiniteQuotientTower.padicTower_q_ofAdd] using hx)⟩
      by_cases h1 : T.q n (Multiplicative.ofAdd x) = b
      · rw [ite_eq_left h1, ite_eq_left (heq.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (mt heq.mpr h1)]
    rw [hind]; exact h n b.toAdd
  have hback := congrArg (AbstractMeasure.map (multToAddCont ℓ)) hmap
  have hcomp : (multToAddCont ℓ).comp (multOfAddCont ℓ) = ContinuousMap.id ℤ_[ℓ] :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [AbstractMeasure.map_map, AbstractMeasure.map_map, hcomp, AbstractMeasure.map_id,
    AbstractMeasure.map_id] at hback
  exact hback

/-- **Clopen-Ball Riemann Sum Formula**: for every $\mu \in D(\mathbb{Z}_\ell, \mathbb{Z}_\ell)$
and $f \in C(\mathbb{Z}_\ell, \mathbb{Z}_\ell)$,
$\sum_{a \in \mathbb{Z}/\ell^n\mathbb{Z}} f(\tilde{a}) \, \mu(a + \ell^n \mathbb{Z}_\ell) \to
\mu(f)$ as $n \to \infty$. -/
theorem padicMeas_riemannSum_tendsto {ℓ : ℕ} [Fact ℓ.Prime]
    (μ : D(ℤ_[ℓ], ℤ_[ℓ])) (f : C(ℤ_[ℓ], ℤ_[ℓ])) :
    Tendsto
      (fun n : ℕ ↦ ∑ a : ZMod (ℓ ^ n), f (a.val : ℤ_[ℓ]) * padicMeasBallMass μ n a)
      atTop (nhds (μ f)) := by
  let g : ℕ → C(ℤ_[ℓ], ℤ_[ℓ]) := fun n ↦
    ∑ a : ZMod (ℓ ^ n), f (a.val : ℤ_[ℓ]) • (toZModPowCont ℓ n).fiberIndicator a
  have hμg : ∀ n, μ (g n) =
      ∑ a : ZMod (ℓ ^ n), f (a.val : ℤ_[ℓ]) * padicMeasBallMass μ n a := fun n ↦ by
    simp only [g, map_sum, map_smul, smul_eq_mul, padicMeasBallMass]
  simp_rw [← hμg]
  refine (μ.continuous.tendsto f).comp (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (inv_lt_one_of_one_lt₀ hℓ_gt1)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]; intro x
  have hg_val : g n x = f ((PadicInt.toZModPow n x).val : ℤ_[ℓ]) := by
    simp only [g, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, fiberIndicator_apply, toZModPowCont, ContinuousMap.coe_mk, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [ContinuousMap.sub_apply, hg_val, ← dist_eq_norm]
  have hdvd : (ℓ : ℤ_[ℓ]) ^ n ∣ ((PadicInt.toZModPow n x).val : ℤ_[ℓ]) - x := by
    rw [← PadicInt.toZModPow_eq_iff_dvd_sub, map_natCast, ZMod.natCast_zmod_val]
  have hdist_x : dist ((PadicInt.toZModPow n x).val : ℤ_[ℓ]) x < δ := by
    rw [dist_eq_norm]
    have hle : ‖((PadicInt.toZModPow n x).val : ℤ_[ℓ]) - x‖ ≤
        (ℓ : ℝ) ^ (-(n : ℤ)) :=
      (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr (Ideal.mem_span_singleton.mpr hdvd)
    have hpow : (ℓ : ℝ) ^ (-(n : ℤ)) ≤ ((ℓ : ℝ)⁻¹) ^ N := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (le_of_lt hℓ_gt1)) hn
    exact lt_of_le_of_lt (hle.trans hpow) hN
  exact lt_trans (hδ_spec hdist_x) (half_lt_self hε)

end ClopenBallsAndDistributions

/-! ### 2. Explicit Regularized Mazur–Bernoulli Measure $E_{1, c}$ -/

section MazurBernoulliMeasure

private lemma ratCast_eval_eq_bernoulliFun (k : ℕ) (q : ℚ) :
    (((Polynomial.bernoulli k).eval q : ℚ) : ℝ) = bernoulliFun k (q : ℝ) := by
  unfold bernoulliFun
  induction Polynomial.bernoulli k using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | monomial n a => simp

/-- **Raabe's Multiplication Formula for Bernoulli Polynomials over $\mathbb{Q}$**: for every
$m \ge 1$, $k \ge 0$, and $x \in \mathbb{Q}$,
$m^k \sum_{j = 0}^{m - 1} B_k\bigl((x + j)/m\bigr) = m \cdot B_k(x)$. -/
theorem padicMeas_bernoulliRaabe_rat {m : ℕ} (hm : m ≠ 0) (k : ℕ) (x : ℚ) :
    (m : ℚ) ^ k * ∑ j ∈ Finset.range m, (Polynomial.bernoulli k).eval ((x + j) / m) =
      (m : ℚ) * (Polynomial.bernoulli k).eval x := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hreal := bernoulliFun_mul k hm ((x : ℝ) / m)
  rw [mul_div_cancel₀ _ hmR] at hreal
  have hsum : ∑ j ∈ Finset.range m, bernoulliFun k ((x : ℝ) / m + j / m) =
      ∑ j ∈ Finset.range m, bernoulliFun k (((x : ℝ) + j) / m) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [add_div]
  rw [hsum] at hreal
  apply Rat.cast_injective (α := ℝ)
  push_cast; simp_rw [ratCast_eval_eq_bernoulliFun]; push_cast
  calc (m : ℝ) ^ k * ∑ j ∈ Finset.range m, bernoulliFun k (((x : ℝ) + j) / m)
      = (m : ℝ) * ((m : ℝ) ^ k / m *
          ∑ j ∈ Finset.range m, bernoulliFun k (((x : ℝ) + j) / m)) := by field_simp
    _ = (m : ℝ) * bernoulliFun k (x : ℝ) := by rw [← hreal]

/-- Rational value of the regularized Mazur–Bernoulli distribution $E_{1, c}$ on
$a + \ell^n \mathbb{Z}_\ell$. -/
def padicMeasRegBernoulliRat (ℓ c n : ℕ) (a : ZMod (ℓ ^ n)) : ℚ :=
  (Polynomial.bernoulli 1).eval ((a.val : ℚ) / (ℓ ^ n : ℕ)) -
    (c : ℚ) * (Polynomial.bernoulli 1).eval
      ((((c : ZMod (ℓ ^ n))⁻¹ * a).val : ℚ) / (ℓ ^ n : ℕ))

private lemma zmod_mul_inv_val_mod {c N : ℕ} (hN : 0 < N) (hc : Nat.Coprime c N)
    (a : ZMod N) : (c * ((c : ZMod N)⁻¹ * a).val) % N = a.val := by
  let _ : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hunit : (c : ZMod N) * (c : ZMod N)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime c N).mpr hc)
  have hcb : ((c * ((c : ZMod N)⁻¹ * a).val : ℕ) : ZMod N) = a := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc, hunit, one_mul]
  have hv := congrArg ZMod.val hcb; rwa [ZMod.val_natCast] at hv

/-- **Integral Floor Formula for $E_{1, c}$**: whenever $\gcd(c, \ell) = 1$,
$E_{1, c}(a + \ell^n \mathbb{Z}_\ell) = \frac{c - 1}{2} -
\bigl\lfloor c \cdot \widetilde{c^{-1} a} / \ell^n \bigr\rfloor$. -/
theorem padicMeas_regBernoulliRat_eq_floor {ℓ c : ℕ} [Fact ℓ.Prime]
    (hc : Nat.Coprime c ℓ) (n : ℕ) (a : ZMod (ℓ ^ n)) :
    padicMeasRegBernoulliRat ℓ c n a =
      ((c : ℚ) - 1) / 2 -
        ((c * ((c : ZMod (ℓ ^ n))⁻¹ * a).val / ℓ ^ n : ℕ) : ℚ) := by
  have hℓn_pos : 0 < ℓ ^ n := pow_pos (Fact.out : ℓ.Prime).pos n
  have hℓn_ne : ((ℓ ^ n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hℓn_pos)
  set b : ZMod (ℓ ^ n) := (c : ZMod (ℓ ^ n))⁻¹ * a
  have hdiv : c * b.val = (c * b.val / ℓ ^ n) * ℓ ^ n + a.val := by
    have hd := Nat.div_add_mod (c * b.val) (ℓ ^ n)
    rw [zmod_mul_inv_val_mod hℓn_pos (hc.pow_right n) a, mul_comm (ℓ ^ n)] at hd; exact hd.symm
  have hdivQ : (c : ℚ) * (b.val : ℚ) =
      ((c * b.val / ℓ ^ n : ℕ) : ℚ) * ((ℓ ^ n : ℕ) : ℚ) + (a.val : ℚ) := by
    exact_mod_cast hdiv
  simp only [padicMeasRegBernoulliRat, Polynomial.bernoulli_one, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, b]
  field_simp [hℓn_ne]; linarith

/-- **$\ell$-Adic Boundedness of $E_{1, c}$**: for every prime $\ell$ and $\gcd(c, \ell) = 1$,
every clopen-ball value $E_{1, c}(a + \ell^n \mathbb{Z}_\ell)$ lies in $\mathbb{Z}_\ell$. -/
theorem padicMeas_regBernoulliRat_norm_le_one {ℓ c : ℕ} [Fact ℓ.Prime]
    (hc : Nat.Coprime c ℓ) (n : ℕ) (a : ZMod (ℓ ^ n)) :
    ‖(padicMeasRegBernoulliRat ℓ c n a : ℚ_[ℓ])‖ ≤ 1 := by
  rw [padicMeas_regBernoulliRat_eq_floor hc n a]; push_cast
  refine le_trans (ultra_norm_sub_le_max _ _) (max_le ?_ ?_)
  · by_cases h2 : ℓ = 2
    · subst h2
      obtain ⟨k, rfl⟩ : Odd c := Nat.coprime_two_right.mp hc
      have hcast : ((((2 * k + 1 : ℕ) : ℚ_[2]) - 1) / (2 : ℚ_[2])) = (k : ℚ_[2]) := by
        push_cast; have h2ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
        field_simp [h2ne]; ring
      rw [hcast]; exact_mod_cast Padic.norm_int_le_one (p := 2) (k : ℤ)
    · have h2norm : ‖(2 : ℚ_[ℓ])‖ = 1 := by
        rw [show (2 : ℚ_[ℓ]) = ((2 : ℕ) : ℚ_[ℓ]) by norm_num,
          Padic.norm_natCast_eq_one_iff]
        exact (Nat.coprime_primes (Fact.out : ℓ.Prime) Nat.prime_two).mpr h2
      rw [norm_div, h2norm, div_one,
        show ((c : ℚ_[ℓ]) - 1) = (((c : ℤ) - 1 : ℤ) : ℚ_[ℓ]) by push_cast; ring]
      exact Padic.norm_int_le_one ((c : ℤ) - 1)
  · exact_mod_cast Padic.norm_int_le_one (p := ℓ)
      ((c * ((c : ZMod (ℓ ^ n))⁻¹ * a).val / ℓ ^ n : ℕ) : ℤ)

/-- The $\mathbb{Z}_\ell$-valued clopen-ball mass of $E_{1, c}$. -/
def padicMeasRegBernoulliMass (ℓ c : ℕ) [Fact ℓ.Prime] (hc : Nat.Coprime c ℓ)
    (n : ℕ) (a : ZMod (ℓ ^ n)) : ℤ_[ℓ] :=
  ⟨(padicMeasRegBernoulliRat ℓ c n a : ℚ_[ℓ]),
    padicMeas_regBernoulliRat_norm_le_one hc n a⟩

/-- Norm-compatibility of the regularized Mazur–Bernoulli ball masses $E_{1, c}$. -/
theorem padicMeas_regBernoulliMass_isNormCompat {ℓ c : ℕ} [Fact ℓ.Prime]
    (hc : Nat.Coprime c ℓ) :
    padicMeasIsNormCompat ℓ (padicMeasRegBernoulliMass ℓ c hc) := by
  intro n a; apply Subtype.ext
  change ((∑ j ∈ Finset.range ℓ, padicMeasRegBernoulliMass ℓ c hc (n + 1)
      ((a.val + j * ℓ ^ n : ℕ) : ZMod (ℓ ^ (n + 1))) : ℤ_[ℓ]) : ℚ_[ℓ]) =
    (padicMeasRegBernoulliRat ℓ c n a : ℚ_[ℓ])
  rw [PadicInt.coe_sum]
  change ∑ j ∈ Finset.range ℓ, (padicMeasRegBernoulliRat ℓ c (n + 1)
      ((a.val + j * ℓ ^ n : ℕ) : ZMod (ℓ ^ (n + 1))) : ℚ_[ℓ]) = _
  rw [← Rat.cast_sum]; congr 1
  have hℓ : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  have hℓQ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  have hℓn_ne : ((ℓ ^ n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n hℓ)
  let G : ZMod (ℓ ^ (n + 1)) → ℚ := fun b ↦
    (Polynomial.bernoulli 1).eval ((b.val : ℚ) / (ℓ ^ (n + 1) : ℕ))
  have hB1_raabe : ∀ x : ZMod (ℓ ^ n),
      ∑ j ∈ Finset.range ℓ, G ((x.val + j * ℓ ^ n : ℕ) : ZMod (ℓ ^ (n + 1))) =
        (Polynomial.bernoulli 1).eval ((x.val : ℚ) / (ℓ ^ n : ℕ)) := fun x ↦ by
    have hrew : ∑ j ∈ Finset.range ℓ, G ((x.val + j * ℓ ^ n : ℕ) : ZMod (ℓ ^ (n + 1))) =
        ∑ j ∈ Finset.range ℓ,
          (Polynomial.bernoulli 1).eval (((x.val : ℚ) / (ℓ ^ n : ℕ) + j) / ℓ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp only [G, ZMod.val_natCast_of_lt (fiberLift_lt n x hj)]
        congr 1; push_cast; field_simp [hℓQ, hℓn_ne]; ring
    rw [hrew]
    have hraabe := padicMeas_bernoulliRaabe_rat hℓ 1 ((x.val : ℚ) / (ℓ ^ n : ℕ))
    rw [pow_one] at hraabe; exact mul_left_cancel₀ hℓQ hraabe
  let pMap := ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))
  have hunit_n1 : (c : ZMod (ℓ ^ (n + 1))) * (c : ZMod (ℓ ^ (n + 1)))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime c (ℓ ^ (n + 1))).mpr (hc.pow_right _))
  have hunit_n : (c : ZMod (ℓ ^ n)) * (c : ZMod (ℓ ^ n))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime c (ℓ ^ n)).mpr (hc.pow_right _))
  have hpMap_inv : pMap (c : ZMod (ℓ ^ (n + 1)))⁻¹ = (c : ZMod (ℓ ^ n))⁻¹ := by
    have h1 : (c : ZMod (ℓ ^ n)) * pMap (c : ZMod (ℓ ^ (n + 1)))⁻¹ = 1 := by
      simpa [map_mul, map_natCast, map_one] using congrArg pMap hunit_n1
    calc pMap (c : ZMod (ℓ ^ (n + 1)))⁻¹
        = ((c : ZMod (ℓ ^ n))⁻¹ * (c : ZMod (ℓ ^ n))) *
            pMap (c : ZMod (ℓ ^ (n + 1)))⁻¹ := by
          rw [mul_comm _ (c : ZMod (ℓ ^ n)), hunit_n, one_mul]
      _ = (c : ZMod (ℓ ^ n))⁻¹ := by rw [mul_assoc, h1, mul_one]
  have hfib_mul :
      ∑ j ∈ Finset.range ℓ, G ((c : ZMod (ℓ ^ (n + 1)))⁻¹ *
          ((a.val + j * ℓ ^ n : ℕ) : ZMod (ℓ ^ (n + 1)))) =
        (Polynomial.bernoulli 1).eval
          ((((c : ZMod (ℓ ^ n))⁻¹ * a).val : ℚ) / (ℓ ^ n : ℕ)) := by
    have h1 := (Finset.sum_image (f := fun b : ZMod (ℓ ^ (n + 1)) ↦
      G ((c : ZMod (ℓ ^ (n + 1)))⁻¹ * b)) (injOn_fiberLift n a)).symm
    rw [h1, ← fiber_cast_eq_image n a]
    have hbij :
        (Finset.univ.filter fun b : ZMod (ℓ ^ (n + 1)) ↦ pMap b = a).image
            (fun b ↦ (c : ZMod (ℓ ^ (n + 1)))⁻¹ * b) =
          Finset.univ.filter fun b' : ZMod (ℓ ^ (n + 1)) ↦
            pMap b' = (c : ZMod (ℓ ^ n))⁻¹ * a := by
      ext b'; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨b, hb, h⟩ ↦ by rw [← h, map_mul, hpMap_inv, hb], fun hb' ↦
        ⟨(c : ZMod (ℓ ^ (n + 1))) * b',
          by rw [map_mul, map_natCast, hb', ← mul_assoc, hunit_n, one_mul],
          by rw [← mul_assoc, mul_comm (c : ZMod (ℓ ^ (n + 1)))⁻¹, hunit_n1, one_mul]⟩⟩
    have hinj :
        Set.InjOn (fun b : ZMod (ℓ ^ (n + 1)) ↦ (c : ZMod (ℓ ^ (n + 1)))⁻¹ * b)
          ((Finset.univ.filter fun b : ZMod (ℓ ^ (n + 1)) ↦ pMap b = a) : Set _) :=
      fun _ _ _ _ hxy ↦ by
        simpa [← mul_assoc, hunit_n1] using congrArg ((c : ZMod (ℓ ^ (n + 1))) * ·) hxy
    rw [← Finset.sum_image hinj, hbij, fiber_cast_eq_image n ((c : ZMod (ℓ ^ n))⁻¹ * a),
      Finset.sum_image (injOn_fiberLift n ((c : ZMod (ℓ ^ n))⁻¹ * a))]
    exact hB1_raabe ((c : ZMod (ℓ ^ n))⁻¹ * a)
  simp only [padicMeasRegBernoulliRat, Finset.sum_sub_distrib, ← Finset.mul_sum]
  exact congrArg₂ (· - (c : ℚ) * ·) (hB1_raabe a) hfib_mul

/-- The **Regularized Mazur–Bernoulli Measure** $E_{1, c} \in D(\mathbb{Z}_\ell, \mathbb{Z}_\ell)$
for any prime $\ell$ and parameter $c$ coprime to $\ell$. -/
def padicMeasMazurMeasure (ℓ c : ℕ) [Fact ℓ.Prime] (hc : Nat.Coprime c ℓ) :
    D(ℤ_[ℓ], ℤ_[ℓ]) :=
  padicMeasOfNormCompat (padicMeas_regBernoulliMass_isNormCompat hc)

/-- The **Unit-Restricted Mazur–Bernoulli Measure**
$E_{1, c}^* \in D(\mathbb{Z}_\ell^\times, \mathbb{Z}_\ell)$. -/
@[expose] def padicMeasMazurUnitMeasure (ℓ c : ℕ) [Fact ℓ.Prime] (hc : Nat.Coprime c ℓ) :
    D(ℤ_[ℓ]ˣ, ℤ_[ℓ]) :=
  AbstractMeasure.restrictUnits (padicMeasMazurMeasure ℓ c hc)

/-- The unit-group restriction characterization of `padicMeasMazurUnitMeasure`. -/
theorem padicMeas_mazurUnitMeasure_eq (ℓ c : ℕ) [Fact ℓ.Prime] (hc : Nat.Coprime c ℓ) :
    padicMeasMazurUnitMeasure ℓ c hc =
      AbstractMeasure.restrictUnits (padicMeasMazurMeasure ℓ c hc) := rfl

end MazurBernoulliMeasure

/-! ### 3. Mahler–Amice Power Series, Closed Form for $E_{1, c}$, and Moment Integration -/

section MahlerAmiceAndMoments

/-- The **Mahler–Amice Power-Series Transform** $F_\mu(T) = \sum_{n \ge 0}
\bigl(\int_{\mathbb{Z}_\ell} \binom{x}{n}\, d\mu(x)\bigr) T^n \in
\mathbb{Z}_\ell\llbracket T \rrbracket$. -/
def padicMeasAmiceSeries {ℓ : ℕ} [Fact ℓ.Prime] (μ : D(ℤ_[ℓ], ℤ_[ℓ])) :
    ℤ_[ℓ]⟦X⟧ :=
  AbstractMeasure.amiceTransform μ

/-- The $n$-th coefficient of $F_\mu(T)$ equals $\mu(\binom{x}{n})$ and is the limit of the
clopen-ball binomial Riemann sums. -/
theorem padicMeas_coeff_amiceSeries_eq_limit {ℓ : ℕ} [Fact ℓ.Prime]
    (μ : D(ℤ_[ℓ], ℤ_[ℓ])) (n : ℕ) :
    PowerSeries.coeff n (padicMeasAmiceSeries μ) = μ (mahler n) ∧
      Tendsto (fun N : ℕ ↦ ∑ a : ZMod (ℓ ^ N),
          ((Nat.choose a.val n : ℕ) : ℤ_[ℓ]) * padicMeasBallMass μ N a)
        atTop (nhds (PowerSeries.coeff n (padicMeasAmiceSeries μ))) := by
  have hc : PowerSeries.coeff n (padicMeasAmiceSeries μ) = μ (mahler n) := by
    simpa [padicMeasAmiceSeries, smul_eq_mul, mul_one] using
      AbstractMeasure.coeff_amiceTransform μ n
  refine ⟨hc, hc ▸ (padicMeas_riemannSum_tendsto μ (mahler n)).congr fun N ↦
    Finset.sum_congr rfl fun a _ ↦ by rw [mahler_apply, Ring.choose_natCast]⟩

/-- **Moment Integration via the Mahler Derivation and Exponential Derivative**:
$\int_{\mathbb{Z}_\ell} x^k\, d\mu = (\partial^k F_\mu)(0) =
((d/dT)^k (F_\mu(e^T - 1)))(0)$, $\int_{\mathbb{Z}_\ell^\times} u^k\, d\mu^* =
(\partial^k F_{\mu^*})(0)$, and $((d/dT)^k F_\mu)(0) = k! \cdot \mu(\binom{x}{k})$. -/
theorem padicMeas_moment_integration_formulas {ℓ : ℕ} [Fact ℓ.Prime]
    (μ : D(ℤ_[ℓ], ℤ_[ℓ])) (k : ℕ) :
    μ (ContinuousMap.id ℤ_[ℓ] ^ k) = PowerSeries.constantCoeff
        ((PowerSeries.mahlerDerivation ℤ_[ℓ])^[k] (padicMeasAmiceSeries μ)) ∧
      (AbstractMeasure.restrictUnits μ)
          ((⟨Units.val, Units.continuous_val⟩ : C(ℤ_[ℓ]ˣ, ℤ_[ℓ])) ^ k) =
        PowerSeries.constantCoeff ((PowerSeries.mahlerDerivation ℤ_[ℓ])^[k]
          (padicMeasAmiceSeries (AbstractMeasure.unitRestriction μ))) ∧
      ((μ (ContinuousMap.id ℤ_[ℓ] ^ k) : ℤ_[ℓ]) : ℚ_[ℓ]) = PowerSeries.constantCoeff
        ((PowerSeries.derivative (R := ℚ_[ℓ]))^[k]
          ((PowerSeries.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) (padicMeasAmiceSeries μ)).subst
            (PowerSeries.exp ℚ_[ℓ] - 1))) ∧
      PowerSeries.constantCoeff
          ((PowerSeries.derivative (R := ℤ_[ℓ]))^[k] (padicMeasAmiceSeries μ)) =
        (k.factorial : ℤ_[ℓ]) * μ (mahler k) := by
  refine ⟨AbstractMeasure.ordinaryMoment_eq_constantCoeff μ k, ?_, ?_, ?_⟩
  · rw [show (AbstractMeasure.restrictUnits μ)
        ((⟨Units.val, Units.continuous_val⟩ : C(ℤ_[ℓ]ˣ, ℤ_[ℓ])) ^ k) =
        (AbstractMeasure.unitRestriction μ) (ContinuousMap.id ℤ_[ℓ] ^ k) by
      rw [← AbstractMeasure.map_unitsVal_restrictUnits μ, AbstractMeasure.map_apply]; congr 1]
    exact AbstractMeasure.ordinaryMoment_eq_constantCoeff (AbstractMeasure.unitRestriction μ) k
  · rw [AbstractMeasure.ordinaryMoment_eq_factorial_coeff μ k,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_iterate_derivative_eq_descFactorial]
    simp [Nat.descFactorial_self, padicMeasAmiceSeries]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_iterate_derivative_eq_descFactorial, zero_add,
      (padicMeas_coeff_amiceSeries_eq_limit μ k).1, Nat.descFactorial_self]

private lemma sum_zmod_eq_sum_range {N : ℕ} [NeZero N] {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) : ∑ a : ZMod N, f a.val = ∑ j ∈ Finset.range N, f j :=
  Finset.sum_bij (fun a _ ↦ a.val) (fun a _ ↦ Finset.mem_range.mpr (ZMod.val_lt a))
    (fun _ _ _ _ h ↦ ZMod.val_injective N h)
    (fun j hj ↦ ⟨(j : ZMod N), Finset.mem_univ _,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
    (fun _ _ ↦ rfl)

private lemma mazur_level_bernoulli_sum {ℓ c : ℕ} [Fact ℓ.Prime]
    (hc : Nat.Coprime c ℓ) (k n : ℕ) :
    ∑ a : ZMod (ℓ ^ n), ((ℓ ^ n : ℕ) : ℚ) ^ k *
        ((Polynomial.bernoulli (k + 1)).eval ((a.val : ℚ) / (ℓ ^ n : ℕ)) -
          (c : ℚ) ^ (k + 1) * (Polynomial.bernoulli (k + 1)).eval
            ((((c : ZMod (ℓ ^ n))⁻¹ * a).val : ℚ) / (ℓ ^ n : ℕ))) =
      (1 - (c : ℚ) ^ (k + 1)) * _root_.bernoulli (k + 1) := by
  have hℓn_ne : ℓ ^ n ≠ 0 := pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero
  have hℓnQ : ((ℓ ^ n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓn_ne
  let _ : NeZero (ℓ ^ n) := ⟨hℓn_ne⟩
  have hsum_single : ∑ a : ZMod (ℓ ^ n), ((ℓ ^ n : ℕ) : ℚ) ^ k *
        (Polynomial.bernoulli (k + 1)).eval ((a.val : ℚ) / (ℓ ^ n : ℕ)) =
      _root_.bernoulli (k + 1) := by
    rw [← Finset.mul_sum, sum_zmod_eq_sum_range (fun j ↦
      (Polynomial.bernoulli (k + 1)).eval ((j : ℚ) / (ℓ ^ n : ℕ)))]
    have hraabe := padicMeas_bernoulliRaabe_rat hℓn_ne (k + 1) 0
    simp only [zero_add, Polynomial.bernoulli_eval_zero, pow_succ] at hraabe
    exact mul_left_cancel₀ hℓnQ (by simpa [mul_assoc, mul_comm] using hraabe)
  have hunit : (c : ZMod (ℓ ^ n)) * (c : ZMod (ℓ ^ n))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime c (ℓ ^ n)).mpr (hc.pow_right n))
  have hperm : ∑ a : ZMod (ℓ ^ n), ((ℓ ^ n : ℕ) : ℚ) ^ k *
        (Polynomial.bernoulli (k + 1)).eval
          ((((c : ZMod (ℓ ^ n))⁻¹ * a).val : ℚ) / (ℓ ^ n : ℕ)) =
      _root_.bernoulli (k + 1) := by
    let e : ZMod (ℓ ^ n) ≃ ZMod (ℓ ^ n) :=
      ⟨fun a ↦ (c : ZMod (ℓ ^ n))⁻¹ * a, fun a ↦ (c : ZMod (ℓ ^ n)) * a,
        fun a ↦ by dsimp only; rw [← mul_assoc, hunit, one_mul], fun a ↦ by
          dsimp only; rw [← mul_assoc, mul_comm (c : ZMod (ℓ ^ n))⁻¹, hunit, one_mul]⟩
    rw [← hsum_single]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hsum_single]
  simp_rw [mul_left_comm _ ((c : ℚ) ^ (k + 1))]; rw [← Finset.mul_sum, hperm]; ring

private lemma bernoulli_eval_div_expand {N : ℕ} (hNQ : (N : ℚ) ≠ 0) (k : ℕ) (t : ℚ) :
    (N : ℚ) ^ k * (Polynomial.bernoulli (k + 1)).eval (t / (N : ℚ)) =
      ∑ j ∈ Finset.range (k + 2), (((k + 1).choose j : ℕ) : ℚ) * _root_.bernoulli j *
        t ^ (k + 1 - j) * (N : ℚ) ^ ((j : ℤ) - 1) := by
  rw [Polynomial.bernoulli_def]
  change (N : ℚ) ^ k * Polynomial.evalRingHom (t / (N : ℚ)) (∑ _ ∈ _, _) = _
  rw [map_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show k + 2 - 1 - j = k + 1 - j by omega, Polynomial.coe_evalRingHom,
    Polynomial.eval_monomial, show k + 1 - (k + 1 - j) = j by omega,
    Nat.choose_symm hjle, div_pow, ← show (N : ℚ) ^ k / (N : ℚ) ^ (k + 1 - j) =
      (N : ℚ) ^ ((j : ℤ) - 1) by
        rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hNQ]
        congr 1; omega]; ring

private lemma mazur_term_taylor_diff {ℓ c : ℕ} [Fact ℓ.Prime]
    (hc : Nat.Coprime c ℓ) (k n : ℕ) (a : ZMod (ℓ ^ n)) :
    ∃ R : ℚ,
      ((ℓ ^ n : ℕ) : ℚ) ^ k *
          ((Polynomial.bernoulli (k + 1)).eval ((a.val : ℚ) / (ℓ ^ n : ℕ)) -
            (c : ℚ) ^ (k + 1) * (Polynomial.bernoulli (k + 1)).eval
              ((((c : ZMod (ℓ ^ n))⁻¹ * a).val : ℚ) / (ℓ ^ n : ℕ))) -
        ((k + 1 : ℕ) : ℚ) * (a.val : ℚ) ^ k * padicMeasRegBernoulliRat ℓ c n a =
        ((ℓ ^ n : ℕ) : ℚ) * R ∧
      ‖(R : ℚ_[ℓ])‖ ≤
        ∑ j ∈ Finset.range (k + 2), ‖(_root_.bernoulli j : ℚ_[ℓ])‖ + 1 := by
  have hℓn_pos : 0 < ℓ ^ n := pow_pos (Fact.out : ℓ.Prime).pos n
  have hℓnQ : ((ℓ ^ n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hℓn_pos)
  set N : ℚ := ((ℓ ^ n : ℕ) : ℚ)
  set b : ZMod (ℓ ^ n) := (c : ZMod (ℓ ^ n))⁻¹ * a
  set q : ℕ := c * b.val / ℓ ^ n
  have hcb_eq : (c : ℚ) * (b.val : ℚ) = (a.val : ℚ) + (q : ℚ) * N := by
    have hnat : c * b.val = a.val + q * ℓ ^ n := by
      have hd := Nat.div_add_mod (c * b.val) (ℓ ^ n)
      rw [zmod_mul_inv_val_mod hℓn_pos (hc.pow_right n) a, mul_comm (ℓ ^ n), add_comm] at hd
      exact hd.symm
    simp only [N]; exact_mod_cast hnat
  have h01 : Finset.range (k + 2) =
      insert 0 (insert 1 ((Finset.range (k + 2)).filter (fun j ↦ 2 ≤ j))) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
  have h0 : Finset.range (k + 1) =
      insert 0 ((Finset.range (k + 1)).filter (fun i ↦ 1 ≤ i)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
  set S₁ : ℚ := -∑ i ∈ (Finset.range (k + 2)).filter (fun i ↦ 2 ≤ i),
    (((k + 1).choose i : ℕ) : ℚ) * (a.val : ℚ) ^ (k + 1 - i) * (q : ℚ) ^ i * N ^ (i - 2)
  set T₂ : ℚ := ∑ i ∈ (Finset.range (k + 1)).filter (fun i ↦ 1 ≤ i),
    ((k.choose i : ℕ) : ℚ) * (a.val : ℚ) ^ (k - i) * (q : ℚ) ^ i * N ^ (i - 1)
  set S₂ : ℚ := -((k + 1 : ℕ) : ℚ) * _root_.bernoulli 1 * (c : ℚ) * T₂
  set S₃ : ℚ := ∑ j ∈ (Finset.range (k + 2)).filter (fun j ↦ 2 ≤ j),
    (((k + 1).choose j : ℕ) : ℚ) * _root_.bernoulli j *
      ((a.val : ℚ) ^ (k + 1 - j) -
        (c : ℚ) ^ j * ((c : ℚ) * (b.val : ℚ)) ^ (k + 1 - j)) * N ^ (j - 2)
  refine ⟨S₁ + S₂ + S₃, ?_, ?_⟩
  · have htermB :
        N ^ k * ((c : ℚ) ^ (k + 1) * (Polynomial.bernoulli (k + 1)).eval ((b.val : ℚ) / N)) =
          ∑ j ∈ Finset.range (k + 2),
            (((k + 1).choose j : ℕ) : ℚ) * _root_.bernoulli j * (c : ℚ) ^ j *
              ((c : ℚ) * (b.val : ℚ)) ^ (k + 1 - j) * N ^ ((j : ℤ) - 1) := by
      rw [mul_left_comm, bernoulli_eval_div_expand hℓnQ k (b.val : ℚ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_pow, show (c : ℚ) ^ (k + 1) = (c : ℚ) ^ j * (c : ℚ) ^ (k + 1 - j) by
        rw [← pow_add, Nat.add_sub_of_le hjle]]; ring
    have hpow_succ : ((a.val : ℚ) + (q : ℚ) * N) ^ (k + 1) =
        (a.val : ℚ) ^ (k + 1) + ((k + 1 : ℕ) : ℚ) * (a.val : ℚ) ^ k * ((q : ℚ) * N) -
          N ^ 2 * S₁ := by
      conv_lhs =>
        rw [add_comm (a.val : ℚ), add_pow, h01,
          Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul, mul_one,
        Nat.choose_one_right, pow_one, Nat.add_sub_cancel, S₁, mul_neg, sub_neg_eq_add]
      have hbody : ∑ x ∈ (Finset.range (k + 2)).filter (fun j ↦ 2 ≤ j),
            ((q : ℚ) * N) ^ x * (a.val : ℚ) ^ (k + 1 - x) * (((k + 1).choose x : ℕ) : ℚ) =
          N ^ 2 * ∑ i ∈ (Finset.range (k + 2)).filter (fun i ↦ 2 ≤ i),
            (((k + 1).choose i : ℕ) : ℚ) * (a.val : ℚ) ^ (k + 1 - i) *
              (q : ℚ) ^ i * N ^ (i - 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [mul_pow, show N ^ i = N ^ 2 * N ^ (i - 2) by
          rw [← pow_add, Nat.add_sub_of_le (Finset.mem_filter.mp hi).2]]; ring
      rw [hbody]; ring
    have hpow_k : ((a.val : ℚ) + (q : ℚ) * N) ^ k = (a.val : ℚ) ^ k + N * T₂ := by
      conv_lhs => rw [add_comm (a.val : ℚ), add_pow, h0, Finset.sum_insert (by simp)]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul, mul_one]
      have hbody : ∑ x ∈ (Finset.range (k + 1)).filter (fun i ↦ 1 ≤ i),
            ((q : ℚ) * N) ^ x * (a.val : ℚ) ^ (k - x) * ((k.choose x : ℕ) : ℚ) =
          N * T₂ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_filter.mp hi).2
        rw [mul_pow, show N ^ i = N * N ^ (i - 1) by
          conv_lhs => rw [← Nat.add_sub_of_le hi1, pow_add, pow_one]]; ring
      rw [hbody]
    have htail : ∑ x ∈ (Finset.range (k + 2)).filter (fun j ↦ 2 ≤ j),
          ((((k + 1).choose x : ℕ) : ℚ) * _root_.bernoulli x *
              (a.val : ℚ) ^ (k + 1 - x) * N ^ ((x : ℤ) - 1) -
            (((k + 1).choose x : ℕ) : ℚ) * _root_.bernoulli x * (c : ℚ) ^ x *
              ((c : ℚ) * (b.val : ℚ)) ^ (k + 1 - x) * N ^ ((x : ℤ) - 1)) = N * S₃ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
      have hzp : N ^ ((j : ℤ) - 1) = N * N ^ (j - 2) := by
        rw [show ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) by omega, zpow_natCast]
        conv_lhs => rw [show j - 1 = 1 + (j - 2) by omega, pow_add, pow_one]
      rw [hzp]; ring
    have hNinv : N * N⁻¹ = 1 := mul_inv_cancel₀ hℓnQ
    rw [mul_sub, bernoulli_eval_div_expand hℓnQ k (a.val : ℚ), htermB,
      ← Finset.sum_sub_distrib, h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.cast_one, _root_.bernoulli_zero, one_mul, Nat.sub_zero,
      CharP.cast_eq_zero, zero_sub, zpow_neg_one, pow_zero, Nat.choose_one_right, pow_one,
      Nat.add_sub_cancel, sub_self, zpow_zero, mul_one]
    rw [htail, hcb_eq, hpow_succ, hpow_k, padicMeas_regBernoulliRat_eq_floor hc n a,
      _root_.bernoulli_one]
    have hS2 : S₂ = ((k + 1 : ℕ) : ℚ) * (1 / 2) * (c : ℚ) * T₂ := by
      simp only [S₂, _root_.bernoulli_one]; ring
    rw [hS2]
    linear_combination (N * S₁ - ((k + 1 : ℕ) : ℚ) * (a.val : ℚ) ^ k * (q : ℚ)) * hNinv
  · set M : ℝ := ∑ j ∈ Finset.range (k + 2), ‖(_root_.bernoulli j : ℚ_[ℓ])‖ + 1
    have hM_nonneg : 0 ≤ M := by positivity
    have h1_le_M : (1 : ℝ) ≤ M := by
      linarith [Finset.sum_nonneg (s := Finset.range (k + 2))
        (fun j _ ↦ norm_nonneg (_root_.bernoulli j : ℚ_[ℓ]))]
    have hBj_le_M : ∀ j ∈ Finset.range (k + 2),
        ‖(_root_.bernoulli j : ℚ_[ℓ])‖ ≤ M := fun j hj ↦ by
      have hs := Finset.single_le_sum (f := fun i ↦ ‖(_root_.bernoulli i : ℚ_[ℓ])‖)
        (fun _ _ ↦ norm_nonneg _) hj
      linarith
    have hnorm_S1 : ‖(S₁ : ℚ_[ℓ])‖ ≤ M := by
      have hS1 : (S₁ : ℚ_[ℓ]) =
          ((-∑ i ∈ (Finset.range (k + 2)).filter (fun i ↦ 2 ≤ i),
            ((k + 1).choose i : ℤ) * (a.val : ℤ) ^ (k + 1 - i) *
              (q : ℤ) ^ i * ((ℓ ^ n : ℕ) : ℤ) ^ (i - 2) : ℤ) : ℚ_[ℓ]) := by
        simp only [S₁, N]; push_cast; rfl
      rw [hS1]; exact (Padic.norm_int_le_one _).trans h1_le_M
    have hnorm_S2 : ‖(S₂ : ℚ_[ℓ])‖ ≤ M := by
      have hS2 : (S₂ : ℚ_[ℓ]) = (_root_.bernoulli 1 : ℚ_[ℓ]) *
          (((-((k + 1 : ℕ) : ℤ) * (c : ℤ) *
            ∑ i ∈ (Finset.range (k + 1)).filter (fun i ↦ 1 ≤ i), (k.choose i : ℤ) *
              (a.val : ℤ) ^ (k - i) * (q : ℤ) ^ i *
              ((ℓ ^ n : ℕ) : ℤ) ^ (i - 1)) : ℤ) : ℚ_[ℓ]) := by
        simp only [S₂, T₂, N]; push_cast; ring
      rw [hS2, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)).trans
        (hBj_le_M 1 (Finset.mem_range.mpr (by omega)))
    have hnorm_S3 : ‖(S₃ : ℚ_[ℓ])‖ ≤ M := by
      simp only [S₃, Rat.cast_sum]
      refine ultra_norm_sum_le _ _ hM_nonneg fun j hj ↦ ?_
      have hj' : (((((k + 1).choose j : ℕ) : ℚ) * _root_.bernoulli j *
            ((a.val : ℚ) ^ (k + 1 - j) -
              (c : ℚ) ^ j * ((c : ℚ) * (b.val : ℚ)) ^ (k + 1 - j)) * N ^ (j - 2) : ℚ) :
            ℚ_[ℓ]) =
          (_root_.bernoulli j : ℚ_[ℓ]) *
            ((((k + 1).choose j : ℤ) * ((a.val : ℤ) ^ (k + 1 - j) -
              (c : ℤ) ^ j * ((c : ℤ) * (b.val : ℤ)) ^ (k + 1 - j)) *
              ((ℓ ^ n : ℕ) : ℤ) ^ (j - 2) : ℤ) : ℚ_[ℓ]) := by
        simp only [N]; push_cast; ring
      rw [hj', norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)).trans
        (hBj_le_M j (Finset.mem_filter.mp hj).1)
    push_cast
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hnorm_S1 hnorm_S2)) hnorm_S3)

/-- **Exact Moments of the Regularized Mazur–Bernoulli Measure $E_{1, c}$ on $\mathbb{Z}_\ell$**:
$\int_{\mathbb{Z}_\ell} x^k\, dE_{1, c}(x) = (1 - c^{k + 1}) \frac{B_{k + 1}}{k + 1}$ in
$\mathbb{Q}_\ell$. -/
theorem padicMeas_mazurMeasure_moment {ℓ c : ℕ} [Fact ℓ.Prime]
    (hc : Nat.Coprime c ℓ) (k : ℕ) :
    ((padicMeasMazurMeasure ℓ c hc (ContinuousMap.id ℤ_[ℓ] ^ k) : ℤ_[ℓ]) : ℚ_[ℓ]) =
      (((1 - (c : ℚ) ^ (k + 1)) * _root_.bernoulli (k + 1) /
        (k + 1 : ℚ) : ℚ) : ℚ_[ℓ]) := by
  have hk1 : ((k + 1 : ℕ) : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  let μ := padicMeasMazurMeasure ℓ c hc
  suffices hmul : ((k + 1 : ℕ) : ℚ_[ℓ]) *
        ((μ (ContinuousMap.id ℤ_[ℓ] ^ k) : ℤ_[ℓ]) : ℚ_[ℓ]) =
      (((1 - (c : ℚ) ^ (k + 1)) * _root_.bernoulli (k + 1) : ℚ) : ℚ_[ℓ]) by
    rw [Rat.cast_div,
      show ((k + 1 : ℚ) : ℚ_[ℓ]) = ((k + 1 : ℕ) : ℚ_[ℓ]) by push_cast; rfl,
      eq_div_iff hk1, mul_comm]
    exact hmul
  have hlim1 :
      Tendsto (fun n : ℕ ↦ ((k + 1 : ℕ) : ℚ_[ℓ]) *
          ∑ a : ZMod (ℓ ^ n),
            ((a.val : ℚ_[ℓ]) ^ k * (padicMeasRegBernoulliRat ℓ c n a : ℚ_[ℓ])))
        atTop (nhds (((k + 1 : ℕ) : ℚ_[ℓ]) *
          ((μ (ContinuousMap.id ℤ_[ℓ] ^ k) : ℤ_[ℓ]) : ℚ_[ℓ]))) := by
    have hcont : Continuous (fun x : ℤ_[ℓ] ↦ (x : ℚ_[ℓ])) := continuous_subtype_val
    have hriem := (hcont.tendsto _).comp (padicMeas_riemannSum_tendsto μ
      (ContinuousMap.id ℤ_[ℓ] ^ k))
    refine (hriem.const_mul ((k + 1 : ℕ) : ℚ_[ℓ])).congr fun n ↦ ?_
    congr 1; change ((∑ a : ZMod (ℓ ^ n), (ContinuousMap.id ℤ_[ℓ] ^ k) (a.val : ℤ_[ℓ]) *
      padicMeasBallMass μ n a : ℤ_[ℓ]) : ℚ_[ℓ]) = _
    rw [PadicInt.coe_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [μ]
    rw [PadicInt.coe_mul, padicMeasMazurMeasure, padicMeas_ballMass_ofNormCompat]
    change (((a.val : ℤ_[ℓ]) ^ k : ℤ_[ℓ]) : ℚ_[ℓ]) * _ = _
    rw [PadicInt.coe_pow, PadicInt.coe_natCast]; rfl
  have hlim2 :
      Tendsto (fun n : ℕ ↦ ((k + 1 : ℕ) : ℚ_[ℓ]) *
          ∑ a : ZMod (ℓ ^ n),
            ((a.val : ℚ_[ℓ]) ^ k * (padicMeasRegBernoulliRat ℓ c n a : ℚ_[ℓ])))
        atTop
        (nhds (((1 - (c : ℚ) ^ (k + 1)) * _root_.bernoulli (k + 1) : ℚ) : ℚ_[ℓ])) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    set M : ℝ := ∑ j ∈ Finset.range (k + 2), ‖(_root_.bernoulli j : ℚ_[ℓ])‖ + 1
    have hMpos : 0 < M := by positivity
    have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
    obtain ⟨N, hN⟩ :=
      exists_pow_lt_of_lt_one (div_pos hε hMpos) (inv_lt_one_of_one_lt₀ hℓ_gt1)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev, ← mazur_level_bernoulli_sum hc k n]
    choose R hReq hRnorm using fun a : ZMod (ℓ ^ n) ↦ mazur_term_taylor_diff hc k n a
    have hdiff :
        (((∑ a : ZMod (ℓ ^ n), ((ℓ ^ n : ℕ) : ℚ) ^ k *
              ((Polynomial.bernoulli (k + 1)).eval ((a.val : ℚ) / (ℓ ^ n : ℕ)) -
                (c : ℚ) ^ (k + 1) * (Polynomial.bernoulli (k + 1)).eval
                  ((((c : ZMod (ℓ ^ n))⁻¹ * a).val : ℚ) /
                    (ℓ ^ n : ℕ))) : ℚ) : ℚ_[ℓ]) -
          ((k + 1 : ℕ) : ℚ_[ℓ]) * ∑ a : ZMod (ℓ ^ n),
            ((a.val : ℚ_[ℓ]) ^ k * (padicMeasRegBernoulliRat ℓ c n a : ℚ_[ℓ]))) =
          ((ℓ ^ n : ℕ) : ℚ_[ℓ]) * ∑ a : ZMod (ℓ ^ n), (R a : ℚ_[ℓ]) := by
      rw [Rat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have ha := congrArg (Rat.cast (K := ℚ_[ℓ])) (hReq a); push_cast at ha ⊢
      rw [← ha]; ring
    rw [hdiff, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p]
    have hnorm_sum : ‖∑ a : ZMod (ℓ ^ n), (R a : ℚ_[ℓ])‖ ≤ M :=
      ultra_norm_sum_le _ _ (le_of_lt hMpos) fun a _ ↦ hRnorm a
    have hpow_le : ((ℓ : ℝ)⁻¹) ^ n ≤ ((ℓ : ℝ)⁻¹) ^ N :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (le_of_lt hℓ_gt1)) hn
    calc ((ℓ : ℝ)⁻¹) ^ n * ‖∑ a : ZMod (ℓ ^ n), (R a : ℚ_[ℓ])‖
        ≤ ((ℓ : ℝ)⁻¹) ^ N * M :=
          mul_le_mul hpow_le hnorm_sum (norm_nonneg _) (by positivity)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right hN hMpos
      _ = ε := div_mul_cancel₀ ε (ne_of_gt hMpos)
  exact tendsto_nhds_unique hlim1 hlim2

/-- **$\psi$-Eigenvector Law for $E_{1, c}$**: $\psi(E_{1, c}) = E_{1, c}$. -/
@[simp]
theorem padicMeas_psiMeasure_mazurMeasure {ℓ c : ℕ} [Fact ℓ.Prime]
    (hc : Nat.Coprime c ℓ) :
    AbstractMeasure.psiMeasure (padicMeasMazurMeasure ℓ c hc) =
      padicMeasMazurMeasure ℓ c hc := by
  have hℓ_pos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have hℓQ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  apply padicMeas_ext_of_ballMass; intro n b
  have hblt : ℓ * b.val < ℓ ^ (n + 1) := by
    rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt b) hℓ_pos
  have hfib : AbstractMeasure.pMultiplesIndicator ℓ ℤ_[ℓ] *
        ((toZModPowCont ℓ n).fiberIndicator b).comp (PadicInt.divideByP ℓ) =
      (toZModPowCont ℓ (n + 1)).fiberIndicator ((ℓ * b.val : ℕ) : ZMod (ℓ ^ (n + 1))) := by
    refine ContinuousMap.ext fun x ↦ ?_
    rw [ContinuousMap.mul_apply, ContinuousMap.comp_apply, fiberIndicator_apply,
      fiberIndicator_apply]
    by_cases hdx : (ℓ : ℤ_[ℓ]) ∣ x
    · rw [AbstractMeasure.pMultiplesIndicator_eq_one hdx, one_mul]
      obtain ⟨y, rfl⟩ := hdx
      rw [show PadicInt.divideByP ℓ ((ℓ : ℤ_[ℓ]) * y) = y by simp]
      have heq : (toZModPowCont ℓ n y = b) ↔
          (toZModPowCont ℓ (n + 1) ((ℓ : ℤ_[ℓ]) * y) =
            ((ℓ * b.val : ℕ) : ZMod (ℓ ^ (n + 1)))) := by
        have htoz : ∀ m (z : ℤ_[ℓ]) (d : ZMod (ℓ ^ m)),
            PadicInt.toZModPow m z = d ↔
              (ℓ : ℤ_[ℓ]) ^ m ∣ z - (d.val : ℤ_[ℓ]) := fun m z d ↦ by
          rw [← PadicInt.toZModPow_eq_iff_dvd_sub, map_natCast, ZMod.natCast_zmod_val, eq_comm]
        have hsub : (ℓ : ℤ_[ℓ]) * y -
            (((ℓ * b.val : ℕ) : ZMod (ℓ ^ (n + 1))).val : ℤ_[ℓ]) =
            (ℓ : ℤ_[ℓ]) * (y - (b.val : ℤ_[ℓ])) := by
          rw [ZMod.val_natCast_of_lt hblt]; push_cast; ring
        simp only [toZModPowCont, ContinuousMap.coe_mk, htoz, hsub, pow_succ']
        exact (mul_dvd_mul_iff_left
          (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)).symm
      by_cases hy : toZModPowCont ℓ n y = b
      · rw [ite_eq_left hy, ite_eq_left (heq.mp hy)]
      · rw [ite_eq_right hy, ite_eq_right (mt heq.mpr hy)]
    · rw [AbstractMeasure.pMultiplesIndicator_eq_zero hdx, zero_mul]
      have hne : toZModPowCont ℓ (n + 1) x ≠
          ((ℓ * b.val : ℕ) : ZMod (ℓ ^ (n + 1))) := fun hx ↦ by
        have h0 : PadicInt.toZMod x = 0 := by
          rw [← PadicInt.cast_toZModPow_eq_toZMod (Nat.succ_ne_zero n) x,
            show PadicInt.toZModPow (n + 1) x = _ from hx,
            ZMod.cast_natCast (R := ZMod ℓ) (dvd_pow_self ℓ (Nat.succ_ne_zero n)),
            Nat.cast_mul, ZMod.natCast_self, zero_mul]
        exact hdx (by rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
          ← PadicInt.ker_toZMod, RingHom.mem_ker]; exact h0)
      rw [ite_eq_right hne]
  change AbstractMeasure.psiMeasure (padicMeasMazurMeasure ℓ c hc)
      ((toZModPowCont ℓ n).fiberIndicator b) = _
  rw [AbstractMeasure.psiMeasure_apply, hfib]
  change padicMeasBallMass (padicMeasMazurMeasure ℓ c hc) (n + 1)
      ((ℓ * b.val : ℕ) : ZMod (ℓ ^ (n + 1))) =
    padicMeasBallMass (padicMeasMazurMeasure ℓ c hc) n b
  rw [padicMeasMazurMeasure, padicMeas_ballMass_ofNormCompat, padicMeas_ballMass_ofNormCompat]
  apply Subtype.ext
  change (padicMeasRegBernoulliRat ℓ c (n + 1)
      ((ℓ * b.val : ℕ) : ZMod (ℓ ^ (n + 1))) : ℚ_[ℓ]) =
    (padicMeasRegBernoulliRat ℓ c n b : ℚ_[ℓ])
  congr 1; simp only [padicMeasRegBernoulliRat]; rw [ZMod.val_natCast_of_lt hblt]
  have h1 : ((ℓ * b.val : ℕ) : ℚ) / (ℓ ^ (n + 1) : ℕ) =
      (b.val : ℚ) / (ℓ ^ n : ℕ) := by push_cast; rw [pow_succ']; field_simp [hℓQ]
  set d : ZMod (ℓ ^ n) := (c : ZMod (ℓ ^ n))⁻¹ * b
  have hmul_eq : (c : ZMod (ℓ ^ (n + 1))) * ((ℓ * d.val : ℕ) : ZMod (ℓ ^ (n + 1))) =
      ((ℓ * b.val : ℕ) : ZMod (ℓ ^ (n + 1))) := by
    have hd := Nat.div_add_mod (c * d.val) (ℓ ^ n)
    rw [zmod_mul_inv_val_mod (pow_pos hℓ_pos n) (hc.pow_right n) b] at hd
    have hnat : c * (ℓ * d.val) = ℓ * b.val + (c * d.val / ℓ ^ n) * ℓ ^ (n + 1) := by
      have hmul_ℓ := congrArg (ℓ * ·) hd.symm; rw [pow_succ']; linarith
    rw [← Nat.cast_mul, hnat, Nat.cast_add, Nat.cast_mul (c * d.val / ℓ ^ n),
      ZMod.natCast_self, mul_zero, add_zero]
  have hsol : (c : ZMod (ℓ ^ (n + 1)))⁻¹ * ((ℓ * b.val : ℕ) : ZMod (ℓ ^ (n + 1))) =
      ((ℓ * d.val : ℕ) : ZMod (ℓ ^ (n + 1))) := by
    rw [← hmul_eq, ← mul_assoc, mul_comm (c : ZMod (ℓ ^ (n + 1)))⁻¹,
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime c (ℓ ^ (n + 1))).mpr (hc.pow_right _)),
      one_mul]
  have hdlt : ℓ * d.val < ℓ ^ (n + 1) := by
    rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt d) hℓ_pos
  have h2 : (((c : ZMod (ℓ ^ (n + 1)))⁻¹ *
      ((ℓ * b.val : ℕ) : ZMod (ℓ ^ (n + 1)))).val : ℚ) / (ℓ ^ (n + 1) : ℕ) =
      (d.val : ℚ) / (ℓ ^ n : ℕ) := by
    rw [hsol, ZMod.val_natCast_of_lt hdlt]; push_cast; rw [pow_succ']; field_simp [hℓQ]
  rw [h1, h2]

/-- **Exact Unit-Restricted Moments of $E_{1, c}^*$ on $\mathbb{Z}_\ell^\times$**:
$\int_{\mathbb{Z}_\ell^\times} x^k\, dE_{1, c}(x) =
(1 - c^{k + 1})(1 - \ell^k) \frac{B_{k + 1}}{k + 1}$ in $\mathbb{Q}_\ell$. -/
theorem padicMeas_mazurUnitMeasure_moment {ℓ c : ℕ} [Fact ℓ.Prime]
    (hc : Nat.Coprime c ℓ) (k : ℕ) :
    (((padicMeasMazurUnitMeasure ℓ c hc)
        ((⟨Units.val, Units.continuous_val⟩ : C(ℤ_[ℓ]ˣ, ℤ_[ℓ])) ^ k) : ℤ_[ℓ]) :
          ℚ_[ℓ]) =
      (((1 - (c : ℚ) ^ (k + 1)) * (1 - (ℓ : ℚ) ^ k) *
        _root_.bernoulli (k + 1) / (k + 1 : ℚ) : ℚ) : ℚ_[ℓ]) := by
  let μ := padicMeasMazurMeasure ℓ c hc
  have hpush : (padicMeasMazurUnitMeasure ℓ c hc)
        ((⟨Units.val, Units.continuous_val⟩ : C(ℤ_[ℓ]ˣ, ℤ_[ℓ])) ^ k) =
      (AbstractMeasure.unitRestriction μ) (ContinuousMap.id ℤ_[ℓ] ^ k) := by
    rw [padicMeasMazurUnitMeasure, ← AbstractMeasure.map_unitsVal_restrictUnits,
      AbstractMeasure.map_apply]; congr 1
  have hunit : (AbstractMeasure.unitRestriction μ) (ContinuousMap.id ℤ_[ℓ] ^ k) =
      (1 - (ℓ : ℤ_[ℓ]) ^ k) * μ (ContinuousMap.id ℤ_[ℓ] ^ k) := by
    have hsub := congrArg (fun T ↦ T μ (ContinuousMap.id ℤ_[ℓ] ^ k))
      (AbstractMeasure.unitRestriction_eq_id_sub_phiMeasure_comp_psiMeasure
        (p := ℓ) (R := ℤ_[ℓ]))
    change (AbstractMeasure.unitRestriction μ) (ContinuousMap.id ℤ_[ℓ] ^ k) =
      μ (ContinuousMap.id ℤ_[ℓ] ^ k) -
        AbstractMeasure.phiMeasure (AbstractMeasure.psiMeasure μ)
          (ContinuousMap.id ℤ_[ℓ] ^ k) at hsub
    rw [hsub, padicMeas_psiMeasure_mazurMeasure hc, AbstractMeasure.phiMeasure_apply]
    have hpow : (ContinuousMap.id ℤ_[ℓ] ^ k).comp (ContinuousMap.mulLeft (ℓ : ℤ_[ℓ])) =
        ((ℓ : ℤ_[ℓ]) ^ k) • (ContinuousMap.id ℤ_[ℓ] ^ k) :=
      ContinuousMap.ext fun x ↦ by simp [mul_pow]
    rw [hpow, map_smul, smul_eq_mul]; ring
  rw [hpush, hunit, PadicInt.coe_mul, padicMeas_mazurMeasure_moment hc k]
  push_cast; ring

/-- The denominator polynomial $Q_c(T) = \sum_{j = 1}^c \binom{c}{j} T^{j - 1} \in
\mathbb{Z}_\ell\llbracket T \rrbracket$. -/
def padicMeasRegDenomSeries (ℓ c : ℕ) [Fact ℓ.Prime] : ℤ_[ℓ]⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((c.choose (n + 1) : ℕ) : ℤ_[ℓ])

/-- The numerator polynomial $R_c(T) = \sum_{j = 2}^c \binom{c}{j} T^{j - 2} \in
\mathbb{Z}_\ell\llbracket T \rrbracket$. -/
def padicMeasRegNumerSeries (ℓ c : ℕ) [Fact ℓ.Prime] : ℤ_[ℓ]⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((c.choose (n + 2) : ℕ) : ℤ_[ℓ])

/-- **Closed Rational Mahler–Amice Identity for $E_{1, c}$**:
$Q_c(T) \cdot F_{E_{1, c}}(T) = R_c(T)$, and $Q_c(T)$ is a unit in
$\mathbb{Z}_\ell\llbracket T \rrbracket$. -/
theorem padicMeas_amiceSeries_mazurMeasure_mul {ℓ c : ℕ} [Fact ℓ.Prime]
    (hc : Nat.Coprime c ℓ) :
    padicMeasRegDenomSeries ℓ c * padicMeasAmiceSeries (padicMeasMazurMeasure ℓ c hc) =
        padicMeasRegNumerSeries ℓ c ∧
      IsUnit (padicMeasRegDenomSeries ℓ c) := by
  have hunit : IsUnit (padicMeasRegDenomSeries ℓ c) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hcc : PowerSeries.constantCoeff (padicMeasRegDenomSeries ℓ c) = (c : ℤ_[ℓ]) := by
      rw [padicMeasRegDenomSeries, PowerSeries.constantCoeff_mk]; simp
    rw [hcc, PadicInt.isUnit_iff, PadicInt.norm_def, PadicInt.coe_natCast,
      Padic.norm_natCast_eq_one_iff]
    exact hc.symm
  refine ⟨?_, hunit⟩
  let ι := PowerSeries.map (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  have hinj_map : Function.Injective ι := fun f g hfg ↦ by
    ext n; have hn := congrArg (PowerSeries.coeff n) hfg
    simp only [ι, PowerSeries.coeff_map, PadicInt.algebraMap_apply] at hn; exact hn
  apply hinj_map; rw [map_mul]
  let φ : ℚ_[ℓ]⟦X⟧ := PowerSeries.exp ℚ_[ℓ] - 1
  have hφ0 : PowerSeries.constantCoeff φ = 0 := by simp [φ]
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (PowerSeries.coeff 1) h0; simp [φ, PowerSeries.coeff_exp] at h1
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero hφ0
  apply PowerSeries.substAlgHom_injective hsub hφ_ne
  simp only [PowerSeries.coe_substAlgHom, map_mul]
  have hQ_eq : (PowerSeries.X : ℚ_[ℓ]⟦X⟧) * ι (padicMeasRegDenomSeries ℓ c) =
      (1 + PowerSeries.X) ^ c - 1 := by
    ext n; rcases n with _ | n
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map, map_sub, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero n), sub_zero, add_comm 1, add_pow, map_sum]
      simp only [padicMeasRegDenomSeries, PowerSeries.coeff_mk, one_pow, mul_one,
        PowerSeries.coeff_mul_natCast, PowerSeries.coeff_X_pow, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq (Finset.range (c + 1)) (n + 1)]
      by_cases hle : n + 1 ≤ c
      · rw [ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))]; simp
      · rw [ite_eq_right (by simp only [Finset.mem_range]; omega),
          Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hR_eq : (PowerSeries.X : ℚ_[ℓ]⟦X⟧) * ι (padicMeasRegNumerSeries ℓ c) =
      ι (padicMeasRegDenomSeries ℓ c) - PowerSeries.C (c : ℚ_[ℓ]) := by
    ext n; rcases n with _ | n
    · rw [PowerSeries.coeff_zero_X_mul, map_sub, PowerSeries.coeff_map, PowerSeries.coeff_C,
        ite_eq_left rfl]; simp [padicMeasRegDenomSeries]
    · rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_map, PowerSeries.coeff_map,
        PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero n), sub_zero]
      simp [padicMeasRegNumerSeries, padicMeasRegDenomSeries]
  set Qφ := (ι (padicMeasRegDenomSeries ℓ c)).subst φ
  set Fφ := (ι (padicMeasAmiceSeries (padicMeasMazurMeasure ℓ c hc))).subst φ
  have hQ_subst :
      φ * Qφ = PowerSeries.rescale (c : ℚ_[ℓ]) (PowerSeries.exp ℚ_[ℓ]) - 1 := by
    have h1 := congrArg (PowerSeries.substAlgHom (R := ℚ_[ℓ]) hsub) hQ_eq
    simp only [PowerSeries.coe_substAlgHom, map_mul, map_sub, map_pow, map_add, map_one] at h1
    rw [PowerSeries.subst_X hsub] at h1
    have hexp_c : ∀ d : ℕ, (1 + φ) ^ d =
        PowerSeries.rescale (d : ℚ_[ℓ]) (PowerSeries.exp ℚ_[ℓ]) := fun d ↦ by
      rw [show 1 + φ = PowerSeries.exp ℚ_[ℓ] by simp [φ]]
      induction d with
      | zero => ext m; rcases m with _ | m <;> simp
      | succ d ih =>
        rw [pow_succ, ih, Nat.cast_succ, ← PowerSeries.exp_mul_exp_eq_exp_add]
        simp [PowerSeries.rescale_one]
    simpa [hexp_c c, Qφ] using h1
  have hR_subst : φ * (ι (padicMeasRegNumerSeries ℓ c)).subst φ =
      Qφ - PowerSeries.C (c : ℚ_[ℓ]) := by
    have h1 := congrArg (PowerSeries.substAlgHom (R := ℚ_[ℓ]) hsub) hR_eq
    simp only [PowerSeries.coe_substAlgHom, map_mul, map_sub] at h1
    rw [PowerSeries.subst_X hsub, PowerSeries.subst_C] at h1; exact h1
  have hF_subst : PowerSeries.X * Fφ =
      bernoulliPowerSeries ℚ_[ℓ] -
        PowerSeries.rescale (c : ℚ_[ℓ]) (bernoulliPowerSeries ℚ_[ℓ]) := by
    ext n; rcases n with _ | n
    · simp [bernoulliPowerSeries]
    · rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_rescale]
      have hmom := AbstractMeasure.ordinaryMoment_eq_factorial_coeff
        (padicMeasMazurMeasure ℓ c hc) n
      rw [padicMeas_mazurMeasure_moment hc n] at hmom
      have hnfac : (n.factorial : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hcoeff_F : PowerSeries.coeff n Fφ =
          (((1 - (c : ℚ) ^ (n + 1)) * _root_.bernoulli (n + 1) /
            ((n + 1).factorial : ℚ) : ℚ) : ℚ_[ℓ]) := by
        apply mul_left_cancel₀ hnfac
        change (n.factorial : ℚ_[ℓ]) *
            PowerSeries.coeff n ((PowerSeries.map (algebraMap ℤ_[ℓ] ℚ_[ℓ])
              (AbstractMeasure.amiceTransform (padicMeasMazurMeasure ℓ c hc))).subst
              (PowerSeries.exp ℚ_[ℓ] - 1)) = _
        rw [← hmom]; push_cast; rw [Nat.factorial_succ]; push_cast
        have hn1 : ((n : ℚ_[ℓ]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        field_simp [hnfac, hn1]
      rw [hcoeff_F]; simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, eq_ratCast]
      push_cast; ring
  apply mul_left_cancel₀ (mul_ne_zero PowerSeries.X_ne_zero hφ_ne)
  have hB1 : bernoulliPowerSeries ℚ_[ℓ] * φ = PowerSeries.X :=
    bernoulliPowerSeries_mul_exp_sub_one ℚ_[ℓ]
  have hBc : PowerSeries.rescale (c : ℚ_[ℓ]) (bernoulliPowerSeries ℚ_[ℓ]) *
        (PowerSeries.rescale (c : ℚ_[ℓ]) (PowerSeries.exp ℚ_[ℓ]) - 1) =
      PowerSeries.C (c : ℚ_[ℓ]) * PowerSeries.X := by
    simpa [φ, map_mul, map_sub, map_one, PowerSeries.rescale_X] using
      congrArg (PowerSeries.rescale (c : ℚ_[ℓ])) hB1
  calc (PowerSeries.X * φ) * (Qφ * Fφ) = (φ * Qφ) * (PowerSeries.X * Fφ) := by ring
    _ = (PowerSeries.rescale (c : ℚ_[ℓ]) (PowerSeries.exp ℚ_[ℓ]) - 1) *
          (bernoulliPowerSeries ℚ_[ℓ] -
            PowerSeries.rescale (c : ℚ_[ℓ]) (bernoulliPowerSeries ℚ_[ℓ])) := by
        rw [hQ_subst, hF_subst]
    _ = (PowerSeries.rescale (c : ℚ_[ℓ]) (PowerSeries.exp ℚ_[ℓ]) - 1) *
            bernoulliPowerSeries ℚ_[ℓ] -
          PowerSeries.rescale (c : ℚ_[ℓ]) (bernoulliPowerSeries ℚ_[ℓ]) *
            (PowerSeries.rescale (c : ℚ_[ℓ]) (PowerSeries.exp ℚ_[ℓ]) - 1) := by ring
    _ = Qφ * (bernoulliPowerSeries ℚ_[ℓ] * φ) -
          PowerSeries.C (c : ℚ_[ℓ]) * PowerSeries.X := by rw [hBc, ← hQ_subst]; ring
    _ = PowerSeries.X * (Qφ - PowerSeries.C (c : ℚ_[ℓ])) := by rw [hB1]; ring
    _ = (PowerSeries.X * φ) * (ι (padicMeasRegNumerSeries ℓ c)).subst φ := by
        rw [← hR_subst]; ring

end MahlerAmiceAndMoments

/-! ### 4. Zero-Hypothesis Ground Realizations ($\ell = 11$, $c = 2, 3$) and Sharpness Checks -/

section GroundAndSharpness

private lemma bernoulli_eval_small :
    _root_.bernoulli 1 = -1 / 2 ∧ _root_.bernoulli 2 = 1 / 6 ∧
      _root_.bernoulli 3 = 0 ∧ _root_.bernoulli 4 = -1 / 30 := by
  have h2 : _root_.bernoulli 2 = 1 / 6 := by rw [_root_.bernoulli_two]; norm_num
  have h3 : _root_.bernoulli 3 = 0 := _root_.bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h4 : _root_.bernoulli 4 = -1 / 30 := by
    have hs := _root_.sum_bernoulli 5
    simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, _root_.bernoulli_zero,
      _root_.bernoulli_one, h2, h3] at hs
    norm_num [Nat.choose] at hs; linarith
  exact ⟨_root_.bernoulli_one, h2, h3, h4⟩

private lemma coeff_mul_zero_one_two {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g ∧
      PowerSeries.coeff 1 (f * g) =
        PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
          PowerSeries.coeff 1 f * PowerSeries.coeff 0 g ∧
      PowerSeries.coeff 2 (f * g) =
        PowerSeries.coeff 0 f * PowerSeries.coeff 2 g +
          PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
          PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by
  refine ⟨by simp [PowerSeries.coeff_mul], ?_, ?_⟩
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g)]
    simp [Finset.sum_range_succ]
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g)]
    simp [Finset.sum_range_succ, add_assoc]

private lemma zmod_inv_eq_of_mul {N : ℕ} (c d : ℕ) (hc : Nat.Coprime c N)
    (hcd : (c : ZMod N) * (d : ZMod N) = 1) : (c : ZMod N)⁻¹ = (d : ZMod N) := by
  have hu := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime c N).mpr hc)
  calc (c : ZMod N)⁻¹ = (c : ZMod N)⁻¹ * ((c : ZMod N) * (d : ZMod N)) := by rw [hcd, mul_one]
    _ = ((c : ZMod N) * (c : ZMod N)⁻¹) * (d : ZMod N) := by ring
    _ = (d : ZMod N) := by rw [hu, one_mul]

private lemma amice_coeff012_of_mul {ℓ c : ℕ} [Fact ℓ.Prime] (hc : Nat.Coprime c ℓ)
    {a₀ a₁ a₂ : ℚ_[ℓ]}
    (h0 : (c : ℚ_[ℓ]) * a₀ = ((c.choose 2 : ℕ) : ℚ_[ℓ]))
    (h1 : (c : ℚ_[ℓ]) * a₁ + ((c.choose 2 : ℕ) : ℚ_[ℓ]) * a₀ =
      ((c.choose 3 : ℕ) : ℚ_[ℓ]))
    (h2 : (c : ℚ_[ℓ]) * a₂ + ((c.choose 2 : ℕ) : ℚ_[ℓ]) * a₁ +
        ((c.choose 3 : ℕ) : ℚ_[ℓ]) * a₀ = ((c.choose 4 : ℕ) : ℚ_[ℓ])) :
    let F := padicMeasAmiceSeries (padicMeasMazurMeasure ℓ c hc)
    ((PowerSeries.coeff 0 F : ℤ_[ℓ]) : ℚ_[ℓ]) = a₀ ∧
      ((PowerSeries.coeff 1 F : ℤ_[ℓ]) : ℚ_[ℓ]) = a₁ ∧
      ((PowerSeries.coeff 2 F : ℤ_[ℓ]) : ℚ_[ℓ]) = a₂ := by
  have hcne : (c : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hc; exact (Fact.out : ℓ.Prime).ne_one hc
  have hmul := (padicMeas_amiceSeries_mazurMeasure_mul (ℓ := ℓ) hc).1
  have hcm := coeff_mul_zero_one_two (padicMeasRegDenomSeries ℓ c)
    (padicMeasAmiceSeries (padicMeasMazurMeasure ℓ c hc))
  let F := padicMeasAmiceSeries (padicMeasMazurMeasure ℓ c hc)
  have hm0 : (c : ℚ_[ℓ]) * ((PowerSeries.coeff 0 F : ℤ_[ℓ]) : ℚ_[ℓ]) =
      ((c.choose 2 : ℕ) : ℚ_[ℓ]) := by
    have h := congrArg (fun s ↦ ((PowerSeries.coeff 0 s : ℤ_[ℓ]) : ℚ_[ℓ])) hmul
    rw [hcm.1] at h; simpa [F, padicMeasRegDenomSeries, padicMeasRegNumerSeries] using h
  have hc0 : ((PowerSeries.coeff 0 F : ℤ_[ℓ]) : ℚ_[ℓ]) = a₀ :=
    mul_left_cancel₀ hcne (hm0.trans h0.symm)
  have hcc0 : ((PowerSeries.constantCoeff F : ℤ_[ℓ]) : ℚ_[ℓ]) = a₀ := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hm1 : (c : ℚ_[ℓ]) * ((PowerSeries.coeff 1 F : ℤ_[ℓ]) : ℚ_[ℓ]) +
      ((c.choose 2 : ℕ) : ℚ_[ℓ]) * a₀ = ((c.choose 3 : ℕ) : ℚ_[ℓ]) := by
    have h := congrArg (fun s ↦ ((PowerSeries.coeff 1 s : ℤ_[ℓ]) : ℚ_[ℓ])) hmul
    rw [hcm.2.1] at h; simpa [F, padicMeasRegDenomSeries, padicMeasRegNumerSeries, hcc0] using h
  have hc1 : ((PowerSeries.coeff 1 F : ℤ_[ℓ]) : ℚ_[ℓ]) = a₁ :=
    mul_left_cancel₀ hcne (add_right_cancel (hm1.trans h1.symm))
  have hm2 : (c : ℚ_[ℓ]) * ((PowerSeries.coeff 2 F : ℤ_[ℓ]) : ℚ_[ℓ]) +
      ((c.choose 2 : ℕ) : ℚ_[ℓ]) * a₁ + ((c.choose 3 : ℕ) : ℚ_[ℓ]) * a₀ =
      ((c.choose 4 : ℕ) : ℚ_[ℓ]) := by
    have h := congrArg (fun s ↦ ((PowerSeries.coeff 2 s : ℤ_[ℓ]) : ℚ_[ℓ])) hmul
    rw [hcm.2.2] at h
    simpa [F, padicMeasRegDenomSeries, padicMeasRegNumerSeries, hcc0, hc1] using h
  exact ⟨hc0, hc1,
    mul_left_cancel₀ hcne (add_right_cancel (add_right_cancel (hm2.trans h2.symm)))⟩

/-- **Zero-Hypothesis Ground Realization ($\ell = 11$, $c = 2$)**: ball masses at level $1$,
Mahler–Amice coefficients $(1/2, -1/4, 1/8)$ of $(2 + T)^{-1}$, and moments on $\mathbb{Z}_{11}$
and $\mathbb{Z}_{11}^\times$ for $k = 0, 1, 2, 3$. -/
theorem padicMeas_ground_ell11_c2 :
    have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let μ := padicMeasMazurMeasure 11 2 (by decide)
    let F := padicMeasAmiceSeries μ
    padicMeasRegBernoulliRat 11 2 1 (0 : ZMod 11) = 1 / 2 ∧
      padicMeasRegBernoulliRat 11 2 1 (1 : ZMod 11) = -1 / 2 ∧
      ((PowerSeries.coeff 0 F : ℤ_[11]) : ℚ_[11]) = 1 / 2 ∧
      ((PowerSeries.coeff 1 F : ℤ_[11]) : ℚ_[11]) = -1 / 4 ∧
      ((PowerSeries.coeff 2 F : ℤ_[11]) : ℚ_[11]) = 1 / 8 ∧
      ((μ (ContinuousMap.id ℤ_[11] ^ 0) : ℤ_[11]) : ℚ_[11]) = 1 / 2 ∧
      ((μ (ContinuousMap.id ℤ_[11] ^ 1) : ℤ_[11]) : ℚ_[11]) = -1 / 4 ∧
      ((μ (ContinuousMap.id ℤ_[11] ^ 2) : ℤ_[11]) : ℚ_[11]) = 0 ∧
      ((μ (ContinuousMap.id ℤ_[11] ^ 3) : ℤ_[11]) : ℚ_[11]) = 1 / 8 ∧
      (((padicMeasMazurUnitMeasure 11 2 (by decide))
        ((⟨Units.val, Units.continuous_val⟩ : C(ℤ_[11]ˣ, ℤ_[11])) ^ 1) : ℤ_[11]) :
          ℚ_[11]) = 5 / 2 := by
  have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hc2 : Nat.Coprime 2 11 := by decide
  have hB := bernoulli_eval_small
  have hball0 : padicMeasRegBernoulliRat 11 2 1 (0 : ZMod 11) = 1 / 2 := by
    rw [padicMeas_regBernoulliRat_eq_floor hc2 1 (0 : ZMod 11)]; norm_num
  have hball1 : padicMeasRegBernoulliRat 11 2 1 (1 : ZMod 11) = -1 / 2 := by
    rw [padicMeas_regBernoulliRat_eq_floor hc2 1 (1 : ZMod 11),
      zmod_inv_eq_of_mul (N := 11 ^ 1) 2 6 (by decide) (by decide), mul_one,
      ZMod.val_natCast_of_lt (by decide)]; norm_num
  have hcoeffs := amice_coeff012_of_mul (ℓ := 11) hc2
    (a₀ := (1 / 2 : ℚ_[11])) (a₁ := (-1 / 4 : ℚ_[11])) (a₂ := (1 / 8 : ℚ_[11]))
    (by norm_num [Nat.choose]) (by norm_num [Nat.choose]) (by norm_num [Nat.choose])
  refine ⟨hball0, hball1, hcoeffs.1, hcoeffs.2.1, hcoeffs.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [padicMeas_mazurMeasure_moment hc2 0, hB.1]; norm_num
  · rw [padicMeas_mazurMeasure_moment hc2 1, hB.2.1]; norm_num
  · rw [padicMeas_mazurMeasure_moment hc2 2, hB.2.2.1]; norm_num
  · rw [padicMeas_mazurMeasure_moment hc2 3, hB.2.2.2]; norm_num
  · rw [padicMeas_mazurUnitMeasure_moment hc2 1, hB.2.1]; norm_num

/-- **Zero-Hypothesis Ground Realization ($\ell = 11$, $c = 3$)**: ball masses at level $1$,
Mahler–Amice coefficients $(1, -2/3, 1/3)$ of $(3 + T)/(3 + 3T + T^2)$, and moments on
$\mathbb{Z}_{11}$ and $\mathbb{Z}_{11}^\times$ for $k = 0, 1, 2, 3$. -/
theorem padicMeas_ground_ell11_c3 :
    have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let μ := padicMeasMazurMeasure 11 3 (by decide)
    let F := padicMeasAmiceSeries μ
    padicMeasRegBernoulliRat 11 3 1 (0 : ZMod 11) = 1 ∧
      padicMeasRegBernoulliRat 11 3 1 (1 : ZMod 11) = 0 ∧
      ((PowerSeries.coeff 0 F : ℤ_[11]) : ℚ_[11]) = 1 ∧
      ((PowerSeries.coeff 1 F : ℤ_[11]) : ℚ_[11]) = -2 / 3 ∧
      ((PowerSeries.coeff 2 F : ℤ_[11]) : ℚ_[11]) = 1 / 3 ∧
      ((μ (ContinuousMap.id ℤ_[11] ^ 0) : ℤ_[11]) : ℚ_[11]) = 1 ∧
      ((μ (ContinuousMap.id ℤ_[11] ^ 1) : ℤ_[11]) : ℚ_[11]) = -2 / 3 ∧
      ((μ (ContinuousMap.id ℤ_[11] ^ 2) : ℤ_[11]) : ℚ_[11]) = 0 ∧
      ((μ (ContinuousMap.id ℤ_[11] ^ 3) : ℤ_[11]) : ℚ_[11]) = 2 / 3 ∧
      (((padicMeasMazurUnitMeasure 11 3 (by decide))
        ((⟨Units.val, Units.continuous_val⟩ : C(ℤ_[11]ˣ, ℤ_[11])) ^ 1) : ℤ_[11]) :
          ℚ_[11]) = 20 / 3 := by
  have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hc3 : Nat.Coprime 3 11 := by decide
  have hB := bernoulli_eval_small
  have hball0 : padicMeasRegBernoulliRat 11 3 1 (0 : ZMod 11) = 1 := by
    rw [padicMeas_regBernoulliRat_eq_floor hc3 1 (0 : ZMod 11)]; norm_num
  have hball1 : padicMeasRegBernoulliRat 11 3 1 (1 : ZMod 11) = 0 := by
    rw [padicMeas_regBernoulliRat_eq_floor hc3 1 (1 : ZMod 11),
      zmod_inv_eq_of_mul (N := 11 ^ 1) 3 4 (by decide) (by decide), mul_one,
      ZMod.val_natCast_of_lt (by decide)]; norm_num
  have hcoeffs := amice_coeff012_of_mul (ℓ := 11) hc3
    (a₀ := (1 : ℚ_[11])) (a₁ := (-2 / 3 : ℚ_[11])) (a₂ := (1 / 3 : ℚ_[11]))
    (by norm_num [Nat.choose]) (by norm_num [Nat.choose]) (by norm_num [Nat.choose])
  refine ⟨hball0, hball1, hcoeffs.1, hcoeffs.2.1, hcoeffs.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [padicMeas_mazurMeasure_moment hc3 0, hB.1]; norm_num
  · rw [padicMeas_mazurMeasure_moment hc3 1, hB.2.1]; norm_num
  · rw [padicMeas_mazurMeasure_moment hc3 2, hB.2.2.1]; norm_num
  · rw [padicMeas_mazurMeasure_moment hc3 3, hB.2.2.2]; norm_num
  · rw [padicMeas_mazurUnitMeasure_moment hc3 1, hB.2.1]; norm_num

/-- **Sharpness Check ($c = 1$ Degeneracy & Unregularized Bernoulli Pole)**:
at $c = 1$, $E_{1, 1} = 0$, whereas the unregularized distribution $B_1(a / 11^n)$ blows up
with $\|B_1(1 / 11^n)\|_{11} = 11^n$ for every $n \ge 1$. -/
theorem padicMeas_sharpness_c1_unregularized_pole :
    have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    padicMeasMazurMeasure 11 1 (by decide) = 0 ∧
      ∀ n : ℕ, 1 ≤ n →
        ‖(((Polynomial.bernoulli 1).eval (1 / (11 ^ n : ℚ)) : ℚ) : ℚ_[11])‖ =
          (11 : ℝ) ^ n := by
  have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨padicMeas_ext_of_ballMass fun n a ↦ ?_, fun n hn ↦ ?_⟩
  · rw [padicMeasMazurMeasure, padicMeas_ballMass_ofNormCompat]
    apply Subtype.ext; change (padicMeasRegBernoulliRat 11 1 n a : ℚ_[11]) = 0
    simp [padicMeasRegBernoulliRat]
  · rw [Polynomial.bernoulli_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    push_cast
    have hnorm1 : ‖(1 : ℚ_[11]) / (11 : ℚ_[11]) ^ n‖ = (11 : ℝ) ^ n := by
      rw [norm_div, norm_one, norm_pow, show ‖(11 : ℚ_[11])‖ = (11 : ℝ)⁻¹ by
        simpa using (Padic.norm_p (p := 11)), inv_pow, one_div, inv_inv]
    have hnorm2 : ‖(-(2 : ℚ_[11])⁻¹)‖ = 1 := by
      rw [norm_neg, norm_inv, show (2 : ℚ_[11]) = ((2 : ℕ) : ℚ_[11]) by norm_num,
        (Padic.norm_natCast_eq_one_iff (p := 11) (n := 2)).mpr (by decide), inv_one]
    have hlt : ‖(-(2 : ℚ_[11])⁻¹)‖ < ‖(1 : ℚ_[11]) / (11 : ℚ_[11]) ^ n‖ := by
      rw [hnorm1, hnorm2]
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 11) hn]
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt),
      max_eq_left (le_of_lt hlt), hnorm1]

/-- **Sharpness Check (Non-Coprime $c = 11$, Compatibility Failure, and Plain Derivative)**:
$Q_{11}(T)$ is not a unit, the constant family $1$ fails norm-compatibility, and
$((d/dT)^2 F_{E_{1, 2}})(0) \neq E_{1, 2}(x^2)$. -/
theorem padicMeas_sharpness_noncoprime_compat_deriv :
    have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    ¬ IsUnit (padicMeasRegDenomSeries 11 11) ∧
      ¬ padicMeasIsNormCompat 11 (fun (_ : ℕ) (_ : ZMod (11 ^ _)) ↦ (1 : ℤ_[11])) ∧
      ((PowerSeries.constantCoeff
          ((PowerSeries.derivative (R := ℤ_[11]))^[2]
            (padicMeasAmiceSeries (padicMeasMazurMeasure 11 2 (by decide)))) : ℤ_[11]) :
          ℚ_[11]) ≠
        ((padicMeasMazurMeasure 11 2 (by decide) (ContinuousMap.id ℤ_[11] ^ 2) :
          ℤ_[11]) : ℚ_[11]) := by
  have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨?_, fun hcompat ↦ ?_, ?_⟩
  · rw [PowerSeries.isUnit_iff_constantCoeff,
      show PowerSeries.constantCoeff (padicMeasRegDenomSeries 11 11) = ((11 : ℕ) : ℤ_[11]) by
        rw [padicMeasRegDenomSeries, PowerSeries.constantCoeff_mk]; norm_num [Nat.choose],
      PadicInt.isUnit_iff, PadicInt.norm_def, PadicInt.coe_natCast, Padic.norm_p (p := 11)]
    norm_num
  · have h0 := hcompat 0 (0 : ZMod (11 ^ 0))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
    have h1 := congrArg (fun x : ℤ_[11] ↦ (x : ℚ_[11])) h0
    rw [PadicInt.coe_natCast, PadicInt.coe_one] at h1; norm_num at h1
  · have hground := padicMeas_ground_ell11_c2
    rw [(padicMeas_moment_integration_formulas (padicMeasMazurMeasure 11 2 (by decide)) 2).2.2.2,
      PadicInt.coe_mul, PadicInt.coe_natCast,
      ← (padicMeas_coeff_amiceSeries_eq_limit (padicMeasMazurMeasure 11 2 (by decide)) 2).1,
      hground.2.2.2.2.1, hground.2.2.2.2.2.2.2.1]; norm_num

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
