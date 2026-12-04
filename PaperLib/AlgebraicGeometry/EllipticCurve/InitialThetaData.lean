/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.EllipticCurve.TorsionField
public import PaperLib.NumberTheory.NumberField.ArithmeticDivisor
public import PaperLib.NumberTheory.Ramification.RamificationDataset
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Valuation

import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.FieldTheory.SplittingField.Construction
import PaperLib.NumberTheory.RamificationInertia.PrimeSplitting
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AdicCompletion
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.ObstructionExponent
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Classification
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Surjectivity
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Uniformization
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Basic
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.InertiaDegree
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.NumberTheory.LocalField.RamificationIndex
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeExtension
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Local $q$-Divisors, Ramification Towers, and Initial $\Theta$-Structures

This module develops decoupled Arakelov divisor, ramification-tower, and local minimal
discriminant tools alongside initial $\Theta$-structures for semi-stable elliptic curves over
number fields:

1. **Local parameter Arakelov divisors and normalized logarithmic heights**:
   `PaperLib.AlgebraicGeometry.EllipticCurve.localParameterDivisor` and
   `PaperLib.AlgebraicGeometry.EllipticCurve.localParameterLogHeight` for an arbitrary finite set of
   nonarchimedean places and local orders over any number field.
2. **Arakelov ramification and different invariants along extensions**:
   `PaperLib.AlgebraicGeometry.EllipticCurve.arakelovRamificationIdx`,
   `PaperLib.AlgebraicGeometry.EllipticCurve.arakelovDifferentIdx`, and divisibility in
   number-field towers.
3. **Local $q$-parameter orders, 2-torsion parity, and torsion-field ramification**:
   `PaperLib.AlgebraicGeometry.EllipticCurve.localQOrder`, matching local minimal discriminant
   valuations at multiplicative places, evenness under rational $2$-torsion, and prime
   ramification divisibility in the $l$-torsion field via Tate curve uniformization.
4. **Initial $\Theta$-structures and admissibility predicates**:
   `PaperLib.AlgebraicGeometry.EllipticCurve.InitialThetaStructure`,
   `PaperLib.AlgebraicGeometry.EllipticCurve.InitialThetaStructure.IsRatModuliType`, and
   `PaperLib.AlgebraicGeometry.EllipticCurve.InitialThetaStructure.AdmitsRamificationDataset`,
   with the minimal discriminant properties and `2 * l` ramification divisibility proved as
   theorems.
-/

open NumberField IsDedekindDomain
open scoped BigOperators

namespace PaperLib.AlgebraicGeometry.EllipticCurve

universe u

/-! ### 1. Local Parameter Arakelov Divisors and Normalized Logarithmic Heights -/

section LocalParameterDivisor

variable {F₀ : Type*} [Field F₀]

private lemma arakelovPlace_nonarch_injective :
    Function.Injective (NumberField.ArakelovPlace.nonarch (K := F₀)) := by
  intro u v h
  cases h
  rfl

/-- The $\mathbb{R}$-arithmetic divisor $\sum_{v \in S} q(v) \cdot v$ supported on a finite set
`S` of nonarchimedean places of a number field `F₀`. -/
@[expose]
public noncomputable def localParameterDivisor
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F₀)))
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F₀) → ℕ) :
    NumberField.ArithmeticDivisor F₀ :=
  ∑ v ∈ S, Finsupp.single (NumberField.ArakelovPlace.nonarch v) (q v : ℝ)

/-- Unfolding lemma for `localParameterDivisor`. -/
public theorem localParameterDivisor_def
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F₀)))
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F₀) → ℕ) :
    localParameterDivisor S q =
      ∑ v ∈ S, Finsupp.single (NumberField.ArakelovPlace.nonarch v) (q v : ℝ) :=
  rfl

/-- Coefficient of a nonarchimedean place in `localParameterDivisor S q`. -/
@[simp]
public theorem localParameterDivisor_apply_nonarch
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F₀)))
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F₀) → ℕ)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F₀))
    [DecidablePred (· ∈ S)] :
    localParameterDivisor S q (NumberField.ArakelovPlace.nonarch v) =
      if v ∈ S then (q v : ℝ) else 0 := by
  classical
  rw [localParameterDivisor_def, Finsupp.finsetSum_apply]
  trans ∑ u ∈ S, if u = v then (q u : ℝ) else 0
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [Finsupp.single_apply, arakelovPlace_nonarch_injective.eq_iff]
  · rw [Finset.sum_ite_eq']
    exact ite_congr (propext Iff.rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Archimedean places have zero coefficient in `localParameterDivisor S q`. -/
@[simp]
public theorem localParameterDivisor_apply_arch
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F₀)))
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F₀) → ℕ)
    (v : NumberField.InfinitePlace F₀) :
    localParameterDivisor S q (NumberField.ArakelovPlace.arch v) = 0 := by
  rw [localParameterDivisor_def, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  exact Finsupp.single_eq_of_ne (fun h ↦ by cases h)

variable [NumberField F₀]

/-- Normalized Arakelov degree of `localParameterDivisor S q`. -/
@[expose]
public noncomputable def localParameterLogHeight
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F₀)))
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F₀) → ℕ) : ℝ :=
  NumberField.ArithmeticDivisor.normalizedDeg (localParameterDivisor S q)

/-- Unfolding lemma for `localParameterLogHeight`. -/
public theorem localParameterLogHeight_def
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F₀)))
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F₀) → ℕ) :
    localParameterLogHeight S q =
      NumberField.ArithmeticDivisor.normalizedDeg (localParameterDivisor S q) :=
  rfl

/-- Explicit sum formula for `localParameterLogHeight S q`. -/
public theorem localParameterLogHeight_eq_sum
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F₀)))
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F₀) → ℕ) :
    localParameterLogHeight S q =
      (∑ v ∈ S, (q v : ℝ) * Real.log (v.asIdeal.absNorm : ℝ)) /
        (Module.finrank ℚ F₀ : ℝ) := by
  rw [localParameterLogHeight_def, localParameterDivisor_def,
    NumberField.ArithmeticDivisor.normalizedDeg_def]
  congr 1
  induction S using Finset.cons_induction with
  | empty => simp
  | cons v s hv ih => simp [Finset.sum_cons, ih]

private lemma one_lt_absNorm (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F₀)) :
    1 < v.asIdeal.absNorm := by
  have hpos : 0 < v.asIdeal.absNorm :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  have hne1 : v.asIdeal.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
  omega

/-- Nonnegativity of `localParameterLogHeight S q`. -/
public theorem localParameterLogHeight_nonneg
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F₀)))
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F₀) → ℕ) :
    0 ≤ localParameterLogHeight S q := by
  rw [localParameterLogHeight_eq_sum]
  exact div_nonneg
    (Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (one_lt_absNorm v).le)))
    (Nat.cast_nonneg _)

/-- Strict positivity of `localParameterLogHeight S q` when `S` is nonempty and `q` is strictly
positive on `S`. -/
public theorem localParameterLogHeight_pos
    {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F₀))}
    {q : IsDedekindDomain.HeightOneSpectrum (𝓞 F₀) → ℕ}
    (hS : S.Nonempty) (hq : ∀ v ∈ S, 0 < q v) :
    0 < localParameterLogHeight S q := by
  rw [localParameterLogHeight_eq_sum]
  exact div_pos
    (Finset.sum_pos
      (fun v hv ↦ mul_pos (Nat.cast_pos.mpr (hq v hv))
        (Real.log_pos (by exact_mod_cast one_lt_absNorm v)))
      hS)
    (Nat.cast_pos.mpr Module.finrank_pos)

end LocalParameterDivisor

/-! ### 2. Arakelov Ramification and Different Invariants in Number-Field Towers -/

section RamificationTower

/-- Absolute ramification index of an Arakelov place `w` of `K` over `ℤ` (equal to `1` if `w` is
archimedean). -/
@[expose]
public noncomputable def arakelovRamificationIdx (K : Type*) [Field K]
    (w : NumberField.ArakelovPlace K) : ℕ :=
  w.elim (fun u ↦ Ideal.ramificationIdx u.asIdeal ℤ) (fun _ ↦ 1)

/-- Unfolding lemma for `arakelovRamificationIdx`. -/
public theorem arakelovRamificationIdx_def (K : Type*) [Field K]
    (w : NumberField.ArakelovPlace K) :
    arakelovRamificationIdx K w =
      w.elim (fun u ↦ Ideal.ramificationIdx u.asIdeal ℤ) (fun _ ↦ 1) :=
  rfl

/-- Evaluation of `arakelovRamificationIdx` at a nonarchimedean place. -/
@[simp]
public theorem arakelovRamificationIdx_nonarch (K : Type*) [Field K]
    (u : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    arakelovRamificationIdx K (NumberField.ArakelovPlace.nonarch u) =
      Ideal.ramificationIdx u.asIdeal ℤ :=
  rfl

/-- Evaluation of `arakelovRamificationIdx` at an archimedean place. -/
@[simp]
public theorem arakelovRamificationIdx_arch (K : Type*) [Field K]
    (u : NumberField.InfinitePlace K) :
    arakelovRamificationIdx K (NumberField.ArakelovPlace.arch u) = 1 :=
  rfl

/-- Normalized different index
$\mathrm{ord}_w(\mathfrak{D}_{\mathcal{O}_K / \mathbb{Z}}) / e(w / \mathbb{Z})$
of an Arakelov place `w` of `K` (equal to `0` if `w` is archimedean). -/
@[expose]
public noncomputable def arakelovDifferentIdx (K : Type*) [Field K] [NumberField K]
    (w : NumberField.ArakelovPlace K) : ℚ :=
  w.elim
    (fun u ↦
      (multiplicity u.asIdeal (differentIdeal ℤ (𝓞 K)) : ℚ) /
        (Ideal.ramificationIdx u.asIdeal ℤ : ℚ))
    (fun _ ↦ 0)

/-- Unfolding lemma for `arakelovDifferentIdx`. -/
public theorem arakelovDifferentIdx_def (K : Type*) [Field K] [NumberField K]
    (w : NumberField.ArakelovPlace K) :
    arakelovDifferentIdx K w =
      w.elim
        (fun u ↦
          (multiplicity u.asIdeal (differentIdeal ℤ (𝓞 K)) : ℚ) /
            (Ideal.ramificationIdx u.asIdeal ℤ : ℚ))
        (fun _ ↦ 0) :=
  rfl

/-- Evaluation of `arakelovDifferentIdx` at a nonarchimedean place. -/
@[simp]
public theorem arakelovDifferentIdx_nonarch (K : Type*) [Field K] [NumberField K]
    (u : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    arakelovDifferentIdx K (NumberField.ArakelovPlace.nonarch u) =
      (multiplicity u.asIdeal (differentIdeal ℤ (𝓞 K)) : ℚ) /
        (Ideal.ramificationIdx u.asIdeal ℤ : ℚ) :=
  rfl

/-- Evaluation of `arakelovDifferentIdx` at an archimedean place. -/
@[simp]
public theorem arakelovDifferentIdx_arch (K : Type*) [Field K] [NumberField K]
    (u : NumberField.InfinitePlace K) :
    arakelovDifferentIdx K (NumberField.ArakelovPlace.arch u) = 0 :=
  rfl

private lemma isTorsionFree_of_faithful (A B : Type*) [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Algebra A B] [FaithfulSMul A B] : Module.IsTorsionFree A B :=
  ⟨fun {r} hr {x y} h ↦ by
    have h' : algebraMap A B r * x = algebraMap A B r * y := by simpa [Algebra.smul_def] using h
    exact mul_left_cancel₀ (fun hr0 ↦ hr.ne_zero
      (FaithfulSMul.algebraMap_injective A B (hr0.trans (map_zero _).symm))) h'⟩

private lemma ramificationIdx_tower_ringOfIntegers {A B C : Type*}
    [CommRing A] [IsDomain A] [CommRing B] [IsDedekindDomain B] [CommRing C] [IsDedekindDomain C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [FaithfulSMul A B] [FaithfulSMul B C] [FaithfulSMul A C]
    (p : Ideal A) (q : Ideal B) (r : Ideal C) [q.IsPrime] [r.IsPrime]
    (hp : p ≠ ⊥) (hq : q ≠ ⊥) [q.LiesOver p] [r.LiesOver q] :
    r.ramificationIdx A = q.ramificationIdx A * r.ramificationIdx B := by
  have _ := isTorsionFree_of_faithful A B
  have _ := isTorsionFree_of_faithful B C
  have _ := isTorsionFree_of_faithful A C
  have _ : r.LiesOver p := Ideal.LiesOver.trans r q p
  have he1 : p.ramificationIdx' q = q.ramificationIdx A :=
    Ideal.ramificationIdx'_eq_ramificationIdx (q := q) (p := p) hp
  have he2 : q.ramificationIdx' r = r.ramificationIdx B :=
    Ideal.ramificationIdx'_eq_ramificationIdx (q := r) (p := q) hq
  have he3 : p.ramificationIdx' r = r.ramificationIdx A :=
    Ideal.ramificationIdx'_eq_ramificationIdx (q := r) (p := p) hp
  have htower := Ideal.ramificationIdx'_algebra_tower' p q r
  rwa [he1, he2, he3] at htower

private lemma ringOfIntegers_under_trans {F₀ F K : Type*} [Field F₀] [Field F] [Field K]
    [Algebra F₀ F] [Algebra F K] [Algebra F₀ K] [IsScalarTower F₀ F K]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F₀)}
    {u : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (huv : u.under (𝓞 F₀) = v) :
    (u.under (𝓞 F)).under (𝓞 F₀) = v := by
  have hLies_uv := (HeightOneSpectrum.under_eq_iff_liesOver).1 huv
  refine (HeightOneSpectrum.under_eq_iff_liesOver).2 ⟨Ideal.ext fun x ↦ ?_⟩
  have ha := Ideal.mem_under (𝓞 F₀) u.asIdeal (x := x)
  have hc := Ideal.mem_under (𝓞 F) u.asIdeal (x := algebraMap (𝓞 F₀) (𝓞 F) x)
  rw [← hLies_uv.over] at ha
  rw [ha, IsScalarTower.algebraMap_apply (𝓞 F₀) (𝓞 F) (𝓞 K), ← hc]
  rfl

/-- Multiplicativity of ramification indices in the tower `ℤ ⊆ 𝓞 F₀ ⊆ 𝓞 K`. -/
public theorem ramificationIdx_int_eq_mul {F₀ K : Type*} [Field F₀] [Field K]
    [NumberField F₀] [NumberField K] [Algebra F₀ K]
    (u : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Ideal.ramificationIdx u.asIdeal ℤ =
      Ideal.ramificationIdx (u.under (𝓞 F₀)).asIdeal ℤ *
        Ideal.ramificationIdx u.asIdeal (𝓞 F₀) := by
  let v := u.under (𝓞 F₀)
  have _ : u.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let p0 : Ideal ℤ := v.asIdeal.under ℤ
  have _ : v.asIdeal.LiesOver p0 := ⟨rfl⟩
  have hp0_ne : p0 ≠ ⊥ := fun hbot ↦ by
    have : v.asIdeal.LiesOver (⊥ : Ideal ℤ) := hbot ▸ inferInstance
    exact v.ne_bot (Ideal.eq_bot_of_liesOver_bot (A := ℤ) (B := 𝓞 F₀) v.asIdeal)
  exact ramificationIdx_tower_ringOfIntegers p0 v.asIdeal u.asIdeal hp0_ne v.ne_bot

/-- Relative ramification index `e(u / v)` divides the absolute ramification index `e(u / ℤ)`. -/
public theorem ramificationIdx_under_dvd_ramificationIdx_int {F₀ K : Type*} [Field F₀] [Field K]
    [NumberField F₀] [NumberField K] [Algebra F₀ K]
    (u : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Ideal.ramificationIdx u.asIdeal (𝓞 F₀) ∣ Ideal.ramificationIdx u.asIdeal ℤ :=
  ⟨Ideal.ramificationIdx (u.under (𝓞 F₀)).asIdeal ℤ, by
    rw [ramificationIdx_int_eq_mul (F₀ := F₀) u, mul_comm]⟩

end RamificationTower

/-! ### 3. Local $q$-Orders, Minimal Discriminants, and Torsion-Field Ramification -/

section EllipticLocalArithmetic

/-- Local Tate $q$-parameter order $\max(0, -\mathrm{ord}_v(j_0))$ associated with a $j$-invariant
`j₀ : F₀` at a nonarchimedean place `v` of `F₀`. -/
@[expose]
public noncomputable def localQOrder {F₀ : Type*} [Field F₀] [NumberField F₀]
    (j₀ : F₀) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F₀)) : ℕ :=
  (-((v.valuation F₀).ord j₀)).toNat

/-- Unfolding lemma for `localQOrder`. -/
public theorem localQOrder_def {F₀ : Type*} [Field F₀] [NumberField F₀]
    (j₀ : F₀) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F₀)) :
    localQOrder j₀ v = (-((v.valuation F₀).ord j₀)).toNat :=
  rfl

private lemma ord_algebraMap_eq_ramificationIdx_mul
    {F₀ F : Type*} [Field F₀] [Field F] [NumberField F₀] [NumberField F] [Algebra F₀ F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F₀))
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (hw : w.under (𝓞 F₀) = v)
    (x : F₀) :
    (w.valuation F).ord (algebraMap F₀ F x) =
      (Ideal.ramificationIdx w.asIdeal (𝓞 F₀) : ℤ) * (v.valuation F₀).ord x := by
  have hLies : w.asIdeal.LiesOver v.asIdeal :=
    (HeightOneSpectrum.under_eq_iff_liesOver).1 hw
  have hval := HeightOneSpectrum.valued_adicCompletionExtension F₀ F v w
    (HeightOneSpectrum.adicCompletion.ofCompletion (WithVal.toVal (v.valuation F₀) x))
  rw [HeightOneSpectrum.adicCompletionExtension_coe,
    HeightOneSpectrum.adicCompletion.valued_ofCompletion_apply,
    HeightOneSpectrum.adicCompletion.valued_ofCompletion_apply] at hval
  have _ := isTorsionFree_of_faithful (𝓞 F₀) (𝓞 F)
  have he : v.asIdeal.ramificationIdx' w.asIdeal = Ideal.ramificationIdx w.asIdeal (𝓞 F₀) :=
    Ideal.ramificationIdx'_eq_ramificationIdx (q := w.asIdeal) (p := v.asIdeal) v.ne_bot
  have hpow : w.valuation F (algebraMap F₀ F x) =
      v.valuation F₀ x ^ Ideal.ramificationIdx w.asIdeal (𝓞 F₀) := by
    simpa [he] using hval
  rw [Valuation.ord_def, Valuation.ord_def, hpow, WithZero.log_pow]
  simp only [nsmul_eq_mul]
  ring

private lemma ord_j_eq_neg_localMinimalDiscriminantValuation
    {F : Type*} [Field F] [NumberField F] (E : WeierstrassCurve F) [E.IsElliptic]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (hmult : ((E.baseChange F).minimal (Localization.AtPrime w.asIdeal)).HasMultiplicativeReduction
      (Localization.AtPrime w.asIdeal)) :
    E.j ≠ 0 ∧
      0 < (E.baseChange F).localMinimalDiscriminantValuation (Localization.AtPrime w.asIdeal) ∧
      (w.valuation F).ord E.j =
        -((E.baseChange F).localMinimalDiscriminantValuation
          (Localization.AtPrime w.asIdeal) : ℤ) := by
  let R := Localization.AtPrime w.asIdeal
  let W' := (E.baseChange F).minimal R
  have hW'_ell : W'.IsElliptic := WeierstrassCurve.isElliptic_minimal R (E.baseChange F)
  obtain ⟨D, hD⟩ := WeierstrassCurve.exists_smul_eq_minimal R (E.baseChange F)
  have hj_eq : W'.j = E.j := by
    have hj1 : W'.j = (D • E.baseChange F).j := by simp only [W', ← hD]
    rw [hj1, WeierstrassCurve.variableChange_j]
    simp
  have hc4_val : (w.valuation F) W'.c₄ = 1 := by
    have hc4 := hmult.multiplicativeReduction
    rwa [HeightOneSpectrum.valuation_maximalIdeal_localizationAtPrime] at hc4
  have hc4_ord : (w.valuation F).ord W'.c₄ = 0 := by
    rw [Valuation.ord_def, hc4_val, WithZero.log_one, neg_zero]
  have hΔ_ord : (w.valuation F).ord W'.Δ =
      ((E.baseChange F).localMinimalDiscriminantValuation R : ℤ) :=
    WeierstrassCurve.ord_Δ_eq_localMinimalDiscriminantValuation (O := 𝓞 F) w (E.baseChange F) D hD
  have hΔ_ne : W'.Δ ≠ 0 := ((WeierstrassCurve.isElliptic_iff _).mp hW'_ell).ne_zero
  have hc4_ne : W'.c₄ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hc4_val
    exact zero_ne_one hc4_val
  have hj_ne0 : E.j ≠ 0 := by
    rw [← hj_eq, WeierstrassCurve.j_eq]
    exact mul_ne_zero (inv_ne_zero hΔ_ne) (pow_ne_zero 3 hc4_ne)
  have hj_ord : (w.valuation F).ord E.j =
      -((E.baseChange F).localMinimalDiscriminantValuation R : ℤ) := by
    rw [← hj_eq, WeierstrassCurve.j_eq,
      Valuation.ord_mul (w.valuation F) ((Valuation.ne_zero_iff _).mpr (inv_ne_zero hΔ_ne))
        ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 3 hc4_ne)),
      Valuation.ord_inv, Valuation.ord_pow, hc4_ord, hΔ_ord]
    ring
  have hpos_W' : 0 < W'.localMinimalDiscriminantValuation R :=
    WeierstrassCurve.localMinimalDiscriminantValuation_pos_of_hasMultiplicativeReduction R W'
  have hpos_val : 0 < (E.baseChange F).localMinimalDiscriminantValuation R := by
    simpa only [W', ← hD, WeierstrassCurve.localMinimalDiscriminantValuation_smul] using hpos_W'
  exact ⟨hj_ne0, hpos_val, hj_ord⟩

/-- At a place `w` of `F` lying over `v` of `F₀` where `E` has multiplicative reduction and
`E.j = algebraMap F₀ F j₀`, `e(w / v) * localQOrder j₀ v` equals the local minimal discriminant
valuation of `E` at `w`, and `0 < localQOrder j₀ v`. -/
public theorem ramificationIdx_mul_localQOrder_eq_localMinimalDiscriminantValuation
    {F₀ F : Type*} [Field F₀] [Field F] [NumberField F₀] [NumberField F] [Algebra F₀ F]
    (E : WeierstrassCurve F) [E.IsElliptic] (j₀ : F₀) (hj₀ : algebraMap F₀ F j₀ = E.j)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F₀))
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (hw : w.under (𝓞 F₀) = v)
    (hmult : ((E.baseChange F).minimal (Localization.AtPrime w.asIdeal)).HasMultiplicativeReduction
      (Localization.AtPrime w.asIdeal)) :
    0 < localQOrder j₀ v ∧
      Ideal.ramificationIdx w.asIdeal (𝓞 F₀) * localQOrder j₀ v =
        (E.baseChange F).localMinimalDiscriminantValuation (Localization.AtPrime w.asIdeal) := by
  let R := Localization.AtPrime w.asIdeal
  obtain ⟨_, hpos_val, hj_ord⟩ := ord_j_eq_neg_localMinimalDiscriminantValuation E w hmult
  have hord_scale : (w.valuation F).ord (algebraMap F₀ F j₀) =
      (Ideal.ramificationIdx w.asIdeal (𝓞 F₀) : ℤ) * (v.valuation F₀).ord j₀ :=
    ord_algebraMap_eq_ramificationIdx_mul v w hw j₀
  rw [hj₀, hj_ord] at hord_scale
  have he_pos : 0 < Ideal.ramificationIdx w.asIdeal (𝓞 F₀) :=
    Ideal.ramificationIdx_pos (𝓞 F₀) w.asIdeal
  have hneg_ord : -((v.valuation F₀).ord j₀) > 0 := by
    have hmul : (Ideal.ramificationIdx w.asIdeal (𝓞 F₀) : ℤ) * (-((v.valuation F₀).ord j₀)) =
        ((E.baseChange F).localMinimalDiscriminantValuation R : ℤ) := by
      linarith
    nlinarith
  have hq_cast : (localQOrder j₀ v : ℤ) = -((v.valuation F₀).ord j₀) := by
    rw [localQOrder_def]
    exact Int.toNat_of_nonneg (le_of_lt hneg_ord)
  refine ⟨?_, ?_⟩
  · omega
  · zify
    rw [hq_cast]
    linarith

private lemma poly_factor_of_three_roots {F : Type*} [Field F]
    (a b c d r₁ r₂ r₃ : F) (_ha : a ≠ 0) (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hr₁ : a * r₁ ^ 3 + b * r₁ ^ 2 + c * r₁ + d = 0)
    (hr₂ : a * r₂ ^ 3 + b * r₂ ^ 2 + c * r₂ + d = 0)
    (hr₃ : a * r₃ ^ 3 + b * r₃ ^ 2 + c * r₃ + d = 0) :
    b = -a * (r₁ + r₂ + r₃) ∧ c = a * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) ∧
      d = -a * (r₁ * r₂ * r₃) := by
  have h21 : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have h31 : r₃ - r₁ ≠ 0 := sub_ne_zero.mpr h13.symm
  have h32 : r₃ - r₂ ≠ 0 := sub_ne_zero.mpr h23.symm
  have hd : d = -(a * r₁ ^ 3 + b * r₁ ^ 2 + c * r₁) := by linear_combination hr₁
  have h2' : a * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) + b * (r₂ + r₁) + c = 0 := by
    apply mul_left_cancel₀ h21
    linear_combination hr₂ - hr₁
  have h3' : a * (r₃ ^ 2 + r₃ * r₁ + r₁ ^ 2) + b * (r₃ + r₁) + c = 0 := by
    apply mul_left_cancel₀ h31
    linear_combination hr₃ - hr₁
  have hb : b = -a * (r₁ + r₂ + r₃) := by
    have hdiff : a * (r₃ + r₂ + r₁) + b = 0 := by
      apply mul_left_cancel₀ h32
      linear_combination h3' - h2'
    linear_combination hdiff
  have hc : c = a * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) := by
    linear_combination h2' - (r₂ + r₁) * hb
  refine ⟨hb, hc, ?_⟩
  linear_combination hd - r₁ ^ 2 * hb - r₁ * hc

/-- If all $2$-torsion points of an elliptic curve `E` over a number field `F` are defined over `F`,
then the local minimal discriminant valuation of `E` at every nonarchimedean place of `F` is
even. -/
public theorem even_localMinimalDiscriminantValuation_of_allTorsionDefinedOver_two
    {F Fbar : Type*} [Field F] [NumberField F] [Field Fbar] [DecidableEq Fbar]
    [Algebra F Fbar] [IsAlgClosure F Fbar]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (h2 : E.AllTorsionDefinedOver Fbar 2)
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    2 ∣ (E.baseChange F).localMinimalDiscriminantValuation (Localization.AtPrime w.asIdeal) := by
  have : IsAlgClosed Fbar := IsAlgClosure.isAlgClosed F
  have : CharZero Fbar :=
    charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective F Fbar)
  have hcard : Nat.card (E.torsionSubgroup Fbar 2) = 4 := by
    have h := WeierstrassCurve.natCard_tateModuleLevel (E.baseChange Fbar)
      (by norm_num : ((2 : ℕ) : Fbar) ≠ 0) 1
    simp only [TauCeti.TateModuleLevel, pow_one] at h
    rw [WeierstrassCurve.torsionSubgroup_def]
    convert h
  have hfin : Finite (E.torsionSubgroup Fbar 2) := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite (E.torsionSubgroup Fbar 2)
  have hfcard : Fintype.card (E.torsionSubgroup Fbar 2) = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard
  have hex : ∃ P₁ P₂ P₃ : E.torsionSubgroup Fbar 2,
      P₁ ≠ 0 ∧ P₂ ≠ 0 ∧ P₃ ≠ 0 ∧ P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ := by
    have hsub : 2 < (Finset.univ.erase (0 : E.torsionSubgroup Fbar 2)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hfcard]
      decide
    obtain ⟨P₁, hP₁m, P₂, hP₂m, P₃, hP₃m, h12, h13, h23⟩ := Finset.two_lt_card.mp hsub
    have h1n : P₁ ≠ 0 := (Finset.mem_erase.mp hP₁m).1
    have h2n : P₂ ≠ 0 := (Finset.mem_erase.mp hP₂m).1
    have h3n : P₃ ≠ 0 := (Finset.mem_erase.mp hP₃m).1
    exact ⟨P₁, P₂, P₃, h1n, h2n, h3n, h12, h13, h23⟩
  rcases hex with ⟨⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩, ⟨P₃, hP₃⟩, h1n, h2n, h3n, h12, h13, h23⟩
  have hne1 : P₁ ≠ 0 := fun h ↦ h1n (Subtype.ext h)
  have hne2 : P₂ ≠ 0 := fun h ↦ h2n (Subtype.ext h)
  have hne3 : P₃ ≠ 0 := fun h ↦ h3n (Subtype.ext h)
  have h2y_of : ∀ {x y : F}
      (hns : (E.baseChange Fbar).toAffine.Nonsingular (algebraMap F Fbar x) (algebraMap F Fbar y)),
      WeierstrassCurve.Affine.Point.some (algebraMap F Fbar x) (algebraMap F Fbar y) hns ∈
        E.torsionSubgroup Fbar 2 →
      2 * y + E.a₁ * x + E.a₃ = 0 := by
    intro x y hns hmem
    have h2P : (2 : ℕ) • WeierstrassCurve.Affine.Point.some (algebraMap F Fbar x)
        (algebraMap F Fbar y) hns = 0 := (WeierstrassCurve.mem_torsionSubgroup_iff).mp hmem
    rw [two_nsmul] at h2P
    have hneg := (eq_neg_of_add_eq_zero_left h2P).symm
    rw [WeierstrassCurve.Affine.Point.neg_some] at hneg
    have hy_eq := (WeierstrassCurve.Affine.Point.some.inj hneg).2
    apply FaithfulSMul.algebraMap_injective F Fbar
    change -(algebraMap F Fbar y) -
        (algebraMap F Fbar E.a₁) * (algebraMap F Fbar x) - (algebraMap F Fbar E.a₃) =
        algebraMap F Fbar y at hy_eq
    have h0 : algebraMap F Fbar (2 * y + E.a₁ * x + E.a₃) =
        algebraMap F Fbar y - (-(algebraMap F Fbar y) -
          algebraMap F Fbar E.a₁ * algebraMap F Fbar x - algebraMap F Fbar E.a₃) := by
      simp only [map_add, map_mul, map_ofNat]
      ring
    rw [h0, hy_eq, sub_self, map_zero]
  have hx_of : ∀ {P : (E.baseChange Fbar).toAffine.Point}, P ≠ 0 →
      P ∈ E.torsionSubgroup Fbar 2 →
      ∃ x y : F, ∃ hns : (E.baseChange Fbar).toAffine.Nonsingular
          (algebraMap F Fbar x) (algebraMap F Fbar y),
        P = WeierstrassCurve.Affine.Point.some (algebraMap F Fbar x) (algebraMap F Fbar y) hns ∧
          4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 0 := by
    intro P hP0 hPmem
    cases P with
    | zero => exact False.elim (hP0 rfl)
    | some x' y' hns =>
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := (WeierstrassCurve.allTorsionDefinedOver_iff E Fbar 2).mp h2
        x' y' hns hPmem
      subst hx hy
      have h2y := h2y_of hns hPmem
      have heq : y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ := by
        apply FaithfulSMul.algebraMap_injective F Fbar
        simpa [WeierstrassCurve.Affine.equation_iff, map_add, map_mul, map_pow] using hns.left
      refine ⟨x, y, hns, rfl, ?_⟩
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      linear_combination (2 * y + E.a₁ * x + E.a₃) * h2y - 4 * heq
  obtain ⟨r₁, y₁, hns₁, rfl, hr₁⟩ := hx_of hne1 hP₁
  obtain ⟨r₂, y₂, hns₂, rfl, hr₂⟩ := hx_of hne2 hP₂
  obtain ⟨r₃, y₃, hns₃, rfl, hr₃⟩ := hx_of hne3 hP₃
  have h2y_inj : ∀ {x y₁ y₂ : F}, 2 * y₁ + E.a₁ * x + E.a₃ = 0 →
      2 * y₂ + E.a₁ * x + E.a₃ = 0 → y₁ = y₂ := fun h₁ h₂ ↦ by
    linear_combination (h₁ - h₂) / 2
  have hr12 : r₁ ≠ r₂ := fun h ↦ by
    subst h; obtain rfl := h2y_inj (h2y_of hns₁ hP₁) (h2y_of hns₂ hP₂); exact h12 (Subtype.ext rfl)
  have hr13 : r₁ ≠ r₃ := fun h ↦ by
    subst h; obtain rfl := h2y_inj (h2y_of hns₁ hP₁) (h2y_of hns₃ hP₃); exact h13 (Subtype.ext rfl)
  have hr23 : r₂ ≠ r₃ := fun h ↦ by
    subst h; obtain rfl := h2y_inj (h2y_of hns₂ hP₂) (h2y_of hns₃ hP₃); exact h23 (Subtype.ext rfl)
  obtain ⟨hb₂, hb₄, hb₆⟩ := poly_factor_of_three_roots 4 E.b₂ (2 * E.b₄) E.b₆ r₁ r₂ r₃
    (by norm_num) hr12 hr13 hr23 hr₁ hr₂ hr₃
  have hΔ_sq : E.Δ = (4 * (r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) ^ 2 := by
    have hb₈ : 4 * E.b₈ = E.b₂ * E.b₆ - E.b₄ ^ 2 := by
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      ring
    have h4Δ : 4 * E.Δ = 4 * (4 * (r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) ^ 2 := by
      have hΔdef : E.Δ = -E.b₂ ^ 2 * E.b₈ - 8 * E.b₄ ^ 3 - 27 * E.b₆ ^ 2 +
          9 * E.b₂ * E.b₄ * E.b₆ := rfl
      have hb₄' : E.b₄ = 2 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) := by
        linear_combination hb₄ / 2
      calc
        4 * E.Δ = -E.b₂ ^ 2 * (4 * E.b₈) - 32 * E.b₄ ^ 3 - 108 * E.b₆ ^ 2 +
            36 * E.b₂ * E.b₄ * E.b₆ := by rw [hΔdef]; ring
        _ = -E.b₂ ^ 2 * (E.b₂ * E.b₆ - E.b₄ ^ 2) - 32 * E.b₄ ^ 3 - 108 * E.b₆ ^ 2 +
            36 * E.b₂ * E.b₄ * E.b₆ := by rw [hb₈]
        _ = 4 * (4 * (r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) ^ 2 := by
            rw [hb₂, hb₄', hb₆]; ring
    exact mul_left_cancel₀ (by norm_num : (4 : F) ≠ 0) h4Δ
  have h12_dvd := WeierstrassCurve.twelve_dvd_ord_Δ_sub_localMinimalDiscriminantValuation
    (O := 𝓞 F) w (E.baseChange F)
  have h2_dvd_sub : (2 : ℤ) ∣ (w.valuation F).ord (E.baseChange F).Δ -
      ((E.baseChange F).localMinimalDiscriminantValuation
        (Localization.AtPrime w.asIdeal) : ℤ) :=
    dvd_trans (by decide : (2 : ℤ) ∣ 12) h12_dvd
  have hΔ_ord : (w.valuation F).ord (E.baseChange F).Δ =
      2 * (w.valuation F).ord (4 * (r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) := by
    have hEΔ : (E.baseChange F).Δ = E.Δ := by simp
    rw [hEΔ, hΔ_sq, Valuation.ord_pow]
    ring
  have h2_dvd_ord : (2 : ℤ) ∣ (w.valuation F).ord (E.baseChange F).Δ :=
    ⟨(w.valuation F).ord (4 * (r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)), hΔ_ord⟩
  have h2_dvd_val : (2 : ℤ) ∣
      ((E.baseChange F).localMinimalDiscriminantValuation
        (Localization.AtPrime w.asIdeal) : ℤ) := by
    have hsub := dvd_sub h2_dvd_ord h2_dvd_sub
    simpa using hsub
  exact Int.ofNat_dvd.mp h2_dvd_val

private def pointCast {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point :=
  h ▸ AddEquiv.refl _

private def torsionByMapOfPointHom {P₁ P₂ : Type*} [AddCommGroup P₁] [AddCommGroup P₂]
    (f : P₁ →+ P₂) (l : ℤ) : AddSubgroup.torsionBy P₁ l →+ AddSubgroup.torsionBy P₂ l where
  toFun P := ⟨f P.1, show l • f P.1 = 0 by
    have hP : l • P.1 = 0 := P.2
    rw [← map_zsmul, hP, map_zero]⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' P Q := Subtype.ext (map_add f P.1 Q.1)

private lemma torsionByMapOfPointHom_injective {P₁ P₂ : Type*} [AddCommGroup P₁] [AddCommGroup P₂]
    {f : P₁ →+ P₂} (hf : Function.Injective f) (l : ℤ) :
    Function.Injective (torsionByMapOfPointHom f l) := fun _ _ h ↦
  Subtype.ext (hf (congrArg Subtype.val h))

private lemma natCard_torsionBy_le_sq
    {K : Type*} [Field K] [CharZero K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    {l : ℕ} (hl : l ≠ 0) :
    Finite (AddSubgroup.torsionBy W.toAffine.Point (l : ℤ)) ∧
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point (l : ℤ)) ≤ l ^ 2 := by
  let Ω := AlgebraicClosure K
  let _ : DecidableEq Ω := Classical.decEq _
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let h_KΩ := torsionByMapOfPointHom
    (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) (Algebra.ofId K Ω)) (l : ℤ)
  have hh_inj : Function.Injective h_KΩ :=
    torsionByMapOfPointHom_injective (WeierstrassCurve.Affine.Point.map_injective _) (l : ℤ)
  have hl_ne : ((l : ℤ) : Ω) ≠ 0 := by rw [Int.cast_natCast]; exact Nat.cast_ne_zero.mpr hl
  have hcard_Ω : Nat.card (AddSubgroup.torsionBy (W.baseChange Ω).toAffine.Point (l : ℤ)) =
      l ^ 2 := by
    convert (W.baseChange Ω).natCard_torsionBy (n := (l : ℤ)) hl_ne
    exact (Int.natAbs_natCast l).symm
  have _ : Finite (AddSubgroup.torsionBy (W.baseChange Ω).toAffine.Point (l : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_Ω]; exact pow_ne_zero 2 hl)
  refine ⟨Finite.of_injective h_KΩ hh_inj, ?_⟩
  rw [← hcard_Ω]
  exact Nat.card_le_card_of_injective h_KΩ hh_inj

private lemma exists_root_of_tate_splitting
    {K₁ : Type*} [Field K₁] [CharZero K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁] [DecidableEq K₁]
    {l : ℕ} (hl : l.Prime)
    (q : K₁ˣ) (hq : @Norm.norm K₁ (TauCeti.normalizedNormedField K₁).toNorm (q : K₁) < 1)
    (E₁ : WeierstrassCurve K₁)
    (htors : Nat.card (AddSubgroup.torsionBy E₁.toAffine.Point (l : ℤ)) = l ^ 2)
    (M₁ : Type*) [Field M₁] [Algebra K₁ M₁] [FiniteDimensional K₁ M₁]
    (C : WeierstrassCurve.VariableChange M₁)
    (hC : C • E₁.baseChange M₁ =
      (@TauCeti.tateCurveAt K₁ (TauCeti.normalizedNormedField K₁).toNormedCommRing
        (TauCeti.normalizedNormedField_completeSpace K₁)
        (TauCeti.normalizedNormedField_isUltrametricDist K₁) q hq).baseChange M₁) :
    ∃ u_M : M₁ˣ, u_M ^ l = Units.map (algebraMap K₁ M₁ : K₁ →* M₁) q := by
  classical
  let N_K1 : NormedField K₁ := TauCeti.normalizedNormedField K₁
  let E_tate := @TauCeti.tateCurveAt K₁ N_K1.toNormedCommRing
    (TauCeti.normalizedNormedField_completeSpace K₁)
    (TauCeti.normalizedNormedField_isUltrametricDist K₁) q hq
  have _ : E_tate.IsElliptic := @TauCeti.isElliptic_tateCurveAt K₁ N_K1.toNormedCommRing
    (TauCeti.normalizedNormedField_completeSpace K₁)
    (TauCeti.normalizedNormedField_isUltrametricDist K₁) q hq
  have _ : CharZero M₁ := charZero_of_injective_algebraMap (algebraMap K₁ M₁).injective
  let f_q : Polynomial M₁ := Polynomial.X ^ l - Polynomial.C (algebraMap K₁ M₁ (q : K₁))
  let N := f_q.SplittingField
  have _ : FiniteDimensional M₁ N := inferInstance
  have _ : FiniteDimensional K₁ N := Module.Finite.trans M₁ N
  have _ : Algebra.IsAlgebraic K₁ N := Algebra.IsAlgebraic.of_finite K₁ N
  have _ : Normal M₁ N := Polynomial.SplittingField.instNormal f_q
  have _ : IsGalois M₁ N := { to_isSeparable := inferInstance, to_normal := inferInstance }
  have hdeg_f : (f_q.map (algebraMap M₁ N)).degree ≠ 0 :=
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by
      simp only [f_q, Polynomial.natDegree_map, Polynomial.natDegree_X_pow_sub_C]
      exact hl.pos)).ne'
  obtain ⟨u_val, hu_val⟩ := (Polynomial.SplittingField.splits f_q).exists_eval_eq_zero hdeg_f
  have hu_pow : u_val ^ l = algebraMap K₁ N (q : K₁) := by
    have hev : u_val ^ l - algebraMap M₁ N (algebraMap K₁ M₁ (q : K₁)) = 0 := by
      simpa [f_q] using hu_val
    rw [sub_eq_zero] at hev
    simpa [IsScalarTower.algebraMap_apply K₁ M₁ N] using hev
  have hu_ne : u_val ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hl.ne_zero] at hu_pow
    exact ((map_ne_zero_iff _ (algebraMap K₁ N).injective).mpr q.ne_zero) hu_pow.symm
  let u_N : Nˣ := Units.mk0 u_val hu_ne
  have hu_N : u_N ^ l = Units.map (algebraMap K₁ N : K₁ →* N) q :=
    Units.ext (by simpa [u_N] using hu_pow)
  let _ : ValuativeRel N := TauCeti.algebraicExtensionValuativeRel K₁ N
  let _ : TopologicalSpace N := TauCeti.algebraicExtensionNormedFieldTopology K₁ N
  have _ : ValuativeExtension K₁ N := TauCeti.algebraicExtension_valuativeExtension K₁ N
  have _ : IsValuativeTopology N := TauCeti.algebraicExtension_isValuativeTopology K₁ N
  let N_N : NormedField N := TauCeti.algebraicExtensionNormedField K₁ N
  have hC_N : @CompleteSpace N N_N.toUniformSpace :=
    TauCeti.algebraicExtensionNormedField_completeSpace K₁ N
  have hU_N : @IsUltrametricDist N N_N.toDist :=
    TauCeti.algebraicExtensionNormedField_isUltrametricDist K₁ N
  let hNA_KN : @NormedAlgebra K₁ N N_K1
      N_N.toNormedDivisionRing.toNormedRing.toSeminormedRing :=
    { norm_smul_le := fun r x ↦ by
        let _ : NormedField N := N_N
        rw [Algebra.smul_def, norm_mul,
          TauCeti.algebraicExtensionNormedField_norm_algebraMap,
          TauCeti.normalizedNormedField_norm_def] }
  let P₀ := @TauCeti.tateDivisionPoint K₁ N_K1 (TauCeti.normalizedNormedField_completeSpace K₁)
    (TauCeti.normalizedNormedField_isUltrametricDist K₁) N N_N hNA_KN hC_N hU_N _ q hq l u_N hu_N
  let f_KM : E₁.toAffine.Point →+ (E₁.baseChange M₁).toAffine.Point :=
    (WeierstrassCurve.Affine.Point.map (W' := E₁.toAffine) (Algebra.ofId K₁ M₁)).comp
      (pointCast (WeierstrassCurve.Affine.baseChange_self E₁.toAffine).symm).toAddMonoidHom
  let e_C := (E₁.baseChange M₁).pointEquivVariableChange M₁ C
  let φ_EM : (E₁.baseChange M₁).toAffine.Point ≃+ (E_tate.baseChange M₁).toAffine.Point :=
    (pointCast (WeierstrassCurve.Affine.baseChange_self (E₁.baseChange M₁).toAffine).symm).trans
      (e_C.symm.trans
        ((pointCast (congrArg (fun W : WeierstrassCurve M₁ ↦ (W.baseChange M₁).toAffine) hC)).trans
          (pointCast (WeierstrassCurve.Affine.baseChange_self (E_tate.baseChange M₁).toAffine))))
  let e_tor_EM := torsionByMapOfPointHom (φ_EM.toAddMonoidHom.comp f_KM) (l : ℤ)
  have he_tor_inj : Function.Injective e_tor_EM := torsionByMapOfPointHom_injective
    (φ_EM.injective.comp ((WeierstrassCurve.Affine.Point.map_injective _).comp
      (pointCast _).injective)) (l : ℤ)
  let h_MN := torsionByMapOfPointHom
    (WeierstrassCurve.Affine.Point.map (W' := E_tate.toAffine) (Algebra.ofId M₁ N)) (l : ℤ)
  have hh_MN_inj : Function.Injective h_MN :=
    torsionByMapOfPointHom_injective (WeierstrassCurve.Affine.Point.map_injective _) (l : ℤ)
  have ⟨_, hle_N⟩ := natCard_torsionBy_le_sq (E_tate.baseChange N) hl.ne_zero
  have _ : Finite (AddSubgroup.torsionBy (E_tate.baseChange M₁).toAffine.Point (l : ℤ)) :=
    Finite.of_injective h_MN hh_MN_inj
  have hcard_M : l ^ 2 ≤
      Nat.card (AddSubgroup.torsionBy (E_tate.baseChange M₁).toAffine.Point (l : ℤ)) := by
    rw [← htors]; exact Nat.card_le_card_of_injective e_tor_EM he_tor_inj
  obtain ⟨Q, hQ⟩ := (hh_MN_inj.bijective_of_nat_card_le (hle_N.trans hcard_M)).2 P₀
  have hfix_P₀ : ∀ σ : Gal(N/M₁),
      TauCeti.torsionByMap (l : ℤ)
        (WeierstrassCurve.Affine.Point.map (W' := E_tate.toAffine)
          (σ.toAlgHom.restrictScalars K₁)).toIntLinearMap P₀ = P₀ := fun σ ↦ by
    apply Subtype.ext
    rw [TauCeti.coe_torsionByMap_apply, ← hQ]
    change WeierstrassCurve.Affine.Point.map (W' := E_tate.toAffine)
        (σ.toAlgHom.restrictScalars K₁)
        (WeierstrassCurve.Affine.Point.map (W' := E_tate.toAffine)
          ((Algebra.ofId M₁ N).restrictScalars K₁) Q.1) =
      WeierstrassCurve.Affine.Point.map (W' := E_tate.toAffine)
        ((Algebra.ofId M₁ N).restrictScalars K₁) Q.1
    have hcomp : ((σ.toAlgHom.restrictScalars K₁).comp ((Algebra.ofId M₁ N).restrictScalars K₁)) =
        (Algebra.ofId M₁ N).restrictScalars K₁ := by
      ext x; exact σ.commutes x
    rw [WeierstrassCurve.Affine.Point.map_map, hcomp]
  have hfix_u : ∀ σ : Gal(N/M₁), σ (u_N : N) = (u_N : N) := fun σ ↦ by
    let σ_K : N ≃ₐ[K₁] N :=
      { σ.toEquiv with
        map_mul' := σ.map_mul', map_add' := σ.map_add',
        commutes' := fun x ↦ by
          change σ (algebraMap K₁ N x) = algebraMap K₁ N x
          rw [IsScalarTower.algebraMap_apply K₁ M₁ N]; exact σ.commutes _ }
    have hcont : @Continuous N N N_N.toUniformSpace.toTopologicalSpace
        N_N.toUniformSpace.toTopologicalSpace (σ.toAlgHom.restrictScalars K₁) :=
      AlgEquiv.continuous_of_valuativeExtension σ_K
    exact congrArg Units.val ((@TauCeti.torsionByMap_tateDivisionPoint_eq_self_iff K₁ N_K1
      (TauCeti.normalizedNormedField_completeSpace K₁)
      (TauCeti.normalizedNormedField_isUltrametricDist K₁) N N_N hNA_KN hC_N hU_N _ q hq l
      (σ.toAlgHom.restrictScalars K₁) hcont u_N hu_N).mp (hfix_P₀ σ))
  have hu_in_M : (u_N : N) ∈ (⊥ : IntermediateField M₁ N) := by
    rw [← IsGalois.fixedField_top (F := M₁) (E := N)]; rintro ⟨σ, _⟩; exact hfix_u σ
  obtain ⟨u_M_val, hu_M_val⟩ := IntermediateField.mem_bot.mp hu_in_M
  let u_M : M₁ˣ := Units.mk0 u_M_val fun h0 ↦ u_N.ne_zero (by rw [← hu_M_val, h0, map_zero])
  refine ⟨u_M, Units.ext ((algebraMap M₁ N).injective ?_)⟩
  have h1 : algebraMap M₁ N (u_M ^ l : M₁ˣ) = (u_N : N) ^ l := by simp [u_M, hu_M_val]
  have h2 : ((Units.map (algebraMap K₁ N : K₁ →* N) q : Nˣ) : N) =
      algebraMap M₁ N ((Units.map (algebraMap K₁ M₁ : K₁ →* M₁) q : M₁ˣ) : M₁) := by
    simp [IsScalarTower.algebraMap_apply K₁ M₁ N]
  rw [h1, ← h2]; exact congrArg Units.val hu_N

private lemma not_allTorsion_of_tate_quadraticTwist
    {K₁ : Type*} [Field K₁] [CharZero K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁] [DecidableEq K₁]
    {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2)
    (q : K₁ˣ) (hq : @Norm.norm K₁ (TauCeti.normalizedNormedField K₁).toNorm (q : K₁) < 1)
    (hcop : (Multiplicative.toAdd (TauCeti.normalizedValuation K₁ q)).natAbs.Coprime l)
    (E₁ : WeierstrassCurve K₁)
    (htors : Nat.card (AddSubgroup.torsionBy E₁.toAffine.Point (l : ℤ)) = l ^ 2)
    (M₁ : Type*) [Field M₁] [Algebra K₁ M₁] [FiniteDimensional K₁ M₁]
    (hdeg : Module.finrank K₁ M₁ ∣ 2)
    (C : WeierstrassCurve.VariableChange M₁)
    (hC : C • E₁.baseChange M₁ =
      (@TauCeti.tateCurveAt K₁ (TauCeti.normalizedNormedField K₁).toNormedCommRing
        (TauCeti.normalizedNormedField_completeSpace K₁)
        (TauCeti.normalizedNormedField_isUltrametricDist K₁) q hq).baseChange M₁) :
    False := by
  obtain ⟨u_M, hu_M⟩ := exists_root_of_tate_splitting hl q hq E₁ htors M₁ C hC
  let _ : ValuativeRel M₁ := TauCeti.algebraicExtensionValuativeRel K₁ M₁
  let _ : TopologicalSpace M₁ := TauCeti.algebraicExtensionNormedFieldTopology K₁ M₁
  have _ : ValuativeExtension K₁ M₁ := TauCeti.algebraicExtension_valuativeExtension K₁ M₁
  have _ : IsNonarchimedeanLocalField M₁ := TauCeti.finiteExtension_isNonarchimedeanLocalField K₁ M₁
  have hval_pow : (TauCeti.normalizedValuation M₁ u_M) ^ l =
      TauCeti.normalizedValuation M₁ (Units.map (algebraMap K₁ M₁ : K₁ →* M₁) q) := by
    rw [← map_pow, hu_M]
  have hdvd_e : l ∣ TauCeti.ramificationIndex K₁ M₁ :=
    TauCeti.dvd_ramificationIndex_of_normalizedValuation_pow_eq hcop hval_pow
  have he_dvd_deg : TauCeti.ramificationIndex K₁ M₁ ∣ Module.finrank K₁ M₁ :=
    ⟨TauCeti.inertiaDegree K₁ M₁, (TauCeti.ramificationIndex_mul_inertiaDegree K₁ M₁).symm⟩
  have hl_dvd_two : l ∣ 2 := hdvd_e.trans (he_dvd_deg.trans hdeg)
  rcases (Nat.dvd_prime Nat.prime_two).mp hl_dvd_two with hl1 | hl2'
  · exact hl.ne_one hl1
  · exact hl2 hl2'

section
open scoped AdicCompletionExtension

/-- For an odd prime `l`, if `E` over `F` has multiplicative reduction at `w`, `l` does not divide
the local minimal discriminant valuation at `w`, and all `l`-torsion points of `E` in `Fbar` are
defined over `K / F`, then `l` divides the relative ramification index `e(u / w)` for every place
`u` of `K` lying over `w`. -/
public theorem prime_dvd_ramificationIdx_of_torsionField
    {F K Fbar : Type*} [Field F] [Field K] [Field Fbar] [NumberField F] [NumberField K]
    [DecidableEq Fbar] [Algebra F K] [Algebra F Fbar] [Algebra K Fbar] [IsScalarTower F K Fbar]
    [IsAlgClosure F Fbar]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (l : ℕ) (hl : l.Prime) (hl2 : l ≠ 2)
    (hK : ∀ x : Fbar, x ∈ E.torsionField Fbar l → x ∈ Set.range (algebraMap K Fbar))
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (hmult : ((E.baseChange F).minimal (Localization.AtPrime w.asIdeal)).HasMultiplicativeReduction
      (Localization.AtPrime w.asIdeal))
    (hndvd : ¬ l ∣ (E.baseChange F).localMinimalDiscriminantValuation
      (Localization.AtPrime w.asIdeal))
    (u : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hu : u.under (𝓞 F) = w) :
    l ∣ Ideal.ramificationIdx u.asIdeal (𝓞 F) := by
  have : u.asIdeal.LiesOver w.asIdeal := (HeightOneSpectrum.under_eq_iff_liesOver).1 hu
  have _ : Finite (𝓞 F ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  have _ : Finite (𝓞 K ⧸ u.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot u.asIdeal u.ne_bot
  let _ : Algebra (w.adicCompletion F) (u.adicCompletion K) :=
    HeightOneSpectrum.adicCompletionExtensionAlgebra F K w u
  have hVE_FK : ValuativeExtension (w.adicCompletion F) (u.adicCompletion K) :=
    HeightOneSpectrum.completionValuativeExtension w u
  let F₁ := w.adicCompletion F
  let K₁ := u.adicCompletion K
  let _ : Algebra F K₁ := ((algebraMap K K₁).comp (algebraMap F K)).toAlgebra
  have _ : IsScalarTower F K K₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower F F₁ K₁ := IsScalarTower.of_algebraMap_eq fun x ↦ by
    dsimp only [F₁, K₁]
    rw [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
    exact (HeightOneSpectrum.adicCompletionExtension_coe F K w u x).symm
  have _ : CharZero F₁ := charZero_of_injective_algebraMap (algebraMap F F₁).injective
  have _ : CharZero K₁ := charZero_of_injective_algebraMap (algebraMap K K₁).injective
  let _ : DecidableEq K₁ := Classical.decEq _
  by_contra hndvd_e
  have hram_eq : TauCeti.ramificationIndex F₁ K₁ = Ideal.ramificationIdx u.asIdeal (𝓞 F) :=
    HeightOneSpectrum.ramificationIndex_adicCompletion w u
  have hndvd_ram : ¬ l ∣ TauCeti.ramificationIndex F₁ K₁ := by rwa [hram_eq]
  let R := Localization.AtPrime w.asIdeal
  obtain ⟨hj_ne0, hpos_val, hj_ord⟩ := ord_j_eq_neg_localMinimalDiscriminantValuation E w hmult
  let j_F1 : F₁ := algebraMap F F₁ E.j
  have hjF1_ne : j_F1 ≠ 0 := (map_ne_zero_iff _ (algebraMap F F₁).injective).mpr hj_ne0
  have hnormVal_F1 :
      Multiplicative.toAdd (TauCeti.normalizedValuation F₁ (Units.mk0 j_F1 hjF1_ne)) =
        (w.valuation F).ord E.j := by
    have h1 : (TauCeti.normalizedValuation F₁ (Units.mk0 j_F1 hjF1_ne) :
        WithZero (Multiplicative ℤ)) = (Valued.v j_F1)⁻¹ := by
      rw [← TauCeti.normalizedValuationWithZero_coe]
      exact HeightOneSpectrum.normalizedValuationWithZero_adicCompletion w j_F1
    have hv : Valued.v j_F1 = w.valuation F E.j := by
      rw [show j_F1 = HeightOneSpectrum.adicCompletion.ofCompletion
          (WithVal.toVal (w.valuation F) E.j) from rfl,
        HeightOneSpectrum.adicCompletion.valued_ofCompletion_apply,
        Valued.valuedCompletion_apply, WithVal.valued_toVal]
    rw [hv] at h1
    have hlog := congrArg WithZero.log h1
    rw [WithZero.log_inv, ← Valuation.ord_def] at hlog
    exact hlog
  let E₁ := E.baseChange K₁
  have _ : E₁.IsElliptic := inferInstance
  have hj_K1_eq : E₁.j = algebraMap F₁ K₁ j_F1 := by
    change (E.map (algebraMap F K₁)).j = algebraMap F₁ K₁ (algebraMap F F₁ E.j)
    rw [WeierstrassCurve.map_j, IsScalarTower.algebraMap_apply F F₁ K₁]
  have hjK1_ne : E₁.j ≠ 0 := by
    rw [hj_K1_eq]
    exact (map_ne_zero_iff _ (algebraMap F₁ K₁).injective).mpr hjF1_ne
  have hnormVal_K1 :
      Multiplicative.toAdd (TauCeti.normalizedValuation K₁ (Units.mk0 E₁.j hjK1_ne)) =
        (TauCeti.ramificationIndex F₁ K₁ : ℤ) *
          (-((E.baseChange F).localMinimalDiscriminantValuation R : ℤ)) := by
    have hunit : Units.mk0 E₁.j hjK1_ne =
        Units.map (algebraMap F₁ K₁ : F₁ →* K₁) (Units.mk0 j_F1 hjF1_ne) :=
      Units.ext hj_K1_eq
    have hta := @TauCeti.toAdd_normalizedValuation_algebraMap F₁ K₁ _ _ _ _ _ _ _ _ _ hVE_FK
      (Units.mk0 j_F1 hjF1_ne)
    rw [hunit, hta, hnormVal_F1, hj_ord]
  let N_K1 : NormedField K₁ := TauCeti.normalizedNormedField K₁
  have hj_gt : 1 < @Norm.norm K₁ N_K1.toNorm E₁.j := by
    change 1 < ((TauCeti.normalizedAbsoluteValue K₁ E₁.j : ℚ≥0) : ℝ)
    rw [TauCeti.normalizedAbsoluteValue_apply_ne_zero E₁.j hjK1_ne]
    have hcard_gt : 1 < Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K₁).integer) :=
      Finite.one_lt_card
    have hbase : 1 <
        (Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K₁).integer) : ℝ) := by
      exact_mod_cast hcard_gt
    have hexp_pos : 0 < -Multiplicative.toAdd
        (TauCeti.normalizedValuation K₁ (Units.mk0 E₁.j hjK1_ne)) := by
      rw [hnormVal_K1]
      have hram_pos : 0 < (TauCeti.ramificationIndex F₁ K₁ : ℤ) := by
        rw [hram_eq]; exact_mod_cast Ideal.ramificationIdx_pos (𝓞 F) u.asIdeal
      have hval_pos : 0 < ((E.baseChange F).localMinimalDiscriminantValuation R : ℤ) := by
        exact_mod_cast hpos_val
      nlinarith
    have hpow_gt : 1 < (Nat.card
        (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K₁).integer) : ℝ) ^
        (-Multiplicative.toAdd (TauCeti.normalizedValuation K₁ (Units.mk0 E₁.j hjK1_ne))) :=
      one_lt_zpow₀ hbase hexp_pos
    simpa using hpow_gt
  have hC_K1 := TauCeti.normalizedNormedField_completeSpace K₁
  have hU_K1 := TauCeti.normalizedNormedField_isUltrametricDist K₁
  have hj1728 : E₁.j ≠ 1728 := by
    have h1728_int : (1728 : K₁) ∈ (ValuativeRel.valuation K₁).integer :=
      natCast_mem (ValuativeRel.valuation K₁).integer 1728
    rw [TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one] at h1728_int
    have hnorm1728 : @Norm.norm K₁ N_K1.toNorm (1728 : K₁) ≤ 1 := by
      change ((TauCeti.normalizedAbsoluteValue K₁ 1728 : ℚ≥0) : ℝ) ≤ 1
      exact_mod_cast h1728_int
    intro h1728; rw [h1728] at hj_gt; linarith
  let q : K₁ˣ := @TauCeti.tateParameterOfJ K₁ N_K1 hC_K1 hU_K1 E₁.j hj_gt
  have hq : @Norm.norm K₁ N_K1.toNorm (q : K₁) < 1 :=
    @TauCeti.norm_tateParameterOfJ_lt_one K₁ N_K1 hC_K1 hU_K1 E₁.j hj_gt
  let E_tate := @TauCeti.tateCurveAt K₁ N_K1.toNormedCommRing hC_K1 hU_K1 q hq
  have _ : E_tate.IsElliptic :=
    @TauCeti.isElliptic_tateCurveAt K₁ N_K1.toNormedCommRing hC_K1 hU_K1 q hq
  have hj_tate_eq : E_tate.j = E₁.j :=
    @TauCeti.j_tateCurveAt_tateParameterOfJ K₁ N_K1 hC_K1 hU_K1 E₁.j hj_gt
  have hnorm_q : @Norm.norm K₁ N_K1.toNorm (q : K₁) = (@Norm.norm K₁ N_K1.toNorm E₁.j)⁻¹ :=
    @TauCeti.norm_tateParameterOfJ K₁ N_K1 hC_K1 hU_K1 E₁.j hj_gt
  have hord_q : Multiplicative.toAdd (TauCeti.normalizedValuation K₁ q) =
      -Multiplicative.toAdd (TauCeti.normalizedValuation K₁ (Units.mk0 E₁.j hjK1_ne)) := by
    have h1 := TauCeti.normalizedAbsoluteValue_apply_ne_zero (q : K₁) q.ne_zero
    have h2 := TauCeti.normalizedAbsoluteValue_apply_ne_zero E₁.j hjK1_ne
    have hq_nn : TauCeti.normalizedAbsoluteValue K₁ (q : K₁) =
        (TauCeti.normalizedAbsoluteValue K₁ E₁.j)⁻¹ := by
      change ((TauCeti.normalizedAbsoluteValue K₁ (q : K₁) : ℚ≥0) : ℝ) =
        ((TauCeti.normalizedAbsoluteValue K₁ E₁.j : ℚ≥0) : ℝ)⁻¹ at hnorm_q
      rw [← NNRat.cast_inv] at hnorm_q
      exact NNRat.cast_injective hnorm_q
    rw [h1, h2, ← zpow_neg] at hq_nn
    have hbase : 1 <
        (Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K₁).integer) : ℝ) := by
      exact_mod_cast (Finite.one_lt_card :
        1 < Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K₁).integer))
    have hreal :
        ((Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K₁).integer) : ℝ) ^
          (-Multiplicative.toAdd
            (TauCeti.normalizedValuation K₁ (Units.mk0 (q : K₁) q.ne_zero)))) =
        ((Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K₁).integer) : ℝ) ^
          (-(-Multiplicative.toAdd
            (TauCeti.normalizedValuation K₁ (Units.mk0 E₁.j hjK1_ne))))) := by
      simpa using congrArg (NNRat.cast (K := ℝ)) hq_nn
    have hexp := StrictMono.injective (zpow_right_strictMono₀ hbase) hreal
    simp only [Units.mk0_val, neg_neg] at hexp
    omega
  have hcop_q : (Multiplicative.toAdd (TauCeti.normalizedValuation K₁ q)).natAbs.Coprime l := by
    have hval_q : Multiplicative.toAdd (TauCeti.normalizedValuation K₁ q) =
        ((TauCeti.ramificationIndex F₁ K₁ *
          (E.baseChange F).localMinimalDiscriminantValuation R : ℕ) : ℤ) := by
      rw [hord_q, hnormVal_K1]
      push_cast
      ring
    rw [hval_q, Int.natAbs_natCast]
    exact (hl.coprime_iff_not_dvd.mpr fun hd ↦ by
      rcases hl.dvd_mul.mp hd with hd1 | hd2
      · exact hndvd_ram hd1
      · exact hndvd hd2).symm
  let _ : DecidableEq K := Classical.decEq _
  have htors_K : Nat.card (AddSubgroup.torsionBy (E.baseChange K).toAffine.Point (l : ℤ)) =
      l ^ 2 := by
    let f_KF := WeierstrassCurve.Affine.Point.map (W' := E.toAffine)
      (IsScalarTower.toAlgHom F K Fbar)
    have hf_inj : Function.Injective f_KF := WeierstrassCurve.Affine.Point.map_injective _
    let hmap : AddSubgroup.torsionBy (E.baseChange K).toAffine.Point (l : ℤ) →+
        E.torsionSubgroup Fbar l := torsionByMapOfPointHom f_KF (l : ℤ)
    have hinj : Function.Injective hmap := torsionByMapOfPointHom_injective hf_inj (l : ℤ)
    have hsurj : Function.Surjective hmap := by
      intro ⟨P, hP⟩
      cases P with
      | zero => exact ⟨0, Subtype.ext (map_zero f_KF)⟩
      | some x y hns =>
        obtain ⟨x₀, hx₀⟩ := hK x (E.x_mem_torsionField_of_mem_torsionSubgroup hP)
        obtain ⟨y₀, hy₀⟩ := hK y (E.y_mem_torsionField_of_mem_torsionSubgroup hP)
        have hns₀ : (E.baseChange K).toAffine.Nonsingular x₀ y₀ := by
          have hinjKF := (algebraMap K Fbar).injective
          have hns_map : (E.baseChange Fbar).toAffine.Nonsingular
              (algebraMap K Fbar x₀) (algebraMap K Fbar y₀) := by
            simpa [hx₀, hy₀] using hns
          rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
            at hns_map ⊢
          simpa [IsScalarTower.algebraMap_apply F K Fbar, ← map_ofNat (algebraMap K Fbar),
            ← map_pow, ← map_mul, ← map_add, ← map_neg, ← map_sub, hinjKF.eq_iff] using hns_map
        have hpt : f_KF (WeierstrassCurve.Affine.Point.some x₀ y₀ hns₀) =
            WeierstrassCurve.Affine.Point.some x y hns := by
          simp [f_KF, WeierstrassCurve.Affine.Point.map_some, hx₀, hy₀]
        refine ⟨⟨WeierstrassCurve.Affine.Point.some x₀ y₀ hns₀,
          AddSubgroup.torsionBy.nsmul_iff.mpr (hf_inj ?_)⟩, Subtype.ext hpt⟩
        have hlP : l • WeierstrassCurve.Affine.Point.some x y hns = 0 :=
          (WeierstrassCurve.mem_torsionSubgroup_iff).mp hP
        rw [map_nsmul, map_zero, hpt, hlP]
    have hcard_bar : Nat.card (E.torsionSubgroup Fbar l) = l ^ 2 := by
      have : IsAlgClosed Fbar := IsAlgClosure.isAlgClosed F
      have : CharZero Fbar := charZero_of_injective_algebraMap (algebraMap F Fbar).injective
      have h := WeierstrassCurve.natCard_tateModuleLevel (E.baseChange Fbar)
        (Nat.cast_ne_zero.mpr hl.ne_zero) 1
      simp only [TauCeti.TateModuleLevel, pow_one] at h
      rw [WeierstrassCurve.torsionSubgroup_def]
      convert h
    rw [← hcard_bar]
    exact Nat.card_congr (Equiv.ofBijective hmap ⟨hinj, hsurj⟩)
  have htors_K1 : Nat.card (AddSubgroup.torsionBy E₁.toAffine.Point (l : ℤ)) = l ^ 2 := by
    let h_KK1 := torsionByMapOfPointHom
      (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (IsScalarTower.toAlgHom F K K₁)) (l : ℤ)
    have hh_KK1_inj : Function.Injective h_KK1 :=
      torsionByMapOfPointHom_injective (WeierstrassCurve.Affine.Point.map_injective _) (l : ℤ)
    obtain ⟨_, hle⟩ := natCard_torsionBy_le_sq E₁ hl.ne_zero
    have hge : l ^ 2 ≤ Nat.card (AddSubgroup.torsionBy E₁.toAffine.Point (l : ℤ)) := by
      rw [← htors_K]
      exact Nat.card_le_card_of_injective h_KK1 hh_KK1_inj
    omega
  rcases WeierstrassCurve.exists_smul_eq_or_exists_smul_eq_quadraticTwist_of_j_eq
      E_tate (Ω := SeparableClosure K₁) (hj_tate_eq ▸ hjK1_ne) (hj_tate_eq ▸ hj1728)
      E₁ hj_tate_eq.symm with
      ⟨C, hC⟩ | ⟨L, hquad, C, hC⟩
  · exact not_allTorsion_of_tate_quadraticTwist hl hl2 q hq hcop_q E₁ htors_K1 K₁
      (by simp) C (by simpa [WeierstrassCurve.map_id] using hC)
  · have _ : FiniteDimensional K₁ L :=
      Module.finite_of_finrank_pos
        (by rw [Algebra.IsQuadraticExtension.finrank_eq_two K₁ L]; norm_num)
    obtain ⟨C', hC'⟩ := WeierstrassCurve.exists_smul_quadraticTwist_baseChange_eq L E_tate
    exact not_allTorsion_of_tate_quadraticTwist hl hl2 q hq hcop_q E₁ htors_K1 L
      (by rw [Algebra.IsQuadraticExtension.finrank_eq_two K₁ L])
      (C' * C.map (algebraMap K₁ L)) (by
        rw [mul_smul,
          show C.map (algebraMap K₁ L) • E₁.baseChange L = (C • E₁).baseChange L from
            WeierstrassCurve.map_variableChange E₁ C (algebraMap K₁ L), hC, hC'])

end

/-- Combined `2 * l` ramification divisibility along `u ∣ v` in `K / F / F₀`. -/
public theorem two_mul_prime_dvd_ramificationIdx_mul_localQOrder
    {F₀ F K Fbar : Type*} [Field F₀] [Field F] [Field K] [Field Fbar]
    [NumberField F₀] [NumberField F] [NumberField K] [DecidableEq Fbar]
    [Algebra F₀ F] [Algebra F K] [Algebra F₀ K] [IsScalarTower F₀ F K]
    [Algebra F Fbar] [Algebra K Fbar] [IsScalarTower F K Fbar] [IsAlgClosure F Fbar]
    [IsGalois F₀ F]
    (E : WeierstrassCurve F) [E.IsElliptic] (j₀ : F₀) (hj₀ : algebraMap F₀ F j₀ = E.j)
    (l : ℕ) (hl : l.Prime) (hl2 : l ≠ 2)
    (h2 : E.AllTorsionDefinedOver Fbar 2)
    (hK : ∀ x : Fbar, x ∈ E.torsionField Fbar l → x ∈ Set.range (algebraMap K Fbar))
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F₀))
    (u : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (huv : u.under (𝓞 F₀) = v)
    (hmult :
      ((E.baseChange F).minimal
        (Localization.AtPrime (u.under (𝓞 F)).asIdeal)).HasMultiplicativeReduction
        (Localization.AtPrime (u.under (𝓞 F)).asIdeal))
    (hndvd : ¬ l ∣ localQOrder j₀ v) (hcop : (Module.finrank F₀ F).Coprime l) :
    2 * l ∣ Ideal.ramificationIdx u.asIdeal (𝓞 F₀) * localQOrder j₀ v := by
  let w := u.under (𝓞 F)
  have _ : u.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  have hwv : w.under (𝓞 F₀) = v := ringOfIntegers_under_trans huv
  have _ : w.asIdeal.LiesOver v.asIdeal := (HeightOneSpectrum.under_eq_iff_liesOver).1 hwv
  have htower : Ideal.ramificationIdx u.asIdeal (𝓞 F₀) =
      Ideal.ramificationIdx w.asIdeal (𝓞 F₀) * Ideal.ramificationIdx u.asIdeal (𝓞 F) :=
    ramificationIdx_tower_ringOfIntegers v.asIdeal w.asIdeal u.asIdeal v.ne_bot w.ne_bot
  have hq_eq :=
    (ramificationIdx_mul_localQOrder_eq_localMinimalDiscriminantValuation E j₀ hj₀ v w hwv hmult).2
  have heven : 2 ∣ Ideal.ramificationIdx w.asIdeal (𝓞 F₀) * localQOrder j₀ v :=
    hq_eq ▸ even_localMinimalDiscriminantValuation_of_allTorsionDefinedOver_two E h2 w
  have hdvd_2 : 2 ∣ Ideal.ramificationIdx u.asIdeal (𝓞 F₀) * localQOrder j₀ v :=
    heven.trans (mul_dvd_mul_right ⟨Ideal.ramificationIdx u.asIdeal (𝓞 F), htower⟩ _)
  have hw_dvd_deg : Ideal.ramificationIdx w.asIdeal (𝓞 F₀) ∣ Module.finrank F₀ F := by
    have hgal := Ideal.ramificationIdxIn_mul_inertiaDegIn_mul_ncard_primesOver
      (𝓞 F₀) F₀ F (𝓞 F) v.asIdeal
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx_of_isGalois
      (𝓞 F₀) F₀ F (𝓞 F) v.asIdeal w.asIdeal] at hgal
    exact ⟨v.asIdeal.inertiaDegIn (𝓞 F) * (v.asIdeal.primesOver (𝓞 F)).ncard,
      by rw [← mul_assoc, hgal]⟩
  have hndvd_ew : ¬ l ∣ Ideal.ramificationIdx w.asIdeal (𝓞 F₀) := fun hd ↦
    hl.not_dvd_one (by simpa [hcop] using Nat.dvd_gcd (hd.trans hw_dvd_deg) (dvd_refl l))
  have hndvd_min : ¬ l ∣
      (E.baseChange F).localMinimalDiscriminantValuation (Localization.AtPrime w.asIdeal) := by
    rw [← hq_eq]
    intro hd
    rcases hl.dvd_mul.mp hd with hd1 | hd2 <;> [exact hndvd_ew hd1; exact hndvd hd2]
  have hdvd_lu : l ∣ Ideal.ramificationIdx u.asIdeal (𝓞 F) :=
    prime_dvd_ramificationIdx_of_torsionField E l hl hl2 hK w hmult hndvd_min u rfl
  have hdvd_l : l ∣ Ideal.ramificationIdx u.asIdeal (𝓞 F₀) * localQOrder j₀ v :=
    hdvd_lu.trans (dvd_trans ⟨Ideal.ramificationIdx w.asIdeal (𝓞 F₀), by rw [htower, mul_comm]⟩
      (dvd_mul_right _ _))
  have hcop2l : Nat.Coprime 2 l := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦ by
    rcases (Nat.dvd_prime hl).mp hd with h1 | h2' <;> [omega; exact hl2 h2'.symm]
  exact hcop2l.mul_dvd_of_dvd_of_dvd hdvd_2 hdvd_l

end EllipticLocalArithmetic

/-! ### 4. Initial $\Theta$-Structures, Rational-Moduli Types, and Admissibility -/

/-- Arithmetic-geometric carrier encoding a $\mu_6$-initial $\Theta$-structure associated with a
semi-stable elliptic curve $E$ over a number field $F$ with field of moduli $F_{\mathrm{mod}}$,
$l$-torsion field $K$, and odd prime $l \ge 5$. -/
public structure InitialThetaStructure where
  /-- Base number field $F$. -/
  F : Type u
  [fieldF : Field F]
  [numberFieldF : NumberField F]
  /-- Algebraic closure $\overline{F}$ of $F$. -/
  Fbar : Type u
  [fieldFbar : Field Fbar]
  [decidableEqFbar : DecidableEq Fbar]
  [algebraFFbar : Algebra F Fbar]
  [isAlgClosureFbar : IsAlgClosure F Fbar]
  /-- Elliptic curve $E$ defined over $F$. -/
  E : WeierstrassCurve F
  [isEllipticE : E.IsElliptic]
  /-- Odd prime level $l \ge 5$. -/
  l : ℕ
  l_prime : l.Prime
  five_le_l : 5 ≤ l
  /-- Field of moduli $F_{\mathrm{mod}} \subseteq F$. -/
  modField : Type u
  [fieldFmod : Field modField]
  [numberFieldFmod : NumberField modField]
  [algebraFmodF : Algebra modField F]
  /-- Generator $j_0 = j(E) \in F_{\mathrm{mod}}$ of the field of moduli over $\mathbb{Q}$. -/
  j₀ : modField
  /-- The $l$-torsion number field $K = F(E[l])$ realized inside $\overline{F}$. -/
  K : Type u
  [fieldK : Field K]
  [numberFieldK : NumberField K]
  [algebraFK : Algebra F K]
  [algebraFmodK : Algebra modField K]
  [isScalarTowerModFK : IsScalarTower modField F K]
  [algebraKFbar : Algebra K Fbar]
  [isScalarTowerFKFbar : IsScalarTower F K Fbar]
  /-- Nonempty finite set of nonarchimedean bad places
  $\mathbb{V}_{\mathrm{mod}}^{\mathrm{bad}}$. -/
  badPlaces : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 modField))
  /-- Section $\eta : \mathbb{V}(F_{\mathrm{mod}}) \to \mathbb{V}(K)$ of the restriction
  map on Arakelov places. -/
  placeSection : NumberField.ArakelovPlace modField → NumberField.ArakelovPlace K
  /-- Presence of $\sqrt{-1} \in F$. -/
  has_sqrt_neg_one : ∃ i : F, i ^ 2 = -1
  /-- Semi-stability of $E$ over $\mathcal{O}_F$. -/
  semistable : E.IsSemistable (𝓞 F)
  /-- Rationality of all $6$-torsion points of $E$ over $F$. -/
  six_torsion_defined : E.AllTorsionDefinedOver Fbar 6
  /-- Galois condition on $F / F_{\mathrm{mod}}$. -/
  isGalois_mod : IsGalois modField F
  /-- Degree $[F : F_{\mathrm{mod}}]$ is coprime to $l$. -/
  finrank_mod_coprime_l : (Module.finrank modField F).Coprime l
  /-- The $j$-invariant of $E$ descends to and generates $F_{\mathrm{mod}}$ over $\mathbb{Q}$, i.e.,
  $F_{\mathrm{mod}} = \mathbb{Q}(j(E))$. -/
  j_in_moduli :
    let _ := numberFieldFmod
    algebraMap modField F j₀ = E.j ∧
      IntermediateField.adjoin ℚ ({j₀} : Set modField) = ⊤
  /-- Identification of $K$ inside $\overline{F}$ with the $l$-torsion field $F(E[l])$. -/
  torsionField_spec :
    ∀ x : Fbar, x ∈ E.torsionField Fbar l ↔ x ∈ Set.range (algebraMap K Fbar)
  /-- Nonemptiness of $\mathbb{V}_{\mathrm{mod}}^{\mathrm{bad}}$. -/
  badPlaces_nonempty : badPlaces.Nonempty
  /-- Bad multiplicative reduction at every place of $F$ lying over `badPlaces`. -/
  badPlaces_multiplicative :
    ∀ v ∈ badPlaces, ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      w.under (𝓞 modField) = v →
        ((E.baseChange F).minimal (Localization.AtPrime w.asIdeal)).HasMultiplicativeReduction
          (Localization.AtPrime w.asIdeal)
  /-- Residue characteristics at `badPlaces` are coprime to $l$. -/
  badPlaces_coprime_l : ∀ v ∈ badPlaces, ¬ (l : 𝓞 modField) ∈ v.asIdeal
  /-- Non-divisibility of local $q$-parameter orders by $l$ on `badPlaces`. -/
  badPlaces_qParam_not_dvd_l : ∀ v ∈ badPlaces, ¬ l ∣ localQOrder j₀ v
  /-- The image of the mod-$l$ Galois representation of $E$ contains
  $\mathrm{SL}_2(\mathbb{F}_l)$. -/
  modL_contains_SL2 :
    let _ : Fact l.Prime := ⟨l_prime⟩
    E.ModLGaloisRepContainsSL2 Fbar l
  /-- Compatibility of `placeSection` with restriction of Arakelov places. -/
  placeSection_liesOver : ∀ v, (placeSection v).LiesOver modField v

attribute [instance] InitialThetaStructure.fieldF InitialThetaStructure.numberFieldF
  InitialThetaStructure.fieldFbar InitialThetaStructure.decidableEqFbar
  InitialThetaStructure.algebraFFbar InitialThetaStructure.isAlgClosureFbar
  InitialThetaStructure.isEllipticE InitialThetaStructure.fieldFmod
  InitialThetaStructure.numberFieldFmod InitialThetaStructure.algebraFmodF
  InitialThetaStructure.fieldK InitialThetaStructure.numberFieldK
  InitialThetaStructure.algebraFK InitialThetaStructure.algebraFmodK
  InitialThetaStructure.isScalarTowerModFK InitialThetaStructure.algebraKFbar
  InitialThetaStructure.isScalarTowerFKFbar

namespace InitialThetaStructure

/-- `D.l` is an odd prime. -/
public theorem l_odd (D : InitialThetaStructure) : Odd D.l :=
  D.l_prime.odd_of_ne_two (by have := D.five_le_l; omega)

/-- Local Tate $q$-parameter order $v(q_v)$ at nonarchimedean places of $F_{\mathrm{mod}}$,
supported on `D.badPlaces`. -/
@[expose]
public noncomputable def qParam (D : InitialThetaStructure)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.modField)) : ℕ :=
  let _ := Classical.propDecidable
  if v ∈ D.badPlaces then localQOrder D.j₀ v else 0

/-- Unfolding lemma for `InitialThetaStructure.qParam`. -/
public theorem qParam_def (D : InitialThetaStructure)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.modField))
    [Decidable (v ∈ D.badPlaces)] :
    D.qParam v = if v ∈ D.badPlaces then localQOrder D.j₀ v else 0 := by
  simp only [qParam]
  split_ifs <;> rfl

/-- Outside `D.badPlaces`, `D.qParam v = 0`. -/
public theorem qParam_eq_zero_of_notMem (D : InitialThetaStructure)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.modField)} (hv : v ∉ D.badPlaces) :
    D.qParam v = 0 := by
  classical
  simp [qParam, hv]

/-- Over `D.badPlaces`, `D.qParam v` is strictly positive, not divisible by `D.l`, and satisfies
`e(w / v) * D.qParam v = localMinimalDiscriminantValuation w (E.baseChange F)`. -/
public theorem qParam_spec (D : InitialThetaStructure)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.modField)} (hv : v ∈ D.badPlaces) :
    0 < D.qParam v ∧ ¬ D.l ∣ D.qParam v ∧
      ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 D.F), w.under (𝓞 D.modField) = v →
        Ideal.ramificationIdx w.asIdeal (𝓞 D.modField) * D.qParam v =
          (D.E.baseChange D.F).localMinimalDiscriminantValuation
            (Localization.AtPrime w.asIdeal) := by
  have hq : D.qParam v = localQOrder D.j₀ v := by classical simp [qParam, hv]
  rw [hq]
  have hspec : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 D.F), w.under (𝓞 D.modField) = v →
      0 < localQOrder D.j₀ v ∧
        Ideal.ramificationIdx w.asIdeal (𝓞 D.modField) * localQOrder D.j₀ v =
          (D.E.baseChange D.F).localMinimalDiscriminantValuation
            (Localization.AtPrime w.asIdeal) := fun w hw ↦
    ramificationIdx_mul_localQOrder_eq_localMinimalDiscriminantValuation D.E D.j₀
      D.j_in_moduli.1 v w hw (D.badPlaces_multiplicative v hv w hw)
  have hker : RingHom.ker (algebraMap (𝓞 D.modField) (𝓞 D.F)) ≤ v.asIdeal := fun x hx ↦ by
    have hx0 : x = 0 := (FaithfulSMul.algebraMap_injective _ _)
      ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
    simp [hx0]
  obtain ⟨P, hP_max, hP_under⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 D.F)
    v.asIdeal hker
  have hP_over : P.LiesOver v.asIdeal := ⟨hP_under.symm⟩
  have hP_ne_bot : P ≠ ⊥ := fun hbot ↦ v.ne_bot <| by
    have h := hP_over.over; rwa [hbot, Ideal.under_bot] at h
  let w0 : IsDedekindDomain.HeightOneSpectrum (𝓞 D.F) := ⟨P, hP_max.isPrime, hP_ne_bot⟩
  refine ⟨(hspec w0 ((HeightOneSpectrum.under_eq_iff_liesOver).2 hP_over)).1,
    D.badPlaces_qParam_not_dvd_l v hv, fun w hw ↦ (hspec w hw).2⟩

/-- Divisibility `2 * D.l ∣ e(u / v) * D.qParam v` for every nonarchimedean place `v` of
`D.modField` whose section image `η(v)` is a nonarchimedean place `u` of `D.K`. -/
public theorem section_two_mul_l_dvd_qParam (D : InitialThetaStructure)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.modField))
    (u : IsDedekindDomain.HeightOneSpectrum (𝓞 D.K))
    (hu : D.placeSection (NumberField.ArakelovPlace.nonarch v) =
      NumberField.ArakelovPlace.nonarch u) :
    2 * D.l ∣ Ideal.ramificationIdx u.asIdeal (𝓞 D.modField) * D.qParam v := by
  by_cases hv : v ∈ D.badPlaces
  · have hq : D.qParam v = localQOrder D.j₀ v := by classical simp [qParam, hv]
    have hLies_arch := D.placeSection_liesOver (NumberField.ArakelovPlace.nonarch v)
    rw [hu, NumberField.ArakelovPlace.liesOver_nonarch_nonarch] at hLies_arch
    have _ : IsGalois D.modField D.F := D.isGalois_mod
    rw [hq]
    exact two_mul_prime_dvd_ramificationIdx_mul_localQOrder D.E D.j₀ D.j_in_moduli.1
      D.l D.l_prime (by have := D.five_le_l; omega) (D.six_torsion_defined.of_dvd (by decide))
      (fun x hx ↦ (D.torsionField_spec x).mp hx) v u hLies_arch
      (D.badPlaces_multiplicative v hv (u.under (𝓞 D.F)) (ringOfIntegers_under_trans hLies_arch))
      (D.badPlaces_qParam_not_dvd_l v hv) D.finrank_mod_coprime_l
  · rw [D.qParam_eq_zero_of_notMem hv, mul_zero]; exact dvd_zero _

/-- The $\mathbb{R}$-arithmetic divisor
$\mathfrak{q} = \sum_{v \in \mathbb{V}_{\mathrm{mod}}^{\mathrm{bad}}} v(q_v) \cdot v$
on $F_{\mathrm{mod}}$. -/
@[expose]
public noncomputable def qDivisor (D : InitialThetaStructure) :
    NumberField.ArithmeticDivisor D.modField :=
  localParameterDivisor D.badPlaces D.qParam

/-- Unfolding lemma for `InitialThetaStructure.qDivisor`. -/
public theorem qDivisor_def (D : InitialThetaStructure) :
    D.qDivisor = localParameterDivisor D.badPlaces D.qParam :=
  rfl

/-- Coefficient of a nonarchimedean place in `D.qDivisor`. -/
@[simp]
public theorem qDivisor_apply_nonarch (D : InitialThetaStructure)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.modField))
    [DecidablePred (· ∈ D.badPlaces)] :
    D.qDivisor (NumberField.ArakelovPlace.nonarch v) =
      if v ∈ D.badPlaces then (D.qParam v : ℝ) else 0 :=
  localParameterDivisor_apply_nonarch D.badPlaces D.qParam v

/-- Archimedean places have zero coefficient in `D.qDivisor`. -/
@[simp]
public theorem qDivisor_apply_arch (D : InitialThetaStructure)
    (v : NumberField.InfinitePlace D.modField) :
    D.qDivisor (NumberField.ArakelovPlace.arch v) = 0 :=
  localParameterDivisor_apply_arch D.badPlaces D.qParam v

/-- The normalized Arakelov degree
$\log(\mathfrak{q}) = \underline{\deg}_{F_{\mathrm{mod}}}(\mathfrak{q})$. -/
@[expose]
public noncomputable def logQ (D : InitialThetaStructure) : ℝ :=
  localParameterLogHeight D.badPlaces D.qParam

/-- Unfolding lemma for `InitialThetaStructure.logQ`. -/
public theorem logQ_def (D : InitialThetaStructure) :
    D.logQ = localParameterLogHeight D.badPlaces D.qParam :=
  rfl

/-- Explicit sum formula for `D.logQ`. -/
public theorem logQ_eq_sum (D : InitialThetaStructure) :
    D.logQ =
      (∑ v ∈ D.badPlaces, (D.qParam v : ℝ) * Real.log (v.asIdeal.absNorm : ℝ)) /
        (Module.finrank ℚ D.modField : ℝ) :=
  localParameterLogHeight_eq_sum D.badPlaces D.qParam

/-- `D.logQ` is strictly positive because `D.badPlaces` is nonempty and `0 < D.qParam v` on
`D.badPlaces`. -/
public theorem logQ_pos (D : InitialThetaStructure) : 0 < D.logQ :=
  localParameterLogHeight_pos D.badPlaces_nonempty fun _ hv ↦ (D.qParam_spec hv).1

/-- Absolute ramification index $e_v$ of the chosen place $\eta(v)$ of $K$ over $\mathbb{Z}$
(equal to $1$ if $\eta(v)$ is archimedean). -/
@[expose]
public noncomputable def sectionRamificationIdx (D : InitialThetaStructure)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.modField)) : ℕ :=
  arakelovRamificationIdx D.K (D.placeSection (NumberField.ArakelovPlace.nonarch v))

/-- Unfolding lemma for `InitialThetaStructure.sectionRamificationIdx`. -/
public theorem sectionRamificationIdx_def (D : InitialThetaStructure)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.modField)) :
    D.sectionRamificationIdx v =
      arakelovRamificationIdx D.K (D.placeSection (NumberField.ArakelovPlace.nonarch v)) :=
  rfl

/-- If `D.placeSection (nonarch v) = nonarch u`, then `D.sectionRamificationIdx v` equals
`Ideal.ramificationIdx u.asIdeal ℤ`. -/
@[simp]
public theorem sectionRamificationIdx_eq_of_eq (D : InitialThetaStructure)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.modField)}
    {u : IsDedekindDomain.HeightOneSpectrum (𝓞 D.K)}
    (hu : D.placeSection (NumberField.ArakelovPlace.nonarch v) =
      NumberField.ArakelovPlace.nonarch u) :
    D.sectionRamificationIdx v = Ideal.ramificationIdx u.asIdeal ℤ := by
  rw [sectionRamificationIdx_def, hu, arakelovRamificationIdx_nonarch]

/-- Along a nonarchimedean section image `u = η(v)`, `2 * D.l` divides
`D.sectionRamificationIdx v * D.qParam v`, since `e(u / ℤ) = e(u / v) * e(v / ℤ)`. -/
public theorem two_mul_l_dvd_sectionRamificationIdx_mul_qParam (D : InitialThetaStructure)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.modField)}
    {u : IsDedekindDomain.HeightOneSpectrum (𝓞 D.K)}
    (hu : D.placeSection (NumberField.ArakelovPlace.nonarch v) =
      NumberField.ArakelovPlace.nonarch u) :
    2 * D.l ∣ D.sectionRamificationIdx v * D.qParam v := by
  rw [D.sectionRamificationIdx_eq_of_eq hu]
  exact (D.section_two_mul_l_dvd_qParam v u hu).trans
    (mul_dvd_mul_right (ramificationIdx_under_dvd_ramificationIdx_int (F₀ := D.modField) u)
      (D.qParam v))

/-- Different index $d_v \in \mathbb{Q}$ of the chosen place $\eta(v)$ of $K$ over $\mathbb{Z}$
(equal to $0$ if $\eta(v)$ is archimedean). -/
@[expose]
public noncomputable def sectionDifferentIdx (D : InitialThetaStructure)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.modField)) : ℚ :=
  arakelovDifferentIdx D.K (D.placeSection (NumberField.ArakelovPlace.nonarch v))

/-- Unfolding lemma for `InitialThetaStructure.sectionDifferentIdx`. -/
public theorem sectionDifferentIdx_def (D : InitialThetaStructure)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.modField)) :
    D.sectionDifferentIdx v =
      arakelovDifferentIdx D.K (D.placeSection (NumberField.ArakelovPlace.nonarch v)) :=
  rfl

/-- For a structure whose field of moduli has degree $1$ over $\mathbb{Q}$, predicate asserting
that `D` is of rational-moduli type `(l₀, N, N')`: `[F_mod : ℚ] = 1`, $l_0 = l$, $0 < N$,
$0 < N'$, `N` is the denominator of $j(E)$ (in particular, bad places lie over primes dividing
`N`), and $\log(N') = \log(\mathfrak{q})$. -/
@[expose]
public def IsRatModuliType (D : InitialThetaStructure) (l₀ N N' : ℕ) : Prop :=
  Module.finrank ℚ D.modField = 1 ∧ l₀ = D.l ∧ 0 < N ∧ 0 < N' ∧ Real.log (N' : ℝ) = D.logQ ∧
    (∃ j₀ : ℚ, algebraMap ℚ D.F j₀ = D.E.j ∧ j₀.den = N) ∧
    ∀ (p : ℕ) (hp : p.Prime) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.modField)),
      (NumberField.ArakelovPlace.nonarch v).LiesOver ℚ
        (NumberField.ArakelovPlace.nonarch (@NumberField.ratFinitePlace p ⟨hp⟩)) →
        v ∈ D.badPlaces → p ∣ N

/-- Unfolding lemma for `InitialThetaStructure.IsRatModuliType`. -/
public theorem isRatModuliType_def (D : InitialThetaStructure) (l₀ N N' : ℕ) :
    D.IsRatModuliType l₀ N N' ↔
      Module.finrank ℚ D.modField = 1 ∧ l₀ = D.l ∧ 0 < N ∧ 0 < N' ∧
        Real.log (N' : ℝ) = D.logQ ∧
        (∃ j₀ : ℚ, algebraMap ℚ D.F j₀ = D.E.j ∧ j₀.den = N) ∧
        ∀ (p : ℕ) (hp : p.Prime) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.modField)),
          (NumberField.ArakelovPlace.nonarch v).LiesOver ℚ
            (NumberField.ArakelovPlace.nonarch (@NumberField.ratFinitePlace p ⟨hp⟩)) →
            v ∈ D.badPlaces → p ∣ N :=
  Iff.rfl

/-- Predicate asserting that a structure `D` with rational field of moduli and denominator
parameter `N` admits a ramification dataset `R : NumberTheory.RamificationDataset`, with the
local reduction dichotomy matching whether $p \mid N$ (`HasMultiplicativeReduction` vs.
`HasGoodReduction` at $\eta(v_p)$). -/
@[expose]
public def AdmitsRamificationDataset (D : InitialThetaStructure) (N : ℕ)
    (R : NumberTheory.RamificationDataset) : Prop :=
  Module.finrank ℚ D.modField = 1 ∧ R.basePrime = D.l ∧
    ∀ (p : ℕ) (hp : p.Prime) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.modField)),
      (NumberField.ArakelovPlace.nonarch v).LiesOver ℚ
        (NumberField.ArakelovPlace.nonarch (@NumberField.ratFinitePlace p ⟨hp⟩)) →
        (∀ u : IsDedekindDomain.HeightOneSpectrum (𝓞 D.K),
          D.placeSection (NumberField.ArakelovPlace.nonarch v) =
            NumberField.ArakelovPlace.nonarch u →
          ((¬ p ∣ N ↔
            ((D.E.baseChange D.K).minimal (Localization.AtPrime u.asIdeal)).HasGoodReduction
              (Localization.AtPrime u.asIdeal)) ∧
           (p ∣ N ↔
            ((D.E.baseChange D.K).minimal
              (Localization.AtPrime u.asIdeal)).HasMultiplicativeReduction
              (Localization.AtPrime u.asIdeal)))) ∧
        if p ∈ R.specialPrimes then
          (¬ p ∣ N → D.sectionRamificationIdx v ∈ R.goodIndices p) ∧
            (p ∣ N → D.sectionRamificationIdx v ∈ R.multIndices p)
        else
          (¬ p ∣ N → D.sectionRamificationIdx v = 1) ∧
            (p ∣ N → D.sectionRamificationIdx v ∈ R.genMultIndices)

/-- Unfolding lemma for `InitialThetaStructure.AdmitsRamificationDataset`. -/
public theorem admitsRamificationDataset_def (D : InitialThetaStructure) (N : ℕ)
    (R : NumberTheory.RamificationDataset) :
    D.AdmitsRamificationDataset N R ↔
      Module.finrank ℚ D.modField = 1 ∧ R.basePrime = D.l ∧
        ∀ (p : ℕ) (hp : p.Prime) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.modField)),
          (NumberField.ArakelovPlace.nonarch v).LiesOver ℚ
            (NumberField.ArakelovPlace.nonarch (@NumberField.ratFinitePlace p ⟨hp⟩)) →
            (∀ u : IsDedekindDomain.HeightOneSpectrum (𝓞 D.K),
              D.placeSection (NumberField.ArakelovPlace.nonarch v) =
                NumberField.ArakelovPlace.nonarch u →
              ((¬ p ∣ N ↔
                ((D.E.baseChange D.K).minimal (Localization.AtPrime u.asIdeal)).HasGoodReduction
                  (Localization.AtPrime u.asIdeal)) ∧
               (p ∣ N ↔
                ((D.E.baseChange D.K).minimal
                  (Localization.AtPrime u.asIdeal)).HasMultiplicativeReduction
                  (Localization.AtPrime u.asIdeal)))) ∧
            if p ∈ R.specialPrimes then
              (¬ p ∣ N → D.sectionRamificationIdx v ∈ R.goodIndices p) ∧
                (p ∣ N → D.sectionRamificationIdx v ∈ R.multIndices p)
            else
              (¬ p ∣ N → D.sectionRamificationIdx v = 1) ∧
                (p ∣ N → D.sectionRamificationIdx v ∈ R.genMultIndices) :=
  Iff.rfl

end InitialThetaStructure

/-! ### Negative Witnesses -/

/-- Negative witness: no `InitialThetaStructure` can have base prime `l = 3`. -/
public theorem no_initialThetaStructure_basePrime_three :
    ¬ ∃ D : InitialThetaStructure, D.l = 3 := by
  rintro ⟨D, hl⟩; have := D.five_le_l; omega

/-- Negative witness: no `InitialThetaStructure` can have an even level `l`. -/
public theorem no_initialThetaStructure_even_basePrime :
    ¬ ∃ D : InitialThetaStructure, Even D.l := by
  rintro ⟨D, heven⟩; exact Nat.not_odd_iff_even.mpr heven D.l_odd

example :
    0 < localParameterLogHeight (F₀ := ℚ) {@NumberField.ratFinitePlace 2 ⟨Nat.prime_two⟩}
      (fun _ ↦ 1) :=
  localParameterLogHeight_pos (Finset.singleton_nonempty _) (fun _ _ ↦ Nat.one_pos)

example :
    arakelovRamificationIdx ℚ
        (NumberField.ArakelovPlace.nonarch (@NumberField.ratFinitePlace 2 ⟨Nat.prime_two⟩)) =
      Ideal.ramificationIdx (@NumberField.ratFinitePlace 2 ⟨Nat.prime_two⟩).asIdeal ℤ :=
  arakelovRamificationIdx_nonarch ℚ _

end PaperLib.AlgebraicGeometry.EllipticCurve
