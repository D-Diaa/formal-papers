/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_1.LocalCharacters
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.UnramifiedShintani

import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_1.GlobalDuality
import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonarchimedean Local Additive Conductors, Congruence Subgroups, and Levi Block Forcing

Establishes at every finite place $v$ of an arbitrary number field $F$, under standard Lean axioms:

1. **Multiplicative local additive characters, conductors, and the ramified character finset**:
   `localStdMultChar`, `localAddCharConductor`, `ramifiedAddCharFinset`,
   `isConductorZeroChar_localStdMultChar_of_notMem`, and exact valuation-exponent conductor duality
   at all finite places (`forall_mem_integers_localStdMultChar_zpow_eq_one_iff`,
   `forall_mem_integers_localStdMultChar_neg_conductor_iff`,
   `mem_integers_of_forall_localStdMultChar_neg_conductor_sub_one`).
2. **Principal congruence subgroups and strict-rank Levi block forcing**:
   `localCongruenceSubgroup`, local-ring determinant unit automaticity, openness and compactness
   (`isOpen_localCongruenceSubgroup`, `isCompact_localCongruenceSubgroup`), `leviBlockGL_comp`, and
   `leviBlockGL_mem_unipotent_mul_congruence_iff`.

## Main declarations

- `localStdMultChar`, `localAddCharConductor`, `ramifiedAddCharFinset`,
  `isConductorZeroChar_localStdMultChar_of_notMem`,
  `forall_mem_integers_localStdMultChar_zpow_eq_one_iff`
- `localCongruenceSubgroup`, `isOpen_localCongruenceSubgroup`, `isCompact_localCongruenceSubgroup`,
  `leviBlockGL_comp`, `leviBlockGL_mem_unipotent_mul_congruence_iff`
-/

public noncomputable section

open AutomorphicForm

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
open NumberField.AdelicTamagawa Topology ValuativeRel
open PaperLib.Automorphic.UnipotentConductorVanishing (upperUnipotent mkUpperUnipotent
  mkUpperUnipotent_mem_upperUnipotent upperUnipotent_mul_superdiag_apply toAdd_superdiagSum
  whittakerChar whittakerChar_apply whittakerChar_eq_one_of_mem_integralGL IsConductorZeroChar
  integralGL mem_integralGL_iff_entries_and_isUnit_det)
open PaperLib.AutomorphicForm (localHyperspecialSubgroup)
open scoped BigOperators ComplexConjugate MatrixGroups NumberField Pointwise WithZero

namespace PaperLib

open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SphericalShintani
  (leviBlockGL coe_leviBlockGL_apply
  leviBlockGL_mem_upperUnipotent leviBlockGL_mem_localHyperspecialSubgroup
  localHyperspecialSubgroup_eq_integralGL mem_localHyperspecialSubgroup_iff_entries
  uniformizer_zpow_mem_integers_iff mem_maximalIdeal_adicCompletionIntegers_iff)

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.RamifiedMirabolic

/-! ### 1. Multiplicative Local Additive Characters, Conductors, and `ramifiedAddCharFinset` -/

section LocalAdditiveConductor

variable {F : Type*} [Field F] [NumberField F]

private lemma localFiniteStdAddChar_ne_zero (v : HeightOneSpectrum (𝓞 F))
    (x : v.adicCompletion F) : localFiniteStdAddChar v x ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_localFiniteStdAddChar v x).trans_ne one_ne_zero)

/-- Multiplicative lift `Multiplicative (v.adicCompletion F) →* ℂˣ` of the canonical unitary
nonarchimedean additive character `NumberField.AdelicTamagawa.localFiniteStdAddChar v`. -/
def localStdMultChar (v : HeightOneSpectrum (𝓞 F)) :
    Multiplicative (v.adicCompletion F) →* ℂˣ where
  toFun a := Units.mk0 (localFiniteStdAddChar v (Multiplicative.toAdd a))
    (localFiniteStdAddChar_ne_zero v (Multiplicative.toAdd a))
  map_one' := Units.ext (by simp [toAdd_one, AddChar.map_zero_eq_one])
  map_mul' a b := Units.ext (by simp [toAdd_mul, AddChar.map_add_eq_mul])

@[simp, grind =]
theorem coe_localStdMultChar_apply (v : HeightOneSpectrum (𝓞 F))
    (a : Multiplicative (v.adicCompletion F)) :
    ((localStdMultChar v a : ℂˣ) : ℂ) = localFiniteStdAddChar v (Multiplicative.toAdd a) := by
  rfl

/-- Evaluation of `localStdMultChar v` on `Multiplicative.ofAdd x`. -/
@[grind =]
theorem coe_localStdMultChar_ofAdd (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    ((localStdMultChar v (Multiplicative.ofAdd x) : ℂˣ) : ℂ) = localFiniteStdAddChar v x := by
  rfl

/-- `localStdMultChar v (Multiplicative.ofAdd x) = 1` iff `localFiniteStdAddChar v x = 1`. -/
theorem localStdMultChar_ofAdd_eq_one_iff (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    localStdMultChar v (Multiplicative.ofAdd x) = 1 ↔ localFiniteStdAddChar v x = 1 := by
  rw [Units.ext_iff, coe_localStdMultChar_ofAdd, Units.val_one]

/-- Every value of `localStdMultChar v` has complex norm `1`. -/
@[grind =]
theorem norm_coe_localStdMultChar (v : HeightOneSpectrum (𝓞 F))
    (a : Multiplicative (v.adicCompletion F)) : ‖((localStdMultChar v a : ℂˣ) : ℂ)‖ = 1 := by
  rw [coe_localStdMultChar_apply]
  exact norm_localFiniteStdAddChar v (Multiplicative.toAdd a)

/-- Unitary self-cancellation `(localStdMultChar v a : ℂ) * star (localStdMultChar v a : ℂ) = 1`. -/
theorem mul_star_coe_localStdMultChar (v : HeightOneSpectrum (𝓞 F))
    (a : Multiplicative (v.adicCompletion F)) :
    ((localStdMultChar v a : ℂˣ) : ℂ) * star ((localStdMultChar v a : ℂˣ) : ℂ) = 1 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_coe_localStdMultChar,
    one_pow, Complex.ofReal_one]

/-- Complex conjugation on `localStdMultChar v (ofAdd x)` negates the additive argument `x`. -/
theorem star_coe_localStdMultChar_ofAdd (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    star ((localStdMultChar v (Multiplicative.ofAdd x) : ℂˣ) : ℂ) =
      ((localStdMultChar v (Multiplicative.ofAdd (-x)) : ℂˣ) : ℂ) := by
  have h1 := mul_star_coe_localStdMultChar v (Multiplicative.ofAdd x)
  have h2 : ((localStdMultChar v (Multiplicative.ofAdd x) : ℂˣ) : ℂ) *
      ((localStdMultChar v (Multiplicative.ofAdd (-x)) : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one, Units.val_one]
  exact mul_left_cancel₀ (Units.ne_zero _) (h1.trans h2.symm)

/-- At every finite place `v` (including ramified places), `localStdMultChar v` equals `1` on
`v.adicCompletionIntegers F`. -/
theorem localStdMultChar_eq_one_of_mem_integers (v : HeightOneSpectrum (𝓞 F))
    {x : v.adicCompletion F} (hx : x ∈ v.adicCompletionIntegers F) :
    localStdMultChar v (Multiplicative.ofAdd x) = 1 :=
  (localStdMultChar_ofAdd_eq_one_iff v x).mpr (localFiniteStdAddChar_eq_one_of_mem_integers v hx)

/-- Nonnegative local additive character conductor exponent
`c_v = v(𝔇_{F/ℚ}) = multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))`. -/
def localAddCharConductor (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))

theorem localAddCharConductor_def (v : HeightOneSpectrum (𝓞 F)) :
    localAddCharConductor v = multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) := by
  rfl

variable (F) in
/-- Finite set of height-one primes of `𝓞 F` at which `localStdMultChar v` has nonzero conductor
(the primes dividing the absolute different ideal `differentIdeal ℤ (𝓞 F)`). -/
def ramifiedAddCharFinset : Finset (HeightOneSpectrum (𝓞 F)) :=
  (Filter.eventually_cofinite.mp (eventually_localDifferentNorm_eq_one F)).toFinset

@[simp, grind =]
theorem mem_ramifiedAddCharFinset_iff {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ ramifiedAddCharFinset F ↔ localAddCharConductor v ≠ 0 := by
  rw [ramifiedAddCharFinset, Set.Finite.mem_toFinset]
  change ¬ localDifferentNorm v = 1 ↔ localAddCharConductor v ≠ 0
  rw [localDifferentNorm_eq_one_iff, localAddCharConductor_def]

/-- Non-membership in `ramifiedAddCharFinset F` holds iff `localAddCharConductor v = 0`. -/
theorem notMem_ramifiedAddCharFinset_iff {v : HeightOneSpectrum (𝓞 F)} :
    v ∉ ramifiedAddCharFinset F ↔ localAddCharConductor v = 0 := by
  rw [mem_ramifiedAddCharFinset_iff, not_not]

private lemma normalizedValuationWithZero_adic_eq_exp (v : HeightOneSpectrum (𝓞 F))
    {x : v.adicCompletion F} (hx : x ≠ 0) :
    TauCeti.normalizedValuationWithZero (v.adicCompletion F) x =
      WithZero.exp (TauCeti.normalizedValuation (v.adicCompletion F) (Units.mk0 x hx)).toAdd := by
  simpa [WithZero.exp_eq_coe_ofAdd] using
    TauCeti.normalizedValuationWithZero_coe (K := v.adicCompletion F) (Units.mk0 x hx)

private lemma mem_valuationBall_mul_units_adic_iff (v : HeightOneSpectrum (𝓞 F))
    (u : (v.adicCompletion F)ˣ) (n : ℤ) (x : v.adicCompletion F) :
    (u : v.adicCompletion F) * x ∈
        TauCeti.valuationBall (v.adicCompletion F)
          ((TauCeti.normalizedValuation (v.adicCompletion F) u).toAdd + n) ↔
      x ∈ TauCeti.valuationBall (v.adicCompletion F) n := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simp only [TauCeti.mem_valuationBall_iff, mul_ne_zero u.ne_zero hx, hx, false_or]
    rw [map_mul, normalizedValuationWithZero_adic_eq_exp v u.ne_zero,
      normalizedValuationWithZero_adic_eq_exp v hx, ← WithZero.exp_add, WithZero.exp_le_exp,
      WithZero.exp_le_exp]
    simp

private lemma mem_valuationBall_iff_uniformizer_zpow_mul_mem_integers {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (n : ℤ) (x : v.adicCompletion F) :
    x ∈ TauCeti.valuationBall (v.adicCompletion F) n ↔
      (ϖ : v.adicCompletion F) ^ (-n) * x ∈ v.adicCompletionIntegers F := by
  have hu : (TauCeti.normalizedValuation (v.adicCompletion F) (ϖ ^ (-n))).toAdd = -n := by
    rw [map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def ϖ).mp hϖ, toAdd_ofAdd]
    simp
  have hshift := mem_valuationBall_mul_units_adic_iff v (ϖ ^ (-n)) n x
  rw [hu, neg_add_cancel, TauCeti.valuationBall_zero, SetLike.mem_coe,
    v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring,
    Units.val_zpow_eq_zpow_val] at hshift
  exact hshift.symm

/-- **Unramified Conductor-Zero Theorem Outside `ramifiedAddCharFinset F`**: for every finite place
`v ∉ ramifiedAddCharFinset F` and every uniformizer `ϖ` of `v.adicCompletion F`,
`localStdMultChar v` satisfies `IsConductorZeroChar` on `(v.adicCompletionIntegers F, ϖ)`. -/
theorem isConductorZeroChar_localStdMultChar_of_notMem {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ ramifiedAddCharFinset F) {ϖ : (v.adicCompletion F)ˣ}
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) :
    IsConductorZeroChar (v.adicCompletionIntegers F).toSubring (ϖ : v.adicCompletion F)
      (localStdMultChar v) := by
  have hc0 : multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) = 0 :=
    localAddCharConductor_def v ▸ notMem_ramifiedAddCharFinset_iff.mp hv
  refine ⟨fun x hx ↦ localStdMultChar_eq_one_of_mem_integers v hx, ?_⟩
  obtain ⟨x₀, hx₀_ball, hx₀_ne⟩ := exists_mem_valuationBall_localFiniteStdAddChar_ne_one v
  rw [hc0, Nat.cast_zero, neg_zero, zero_sub,
    mem_valuationBall_iff_uniformizer_zpow_mul_mem_integers hϖ (-1) x₀, neg_neg, zpow_one]
    at hx₀_ball
  exact ⟨x₀, hx₀_ball, fun h1 ↦ hx₀_ne ((localStdMultChar_ofAdd_eq_one_iff v x₀).mp h1)⟩

/-- **Exact Valuation-Exponent Conductor Duality at Every Finite Place**: for every finite place `v`
(ramified or unramified), every uniformizer `ϖ`, every `m : ℤ`, and every `a : v.adicCompletion F`,
`localStdMultChar v (ofAdd (a * ϖ ^ (-c_v - m) * y)) = 1` for all `y ∈ 𝒪_v` iff
`ϖ ^ (-m) * a ∈ 𝒪_v`. -/
theorem forall_mem_integers_localStdMultChar_zpow_eq_one_iff {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (m : ℤ) (a : v.adicCompletion F) :
    (∀ y ∈ v.adicCompletionIntegers F,
      localStdMultChar v (Multiplicative.ofAdd
        (a * (ϖ : v.adicCompletion F) ^ (-(localAddCharConductor v : ℤ) - m) * y)) = 1) ↔
      (ϖ : v.adicCompletion F) ^ (-m) * a ∈ v.adicCompletionIntegers F := by
  have hcomm (y : v.adicCompletion F) :
      a * (ϖ : v.adicCompletion F) ^ (-(localAddCharConductor v : ℤ) - m) * y =
        y * (a * (ϖ : v.adicCompletion F) ^ (-(localAddCharConductor v : ℤ) - m)) := mul_comm _ y
  simp_rw [localStdMultChar_ofAdd_eq_one_iff, hcomm]
  change (∀ y ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F)),
      localFiniteStdAddChar v
        (y * (a * (ϖ : v.adicCompletion F) ^ (-(localAddCharConductor v : ℤ) - m))) = 1) ↔ _
  rw [forall_mem_integers_localFiniteStdAddChar_mul_eq_one_iff,
    mem_valuationBall_iff_uniformizer_zpow_mul_mem_integers hϖ, neg_neg,
    ← localAddCharConductor_def, mul_left_comm, ← zpow_add₀ ϖ.ne_zero]
  have hexp : (localAddCharConductor v : ℤ) + (-(localAddCharConductor v : ℤ) - m) = -m := by omega
  rw [hexp, mul_comm]

/-- Exact `𝒪_v`-membership characterization via `localAddCharConductor v` at every finite place `v`.
-/
theorem forall_mem_integers_localStdMultChar_neg_conductor_iff {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (a : v.adicCompletion F) :
    (∀ y ∈ v.adicCompletionIntegers F,
      localStdMultChar v (Multiplicative.ofAdd
        (a * (ϖ : v.adicCompletion F) ^ (-(localAddCharConductor v : ℤ)) * y)) = 1) ↔
      a ∈ v.adicCompletionIntegers F := by
  simpa using forall_mem_integers_localStdMultChar_zpow_eq_one_iff hϖ 0 a

/-- Testing `a * ϖ ^ (-c_v - 1) * y` against all `y ∈ 𝒪_v` forces `a ∈ 𝒪_v`. -/
theorem mem_integers_of_forall_localStdMultChar_neg_conductor_sub_one
    {v : HeightOneSpectrum (𝓞 F)} {ϖ : (v.adicCompletion F)ˣ}
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) {a : v.adicCompletion F}
    (ha : ∀ y ∈ v.adicCompletionIntegers F,
      localStdMultChar v (Multiplicative.ofAdd
        (a * (ϖ : v.adicCompletion F) ^ (-(localAddCharConductor v : ℤ) - 1) * y)) = 1) :
    a ∈ v.adicCompletionIntegers F := by
  have h1 := (forall_mem_integers_localStdMultChar_zpow_eq_one_iff hϖ 1 a).mp ha
  have hϖ_int : (ϖ : v.adicCompletion F) ∈ v.adicCompletionIntegers F := by
    simpa using (uniformizer_zpow_mem_integers_iff hϖ 1).mpr (by omega)
  have hrew : a = (ϖ : v.adicCompletion F) * ((ϖ : v.adicCompletion F) ^ (-1 : ℤ) * a) := by
    rw [_root_.zpow_neg_one, ← mul_assoc, mul_inv_cancel₀ ϖ.ne_zero, one_mul]
  exact hrew ▸ mul_mem hϖ_int h1

end LocalAdditiveConductor

/-! ### 2. Principal Congruence Subgroups and Strict-Rank Block Forcing -/

/-- Principal congruence subgroup $K_n(\varpi^M) \le \mathrm{GL}_n(F_v)$ of matrices in
`localHyperspecialSubgroup F n v` congruent to the identity modulo $\varpi^M$. -/
def localCongruenceSubgroup (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ) (M : ℕ) :
    Subgroup (GL (Fin n) (v.adicCompletion F)) where
  carrier := {k | k ∈ localHyperspecialSubgroup F n v ∧
    ∀ i j : Fin n, (ϖ : v.adicCompletion F) ^ (-(M : ℤ)) * (k.val - 1) i j ∈
      v.adicCompletionIntegers F}
  one_mem' := ⟨one_mem _, fun _ _ ↦ by simp [zero_mem]⟩
  mul_mem' {a b} ha hb := by
    refine ⟨mul_mem ha.1 hb.1, fun i j ↦ ?_⟩
    obtain ⟨hb_ent, _⟩ := mem_localHyperspecialSubgroup_iff_entries.mp hb.1
    have hmat : (a * b).val - 1 = (a.val - 1) * b.val + (b.val - 1) := by
      rw [Units.val_mul, sub_mul, one_mul, sub_add_sub_cancel]
    rw [hmat, Matrix.add_apply, Matrix.mul_apply, mul_add, Finset.mul_sum]
    refine add_mem (sum_mem fun r _ ↦ ?_) (hb.2 i j)
    rw [← mul_assoc]
    exact mul_mem (ha.2 i r) (hb_ent r j)
  inv_mem' {a} ha := by
    refine ⟨inv_mem ha.1, fun i j ↦ ?_⟩
    obtain ⟨_, hainv_ent⟩ := mem_localHyperspecialSubgroup_iff_entries.mp ha.1
    have hmat : (a⁻¹).val - 1 = -((a⁻¹).val * (a.val - 1)) := by
      rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
    rw [hmat, Matrix.neg_apply, Matrix.mul_apply, mul_neg, Finset.mul_sum]
    refine neg_mem (sum_mem fun r _ ↦ ?_)
    rw [mul_left_comm]
    exact mul_mem (hainv_ent i r) (ha.2 r j)

section CongruenceAndBlockForcing

variable {F : Type*} [Field F] [NumberField F]

@[grind =]
theorem mem_localCongruenceSubgroup_iff {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} {M : ℕ} {k : GL (Fin n) (v.adicCompletion F)} :
    k ∈ localCongruenceSubgroup F n v ϖ M ↔
      k ∈ localHyperspecialSubgroup F n v ∧
        ∀ i j : Fin n, (ϖ : v.adicCompletion F) ^ (-(M : ℤ)) * (k.val - 1) i j ∈
          v.adicCompletionIntegers F := by
  rfl

/-- Every congruence subgroup is contained in `localHyperspecialSubgroup F n v`. -/
theorem localCongruenceSubgroup_le_hyperspecial (n : ℕ) (v : HeightOneSpectrum (𝓞 F))
    (ϖ : (v.adicCompletion F)ˣ) (M : ℕ) :
    localCongruenceSubgroup F n v ϖ M ≤ localHyperspecialSubgroup F n v :=
  fun _ hk ↦ hk.1

@[simp, grind =]
theorem localCongruenceSubgroup_zero (n : ℕ) (v : HeightOneSpectrum (𝓞 F))
    (ϖ : (v.adicCompletion F)ˣ) :
    localCongruenceSubgroup F n v ϖ 0 = localHyperspecialSubgroup F n v := by
  ext k
  rw [mem_localCongruenceSubgroup_iff, Nat.cast_zero, neg_zero, zpow_zero]
  refine ⟨fun h ↦ h.1, fun hk ↦ ⟨hk, fun i j ↦ ?_⟩⟩
  rw [one_mul, Matrix.sub_apply]
  obtain ⟨hk1, _⟩ := mem_localHyperspecialSubgroup_iff_entries.mp hk
  refine sub_mem (hk1 i j) ?_
  rw [Matrix.one_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

/-- Antitonicity of `localCongruenceSubgroup F n v ϖ M` in `M` for any uniformizer `ϖ`. -/
theorem localCongruenceSubgroup_antitone {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    localCongruenceSubgroup F n v ϖ M₂ ≤ localCongruenceSubgroup F n v ϖ M₁ := by
  refine fun k hk ↦ ⟨hk.1, fun i j ↦ ?_⟩
  have hpow : (ϖ : v.adicCompletion F) ^ ((M₂ : ℤ) - (M₁ : ℤ)) ∈ v.adicCompletionIntegers F :=
    (uniformizer_zpow_mem_integers_iff hϖ _).mpr (by omega)
  have hrew : (ϖ : v.adicCompletion F) ^ (-(M₁ : ℤ)) * (k.val - 1) i j =
      (ϖ : v.adicCompletion F) ^ ((M₂ : ℤ) - (M₁ : ℤ)) *
        ((ϖ : v.adicCompletion F) ^ (-(M₂ : ℤ)) * (k.val - 1) i j) := by
    rw [← mul_assoc, ← zpow_add₀ ϖ.ne_zero]
    congr 2
    omega
  exact hrew ▸ mul_mem hpow (hk.2 i j)

/-- Explicit matrix perturbation characterization `k.val = 1 + ϖ^M • X` of
`localCongruenceSubgroup F n v ϖ M`. -/
theorem mem_localCongruenceSubgroup_iff_exists_matrix {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} {M : ℕ} {k : GL (Fin n) (v.adicCompletion F)} :
    k ∈ localCongruenceSubgroup F n v ϖ M ↔
      k ∈ localHyperspecialSubgroup F n v ∧
        ∃ X : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F),
          k.val = 1 + (ϖ : v.adicCompletion F) ^ M • X.map Subtype.val := by
  rw [mem_localCongruenceSubgroup_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, ?_⟩
  · refine ⟨Matrix.of fun i j ↦ ⟨(ϖ : v.adicCompletion F) ^ (-(M : ℤ)) * (k.val - 1) i j, h i j⟩,
      Matrix.ext fun i j ↦ ?_⟩
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
    change k.val i j = (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j +
      (ϖ : v.adicCompletion F) ^ M * ((ϖ : v.adicCompletion F) ^ (-(M : ℤ)) *
        (k.val i j - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j))
    rw [← mul_assoc, ← zpow_natCast (ϖ : v.adicCompletion F) M, ← zpow_add₀ ϖ.ne_zero,
      add_neg_cancel, zpow_zero, one_mul, add_sub_cancel]
  · rintro ⟨X, hX⟩ i j
    have hij := congrFun (congrFun hX i) j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hij
    rw [Matrix.sub_apply, hij, add_sub_cancel_left, ← zpow_natCast (ϖ : v.adicCompletion F) M,
      ← mul_assoc, ← zpow_add₀ ϖ.ne_zero, neg_add_cancel, zpow_zero, one_mul]
    exact (X i j).2

private lemma isUnit_det_of_congruent_matrix {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    {M : ℕ} (hM : 1 ≤ M) {B : Matrix (Fin n) (Fin n) (v.adicCompletion F)}
    (hB : ∀ i j : Fin n,
      (ϖ : v.adicCompletion F) ^ (-(M : ℤ)) * (B - 1) i j ∈ v.adicCompletionIntegers F) :
    ∃ A : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F),
      A.map Subtype.val = B ∧ IsUnit A.det := by
  have hpowM : (ϖ : v.adicCompletion F) ^ (M : ℤ) ∈ v.adicCompletionIntegers F :=
    (uniformizer_zpow_mem_integers_iff hϖ M).mpr (by omega)
  have hpowM_sub1 : (ϖ : v.adicCompletion F) ^ ((M : ℤ) - 1) ∈ v.adicCompletionIntegers F :=
    (uniformizer_zpow_mem_integers_iff hϖ _).mpr (by omega)
  have hB_int (i j : Fin n) : B i j ∈ v.adicCompletionIntegers F := by
    have hrew : B i j = (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j +
        (ϖ : v.adicCompletion F) ^ (M : ℤ) *
          ((ϖ : v.adicCompletion F) ^ (-(M : ℤ)) * (B - 1) i j) := by
      rw [Matrix.sub_apply, ← mul_assoc, ← zpow_add₀ ϖ.ne_zero, add_neg_cancel, zpow_zero,
        one_mul, add_sub_cancel]
    rw [hrew]
    refine add_mem ?_ (mul_mem hpowM (hB i j))
    rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  let A : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) := fun i j ↦ ⟨B i j, hB_int i j⟩
  have hA_map : A.map Subtype.val = B := Matrix.ext fun _ _ ↦ rfl
  let qHom := Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F))
  have hA_mod : qHom.mapMatrix A = 1 := Matrix.ext fun i j ↦ by
    rw [RingHom.mapMatrix_apply, Matrix.map_apply,
      show (1 : Matrix _ _ _) i j = qHom ((1 : Matrix (Fin n) (Fin n) _) i j) by
        rw [Matrix.one_apply, Matrix.one_apply]
        split_ifs
        · exact (map_one qHom).symm
        · exact (map_zero qHom).symm,
      Ideal.Quotient.eq, mem_maximalIdeal_adicCompletionIntegers_iff hϖ]
    have hval : ((A i j - (1 : Matrix (Fin n) (Fin n) _) i j : v.adicCompletionIntegers F) :
        v.adicCompletion F) = (B - 1) i j := by
      rw [Matrix.sub_apply]
      change B i j - (((1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F)) i j :
        v.adicCompletionIntegers F) : v.adicCompletion F) = _
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs
      · rfl
      · rfl
    rw [hval]
    have hrew : (ϖ : v.adicCompletion F)⁻¹ * (B - 1) i j =
        (ϖ : v.adicCompletion F) ^ ((M : ℤ) - 1) *
          ((ϖ : v.adicCompletion F) ^ (-(M : ℤ)) * (B - 1) i j) := by
      rw [← mul_assoc, ← _root_.zpow_neg_one, ← zpow_add₀ ϖ.ne_zero]
      congr 2
      omega
    exact hrew ▸ mul_mem hpowM_sub1 (hB i j)
  have hq_det : qHom A.det = qHom 1 := by
    rw [qHom.map_det A, hA_mod, Matrix.det_one, map_one]
  have hsub_mem : A.det - 1 ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) :=
    Ideal.Quotient.eq.mp hq_det
  refine ⟨A, hA_map, IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦ ?_⟩
  have hone_mem : (1 : v.adicCompletionIntegers F) ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
    have h1 : (1 : v.adicCompletionIntegers F) = A.det - (A.det - 1) := by ring
    exact h1 ▸ sub_mem hmem hsub_mem
  exact (IsLocalRing.maximalIdeal.isMaximal (v.adicCompletionIntegers F)).ne_top
    ((Ideal.eq_top_iff_one _).mpr hone_mem)

/-- For `1 ≤ M` and any uniformizer `ϖ`, any `k : GL (Fin n) F_v` congruent to `1` modulo `ϖ^M`
automatically belongs to `localCongruenceSubgroup F n v ϖ M`. -/
theorem mem_localCongruenceSubgroup_of_one_le {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    {M : ℕ} (hM : 1 ≤ M) {k : GL (Fin n) (v.adicCompletion F)}
    (hk : ∀ i j : Fin n,
      (ϖ : v.adicCompletion F) ^ (-(M : ℤ)) * (k.val - 1) i j ∈ v.adicCompletionIntegers F) :
    k ∈ localCongruenceSubgroup F n v ϖ M := by
  refine ⟨?_, hk⟩
  rw [localHyperspecialSubgroup_eq_integralGL, mem_integralGL_iff_entries_and_isUnit_det]
  obtain ⟨A, hA_map, u, hu⟩ := isUnit_det_of_congruent_matrix hϖ hM hk
  have hsub_map : (v.adicCompletionIntegers F).subtype.mapMatrix A = k.val := hA_map
  have hdet : (A.det : v.adicCompletion F) = k.val.det := by
    change (v.adicCompletionIntegers F).subtype A.det = k.val.det
    rw [(v.adicCompletionIntegers F).subtype.map_det A, hsub_map]
  exact ⟨fun i j ↦ hA_map ▸ (A i j).2, u, (congrArg Subtype.val hu).trans hdet⟩

/-- Every matrix `B` over `v.adicCompletion F` congruent to `1` modulo `ϖ^M` (`1 ≤ M`) lifts to a
unit `k ∈ localCongruenceSubgroup F n v ϖ M` with `k.val = B`. -/
theorem exists_gl_mem_localCongruenceSubgroup_of_congruent {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    {M : ℕ} (hM : 1 ≤ M) {B : Matrix (Fin n) (Fin n) (v.adicCompletion F)}
    (hB : ∀ i j : Fin n,
      (ϖ : v.adicCompletion F) ^ (-(M : ℤ)) * (B - 1) i j ∈ v.adicCompletionIntegers F) :
    ∃ k : GL (Fin n) (v.adicCompletion F),
      k.val = B ∧ k ∈ localCongruenceSubgroup F n v ϖ M := by
  obtain ⟨A, hA_map, hisunit⟩ := isUnit_det_of_congruent_matrix hϖ hM hB
  let k₀ : GL (Fin n) (v.adicCompletionIntegers F) := Matrix.GeneralLinearGroup.mk'' A hisunit
  let k : GL (Fin n) (v.adicCompletion F) :=
    Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k₀
  have hk_val : k.val = B := by
    rw [← hA_map]
    exact Matrix.ext fun i j ↦
      congrArg Subtype.val (congrFun (congrFun (Matrix.GeneralLinearGroup.val_mk'' A hisunit) i) j)
  exact ⟨k, hk_val, mem_localCongruenceSubgroup_of_one_le hϖ hM (hk_val ▸ hB)⟩

/-- `localCongruenceSubgroup F n v ϖ M` is normalized by `localHyperspecialSubgroup F n v`. -/
theorem conj_mem_localCongruenceSubgroup_of_mem_hyperspecial {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} {M : ℕ} {g k : GL (Fin n) (v.adicCompletion F)}
    (hg : g ∈ localHyperspecialSubgroup F n v) (hk : k ∈ localCongruenceSubgroup F n v ϖ M) :
    g * k * g⁻¹ ∈ localCongruenceSubgroup F n v ϖ M := by
  refine ⟨mul_mem (mul_mem hg hk.1) (inv_mem hg), fun i j ↦ ?_⟩
  obtain ⟨hg1, hg2⟩ := mem_localHyperspecialSubgroup_iff_entries.mp hg
  have hdiff : (g * k * g⁻¹).val - 1 = g.val * (k.val - 1) * (g⁻¹).val := by
    rw [Units.val_mul, Units.val_mul, mul_sub, mul_one, sub_mul, Units.mul_inv]
  rw [hdiff, Matrix.mul_apply, Finset.mul_sum]
  refine sum_mem fun b _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine sum_mem fun a _ ↦ ?_
  have hassoc : (ϖ : v.adicCompletion F) ^ (-(M : ℤ)) *
      (g.val i a * (k.val - 1) a b * (g⁻¹).val b j) =
      g.val i a * ((ϖ : v.adicCompletion F) ^ (-(M : ℤ)) * (k.val - 1) a b) *
        (g⁻¹).val b j := by ring
  rw [hassoc]
  exact mul_mem (mul_mem (hg1 i a) (hk.2 a b)) (hg2 b j)

/-- Every principal congruence subgroup `localCongruenceSubgroup F n v ϖ M` is open in
`GL (Fin n) (v.adicCompletion F)`. -/
theorem isOpen_localCongruenceSubgroup (n : ℕ) (v : HeightOneSpectrum (𝓞 F))
    (ϖ : (v.adicCompletion F)ˣ) (M : ℕ) :
    IsOpen (localCongruenceSubgroup F n v ϖ M : Set (GL (Fin n) (v.adicCompletion F))) := by
  have hO : IsOpen (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
    Valued.isOpen_valuationSubring (v.adicCompletion F)
  have heq : (localCongruenceSubgroup F n v ϖ M : Set (GL (Fin n) (v.adicCompletion F))) =
      (localHyperspecialSubgroup F n v : Set (GL (Fin n) (v.adicCompletion F))) ∩
        ⋂ i : Fin n, ⋂ j : Fin n,
          {k : GL (Fin n) (v.adicCompletion F) |
            (ϖ : v.adicCompletion F) ^ (-(M : ℤ)) * (k.val - 1) i j ∈
              v.adicCompletionIntegers F} := by
    ext k
    simp [mem_localCongruenceSubgroup_iff]
  rw [heq]
  refine (AdelicRankinSelberg.QuotientHaar.isOpen_localHyperspecialSubgroup F n v).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ hO.preimage ?_)
  have hfun : (fun k : GL (Fin n) (v.adicCompletion F) ↦
      (ϖ : v.adicCompletion F) ^ (-(M : ℤ)) * (k.val - 1) i j) =
      fun k ↦ (ϖ : v.adicCompletion F) ^ (-(M : ℤ)) *
        (k.val i j - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j) := rfl
  rw [hfun]
  exact continuous_const.mul ((Units.continuous_val.matrix_elem i j).sub continuous_const)

/-- Every principal congruence subgroup `localCongruenceSubgroup F n v ϖ M` is compact in
`GL (Fin n) (v.adicCompletion F)`. -/
theorem isCompact_localCongruenceSubgroup (n : ℕ) (v : HeightOneSpectrum (𝓞 F))
    (ϖ : (v.adicCompletion F)ˣ) (M : ℕ) :
    IsCompact (localCongruenceSubgroup F n v ϖ M : Set (GL (Fin n) (v.adicCompletion F))) :=
  (AdelicRankinSelberg.QuotientHaar.isCompact_localHyperspecialSubgroup F n v).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen (localCongruenceSubgroup F n v ϖ M)
      (isOpen_localCongruenceSubgroup n v ϖ M))
    (localCongruenceSubgroup_le_hyperspecial n v ϖ M)

/-- `leviBlockGL hm` (`m ≤ n`) maps `localCongruenceSubgroup F m v ϖ M` into
`localCongruenceSubgroup F n v ϖ M`. -/
theorem leviBlockGL_mem_localCongruenceSubgroup {m n : ℕ} (hm : m ≤ n)
    {v : HeightOneSpectrum (𝓞 F)} {ϖ : (v.adicCompletion F)ˣ} {M : ℕ}
    {k : GL (Fin m) (v.adicCompletion F)} (hk : k ∈ localCongruenceSubgroup F m v ϖ M) :
    leviBlockGL hm k ∈ localCongruenceSubgroup F n v ϖ M := by
  refine ⟨leviBlockGL_mem_localHyperspecialSubgroup hm v hk.1, fun i j ↦ ?_⟩
  rw [Matrix.sub_apply, coe_leviBlockGL_apply]
  by_cases hi : i.1 < m
  · by_cases hj : j.1 < m
    · rw [dite_eq_left hi, dite_eq_left hj]
      have hone : (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j =
          (1 : Matrix (Fin m) (Fin m) (v.adicCompletion F)) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
        simp [Matrix.one_apply, Fin.ext_iff]
      rw [hone, ← Matrix.sub_apply]
      exact hk.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [hi, hj, Matrix.one_apply_ne hij, zero_mem]
  · simp [hi, Matrix.one_apply, zero_mem]

/-- Functoriality of block-diagonal Levi embeddings: composing `leviBlockGL hab` and
`leviBlockGL hbc` equals `leviBlockGL (hab.trans hbc)`. -/
theorem leviBlockGL_comp {R : Type*} [CommRing R] {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (g : GL (Fin a) R) :
    leviBlockGL hbc (leviBlockGL hab g) = leviBlockGL (hab.trans hbc) g := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  rw [coe_leviBlockGL_apply, coe_leviBlockGL_apply]
  by_cases hi : i.1 < b
  · rw [dite_eq_left hi]
    by_cases hj : j.1 < b
    · rw [dite_eq_left hj, coe_leviBlockGL_apply]
      by_cases hia : i.1 < a
      · simp [hia]
      · simp [hia, Fin.ext_iff]
    · rw [dite_eq_right hj]
      have hja : ¬ j.1 < a := by omega
      by_cases hia : i.1 < a
      · rw [dite_eq_left hia, dite_eq_right hja]
      · have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
        rw [dite_eq_right hia, ite_eq_right hne]
  · have hia : ¬ i.1 < a := by omega
    rw [dite_eq_right hi, dite_eq_right hia]

private lemma sum_fin_eq_sum_lt {R : Type*} [AddCommMonoid R] {m n : ℕ} (hm : m ≤ n)
    (f : Fin n → R) (hf : ∀ r : Fin n, ¬ r.1 < m → f r = 0) :
    (∑ r : Fin n, f r) = ∑ r : Fin m, f ⟨r.1, r.isLt.trans_le hm⟩ := by
  let emb : Fin m ↪ Fin n := ⟨fun r ↦ ⟨r.1, r.isLt.trans_le hm⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hsub : (∑ r : Fin n, f r) = ∑ r ∈ Finset.univ.map emb, f r := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hnr ↦ hf r fun hlt ↦
      hnr (Finset.mem_map.mpr ⟨⟨r.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  rw [hsub, Finset.sum_map]
  rfl

private lemma upperUnipotent_topLeft_inv_apply {m n : ℕ} (hm : m ≤ n) {F₀ : Type*} [Field F₀]
    (u : upperUnipotent n F₀) :
    let u₁₁ : upperUnipotent m F₀ :=
      ⟨mkUpperUnipotent (fun i j : Fin m ↦ u.1.val ⟨i.1, i.isLt.trans_le hm⟩
          ⟨j.1, j.isLt.trans_le hm⟩)
        (fun i ↦ u.2.1 ⟨i.1, i.isLt.trans_le hm⟩)
        (fun i j hij ↦ u.2.2 ⟨i.1, i.isLt.trans_le hm⟩ ⟨j.1, j.isLt.trans_le hm⟩ hij),
      mkUpperUnipotent_mem_upperUnipotent _ _ _⟩
    ∀ i j : Fin m,
      (u₁₁⁻¹).1.val i j = (u⁻¹).1.val ⟨i.1, i.isLt.trans_le hm⟩ ⟨j.1, j.isLt.trans_le hm⟩ := by
  intro u₁₁
  have hB_mul : u₁₁.1.val *
      (Matrix.of fun i j : Fin m ↦
        (u⁻¹).1.val ⟨i.1, i.isLt.trans_le hm⟩ ⟨j.1, j.isLt.trans_le hm⟩) = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply]
    have hprod := congrFun (congrFun (Units.mul_inv u.1) ⟨i.1, i.isLt.trans_le hm⟩)
      ⟨j.1, j.isLt.trans_le hm⟩
    rw [Matrix.mul_apply, sum_fin_eq_sum_lt hm _ fun r hr ↦ by
      have hjr : (⟨j.1, j.isLt.trans_le hm⟩ : Fin n) < r := by
        change j.1 < r.1
        omega
      have hzero : (u.1⁻¹).val r ⟨j.1, j.isLt.trans_le hm⟩ = 0 := (u⁻¹).2.2 r _ hjr
      rw [hzero, mul_zero]] at hprod
    refine (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (hprod.trans ?_)
    simp [Matrix.one_apply, Fin.ext_iff]
  have heq : (u₁₁⁻¹).1.val = Matrix.of fun i j : Fin m ↦
      (u⁻¹).1.val ⟨i.1, i.isLt.trans_le hm⟩ ⟨j.1, j.isLt.trans_le hm⟩ := by
    rw [← Matrix.mul_one (u₁₁⁻¹).1.val, ← hB_mul, ← Matrix.mul_assoc, Subgroup.coe_inv,
      Units.inv_mul, Matrix.one_mul]
  exact fun i j ↦ congrFun (congrFun heq i) j

private lemma leviBlockGL_factor_unipotent_congruence {m n : ℕ} (hm : m ≤ n)
    {v : HeightOneSpectrum (𝓞 F)} {ϖ : (v.adicCompletion F)ˣ} {M : ℕ}
    {h : GL (Fin m) (v.adicCompletion F)} {u_n : upperUnipotent n (v.adicCompletion F)}
    {k_n : GL (Fin n) (v.adicCompletion F)} (hk_n : k_n ∈ localCongruenceSubgroup F n v ϖ M)
    (hfac : leviBlockGL hm h = u_n.1 * k_n) :
    ∃ (u₁₁ : upperUnipotent m (v.adicCompletion F)) (k₁₁ : GL (Fin m) (v.adicCompletion F)),
      k₁₁ ∈ localCongruenceSubgroup F m v ϖ M ∧ h = u₁₁.1 * k₁₁ ∧
      localStdMultChar v (Automorphic.UnipotentConductorVanishing.superdiagSum u_n) =
        localStdMultChar v (Automorphic.UnipotentConductorVanishing.superdiagSum u₁₁) := by
  let u₁₁ : upperUnipotent m (v.adicCompletion F) :=
    ⟨mkUpperUnipotent (fun i j : Fin m ↦ u_n.1.val ⟨i.1, i.isLt.trans_le hm⟩
        ⟨j.1, j.isLt.trans_le hm⟩)
      (fun i ↦ u_n.2.1 ⟨i.1, i.isLt.trans_le hm⟩)
      (fun i j hij ↦ u_n.2.2 ⟨i.1, i.isLt.trans_le hm⟩ ⟨j.1, j.isLt.trans_le hm⟩ hij),
    mkUpperUnipotent_mem_upperUnipotent _ _ _⟩
  have hu₁₁_inv := upperUnipotent_topLeft_inv_apply hm u_n
  let k₁₁ : GL (Fin m) (v.adicCompletion F) := (u₁₁⁻¹).1 * h
  have hk_eq : (u_n⁻¹).1 * leviBlockGL hm h = k_n := by
    rw [hfac, Subgroup.coe_inv, inv_mul_cancel_left]
  have hkinv_eq : leviBlockGL hm h⁻¹ * u_n.1 = k_n⁻¹ := by
    rw [map_inv, hfac]
    group
  have hk₁₁_val (i j : Fin m) :
      k₁₁.val i j = k_n.val ⟨i.1, i.isLt.trans_le hm⟩ ⟨j.1, j.isLt.trans_le hm⟩ := by
    rw [← hk_eq]
    change (∑ r : Fin m, (u₁₁⁻¹).1.val i r * h.val r j) =
      ((u_n⁻¹).1.val * (leviBlockGL hm h).val) ⟨i.1, i.isLt.trans_le hm⟩ ⟨j.1, j.isLt.trans_le hm⟩
    rw [Matrix.mul_apply, sum_fin_eq_sum_lt hm _ fun r hr ↦ by
      have hrne : r ≠ ⟨j.1, j.isLt.trans_le hm⟩ := fun he ↦ hr (he ▸ j.isLt)
      rw [coe_leviBlockGL_apply, dite_eq_right hr, ite_eq_right hrne, mul_zero]]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hu₁₁_inv i r, coe_leviBlockGL_apply, dite_eq_left r.isLt, dite_eq_left j.isLt]
  have hk₁₁_inv_val (i j : Fin m) :
      (k₁₁⁻¹).val i j = (k_n⁻¹).val ⟨i.1, i.isLt.trans_le hm⟩ ⟨j.1, j.isLt.trans_le hm⟩ := by
    have hkinv : k₁₁⁻¹ = h⁻¹ * u₁₁.1 := by
      dsimp only [k₁₁]
      rw [Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv]
    rw [hkinv, ← hkinv_eq]
    change (∑ r : Fin m, (h⁻¹).val i r * u₁₁.1.val r j) =
      ((leviBlockGL hm h⁻¹).val * u_n.1.val) ⟨i.1, i.isLt.trans_le hm⟩ ⟨j.1, j.isLt.trans_le hm⟩
    rw [Matrix.mul_apply, sum_fin_eq_sum_lt hm _ fun r hr ↦ by
      rw [coe_leviBlockGL_apply, dite_eq_left i.isLt, dite_eq_right hr, zero_mul]]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [coe_leviBlockGL_apply, dite_eq_left i.isLt, dite_eq_left r.isLt]
    rfl
  obtain ⟨hkn1, hkn2⟩ := mem_localHyperspecialSubgroup_iff_entries.mp hk_n.1
  have hk₁₁_mem : k₁₁ ∈ localCongruenceSubgroup F m v ϖ M := by
    refine ⟨mem_localHyperspecialSubgroup_iff_entries.mpr
      ⟨fun i j ↦ hk₁₁_val i j ▸ hkn1 _ _, fun i j ↦ hk₁₁_inv_val i j ▸ hkn2 _ _⟩, fun i j ↦ ?_⟩
    rw [Matrix.sub_apply, hk₁₁_val i j]
    have hone : (1 : Matrix (Fin m) (Fin m) (v.adicCompletion F)) i j =
        (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F))
          ⟨i.1, i.isLt.trans_le hm⟩ ⟨j.1, j.isLt.trans_le hm⟩ := by
      simp [Matrix.one_apply, Fin.ext_iff]
    rw [hone, ← Matrix.sub_apply]
    exact hk_n.2 _ _
  have hcol_right (i j : Fin n) (hj : ¬ j.1 < m) : (u_n⁻¹).1.val i j = k_n.val i j := by
    rw [← hk_eq, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [coe_leviBlockGL_apply, dite_eq_right hj, ite_eq_left rfl, mul_one]
    · intro r _ hrj
      rw [coe_leviBlockGL_apply]
      by_cases hr : r.1 < m
      · rw [dite_eq_left hr, dite_eq_right hj, mul_zero]
      · rw [dite_eq_right hr, ite_eq_right hrj, mul_zero]
    · exact fun h0 ↦ False.elim (h0 (Finset.mem_univ j))
  have hchar : localStdMultChar v (Automorphic.UnipotentConductorVanishing.superdiagSum u_n) =
      localStdMultChar v (Automorphic.UnipotentConductorVanishing.superdiagSum u₁₁) := by
    let emb : Fin (m - 1) ↪ Fin (n - 1) :=
      ⟨fun k ↦ ⟨k.1, by omega⟩, fun _ _ he ↦ Fin.ext (Fin.mk.inj he)⟩
    have hsplit : Multiplicative.toAdd (Automorphic.UnipotentConductorVanishing.superdiagSum u_n) =
        Multiplicative.toAdd (Automorphic.UnipotentConductorVanishing.superdiagSum u₁₁) +
          ∑ k ∈ Finset.univ \ Finset.univ.map emb,
            u_n.1.val ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by
      rw [toAdd_superdiagSum, toAdd_superdiagSum]
      have hmap : (∑ k : Fin (m - 1), u₁₁.1.val ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) =
          ∑ k ∈ Finset.univ.map emb, u_n.1.val ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hmap, Finset.sum_sdiff_eq_sub (Finset.subset_univ _), add_sub_cancel]
    have htail_mem : (∑ k ∈ Finset.univ \ Finset.univ.map emb,
        u_n.1.val ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) ∈ v.adicCompletionIntegers F := by
      refine sum_mem fun k hk ↦ ?_
      have hnk : ¬ k.1 < m - 1 := fun hlt ↦
        (Finset.mem_sdiff.mp hk).2 (Finset.mem_map.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hj_nlt : ¬ ((⟨k.1 + 1, by omega⟩ : Fin n).1 < m) := by
        change ¬ (k.1 + 1 < m)
        omega
      have hadd := upperUnipotent_mul_superdiag_apply u_n u_n⁻¹ k
      have hone_sd : (u_n * u_n⁻¹).1.val ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ = 0 := by
        rw [mul_inv_cancel]
        exact Matrix.one_apply_ne (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self k.1)))
      rw [hone_sd, hcol_right _ _ hj_nlt] at hadd
      rw [eq_neg_of_add_eq_zero_left hadd.symm]
      exact neg_mem (hkn1 _ _)
    have hofAdd : Automorphic.UnipotentConductorVanishing.superdiagSum u_n =
        Automorphic.UnipotentConductorVanishing.superdiagSum u₁₁ *
          Multiplicative.ofAdd (∑ k ∈ Finset.univ \ Finset.univ.map emb,
            u_n.1.val ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_ofAdd, hsplit]
    rw [hofAdd, map_mul, localStdMultChar_eq_one_of_mem_integers v htail_mem, mul_one]
  refine ⟨u₁₁, k₁₁, hk₁₁_mem, ?_, hchar⟩
  dsimp only [k₁₁]
  rw [Subgroup.coe_inv, mul_inv_cancel_left]

/-- On `U_m(F_v) * K_m(ϖ^M)`, `localStdMultChar v (superdiagSum u)` is independent of the choice of
factorization `g = u.1 * k`. -/
theorem localStdMultChar_superdiagSum_eq_of_mul_congruence {m : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} {M : ℕ} {u₁ u₂ : upperUnipotent m (v.adicCompletion F)}
    {k₁ k₂ : GL (Fin m) (v.adicCompletion F)}
    (hk₁ : k₁ ∈ localCongruenceSubgroup F m v ϖ M)
    (hk₂ : k₂ ∈ localCongruenceSubgroup F m v ϖ M) (heq : u₁.1 * k₁ = u₂.1 * k₂) :
    localStdMultChar v (Automorphic.UnipotentConductorVanishing.superdiagSum u₁) =
      localStdMultChar v (Automorphic.UnipotentConductorVanishing.superdiagSum u₂) := by
  let w : upperUnipotent m (v.adicCompletion F) := u₂⁻¹ * u₁
  have hw_eq : w.1 = k₂ * k₁⁻¹ := by
    change (u₂.1)⁻¹ * u₁.1 = k₂ * k₁⁻¹
    calc
      (u₂.1)⁻¹ * u₁.1 = (u₂.1)⁻¹ * (u₁.1 * k₁) * k₁⁻¹ := by group
      _ = (u₂.1)⁻¹ * (u₂.1 * k₂) * k₁⁻¹ := by rw [heq]
      _ = k₂ * k₁⁻¹ := by group
  have hw_int : w.1 ∈ integralGL m (v.adicCompletionIntegers F).toSubring := by
    rw [← localHyperspecialSubgroup_eq_integralGL, hw_eq]
    exact mul_mem hk₂.1 (inv_mem hk₁.1)
  have hw1 : whittakerChar (localStdMultChar v) w = 1 :=
    whittakerChar_eq_one_of_mem_integralGL (fun x hx ↦ localStdMultChar_eq_one_of_mem_integers v hx)
      hw_int
  have hmul : whittakerChar (localStdMultChar v) u₁ =
      whittakerChar (localStdMultChar v) u₂ * whittakerChar (localStdMultChar v) w := by
    rw [← map_mul]
    congr 1
    dsimp only [w]
    group
  rw [← whittakerChar_apply, ← whittakerChar_apply, hmul, hw1, mul_one]

/-- **Strict-Rank (and Equal-Rank) Block Forcing & Superdiagonal Character Identity**: for `m ≤ n`,
`M : ℕ`, and `h : GL (Fin m) (v.adicCompletion F)`, `leviBlockGL hm h ∈ U_n(F_v) * K_n(ϖ^M)` iff
`h ∈ U_m(F_v) * K_m(ϖ^M)`, and any two such decompositions induce identical `localStdMultChar v`
values on `superdiagSum`. -/
theorem leviBlockGL_mem_unipotent_mul_congruence_iff {m n : ℕ} (hm : m ≤ n)
    {v : HeightOneSpectrum (𝓞 F)} {ϖ : (v.adicCompletion F)ˣ} (M : ℕ)
    (h : GL (Fin m) (v.adicCompletion F)) :
    (leviBlockGL hm h ∈
        (upperUnipotent n (v.adicCompletion F) : Set (GL (Fin n) (v.adicCompletion F))) *
          (localCongruenceSubgroup F n v ϖ M : Set (GL (Fin n) (v.adicCompletion F))) ↔
      h ∈ (upperUnipotent m (v.adicCompletion F) : Set (GL (Fin m) (v.adicCompletion F))) *
          (localCongruenceSubgroup F m v ϖ M : Set (GL (Fin m) (v.adicCompletion F)))) ∧
    (∀ (u_n : upperUnipotent n (v.adicCompletion F)) (k_n : GL (Fin n) (v.adicCompletion F))
        (u_m : upperUnipotent m (v.adicCompletion F)) (k_m : GL (Fin m) (v.adicCompletion F)),
      k_n ∈ localCongruenceSubgroup F n v ϖ M → k_m ∈ localCongruenceSubgroup F m v ϖ M →
      leviBlockGL hm h = u_n.1 * k_n → h = u_m.1 * k_m →
      localStdMultChar v (Automorphic.UnipotentConductorVanishing.superdiagSum u_n) =
        localStdMultChar v (Automorphic.UnipotentConductorVanishing.superdiagSum u_m)) := by
  refine ⟨⟨?_, ?_⟩, fun u_n k_n u_m k_m hk_n hk_m hfac_n hfac_m ↦ ?_⟩
  · rintro ⟨u_n, hu_n, k_n, hk_n, hfac⟩
    obtain ⟨u₁₁, k₁₁, hk₁₁, hfac₁₁, _⟩ :=
      leviBlockGL_factor_unipotent_congruence hm hk_n (u_n := ⟨u_n, hu_n⟩) hfac.symm
    exact ⟨u₁₁.1, u₁₁.2, k₁₁, hk₁₁, hfac₁₁.symm⟩
  · rintro ⟨u_m, hu_m, k_m, hk_m, hfac⟩
    refine ⟨leviBlockGL hm u_m, leviBlockGL_mem_upperUnipotent hm ⟨u_m, hu_m⟩,
      leviBlockGL hm k_m, leviBlockGL_mem_localCongruenceSubgroup hm hk_m, ?_⟩
    dsimp only at hfac ⊢
    rw [← map_mul, hfac]
  · obtain ⟨u₁₁, k₁₁, hk₁₁, hfac₁₁, hchar⟩ :=
      leviBlockGL_factor_unipotent_congruence hm hk_n hfac_n
    exact hchar.trans (localStdMultChar_superdiagSum_eq_of_mul_congruence hk₁₁ hk_m
      (hfac₁₁.symm.trans hfac_m))

end CongruenceAndBlockForcing

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.RamifiedMirabolic

end PaperLib
