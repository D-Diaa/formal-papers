module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Higher-Rank Automorphic Satake Families and Edge-Line Nonvanishing

Following R. Godement and H. Jacquet (1972), *Zeta Functions of Simple Algebras*, LNM 260, and
H. Jacquet and J. A. Shalika (1976), *Invent. Math.* 38, 1–16, we construct explicit degree-`2`
and non-self-dual degree-`3` Satake families from primitive Dirichlet characters modulo `3`, `4`,
and `5`, prove entire standard `L`-continuations, simple-pole Rankin–Selberg continuations with
nonzero residues at `s = 1`, strictly unitary Ramanujan families, and higher-pole sharpness.
-/

@[expose] public section
open Complex Filter Finset
open scoped Topology
namespace Automorphic.EdgeLineNonvanishing

/-! ### Explicit primitive Dirichlet characters of moduli `3`, `4`, and `5` -/

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j, P j :=
  Fin.cases h0 (Fin.cases h1 fun i ↦ Fin.elim0 i)

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ j, P j :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 fun i ↦ Fin.elim0 i))

private lemma ne_one_of_apply_ne {N : ℕ} {χ : DirichletCharacter ℂ N} {a : ZMod N}
    (ha : IsUnit a) (hne : χ a ≠ 1) : χ ≠ 1 := fun h ↦
  hne ((congr($h a)).trans (MulChar.one_apply ha))

private lemma ne_one_of_apply_neg_one {N : ℕ} {χ : DirichletCharacter ℂ N} {a : ZMod N}
    (ha : IsUnit a) (h : χ a = -1) : χ ≠ 1 := ne_one_of_apply_ne ha (h ▸ by norm_num)

private lemma ne_one_of_im_ne_zero {N : ℕ} {χ : DirichletCharacter ℂ N} {a : ZMod N}
    (ha : IsUnit a) (h : (χ a).im ≠ 0) : χ ≠ 1 := ne_one_of_apply_ne ha fun h1 ↦ h (by simp [h1])

private lemma ringHomComp_sq_eq_one {N : ℕ} (χ : DirichletCharacter ℤ N)
    (h : ∀ u : (ZMod N)ˣ, χ u ^ 2 = 1) : (χ.ringHomComp (Int.castRingHom ℂ)) ^ 2 = 1 := by
  rw [MulChar.ringHomComp_pow]
  convert MulChar.ringHomComp_one (Int.castRingHom ℂ)
  ext u
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  exact h u

/-- The unique primitive quadratic Dirichlet character modulo `3`, sending `2 ↦ -1`. -/
def primCharModThree : DirichletCharacter ℂ 3 :=
  ({ toFun := fun x ↦ if x = 1 then 1 else if x = 2 then -1 else 0, map_one' := by decide
     map_mul' := by decide, map_nonunit' := by decide } : DirichletCharacter ℤ 3).ringHomComp
    (Int.castRingHom ℂ)

/-- Evaluation of `primCharModThree` at `2 : ZMod 3`. -/
theorem primCharModThree_apply_two : primCharModThree 2 = -1 := by simp +decide [primCharModThree]

/-- The quadratic character `primCharModThree` is nontrivial. -/
theorem primCharModThree_ne_one : primCharModThree ≠ 1 :=
  ne_one_of_apply_neg_one (isUnit_iff_exists_inv.mpr ⟨2, by decide⟩) primCharModThree_apply_two

/-- The character `primCharModThree` has exponent `2`. -/
theorem primCharModThree_sq : primCharModThree ^ 2 = 1 := ringHomComp_sq_eq_one _ (by decide)

/-- Self-duality `primCharModThree⁻¹ = primCharModThree` of the real character modulo `3`. -/
theorem primCharModThree_inv : primCharModThree⁻¹ = primCharModThree :=
  inv_eq_iff_mul_eq_one.mpr (sq primCharModThree ▸ primCharModThree_sq)

/-- Primitivity of `primCharModThree` at prime modulus `3`. -/
theorem isPrimitive_primCharModThree : primCharModThree.IsPrimitive :=
  ((Nat.prime_three.dvd_iff_eq fun h1 ↦ primCharModThree_ne_one
    (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)).mp
      primCharModThree.conductor_dvd_level).symm

/-- The unique primitive quadratic Dirichlet character modulo `4`, sending `3 ↦ -1`. -/
def primCharModFour : DirichletCharacter ℂ 4 :=
  ({ toFun := fun x ↦ if x = 1 then 1 else if x = 3 then -1 else 0, map_one' := by decide
     map_mul' := by decide, map_nonunit' := by decide } : DirichletCharacter ℤ 4).ringHomComp
    (Int.castRingHom ℂ)

/-- Evaluation of `primCharModFour` at `3 : ZMod 4`. -/
theorem primCharModFour_apply_three : primCharModFour 3 = -1 := by simp +decide [primCharModFour]

/-- The quadratic character `primCharModFour` is nontrivial. -/
theorem primCharModFour_ne_one : primCharModFour ≠ 1 :=
  ne_one_of_apply_neg_one (isUnit_iff_exists_inv.mpr ⟨3, by decide⟩) primCharModFour_apply_three

/-- The character `primCharModFour` has exponent `2`. -/
theorem primCharModFour_sq : primCharModFour ^ 2 = 1 := ringHomComp_sq_eq_one _ (by decide)

/-- Self-duality `primCharModFour⁻¹ = primCharModFour` of the real character modulo `4`. -/
theorem primCharModFour_inv : primCharModFour⁻¹ = primCharModFour :=
  inv_eq_iff_mul_eq_one.mpr (sq primCharModFour ▸ primCharModFour_sq)

/-- Primitivity of `primCharModFour` at conductor `4`. -/
theorem isPrimitive_primCharModFour : primCharModFour.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : primCharModFour.conductor ∣ 4 := primCharModFour.conductor_dvd_level
  have hpos : 0 < primCharModFour.conductor := Nat.pos_of_ne_zero primCharModFour.conductor_ne_zero
  have hle : primCharModFour.conductor ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases hc : primCharModFour.conductor
  · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc) primCharModFour_ne_one
  · exfalso
    rcases (hc ▸ primCharModFour.factorsThrough_conductor : primCharModFour.FactorsThrough 2)
      with ⟨h24, χ₀, hχ₀⟩
    have hev : primCharModFour (3 : ℤ) = χ₀ (3 : ℤ) :=
      hχ₀ ▸ DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ h24 (by decide)
    rw [show ((3 : ℤ) : ZMod 2) = 1 from by decide, map_one,
      show ((3 : ℤ) : ZMod 4) = 3 from by decide, primCharModFour_apply_three] at hev
    norm_num at hev
  · exact absurd hdvd (by decide)
  · rfl

/-- Primitive quartic Dirichlet character modulo `5` sending the generator `2` to `Complex.I`. -/
def quarticCharModFive : DirichletCharacter ℂ 5 where
  toFun x := if x.val = 1 then 1 else if x.val = 2 then Complex.I
    else if x.val = 3 then -Complex.I else if x.val = 4 then -1 else 0
  map_one' := by
    rw [show (1 : ZMod 5).val = 1 from by decide]
    norm_num
  map_mul' x y := by
    rw [ZMod.val_mul]
    have hx : x.val < 5 := ZMod.val_lt x
    have hy : y.val < 5 := ZMod.val_lt y
    generalize x.val = xv at *
    generalize y.val = yv at *
    interval_cases xv
    all_goals interval_cases yv
    all_goals norm_num [Complex.I_sq]
  map_nonunit' a ha := by
    have hav : a.val < 5 := ZMod.val_lt a
    rw [← ZMod.natCast_zmod_val a] at ha
    generalize a.val = av at *
    interval_cases av
    · norm_num
    · exact absurd (isUnit_iff_exists_inv.mpr ⟨1, by decide⟩) ha
    · exact absurd (isUnit_iff_exists_inv.mpr ⟨3, by decide⟩) ha
    · exact absurd (isUnit_iff_exists_inv.mpr ⟨2, by decide⟩) ha
    · exact absurd (isUnit_iff_exists_inv.mpr ⟨4, by decide⟩) ha

/-- Evaluation of `quarticCharModFive` at the generator `2 : ZMod 5`. -/
theorem quarticCharModFive_apply_two : quarticCharModFive 2 = Complex.I := by
  change quarticCharModFive.toFun 2 = Complex.I
  dsimp only [quarticCharModFive]
  rw [show (2 : ZMod 5).val = 2 from by decide]
  norm_num

/-- Evaluation of `quarticCharModFive⁻¹` at `2 : ZMod 5`. -/
theorem quarticCharModFive_inv_apply_two : quarticCharModFive⁻¹ 2 = -Complex.I := by
  rw [MulChar.inv_apply_eq_inv', quarticCharModFive_apply_two, Complex.inv_I]

/-- Nontriviality of `quarticCharModFive`. -/
theorem quarticCharModFive_ne_one : quarticCharModFive ≠ 1 :=
  ne_one_of_im_ne_zero (a := 2) (isUnit_iff_exists_inv.mpr ⟨3, by decide⟩)
    (by simp [quarticCharModFive_apply_two])

/-- The square `quarticCharModFive ^ 2` is the nontrivial quadratic character modulo `5`. -/
theorem quarticCharModFive_sq_ne_one : quarticCharModFive ^ 2 ≠ 1 :=
  ne_one_of_apply_ne (a := 2) (isUnit_iff_exists_inv.mpr ⟨3, by decide⟩) <| by
    rw [MulChar.pow_apply' _ two_ne_zero, quarticCharModFive_apply_two, Complex.I_sq]
    norm_num

/-- Fourth-power identity `quarticCharModFive ^ 4 = 1`. -/
theorem quarticCharModFive_pow_four : quarticCharModFive ^ 4 = 1 := by
  ext u
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  change (quarticCharModFive.toFun (u : ZMod 5)) ^ 4 = 1
  dsimp only [quarticCharModFive]
  have hu : (u : ZMod 5).val < 5 := ZMod.val_lt (u : ZMod 5)
  have hu0 : (u : ZMod 5).val ≠ 0 := fun h0 ↦ by
    have hu_z : (u : ZMod 5) = 0 := by simpa [h0] using (ZMod.natCast_zmod_val (u : ZMod 5)).symm
    have h01 := u.val_inv
    rw [hu_z, zero_mul] at h01
    exact absurd h01 (by decide)
  generalize (u : ZMod 5).val = uv at *
  have hi4 : Complex.I ^ 4 = 1 := by
    rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]
    norm_num
  have hni4 : (-Complex.I) ^ 4 = 1 := by rw [show (-Complex.I) ^ 4 = Complex.I ^ 4 by ring, hi4]
  interval_cases uv
  · exact absurd rfl hu0
  · norm_num
  · norm_num [hi4]
  · norm_num [hni4]
  · norm_num

/-- Exact multiplicative order `4` of `quarticCharModFive`. -/
theorem orderOf_quarticCharModFive : orderOf quarticCharModFive = 4 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨quarticCharModFive_pow_four, fun m hm4 hm0 ↦ ?_⟩
  interval_cases m
  · simpa using quarticCharModFive_ne_one
  · exact quarticCharModFive_sq_ne_one
  · intro h3
    have h4 := quarticCharModFive_pow_four
    rw [show (4 : ℕ) = 3 + 1 from rfl, pow_add, pow_one, h3, one_mul] at h4
    exact quarticCharModFive_ne_one h4

/-- Genuine non-self-duality `quarticCharModFive ≠ quarticCharModFive⁻¹`. -/
theorem quarticCharModFive_ne_inv : quarticCharModFive ≠ quarticCharModFive⁻¹ := fun h ↦ by
  have hval : quarticCharModFive 2 = quarticCharModFive⁻¹ 2 := congr($h 2)
  rw [quarticCharModFive_apply_two, quarticCharModFive_inv_apply_two] at hval
  have him := congr_arg Complex.im hval
  norm_num at him

/-- Primitivity of `quarticCharModFive` at prime modulus `5`. -/
theorem isPrimitive_quarticCharModFive : quarticCharModFive.IsPrimitive :=
  ((Nat.prime_five.dvd_iff_eq fun h1 ↦ quarticCharModFive_ne_one
    (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)).mp
      quarticCharModFive.conductor_dvd_level).symm

private lemma changeLevel_mul_inv_int {M₁ M₂ N : ℕ} (h₁ : M₁ ∣ N) (h₂ : M₂ ∣ N)
    (χ₁ : DirichletCharacter ℂ M₁) (χ₂ : DirichletCharacter ℂ M₂) {a : ℤ} (ha : IsCoprime a N) :
    (DirichletCharacter.changeLevel h₁ χ₁ * (DirichletCharacter.changeLevel h₂ χ₂)⁻¹) a =
      χ₁ a * (χ₂ a)⁻¹ := by
  rw [MulChar.mul_apply, MulChar.inv_apply_eq_inv',
    DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ ha,
    DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ ha]

/-- Level-`12` cross-modulus product lifting `primCharModThree` and `primCharModFour⁻¹`. -/
noncomputable def crossCharModTwelve : DirichletCharacter ℂ 12 :=
  DirichletCharacter.changeLevel (by decide : 3 ∣ 12) primCharModThree *
    (DirichletCharacter.changeLevel (by decide : 4 ∣ 12) primCharModFour)⁻¹

/-- Evaluation of `crossCharModTwelve` at `5 : ZMod 12`. -/
theorem crossCharModTwelve_apply_five : crossCharModTwelve 5 = -1 := by
  change crossCharModTwelve (5 : ℤ) = -1
  rw [crossCharModTwelve, changeLevel_mul_inv_int _ _ _ _ (by decide),
    show ((5 : ℤ) : ZMod 3) = 2 from by decide, show ((5 : ℤ) : ZMod 4) = 1 from by decide,
    primCharModThree_apply_two, map_one]
  norm_num

/-- Evaluation of `crossCharModTwelve` at `7 : ZMod 12`. -/
theorem crossCharModTwelve_apply_seven : crossCharModTwelve 7 = -1 := by
  change crossCharModTwelve (7 : ℤ) = -1
  rw [crossCharModTwelve, changeLevel_mul_inv_int _ _ _ _ (by decide),
    show ((7 : ℤ) : ZMod 3) = 1 from by decide, show ((7 : ℤ) : ZMod 4) = 3 from by decide,
    map_one, primCharModFour_apply_three]
  norm_num

/-- Cross-modulus product nontriviality `crossCharModTwelve ≠ 1`. -/
theorem crossCharModTwelve_ne_one : crossCharModTwelve ≠ 1 :=
  ne_one_of_apply_neg_one (isUnit_iff_exists_inv.mpr ⟨5, by decide⟩) crossCharModTwelve_apply_five

/-- Level-`15` cross-modulus product lifting `quarticCharModFive` and `primCharModThree⁻¹`. -/
noncomputable def crossCharModFifteen : DirichletCharacter ℂ 15 :=
  DirichletCharacter.changeLevel (by decide : 5 ∣ 15) quarticCharModFive *
    (DirichletCharacter.changeLevel (by decide : 3 ∣ 15) primCharModThree)⁻¹

/-- Evaluation of `crossCharModFifteen` at `2 : ZMod 15`. -/
theorem crossCharModFifteen_apply_two : crossCharModFifteen 2 = -Complex.I := by
  change crossCharModFifteen (2 : ℤ) = -Complex.I
  rw [crossCharModFifteen, changeLevel_mul_inv_int _ _ _ _ (by decide),
    show ((2 : ℤ) : ZMod 5) = 2 from by decide, show ((2 : ℤ) : ZMod 3) = 2 from by decide,
    quarticCharModFive_apply_two, primCharModThree_apply_two]
  norm_num

/-- Cross-modulus product nontriviality `crossCharModFifteen ≠ 1`. -/
theorem crossCharModFifteen_ne_one : crossCharModFifteen ≠ 1 :=
  ne_one_of_im_ne_zero (a := 2) (isUnit_iff_exists_inv.mpr ⟨8, by decide⟩)
    (by simp [crossCharModFifteen_apply_two])

/-- Level-`15` cross-modulus product lifting `quarticCharModFive⁻¹` and `primCharModThree⁻¹`. -/
noncomputable def conjCrossCharModFifteen : DirichletCharacter ℂ 15 :=
  DirichletCharacter.changeLevel (by decide : 5 ∣ 15) quarticCharModFive⁻¹ *
    (DirichletCharacter.changeLevel (by decide : 3 ∣ 15) primCharModThree)⁻¹

/-- Evaluation of `conjCrossCharModFifteen` at `2 : ZMod 15`. -/
theorem conjCrossCharModFifteen_apply_two : conjCrossCharModFifteen 2 = Complex.I := by
  change conjCrossCharModFifteen (2 : ℤ) = Complex.I
  rw [conjCrossCharModFifteen, changeLevel_mul_inv_int _ _ _ _ (by decide),
    show ((2 : ℤ) : ZMod 5) = 2 from by decide, show ((2 : ℤ) : ZMod 3) = 2 from by decide,
    quarticCharModFive_inv_apply_two, primCharModThree_apply_two]
  norm_num

/-- Cross-modulus product nontriviality `conjCrossCharModFifteen ≠ 1`. -/
theorem conjCrossCharModFifteen_ne_one : conjCrossCharModFifteen ≠ 1 :=
  ne_one_of_im_ne_zero (a := 2) (isUnit_iff_exists_inv.mpr ⟨8, by decide⟩)
    (by simp [conjCrossCharModFifteen_apply_two])

/-! ### `S`-depleted Dirichlet `L`-functions and pole-removed continuations -/

/-- `S`-depleted Dirichlet `L`-function with local Euler factors at primes in `S` removed. -/
noncomputable def dirichletLAway {N : ℕ} [NeZero N] (S : Finset ℕ) (χ : DirichletCharacter ℂ N)
    (s : ℂ) : ℂ :=
  (∏ p ∈ S.filter Nat.Prime, (1 - χ p * (p : ℂ) ^ (-s))) * DirichletCharacter.LFunction χ s

/-- Entire pole-removed Riemann zeta factor equal to `(s - 1) * riemannZeta s` away from `1`. -/
noncomputable def mulSubOneRiemannZeta : ℂ → ℂ :=
  Function.update (fun s : ℂ ↦ (s - 1) * riemannZeta s) 1 1

/-- Entire pole-removed `S`-depleted trivial Dirichlet `L`-function. -/
noncomputable def mulSubOneDirichletLAway (S : Finset ℕ) (s : ℂ) : ℂ :=
  (∏ p ∈ S.filter Nat.Prime, (1 - (p : ℂ) ^ (-s))) * mulSubOneRiemannZeta s

private lemma differentiable_primeFinsetFactor {N : ℕ} (S : Finset ℕ)
    (χ : DirichletCharacter ℂ N) :
    Differentiable ℂ (fun s : ℂ ↦ ∏ p ∈ S.filter Nat.Prime, (1 - χ p * (p : ℂ) ^ (-s))) := fun _ ↦
  DifferentiableAt.fun_finsetProd fun p hp ↦ (differentiableAt_const 1).sub
    ((differentiableAt_const (χ p)).mul (differentiableAt_id.neg.const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero))))

/-- Differentiability of `dirichletLAway S χ` at `s` whenever `s ≠ 1` or `χ ≠ 1`. -/
theorem differentiableAt_dirichletLAway {N : ℕ} [NeZero N] (S : Finset ℕ)
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s ≠ 1 ∨ χ ≠ 1) :
    DifferentiableAt ℂ (dirichletLAway S χ) s :=
  (differentiable_primeFinsetFactor S χ s).mul
    (DirichletCharacter.differentiableAt_LFunction χ s hs)

/-- When `χ ≠ 1`, `dirichletLAway S χ` is entire on all of `ℂ`. -/
theorem differentiable_dirichletLAway {N : ℕ} [NeZero N] (S : Finset ℕ)
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) : Differentiable ℂ (dirichletLAway S χ) :=
  fun _ ↦ differentiableAt_dirichletLAway S χ (Or.inr hχ)

/-- Trivial-character modulo `1` formula for `dirichletLAway`. -/
theorem dirichletLAway_modOne_eq (S : Finset ℕ) (s : ℂ) :
    dirichletLAway S (1 : DirichletCharacter ℂ 1) s =
      (∏ p ∈ S.filter Nat.Prime, (1 - (p : ℂ) ^ (-s))) * riemannZeta s := by
  unfold dirichletLAway
  rw [DirichletCharacter.LFunction_modOne_eq]
  exact congr_arg (· * _)
    (Finset.prod_congr rfl fun _ _ ↦ by rw [DirichletCharacter.modOne_eq_one', one_mul])

/-- Level-independence of `dirichletLAway S 1` away from `s = 1` when `N.primeFactors ⊆ S`. -/
theorem dirichletLAway_trivChar_eq_modOne {N : ℕ} [NeZero N] {S : Finset ℕ}
    (hS : N.primeFactors ⊆ S) {s : ℂ} (hs : s ≠ 1) :
    dirichletLAway S (1 : DirichletCharacter ℂ N) s =
      dirichletLAway S (1 : DirichletCharacter ℂ 1) s := by
  rw [dirichletLAway, show DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s =
      (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s from
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hs,
    dirichletLAway_modOne_eq, ← mul_assoc]
  congr 1
  have hsub : N.primeFactors ⊆ S.filter Nat.Prime := fun p hp ↦
    Finset.mem_filter.mpr ⟨hS hp, Nat.prime_of_mem_primeFactors hp⟩
  rw [← Finset.prod_sdiff hsub]
  have hram : ∏ p ∈ N.primeFactors, (1 - (1 : DirichletCharacter ℂ N) p * (p : ℂ) ^ (-s)) = 1 :=
    Finset.prod_eq_one fun p hp ↦ by
      have hnu : ¬ IsUnit (p : ZMod N) := by
        rw [ZMod.isUnit_prime_iff_not_dvd (Nat.prime_of_mem_primeFactors hp)]
        exact not_not.mpr (Nat.dvd_of_mem_primeFactors hp)
      rw [MulChar.map_nonunit _ hnu, zero_mul, sub_zero]
  rw [hram, mul_one]
  have hunram : ∏ p ∈ S.filter Nat.Prime \ N.primeFactors,
      (1 - (1 : DirichletCharacter ℂ N) p * (p : ℂ) ^ (-s)) =
      ∏ p ∈ S.filter Nat.Prime \ N.primeFactors, (1 - (p : ℂ) ^ (-s)) :=
    Finset.prod_congr rfl fun p hp ↦ by
      rcases Finset.mem_sdiff.mp hp with ⟨hpS, hpN⟩
      have hpr : p.Prime := (Finset.mem_filter.mp hpS).2
      have hnd : ¬ p ∣ N := fun hd ↦ hpN (Nat.mem_primeFactors.mpr ⟨hpr, hd, NeZero.ne N⟩)
      rw [MulChar.one_apply ((ZMod.isUnit_prime_iff_not_dvd hpr).mpr hnd), one_mul]
  rw [hunram, Finset.prod_sdiff hsub]

/-- Holomorphy of `dirichletLAway S (1 : DirichletCharacter ℂ 1)` on `ℂ \ {1}`. -/
theorem differentiableOn_dirichletLAway_modOne (S : Finset ℕ) :
    DifferentiableOn ℂ (dirichletLAway S (1 : DirichletCharacter ℂ 1)) ({1}ᶜ) :=
  fun _ hs ↦ (differentiableAt_dirichletLAway S _ (Or.inl hs)).differentiableWithinAt

/-- Away from `s = 1`, `mulSubOneRiemannZeta s = (s - 1) * riemannZeta s`. -/
theorem mulSubOneRiemannZeta_eq_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    mulSubOneRiemannZeta s = (s - 1) * riemannZeta s := Function.update_of_ne hs 1 _

/-- Residue normalization `mulSubOneRiemannZeta 1 = 1`. -/
@[scoped simp] theorem mulSubOneRiemannZeta_apply_one : mulSubOneRiemannZeta 1 = 1 :=
  Function.update_self 1 1 _

/-- The pole-removed Riemann zeta factor `mulSubOneRiemannZeta` is entire on `ℂ`. -/
theorem differentiable_mulSubOneRiemannZeta : Differentiable ℂ mulSubOneRiemannZeta := fun s ↦ by
  have hne : ∀ {z : ℂ}, z ≠ 1 → DifferentiableAt ℂ mulSubOneRiemannZeta z := fun hz ↦ by
    refine (((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hz)).congr_of_eventuallyEq ?_)
    filter_upwards [eventually_ne_nhds hz] with w hw using Function.update_of_ne hw 1 _
  rcases ne_or_eq s 1 with hs | rfl
  · exact hne hs
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with z hz using hne hz
    · exact continuousAt_update_same.mpr riemannZeta_residue_one

/-- Entirety of `mulSubOneDirichletLAway S` on all of `ℂ`. -/
theorem differentiable_mulSubOneDirichletLAway (S : Finset ℕ) :
    Differentiable ℂ (mulSubOneDirichletLAway S) := fun s ↦
  (DifferentiableAt.fun_finsetProd fun _ hp ↦ (differentiableAt_const 1).sub
    (differentiableAt_id.neg.const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero)))).mul
    (differentiable_mulSubOneRiemannZeta s)

/-- Away from `s = 1`, `mulSubOneDirichletLAway S s = (s - 1) * dirichletLAway S 1 s`. -/
theorem mulSubOneDirichletLAway_eq_of_ne_one (S : Finset ℕ) {s : ℂ} (hs : s ≠ 1) :
    mulSubOneDirichletLAway S s = (s - 1) * dirichletLAway S (1 : DirichletCharacter ℂ 1) s := by
  rw [mulSubOneDirichletLAway, mulSubOneRiemannZeta_eq_of_ne_one hs, dirichletLAway_modOne_eq]
  ring

/-- Evaluation of `mulSubOneDirichletLAway S` at `s = 1`. -/
theorem mulSubOneDirichletLAway_apply_one (S : Finset ℕ) :
    mulSubOneDirichletLAway S 1 = ∏ p ∈ S.filter Nat.Prime, (1 - (p : ℂ) ^ (-1 : ℂ)) := by
  rw [mulSubOneDirichletLAway, mulSubOneRiemannZeta_apply_one, mul_one]

/-- Nonvanishing of the residue `mulSubOneDirichletLAway S 1` at `s = 1`. -/
theorem mulSubOneDirichletLAway_apply_one_ne_zero (S : Finset ℕ) :
    mulSubOneDirichletLAway S 1 ≠ 0 ∧ (∏ p ∈ S.filter Nat.Prime, (1 - (p : ℂ) ^ (-1 : ℂ))) ≠ 0 := by
  have hprod : (∏ p ∈ S.filter Nat.Prime, (1 - (p : ℂ) ^ (-1 : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
      rw [cpow_neg_one, sub_ne_zero]
      exact fun h1 ↦ (Finset.mem_filter.mp hp).2.ne_one
        (Nat.cast_injective ((Nat.cast_one (R := ℂ)).symm ▸ inv_eq_one.mp h1.symm))
  exact ⟨mulSubOneDirichletLAway_apply_one S ▸ hprod, hprod⟩

/-- Punctured-neighborhood residue limit of `(s - 1) * dirichletLAway S 1 s` as `s → 1`. -/
theorem tendsto_mul_sub_one_dirichletLAway_modOne (S : Finset ℕ) :
    Tendsto (fun s ↦ (s - 1) * dirichletLAway S (1 : DirichletCharacter ℂ 1) s) (𝓝[≠] 1)
      (𝓝 (∏ p ∈ S.filter Nat.Prime, (1 - (p : ℂ) ^ (-1 : ℂ)))) := by
  rw [← mulSubOneDirichletLAway_apply_one S]
  refine Tendsto.congr' ?_ ((differentiable_mulSubOneDirichletLAway S 1).continuousAt.tendsto
    |>.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with s hs using mulSubOneDirichletLAway_eq_of_ne_one S hs

private lemma one_sub_char_mul_prime_cpow_ne_zero {N : ℕ} (χ : DirichletCharacter ℂ N) {p : ℕ}
    (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : 1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  rw [sub_ne_zero]
  intro heq
  have hnorm : ‖χ p * (p : ℂ) ^ (-s)‖ = 1 := heq ▸ norm_one
  have hcpow : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hp.pos), neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hp.one_lt) (neg_lt_zero.mpr hs)
  exact ((norm_mul (χ p) _).symm ▸
    (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one p)).trans_lt hcpow).ne hnorm

private lemma hasProd_congr_fun {α : Type*} {f g : α → ℂ} {a : ℂ} (hf : HasProd f a)
    (hfg : ∀ x, f x = g x) : HasProd g a := funext hfg ▸ hf

/-- `HasProd` Euler product representation of `dirichletLAway S χ s` on `{s : ℂ | 1 < s.re}`. -/
theorem hasProd_dirichletLAway {N : ℕ} [NeZero N] (S : Finset ℕ) (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ if p.1 ∈ S then 1 else (1 - χ p.1 * (p.1 : ℂ) ^ (-s))⁻¹)
      (dirichletLAway S χ s) := by
  let f : Subtype Nat.Prime → ℂ := fun p ↦ if p.1 ∈ S then 1 - χ p.1 * (p.1 : ℂ) ^ (-s) else 1
  have hf_supp : ∀ p ∉ S.subtype Nat.Prime, f p = 1 := fun p hp ↦ by
    simp [f, show p.1 ∉ S from fun h ↦ hp (Finset.mem_subtype.mpr h)]
  have hf_fin : f.HasFiniteMulSupport :=
    (S.subtype Nat.Prime).finite_toSet.subset (Function.mulSupport_subset_iff'.mpr hf_supp)
  have hf_prod : ∏' p : Subtype Nat.Prime, f p =
      ∏ p ∈ S.filter Nat.Prime, (1 - χ p * (p : ℂ) ^ (-s)) := by
    rw [tprod_eq_prod hf_supp]
    exact Finset.prod_bij (fun (p : Subtype Nat.Prime) _ ↦ p.1)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hp, p.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).2⟩,
        Finset.mem_subtype.mpr (Finset.mem_filter.mp hq).1, rfl⟩)
      fun p hp ↦ by simp [f, Finset.mem_subtype.mp hp]
  have hf : HasProd (fun p : Nat.Primes ↦ f p)
      (∏ p ∈ S.filter Nat.Prime, (1 - χ p * (p : ℂ) ^ (-s))) :=
    hf_prod ▸ (multipliable_of_hasFiniteMulSupport hf_fin).hasProd
  have hg : HasProd (fun p : Nat.Primes ↦ (1 - χ p.1 * (p.1 : ℂ) ^ (-s))⁻¹)
      (DirichletCharacter.LFunction χ s) :=
    DirichletCharacter.LFunction_eq_LSeries χ hs ▸
      DirichletCharacter.LSeries_eulerProduct_hasProd χ hs
  refine hasProd_congr_fun (hf.mul hg) fun p ↦ ?_
  by_cases hpS : p.1 ∈ S
  · simp only [f, hpS, ↓reduceIte]
    exact mul_inv_cancel₀ (one_sub_char_mul_prime_cpow_ne_zero χ p.2 (zero_lt_one.trans hs))
  · simp [f, hpS]

/-- Euler product identity for `dirichletLAway S χ s` on `{s : ℂ | 1 < s.re}`. -/
theorem eulerProduct_dirichletLAway {N : ℕ} [NeZero N] (S : Finset ℕ) (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes, (if p.1 ∈ S then 1 else (1 - χ p.1 * (p.1 : ℂ) ^ (-s))⁻¹)) =
      dirichletLAway S χ s := (hasProd_dirichletLAway S χ hs).tprod_eq

private lemma conj_dirichletChar_apply {N : ℕ} (χ : DirichletCharacter ℂ N) (a : ZMod N) :
    starRingEnd ℂ (χ a) = χ⁻¹ a := by
  by_cases ha : IsUnit a
  · rw [MulChar.inv_apply_eq_inv']
    have hnorm : ‖χ a‖ = 1 := ha.unit_spec ▸ DirichletCharacter.unit_norm_eq_one χ ha.unit
    exact eq_inv_of_mul_eq_one_left
      (by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, ofReal_one])
  · rw [MulChar.map_nonunit χ ha, MulChar.map_nonunit χ⁻¹ ha, map_zero]

private lemma natCast_cpow_conj (n : ℕ) (z : ℂ) :
    (n : ℂ) ^ (starRingEnd ℂ z) = starRingEnd ℂ ((n : ℂ) ^ z) := by
  have harg : (n : ℂ).arg ≠ Real.pi := by
    rw [← ofReal_natCast, arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
    exact Real.pi_ne_zero.symm
  simpa [Complex.conj_natCast] using Complex.cpow_conj (n : ℂ) z harg

/-- Conjugate symmetry of `dirichletLAway S χ` on `{s : ℂ | 1 < s.re}`. -/
theorem dirichletLAway_inv_conj {N : ℕ} [NeZero N] (S : Finset ℕ) (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    dirichletLAway S χ⁻¹ (starRingEnd ℂ s) = starRingEnd ℂ (dirichletLAway S χ s) := by
  rw [dirichletLAway, dirichletLAway, map_mul, DirichletCharacter.LFunction_eq_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ⁻¹ (by simpa using hs)]
  congr 1
  · rw [map_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ by
      rw [map_sub, map_one, map_mul, conj_dirichletChar_apply, ← map_neg, natCast_cpow_conj]
  · unfold LSeries
    rw [Complex.conj_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn, map_div₀, conj_dirichletChar_apply, natCast_cpow_conj]

/-- Global conjugate symmetry of `dirichletLAway S χ` for all `s : ℂ` whenever `χ ≠ 1`. -/
theorem dirichletLAway_inv_conj_of_ne_one {N : ℕ} [NeZero N] (S : Finset ℕ)
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (s : ℂ) :
    dirichletLAway S χ⁻¹ (starRingEnd ℂ s) = starRingEnd ℂ (dirichletLAway S χ s) := by
  let f : ℂ → ℂ := fun z ↦ dirichletLAway S χ⁻¹ z
  let g : ℂ → ℂ := starRingEnd ℂ ∘ dirichletLAway S χ ∘ starRingEnd ℂ
  have hf_an : AnalyticOnNhd ℂ f Set.univ :=
    (differentiable_dirichletLAway S (inv_ne_one.mpr hχ)).differentiableOn.analyticOnNhd isOpen_univ
  have hg_an : AnalyticOnNhd ℂ g Set.univ :=
    (Differentiable.differentiableOn fun z ↦ differentiableAt_conj_conj_iff.mpr
      (differentiable_dirichletLAway S hχ (starRingEnd ℂ z))).analyticOnNhd isOpen_univ
  have hev : f =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    simpa [f, g, Function.comp_apply] using
      dirichletLAway_inv_conj S χ (s := starRingEnd ℂ z) (by simpa using hz)
  simpa [f, g, Function.comp_apply] using hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an
    isPreconnected_univ (Set.mem_univ (2 : ℂ)) hev (Set.mem_univ (starRingEnd ℂ s))

/-- Nonvanishing of `dirichletLAway S χ s` across `1 ≤ s.re` (away from `s = 1` when `χ = 1`). -/
theorem dirichletLAway_ne_zero_of_one_le_re {N : ℕ} [NeZero N] (S : Finset ℕ)
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hχs : χ ≠ 1 ∨ s ≠ 1) (hs : 1 ≤ s.re) :
    dirichletLAway S χ s ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ hp ↦
    one_sub_char_mul_prime_cpow_ne_zero χ (Finset.mem_filter.mp hp).2 (zero_lt_one.trans_le hs))
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχs hs)

private lemma tendsto_LFunction_atTop {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    Tendsto (fun x : ℝ ↦ DirichletCharacter.LFunction χ x) atTop (𝓝 1) := by
  have habs : LSeries.abscissaOfAbsConv (χ ·) < ⊤ :=
    (DirichletCharacter.abscissaOfAbsConv_eq_one (NeZero.ne N) χ).symm ▸ EReal.coe_lt_top 1
  have ht := LSeries.tendsto_atTop habs
  rw [Nat.cast_one, map_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hx)).symm

private lemma tendsto_two_cpow_mul_LFunction_sub_one {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    Tendsto (fun x : ℝ ↦ (2 : ℂ) ^ (x : ℂ) * (DirichletCharacter.LFunction χ x - 1))
      atTop (𝓝 (χ 2)) := by
  let f : ℕ → ℂ := fun m ↦ if m ≤ 1 then 0 else χ m
  have hf_bdd : ∀ n : ℕ, n ≠ 0 → ‖f n‖ ≤ 1 := fun n _ ↦ by
    simp only [f]
    split_ifs
    · simp
    · exact χ.norm_le_one n
  have habs : LSeries.abscissaOfAbsConv f < ⊤ := (LSeriesSummable.abscissaOfAbsConv_le
    (LSeriesSummable_of_bounded_of_one_lt_re hf_bdd (s := 2) (by norm_num))).trans_lt (by norm_num)
  have ht := LSeries.tendsto_cpow_mul_atTop (n := 1) (fun m hm ↦ by simp [f, hm]) habs
  rw [show f (1 + 1) = χ 2 by simp [f]] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx_re : 1 < (x : ℂ).re := by simpa using hx
  have hsum_d : LSeriesSummable LSeries.delta x :=
    summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp [LSeries.term_of_ne_zero hn0, LSeries.delta,
          show n ≠ 1 from fun h ↦ hn (Finset.mem_singleton.mpr h)]
  rw [Nat.cast_one, one_add_one_eq_two, DirichletCharacter.LFunction_eq_LSeries χ hx_re]
  congr 1
  have hadd : LSeries (f + LSeries.delta) x = LSeries (χ ·) x := LSeries_congr (fun {n} _ ↦ by
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [f, LSeries.delta]
    · simp [f, show ¬ n ≤ 1 by omega, LSeries.delta, hn1]) x
  rw [← hadd, LSeries_add (LSeriesSummable_of_bounded_of_one_lt_re hf_bdd hx_re) hsum_d,
    LSeries_delta, Pi.one_apply, add_sub_cancel_right]

private lemma tendsto_prime_neg_cpow_atTop {q : ℕ} (hq : q.Prime) :
    Tendsto (fun x : ℝ ↦ (q : ℂ) ^ (-(x : ℂ))) atTop (𝓝 0) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_rpow_atTop_of_base_lt_one (q : ℝ)⁻¹ (by linarith [inv_pos.mpr hq_pos])
      (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hq.one_lt)))
  rw [ofReal_zero] at ht
  refine ht.congr fun x ↦ ?_
  simp only [Function.comp_apply]
  rw [Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le, ofReal_cpow hq_pos.le,
    ofReal_natCast, ofReal_neg]

private lemma tendsto_primeFinsetFactor_pair {N : ℕ} (S : Finset ℕ) (χ : DirichletCharacter ℂ N) :
    Tendsto (fun x : ℝ ↦ ∏ p ∈ S.filter Nat.Prime, (1 - χ p * (p : ℂ) ^ (-(x : ℂ)))) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ ↦ (2 : ℂ) ^ (x : ℂ) *
      ((∏ p ∈ S.filter Nat.Prime, (1 - χ p * (p : ℂ) ^ (-(x : ℂ)))) - 1))
      atTop (𝓝 (if 2 ∈ S then -χ 2 else 0)) := by
  have hmem : (2 ∈ S.filter Nat.Prime) ↔ 2 ∈ S := by simp [Nat.prime_two]
  suffices h : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      Tendsto (fun x : ℝ ↦ ∏ p ∈ T, (1 - χ p * (p : ℂ) ^ (-(x : ℂ)))) atTop (𝓝 1) ∧
      Tendsto (fun x : ℝ ↦ (2 : ℂ) ^ (x : ℂ) *
        ((∏ p ∈ T, (1 - χ p * (p : ℂ) ^ (-(x : ℂ)))) - 1)) atTop (𝓝 (if 2 ∈ T then -χ 2 else 0)) by
    simpa only [hmem] using h (S.filter Nat.Prime) fun _ hp ↦ (Finset.mem_filter.mp hp).2
  intro T hT
  induction T using Finset.induction with
  | empty => simp
  | insert q T hqT ih =>
    rw [Finset.forall_mem_insert] at hT
    rcases ih hT.2 with ⟨ih1, ih2⟩
    have h1 : Tendsto (fun x : ℝ ↦ 1 - χ q * (q : ℂ) ^ (-(x : ℂ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (Tendsto.const_mul (χ q) (tendsto_prime_neg_cpow_atTop hT.1))
    refine ⟨by simpa [Finset.prod_insert hqT] using h1.mul ih1, ?_⟩
    have halg : ∀ x : ℝ, (2 : ℂ) ^ (x : ℂ) *
        ((∏ p ∈ insert q T, (1 - χ p * (p : ℂ) ^ (-(x : ℂ)))) - 1) =
        (1 - χ q * (q : ℂ) ^ (-(x : ℂ))) *
          ((2 : ℂ) ^ (x : ℂ) * ((∏ p ∈ T, (1 - χ p * (p : ℂ) ^ (-(x : ℂ)))) - 1)) -
        χ q * ((2 : ℂ) ^ (x : ℂ) * (q : ℂ) ^ (-(x : ℂ))) := fun x ↦ by
      rw [Finset.prod_insert hqT]
      ring
    simp_rw [halg]
    rcases eq_or_ne q 2 with rfl | hq2
    · simp only [Finset.mem_insert_self, ↓reduceIte]
      simp only [hqT, ↓reduceIte] at ih2
      have hc : Tendsto (fun x : ℝ ↦ χ 2 * ((2 : ℂ) ^ (x : ℂ) * ((2 : ℕ) : ℂ) ^ (-(x : ℂ))))
          atTop (𝓝 (χ 2 * 1)) := tendsto_const_nhds.congr fun x ↦ by
        rw [Nat.cast_ofNat, ← cpow_add _ _ two_ne_zero, add_neg_cancel, cpow_zero]
      simpa using (h1.mul ih2).sub hc
    · simp only [show (2 ∈ insert q T) ↔ 2 ∈ T by simp [hq2.symm]]
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hT.1.pos
      have hbase_lt : (2 : ℝ) / q < 1 :=
        (div_lt_one hq_pos).mpr (Nat.ofNat_lt_cast.mpr (lt_of_le_of_ne hT.1.two_le hq2.symm))
      have hr0 : Tendsto (fun x : ℝ ↦ χ q * ((2 : ℂ) ^ (x : ℂ) * (q : ℂ) ^ (-(x : ℂ))))
          atTop (𝓝 0) := by
        have ht := Tendsto.const_mul (χ q) (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_rpow_atTop_of_base_lt_one (2 / q) (by linarith [div_pos two_pos hq_pos])
            hbase_lt))
        rw [ofReal_zero, mul_zero] at ht
        refine ht.congr fun x ↦ ?_
        simp only [Function.comp_apply]
        rw [Real.div_rpow zero_le_two hq_pos.le, div_eq_mul_inv, ← Real.rpow_neg hq_pos.le,
          ofReal_mul, ofReal_cpow zero_le_two, ofReal_cpow hq_pos.le, ofReal_ofNat,
          ofReal_natCast, ofReal_neg]
      simpa using (h1.mul ih2).sub hr0

/-- Limit `dirichletLAway S χ x → 1` as `x → +∞` along `ℝ`. -/
theorem tendsto_dirichletLAway_atTop {N : ℕ} [NeZero N] (S : Finset ℕ)
    (χ : DirichletCharacter ℂ N) : Tendsto (fun x : ℝ ↦ dirichletLAway S χ x) atTop (𝓝 1) := by
  unfold dirichletLAway
  simpa using (tendsto_primeFinsetFactor_pair S χ).1.mul (tendsto_LFunction_atTop χ)

/-- Asymptotic recovery of the prime-`2` coefficient of `dirichletLAway S χ` as `x → +∞` in `ℝ`. -/
theorem tendsto_two_cpow_mul_dirichletLAway_sub_one {N : ℕ} [NeZero N] (S : Finset ℕ)
    (χ : DirichletCharacter ℂ N) :
    Tendsto (fun x : ℝ ↦ (2 : ℂ) ^ (x : ℂ) * (dirichletLAway S χ x - 1))
      atTop (𝓝 (if 2 ∈ S then 0 else χ 2)) := by
  have hdecomp : ∀ x : ℝ, (2 : ℂ) ^ (x : ℂ) * (dirichletLAway S χ x - 1) =
      ((2 : ℂ) ^ (x : ℂ) * ((∏ p ∈ S.filter Nat.Prime, (1 - χ p * (p : ℂ) ^ (-(x : ℂ)))) - 1)) *
        DirichletCharacter.LFunction χ x +
      ((2 : ℂ) ^ (x : ℂ) * (DirichletCharacter.LFunction χ x - 1)) := fun x ↦ by
    set P : ℂ := ∏ p ∈ S.filter Nat.Prime, (1 - χ p * (p : ℂ) ^ (-(x : ℂ)))
    change (2 : ℂ) ^ (x : ℂ) * (P * DirichletCharacter.LFunction χ x - 1) =
      ((2 : ℂ) ^ (x : ℂ) * (P - 1)) * DirichletCharacter.LFunction χ x +
      ((2 : ℂ) ^ (x : ℂ) * (DirichletCharacter.LFunction χ x - 1))
    ring
  simp_rw [hdecomp]
  have hlim : (if 2 ∈ S then -χ 2 else 0) * 1 + χ 2 = (if 2 ∈ S then 0 else χ 2) := by
    by_cases h2 : 2 ∈ S
    · simp [h2]
    · simp [h2]
  rw [← hlim]
  exact ((tendsto_primeFinsetFactor_pair S χ).2.mul
    (tendsto_LFunction_atTop χ)).add (tendsto_two_cpow_mul_LFunction_sub_one χ)

/-! ### Degree-`2` Satake family with simple-pole Rankin–Selberg `L`-function -/

/-- Ramified prime set `S₂ = {2, 3}` for the concrete degree-`2` Satake family. -/
def rankTwoRamifiedSet : Finset ℕ := {2, 3}

/-- Concrete degree-`2` Satake family `p ↦ (χ₃(p), χ₄(p) p⁻¹)` outside `S₂ = {2, 3}`. -/
noncomputable def rankTwoSimplePoleSatake (p : ℕ) : Fin 2 → ℂ :=
  if p ∈ rankTwoRamifiedSet then 0 else ![primCharModThree p, primCharModFour p * (p : ℂ)⁻¹]

/-- Global degree-`2` standard `L`-function `L^{S₂}(s, χ₃) L^{S₂}(s + 1, χ₄)`. -/
noncomputable def rankTwoSimplePoleL (s : ℂ) : ℂ :=
  dirichletLAway rankTwoRamifiedSet primCharModThree s *
    dirichletLAway rankTwoRamifiedSet primCharModFour (s + 1)

/-- Global `2 × 2` Rankin–Selberg `L`-function of `rankTwoSimplePoleSatake`. -/
noncomputable def rankTwoSimplePoleRankinL (s : ℂ) : ℂ :=
  dirichletLAway rankTwoRamifiedSet (1 : DirichletCharacter ℂ 1) s *
    dirichletLAway rankTwoRamifiedSet crossCharModTwelve (s + 1) *
    dirichletLAway rankTwoRamifiedSet crossCharModTwelve⁻¹ (s + 1) *
    dirichletLAway rankTwoRamifiedSet (1 : DirichletCharacter ℂ 1) (s + 2)

/-- Regularized `2 × 2` Rankin–Selberg continuation removing the simple pole at `s = 1`. -/
noncomputable def rankTwoRegularizedRankinL (s : ℂ) : ℂ :=
  mulSubOneDirichletLAway rankTwoRamifiedSet s *
    dirichletLAway rankTwoRamifiedSet crossCharModTwelve (s + 1) *
    dirichletLAway rankTwoRamifiedSet crossCharModTwelve⁻¹ (s + 1) *
    dirichletLAway rankTwoRamifiedSet (1 : DirichletCharacter ℂ 1) (s + 2)

private lemma prime_not_dvd_twelve_of_not_mem {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ rankTwoRamifiedSet) : ¬ p ∣ 3 ∧ ¬ p ∣ 4 ∧ ¬ p ∣ 12 := by
  have hp2 : p ≠ 2 := fun h ↦ hpS (by simp [rankTwoRamifiedSet, h])
  have hp3 : p ≠ 3 := fun h ↦ hpS (by simp [rankTwoRamifiedSet, h])
  have hnd3 : ¬ p ∣ 3 := fun hd ↦ hp3 ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp hd).symm
  have hnd2 : ¬ p ∣ 2 := fun hd ↦ hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm
  have hnd4 : ¬ p ∣ 4 := fun hd ↦ (hp.dvd_mul.mp (show p ∣ 2 * 2 from hd)).elim hnd2 hnd2
  exact ⟨hnd3, hnd4, fun hd ↦ (hp.dvd_mul.mp (show p ∣ 4 * 3 from hd)).elim hnd4 hnd3⟩

private lemma norm_char_prime_eq_one {N : ℕ} (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ p ∣ N) : ‖χ p‖ = 1 := by
  have hu : IsUnit (p : ZMod N) := (ZMod.isUnit_prime_iff_not_dvd hp).mpr hndvd
  exact hu.unit_spec ▸ DirichletCharacter.unit_norm_eq_one χ hu.unit

private lemma char_mul_conj_prime {N : ℕ} (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime)
    (hnd : ¬ p ∣ N) : χ p * starRingEnd ℂ (χ p) = 1 := by
  rw [conj_dirichletChar_apply, ← MulChar.mul_apply, mul_inv_cancel,
    MulChar.one_apply ((ZMod.isUnit_prime_iff_not_dvd hp).mpr hnd)]

private lemma crossChar_apply_prime {M₁ M₂ N : ℕ} (h₁ : M₁ ∣ N) (h₂ : M₂ ∣ N)
    (χ₁ : DirichletCharacter ℂ M₁) (χ₂ : DirichletCharacter ℂ M₂) {p : ℕ} (hp : p.Prime)
    (hnd : ¬ p ∣ N) :
    (DirichletCharacter.changeLevel h₁ χ₁ * (DirichletCharacter.changeLevel h₂ χ₂)⁻¹) p =
      χ₁ p * starRingEnd ℂ (χ₂ p) ∧
    (DirichletCharacter.changeLevel h₁ χ₁ * (DirichletCharacter.changeLevel h₂ χ₂)⁻¹)⁻¹ p =
      χ₂ p * starRingEnd ℂ (χ₁ p) := by
  have hcop : IsCoprime (p : ℤ) N := Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hnd)
  have hfwd : (DirichletCharacter.changeLevel h₁ χ₁ * (DirichletCharacter.changeLevel h₂ χ₂)⁻¹) p =
      χ₁ p * starRingEnd ℂ (χ₂ p) := by
    rw [← Int.cast_natCast, changeLevel_mul_inv_int h₁ h₂ χ₁ χ₂ hcop, Int.cast_natCast,
      Int.cast_natCast, conj_dirichletChar_apply, MulChar.inv_apply_eq_inv']
  refine ⟨hfwd, ?_⟩
  rw [← conj_dirichletChar_apply, hfwd, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    mul_comm]

/-- Nonvanishing of `rankTwoSimplePoleSatake p 0` at unramified primes `p ∉ {2, 3}`. -/
theorem rankTwoSimplePoleSatake_zero_ne_zero {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ rankTwoRamifiedSet) : rankTwoSimplePoleSatake p 0 ≠ 0 := by
  have hnorm : ‖rankTwoSimplePoleSatake p 0‖ = 1 := by
    simp only [rankTwoSimplePoleSatake, hpS, ↓reduceIte, Matrix.cons_val_zero]
    exact norm_char_prime_eq_one primCharModThree hp (prime_not_dvd_twelve_of_not_mem hp hpS).1
  exact norm_ne_zero_iff.mp (hnorm ▸ one_ne_zero)

/-- Nonvanishing of `rankTwoSimplePoleSatake p 1` at unramified primes `p ∉ {2, 3}`. -/
theorem rankTwoSimplePoleSatake_one_ne_zero {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ rankTwoRamifiedSet) : rankTwoSimplePoleSatake p 1 ≠ 0 := by
  simp only [rankTwoSimplePoleSatake, hpS, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h1 : primCharModFour p ≠ 0 := norm_ne_zero_iff.mp
    ((norm_char_prime_eq_one primCharModFour hp (prime_not_dvd_twelve_of_not_mem hp hpS).2.1) ▸
      one_ne_zero)
  exact mul_ne_zero h1 (inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero))

/-- Distinctness of the two Satake eigenvalues at every unramified prime `p ∉ {2, 3}`. -/
theorem rankTwoSimplePoleSatake_zero_ne_one {p : ℕ} (hp : p.Prime) (hpS : p ∉ rankTwoRamifiedSet) :
    rankTwoSimplePoleSatake p 0 ≠ rankTwoSimplePoleSatake p 1 := fun heq ↦ by
  have hn := congr_arg (‖·‖) heq
  simp only [rankTwoSimplePoleSatake, hpS, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, norm_mul, norm_inv, Complex.norm_natCast] at hn
  rw [norm_char_prime_eq_one primCharModThree hp (prime_not_dvd_twelve_of_not_mem hp hpS).1,
    norm_char_prime_eq_one primCharModFour hp (prime_not_dvd_twelve_of_not_mem hp hpS).2.1,
    one_mul] at hn
  exact (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.one_lt)).ne hn.symm

/-- Global Satake norm bound `‖rankTwoSimplePoleSatake p j‖ ≤ 1` for all primes `p`. -/
theorem norm_rankTwoSimplePoleSatake_le_one {p : ℕ} (hp : p.Prime) :
    ∀ j : Fin 2, ‖rankTwoSimplePoleSatake p j‖ ≤ 1 := by
  by_cases hpS : p ∈ rankTwoRamifiedSet
  · exact fun _ ↦ by simp [rankTwoSimplePoleSatake, hpS]
  · refine forall_fin_two ?_ ?_
    · simp only [rankTwoSimplePoleSatake, hpS, ↓reduceIte, Matrix.cons_val_zero]
      exact primCharModThree.norm_le_one p
    · simp only [rankTwoSimplePoleSatake, hpS, ↓reduceIte, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, norm_mul, norm_inv, Complex.norm_natCast]
      exact (mul_le_of_le_one_left (by positivity) (primCharModFour.norm_le_one p)).trans
        (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hp.pos))

private lemma differentiableAt_shifted_dirichletLAway {N : ℕ} [NeZero N] (S : Finset ℕ)
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (c s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ ↦ dirichletLAway S χ (z + c)) s :=
  (differentiable_dirichletLAway S hχ (s + c)).comp s
    (differentiableAt_id.add (differentiableAt_const c))

private lemma differentiableAt_trivShift (S : Finset ℕ) {c s : ℂ} (hs : -1 < s.re)
    (hc : 2 ≤ c.re) :
    DifferentiableAt ℂ (fun z : ℂ ↦ dirichletLAway S (1 : DirichletCharacter ℂ 1) (z + c)) s := by
  have hne : s + c ≠ 1 := fun heq ↦ by
    have hre := congr_arg Complex.re heq
    simp only [add_re, one_re] at hre
    linarith
  exact (differentiableAt_dirichletLAway S (1 : DirichletCharacter ℂ 1) (Or.inl hne)).comp s
    (differentiableAt_id.add (differentiableAt_const c))

private lemma dirichletLAway_shift_ne_zero {N : ℕ} [NeZero N] (S : Finset ℕ)
    (χ : DirichletCharacter ℂ N) {s c : ℂ} (hs : 1 ≤ s.re) (hc : 0 ≤ c.re)
    (hχc : χ ≠ 1 ∨ 0 < c.re) : dirichletLAway S χ (s + c) ≠ 0 := by
  have hre : 1 ≤ (s + c).re := by
    simp only [add_re]
    linarith
  refine dirichletLAway_ne_zero_of_one_le_re S χ ?_ hre
  rcases hχc with hχ | hpos
  · exact Or.inl hχ
  · refine Or.inr fun heq ↦ ?_
    have hr := congr_arg Complex.re heq
    simp only [add_re, one_re] at hr
    linarith

private lemma dirichletLAway_one_add_ne_zero {N : ℕ} [NeZero N] (S : Finset ℕ)
    (χ : DirichletCharacter ℂ N) {c : ℂ} (hc : 0 < c.re) : dirichletLAway S χ (1 + c) ≠ 0 :=
  dirichletLAway_shift_ne_zero S χ (by norm_num) hc.le (Or.inr hc)

private lemma one_lt_add_nat_re {s : ℂ} (hs : 1 < s.re) (k : ℕ) : 1 < (s + k).re := by
  simp only [add_re, natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma prime_cpow_neg_add {p : ℕ} (hp : p.Prime) (s : ℂ) (k : ℕ) (c : ℂ) (hc : c = k) :
    (p : ℂ) ^ (-(s + c)) = (p : ℂ)⁻¹ ^ k * (p : ℂ) ^ (-s) := by
  rw [hc, neg_add, cpow_add _ _ (Nat.cast_ne_zero.mpr hp.ne_zero), cpow_neg (p : ℂ) (k : ℂ),
    cpow_natCast, inv_pow, mul_comm]

/-- Entirety of the degree-`2` standard `L`-function `rankTwoSimplePoleL` on all of `ℂ`. -/
theorem differentiable_rankTwoSimplePoleL : Differentiable ℂ rankTwoSimplePoleL := fun s ↦
  (differentiable_dirichletLAway rankTwoRamifiedSet primCharModThree_ne_one s).mul
    (differentiableAt_shifted_dirichletLAway rankTwoRamifiedSet primCharModFour_ne_one 1 s)

/-- Edge-line nonvanishing of `rankTwoSimplePoleL` across `1 ≤ s.re`. -/
theorem rankTwoSimplePoleL_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    rankTwoSimplePoleL s ≠ 0 :=
  mul_ne_zero (dirichletLAway_ne_zero_of_one_le_re _ _ (Or.inl primCharModThree_ne_one) hs)
    (dirichletLAway_shift_ne_zero _ _ hs (by norm_num) (Or.inl primCharModFour_ne_one))

/-- Degree-`2` Euler product identity for `rankTwoSimplePoleL` on `{s : ℂ | 1 < s.re}`. -/
theorem eulerProduct_rankTwoSimplePoleL {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes, (if p.1 ∈ rankTwoRamifiedSet then 1
      else ∏ j : Fin 2, (1 - rankTwoSimplePoleSatake p.1 j * (p.1 : ℂ) ^ (-s))⁻¹)) =
      rankTwoSimplePoleL s := by
  have hs1 : 1 < (s + 1).re := by simpa using one_lt_add_nat_re hs 1
  refine (hasProd_congr_fun ((hasProd_dirichletLAway rankTwoRamifiedSet primCharModThree hs).mul
    (hasProd_dirichletLAway rankTwoRamifiedSet primCharModFour hs1)) fun p ↦ ?_).tprod_eq
  by_cases hpS : p.1 ∈ rankTwoRamifiedSet
  · simp [hpS]
  · simp only [hpS, ↓reduceIte, Fin.prod_univ_two, rankTwoSimplePoleSatake, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, prime_cpow_neg_add p.2 s 1 1 (by norm_num),
      pow_one, mul_assoc]

/-- `2 × 2` Rankin–Selberg Euler product for `rankTwoSimplePoleRankinL` on `{s : ℂ | 1 < s.re}`. -/
theorem eulerProduct_rankTwoSimplePoleRankinL {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes, (if p.1 ∈ rankTwoRamifiedSet then 1
      else ∏ j : Fin 2, ∏ k : Fin 2, (1 - rankTwoSimplePoleSatake p.1 j *
        starRingEnd ℂ (rankTwoSimplePoleSatake p.1 k) * (p.1 : ℂ) ^ (-s))⁻¹)) =
      rankTwoSimplePoleRankinL s := by
  have hs1 : 1 < (s + 1).re := by simpa using one_lt_add_nat_re hs 1
  have hs2 : 1 < (s + 2).re := by simpa using one_lt_add_nat_re hs 2
  have hp4 := (((hasProd_dirichletLAway rankTwoRamifiedSet (1 : DirichletCharacter ℂ 1) hs).mul
    (hasProd_dirichletLAway rankTwoRamifiedSet crossCharModTwelve hs1)).mul
    (hasProd_dirichletLAway rankTwoRamifiedSet crossCharModTwelve⁻¹ hs1)).mul
    (hasProd_dirichletLAway rankTwoRamifiedSet (1 : DirichletCharacter ℂ 1) hs2)
  refine (hasProd_congr_fun hp4 fun p ↦ ?_).tprod_eq
  by_cases hpS : p.1 ∈ rankTwoRamifiedSet
  · simp [hpS]
  · rcases prime_not_dvd_twelve_of_not_mem p.2 hpS with ⟨hnd3, hnd4, hnd12⟩
    rcases crossChar_apply_prime (by decide : 3 ∣ 12) (by decide : 4 ∣ 12) primCharModThree
      primCharModFour p.2 hnd12 with ⟨hc12, hc12_inv⟩
    simp only [hpS, ↓reduceIte, Fin.prod_univ_two, rankTwoSimplePoleSatake, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, map_inv₀, Complex.conj_natCast,
      DirichletCharacter.modOne_eq_one', one_mul, char_mul_conj_prime primCharModThree p.2 hnd3,
      prime_cpow_neg_add p.2 s 1 1 (by norm_num), prime_cpow_neg_add p.2 s 2 2 (by norm_num),
      pow_one, crossCharModTwelve, hc12, hc12_inv]
    rw [show primCharModFour p.1 * (p.1 : ℂ)⁻¹ *
      (starRingEnd ℂ (primCharModFour p.1) * (p.1 : ℂ)⁻¹) =
      (primCharModFour p.1 * starRingEnd ℂ (primCharModFour p.1)) *
      (p.1 : ℂ)⁻¹ ^ 2 by ring, char_mul_conj_prime primCharModFour p.2 hnd4, one_mul]
    ring

/-- Away from `s = 1`, `rankTwoRegularizedRankinL s = (s - 1) * rankTwoSimplePoleRankinL s`. -/
theorem rankTwoRegularizedRankinL_eq_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    rankTwoRegularizedRankinL s = (s - 1) * rankTwoSimplePoleRankinL s := by
  rw [rankTwoRegularizedRankinL, rankTwoSimplePoleRankinL,
    mulSubOneDirichletLAway_eq_of_ne_one _ hs]
  ring

/-- Holomorphy of `rankTwoRegularizedRankinL` across `{s : ℂ | -1 < s.re}`. -/
theorem differentiableOn_rankTwoRegularizedRankinL :
    DifferentiableOn ℂ rankTwoRegularizedRankinL {s : ℂ | -1 < s.re} := fun s hs ↦
  ((((differentiable_mulSubOneDirichletLAway rankTwoRamifiedSet s).mul
    (differentiableAt_shifted_dirichletLAway rankTwoRamifiedSet crossCharModTwelve_ne_one 1 s)).mul
    (differentiableAt_shifted_dirichletLAway rankTwoRamifiedSet
      (inv_ne_one.mpr crossCharModTwelve_ne_one) 1 s)).mul
    (differentiableAt_trivShift rankTwoRamifiedSet hs (by norm_num))).differentiableWithinAt

/-- Nonvanishing of the residue `rankTwoRegularizedRankinL 1 ≠ 0` at `s = 1`. -/
theorem rankTwoRegularizedRankinL_apply_one_ne_zero : rankTwoRegularizedRankinL 1 ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (mulSubOneDirichletLAway_apply_one_ne_zero _).1
    (dirichletLAway_one_add_ne_zero _ _ (by norm_num)))
    (dirichletLAway_one_add_ne_zero _ _ (by norm_num)))
    (dirichletLAway_one_add_ne_zero _ _ (by norm_num))

/-- Punctured-neighborhood residue limit of `(s - 1) * rankTwoSimplePoleRankinL s` at `s = 1`. -/
theorem tendsto_mul_sub_one_rankTwoSimplePoleRankinL :
    Tendsto (fun s ↦ (s - 1) * rankTwoSimplePoleRankinL s) (𝓝[≠] 1)
      (𝓝 (rankTwoRegularizedRankinL 1)) := by
  have hopen : IsOpen {s : ℂ | -1 < s.re} := isOpen_lt continuous_const continuous_re
  refine Tendsto.congr' ?_ ((differentiableOn_rankTwoRegularizedRankinL.differentiableAt
    (hopen.mem_nhds (by norm_num))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with s hs using rankTwoRegularizedRankinL_eq_of_ne_one hs

/-! ### Degree-`3` non-self-dual Satake family and `9`-factor Rankin–Selberg `L`-function -/

/-- Ramified prime set `S₃ = {3, 5}` for the concrete degree-`3` non-self-dual Satake family. -/
def rankThreeRamifiedSet : Finset ℕ := {3, 5}

/-- Concrete degree-`3` non-self-dual Satake family outside `S₃ = {3, 5}`. -/
noncomputable def rankThreeNonSelfDualSatake (p : ℕ) : Fin 3 → ℂ :=
  if p ∈ rankThreeRamifiedSet then 0
  else ![quarticCharModFive p, quarticCharModFive⁻¹ p * (p : ℂ)⁻¹,
    primCharModThree p * ((p : ℂ) ^ 2)⁻¹]

/-- Contragredient degree-`3` Satake family swapping `quarticCharModFive` and its inverse. -/
noncomputable def rankThreeNonSelfDualDualSatake (p : ℕ) : Fin 3 → ℂ :=
  if p ∈ rankThreeRamifiedSet then 0
  else ![quarticCharModFive⁻¹ p, quarticCharModFive p * (p : ℂ)⁻¹,
    primCharModThree p * ((p : ℂ) ^ 2)⁻¹]

/-- Global degree-`3` standard `L`-function of `rankThreeNonSelfDualSatake`. -/
noncomputable def rankThreeNonSelfDualL (s : ℂ) : ℂ :=
  dirichletLAway rankThreeRamifiedSet quarticCharModFive s *
    dirichletLAway rankThreeRamifiedSet quarticCharModFive⁻¹ (s + 1) *
    dirichletLAway rankThreeRamifiedSet primCharModThree (s + 2)

/-- Global degree-`3` contragredient `L`-function of `rankThreeNonSelfDualSatake`. -/
noncomputable def rankThreeNonSelfDualDualL (s : ℂ) : ℂ :=
  dirichletLAway rankThreeRamifiedSet quarticCharModFive⁻¹ s *
    dirichletLAway rankThreeRamifiedSet quarticCharModFive (s + 1) *
    dirichletLAway rankThreeRamifiedSet primCharModThree (s + 2)

/-- Global `3 × 3 = 9`-factor Rankin–Selberg `L`-function of `rankThreeNonSelfDualSatake`. -/
noncomputable def rankThreeSimplePoleRankinL (s : ℂ) : ℂ :=
  dirichletLAway rankThreeRamifiedSet (1 : DirichletCharacter ℂ 1) s *
    dirichletLAway rankThreeRamifiedSet (quarticCharModFive ^ 2) (s + 1) *
    dirichletLAway rankThreeRamifiedSet (quarticCharModFive ^ 2)⁻¹ (s + 1) *
    dirichletLAway rankThreeRamifiedSet crossCharModFifteen (s + 2) *
    dirichletLAway rankThreeRamifiedSet (1 : DirichletCharacter ℂ 1) (s + 2) *
    dirichletLAway rankThreeRamifiedSet crossCharModFifteen⁻¹ (s + 2) *
    dirichletLAway rankThreeRamifiedSet conjCrossCharModFifteen (s + 3) *
    dirichletLAway rankThreeRamifiedSet conjCrossCharModFifteen⁻¹ (s + 3) *
    dirichletLAway rankThreeRamifiedSet (1 : DirichletCharacter ℂ 1) (s + 4)

/-- Regularized `9`-factor Rankin–Selberg continuation removing the simple pole at `s = 1`. -/
noncomputable def rankThreeRegularizedRankinL (s : ℂ) : ℂ :=
  mulSubOneDirichletLAway rankThreeRamifiedSet s *
    dirichletLAway rankThreeRamifiedSet (quarticCharModFive ^ 2) (s + 1) *
    dirichletLAway rankThreeRamifiedSet (quarticCharModFive ^ 2)⁻¹ (s + 1) *
    dirichletLAway rankThreeRamifiedSet crossCharModFifteen (s + 2) *
    dirichletLAway rankThreeRamifiedSet (1 : DirichletCharacter ℂ 1) (s + 2) *
    dirichletLAway rankThreeRamifiedSet crossCharModFifteen⁻¹ (s + 2) *
    dirichletLAway rankThreeRamifiedSet conjCrossCharModFifteen (s + 3) *
    dirichletLAway rankThreeRamifiedSet conjCrossCharModFifteen⁻¹ (s + 3) *
    dirichletLAway rankThreeRamifiedSet (1 : DirichletCharacter ℂ 1) (s + 4)

private lemma prime_not_dvd_fifteen_of_not_mem {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ rankThreeRamifiedSet) : ¬ p ∣ 3 ∧ ¬ p ∣ 5 ∧ ¬ p ∣ 15 := by
  have hp3 : p ≠ 3 := fun h ↦ hpS (by simp [rankThreeRamifiedSet, h])
  have hp5 : p ≠ 5 := fun h ↦ hpS (by simp [rankThreeRamifiedSet, h])
  have hnd3 : ¬ p ∣ 3 := fun hd ↦ hp3 ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp hd).symm
  have hnd5 : ¬ p ∣ 5 := fun hd ↦ hp5 ((Nat.prime_five.dvd_iff_eq hp.ne_one).mp hd).symm
  exact ⟨hnd3, hnd5, fun hd ↦ (hp.dvd_mul.mp (show p ∣ 3 * 5 from hd)).elim hnd3 hnd5⟩

/-- Pointwise conjugation between `rankThreeNonSelfDualDualSatake` and its dual. -/
theorem rankThreeNonSelfDualDualSatake_eq_conj (p : ℕ) (j : Fin 3) :
    rankThreeNonSelfDualDualSatake p j = starRingEnd ℂ (rankThreeNonSelfDualSatake p j) := by
  revert j
  by_cases hpS : p ∈ rankThreeRamifiedSet
  · exact fun _ ↦ by simp [rankThreeNonSelfDualSatake, rankThreeNonSelfDualDualSatake, hpS]
  · refine forall_fin_three ?_ ?_ ?_
    all_goals simp [rankThreeNonSelfDualSatake, rankThreeNonSelfDualDualSatake, hpS,
      conj_dirichletChar_apply, primCharModThree_inv]

private lemma norm_rankThreeNonSelfDualSatake_unramified {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ rankThreeRamifiedSet) :
    ‖rankThreeNonSelfDualSatake p 0‖ = 1 ∧ ‖rankThreeNonSelfDualSatake p 1‖ = (p : ℝ)⁻¹ ∧
      ‖rankThreeNonSelfDualSatake p 2‖ = ((p : ℝ) ^ 2)⁻¹ := by
  rcases prime_not_dvd_fifteen_of_not_mem hp hpS with ⟨hnd3, hnd5, _⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [rankThreeNonSelfDualSatake, hpS] using norm_char_prime_eq_one quarticCharModFive hp hnd5
  · simp [rankThreeNonSelfDualSatake, hpS, norm_char_prime_eq_one quarticCharModFive⁻¹ hp hnd5]
  · simp [rankThreeNonSelfDualSatake, hpS, norm_char_prime_eq_one primCharModThree hp hnd3]

/-- Nonvanishing of all three Satake eigenvalues at every unramified prime `p ∉ {3, 5}`. -/
theorem rankThreeNonSelfDualSatake_apply_ne_zero {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ rankThreeRamifiedSet) : ∀ j : Fin 3, rankThreeNonSelfDualSatake p j ≠ 0 := by
  rcases norm_rankThreeNonSelfDualSatake_unramified hp hpS with ⟨hn0, hn1, hn2⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  exact forall_fin_three (norm_ne_zero_iff.mp (hn0 ▸ one_ne_zero))
    (norm_ne_zero_iff.mp (hn1 ▸ (inv_pos.mpr hp_pos).ne'))
    (norm_ne_zero_iff.mp (hn2 ▸ (inv_pos.mpr (sq_pos_of_pos hp_pos)).ne'))

/-- Pairwise distinctness of the three Satake eigenvalues at every unramified prime `p ∉ {3, 5}`. -/
theorem rankThreeNonSelfDualSatake_injective {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ rankThreeRamifiedSet) : Function.Injective (rankThreeNonSelfDualSatake p) := by
  rcases norm_rankThreeNonSelfDualSatake_unramified hp hpS with ⟨hn0, hn1, hn2⟩
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hsq_lt_inv : ((p : ℝ) ^ 2)⁻¹ < (p : ℝ)⁻¹ :=
    (inv_lt_inv₀ (sq_pos_of_pos hp0) hp0).mpr (by nlinarith)
  refine forall_fin_three (forall_fin_three (fun _ ↦ rfl) ?_ ?_)
    (forall_fin_three ?_ (fun _ ↦ rfl) ?_) (forall_fin_three ?_ ?_ (fun _ ↦ rfl))
  · exact fun hij ↦ absurd (hn1.symm.trans ((congr_arg (‖·‖) hij).symm.trans hn0)) hinv_lt1.ne
  · exact fun hij ↦ absurd (hn2.symm.trans ((congr_arg (‖·‖) hij).symm.trans hn0))
      (hsq_lt_inv.trans hinv_lt1).ne
  · exact fun hij ↦ absurd (hn1.symm.trans ((congr_arg (‖·‖) hij).trans hn0)) hinv_lt1.ne
  · exact fun hij ↦ absurd (hn2.symm.trans ((congr_arg (‖·‖) hij).symm.trans hn1)) hsq_lt_inv.ne
  · exact fun hij ↦ absurd (hn2.symm.trans ((congr_arg (‖·‖) hij).trans hn0))
      (hsq_lt_inv.trans hinv_lt1).ne
  · exact fun hij ↦ absurd (hn2.symm.trans ((congr_arg (‖·‖) hij).trans hn1)) hsq_lt_inv.ne

/-- Global Satake norm bound `‖rankThreeNonSelfDualSatake p j‖ ≤ 1` for all primes `p`. -/
theorem norm_rankThreeNonSelfDualSatake_le_one {p : ℕ} (hp : p.Prime) :
    ∀ j : Fin 3, ‖rankThreeNonSelfDualSatake p j‖ ≤ 1 := by
  by_cases hpS : p ∈ rankThreeRamifiedSet
  · exact fun _ ↦ by simp [rankThreeNonSelfDualSatake, hpS]
  · have hp_ge1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp.pos
    refine forall_fin_three ?_ ?_ ?_
    · simp only [rankThreeNonSelfDualSatake, hpS, ↓reduceIte, Matrix.cons_val_zero]
      exact quarticCharModFive.norm_le_one p
    · have hv1 : rankThreeNonSelfDualSatake p 1 = quarticCharModFive⁻¹ p * (p : ℂ)⁻¹ := by
        simp [rankThreeNonSelfDualSatake, hpS]
      rw [hv1, norm_mul, norm_inv, Complex.norm_natCast]
      exact (mul_le_of_le_one_left (by positivity) (quarticCharModFive⁻¹.norm_le_one p)).trans
        (inv_le_one_of_one_le₀ hp_ge1)
    · have hv2 : rankThreeNonSelfDualSatake p 2 = primCharModThree p * ((p : ℂ) ^ 2)⁻¹ := by
        simp [rankThreeNonSelfDualSatake, hpS]
      rw [hv2, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      exact (mul_le_of_le_one_left (by positivity) (primCharModThree.norm_le_one p)).trans
        (inv_le_one_of_one_le₀ (by nlinarith))

/-- Entirety of `rankThreeNonSelfDualL` on all of `ℂ`. -/
theorem differentiable_rankThreeNonSelfDualL : Differentiable ℂ rankThreeNonSelfDualL := fun s ↦
  ((differentiable_dirichletLAway rankThreeRamifiedSet quarticCharModFive_ne_one s).mul
    (differentiableAt_shifted_dirichletLAway rankThreeRamifiedSet
      (inv_ne_one.mpr quarticCharModFive_ne_one) 1 s)).mul
    (differentiableAt_shifted_dirichletLAway rankThreeRamifiedSet primCharModThree_ne_one 2 s)

/-- Entirety of the contragredient `L`-function `rankThreeNonSelfDualDualL` on all of `ℂ`. -/
theorem differentiable_rankThreeNonSelfDualDualL :
    Differentiable ℂ rankThreeNonSelfDualDualL := fun s ↦
  ((differentiable_dirichletLAway rankThreeRamifiedSet
      (inv_ne_one.mpr quarticCharModFive_ne_one) s).mul
    (differentiableAt_shifted_dirichletLAway rankThreeRamifiedSet
      quarticCharModFive_ne_one 1 s)).mul
    (differentiableAt_shifted_dirichletLAway rankThreeRamifiedSet primCharModThree_ne_one 2 s)

/-- Edge-line nonvanishing of `rankThreeNonSelfDualL` across `1 ≤ s.re`. -/
theorem rankThreeNonSelfDualL_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    rankThreeNonSelfDualL s ≠ 0 :=
  mul_ne_zero (mul_ne_zero
    (dirichletLAway_ne_zero_of_one_le_re _ _ (Or.inl quarticCharModFive_ne_one) hs)
    (dirichletLAway_shift_ne_zero _ _ hs (by norm_num)
      (Or.inl (inv_ne_one.mpr quarticCharModFive_ne_one))))
    (dirichletLAway_shift_ne_zero _ _ hs (by norm_num) (Or.inl primCharModThree_ne_one))

/-- Edge-line nonvanishing of `rankThreeNonSelfDualDualL` across `1 ≤ s.re`. -/
theorem rankThreeNonSelfDualDualL_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    rankThreeNonSelfDualDualL s ≠ 0 :=
  mul_ne_zero (mul_ne_zero
    (dirichletLAway_ne_zero_of_one_le_re _ _ (Or.inl (inv_ne_one.mpr quarticCharModFive_ne_one)) hs)
    (dirichletLAway_shift_ne_zero _ _ hs (by norm_num) (Or.inl quarticCharModFive_ne_one)))
    (dirichletLAway_shift_ne_zero _ _ hs (by norm_num) (Or.inl primCharModThree_ne_one))

private lemma eulerProduct_rankThreeAux (χ₀ χ₁ : DirichletCharacter ℂ 5) {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes, (if p.1 ∈ rankThreeRamifiedSet then 1 else ∏ j : Fin 3,
      (1 - (![χ₀ p.1, χ₁ p.1 * (p.1 : ℂ)⁻¹, primCharModThree p.1 * ((p.1 : ℂ) ^ 2)⁻¹] :
        Fin 3 → ℂ) j * (p.1 : ℂ) ^ (-s))⁻¹)) =
      dirichletLAway rankThreeRamifiedSet χ₀ s * dirichletLAway rankThreeRamifiedSet χ₁ (s + 1) *
        dirichletLAway rankThreeRamifiedSet primCharModThree (s + 2) := by
  have hs1 : 1 < (s + 1).re := by simpa using one_lt_add_nat_re hs 1
  have hs2 : 1 < (s + 2).re := by simpa using one_lt_add_nat_re hs 2
  have hp3 := ((hasProd_dirichletLAway rankThreeRamifiedSet χ₀ hs).mul
    (hasProd_dirichletLAway rankThreeRamifiedSet χ₁ hs1)).mul
    (hasProd_dirichletLAway rankThreeRamifiedSet primCharModThree hs2)
  refine (hasProd_congr_fun hp3 fun p ↦ ?_).tprod_eq
  by_cases hpS : p.1 ∈ rankThreeRamifiedSet
  · simp [hpS]
  · simp only [hpS, ↓reduceIte, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      prime_cpow_neg_add p.2 s 1 1 (by norm_num), prime_cpow_neg_add p.2 s 2 2 (by norm_num),
      pow_one]
    have hv2 : (![χ₀ p.1, χ₁ p.1 * (p.1 : ℂ)⁻¹, primCharModThree p.1 * ((p.1 : ℂ) ^ 2)⁻¹] :
        Fin 3 → ℂ) 2 = primCharModThree p.1 * (p.1 : ℂ)⁻¹ ^ 2 := by
      change primCharModThree p.1 * ((p.1 : ℂ) ^ 2)⁻¹ = _
      rw [inv_pow]
    rw [hv2]
    ring

/-- Degree-`3` Euler product identity for `rankThreeNonSelfDualL` on `{s : ℂ | 1 < s.re}`. -/
theorem eulerProduct_rankThreeNonSelfDualL {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes, (if p.1 ∈ rankThreeRamifiedSet then 1
      else ∏ j : Fin 3, (1 - rankThreeNonSelfDualSatake p.1 j * (p.1 : ℂ) ^ (-s))⁻¹)) =
      rankThreeNonSelfDualL s := by
  rw [rankThreeNonSelfDualL, ← eulerProduct_rankThreeAux quarticCharModFive quarticCharModFive⁻¹ hs]
  refine tprod_congr fun p ↦ ?_
  by_cases hpS : p.1 ∈ rankThreeRamifiedSet
  · simp [hpS]
  · simp [rankThreeNonSelfDualSatake, hpS]

/-- Degree-`3` Euler product identity for `rankThreeNonSelfDualDualL` on `{s : ℂ | 1 < s.re}`. -/
theorem eulerProduct_rankThreeNonSelfDualDualL {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes, (if p.1 ∈ rankThreeRamifiedSet then 1
      else ∏ j : Fin 3, (1 - rankThreeNonSelfDualDualSatake p.1 j * (p.1 : ℂ) ^ (-s))⁻¹)) =
      rankThreeNonSelfDualDualL s := by
  rw [rankThreeNonSelfDualDualL,
    ← eulerProduct_rankThreeAux quarticCharModFive⁻¹ quarticCharModFive hs]
  refine tprod_congr fun p ↦ ?_
  by_cases hpS : p.1 ∈ rankThreeRamifiedSet
  · simp [hpS]
  · simp [rankThreeNonSelfDualDualSatake, hpS]

/-- Global conjugate symmetry between `rankThreeNonSelfDualDualL` and `rankThreeNonSelfDualL`. -/
theorem rankThreeNonSelfDualDualL_conj (s : ℂ) :
    rankThreeNonSelfDualDualL (starRingEnd ℂ s) = starRingEnd ℂ (rankThreeNonSelfDualL s) := by
  unfold rankThreeNonSelfDualDualL rankThreeNonSelfDualL
  have h0 := dirichletLAway_inv_conj_of_ne_one rankThreeRamifiedSet quarticCharModFive_ne_one s
  have h1 := dirichletLAway_inv_conj_of_ne_one rankThreeRamifiedSet
    (inv_ne_one.mpr quarticCharModFive_ne_one) (s + 1)
  have h2 := dirichletLAway_inv_conj_of_ne_one rankThreeRamifiedSet primCharModThree_ne_one (s + 2)
  rw [inv_inv] at h1
  rw [primCharModThree_inv] at h2
  simp only [map_add, map_one, map_ofNat] at h1 h2
  rw [h0, h1, h2, map_mul, map_mul]

private lemma tendsto_shifted_dirichletLAway_atTop {N : ℕ} [NeZero N] (S : Finset ℕ)
    (χ : DirichletCharacter ℂ N) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ dirichletLAway S χ ((x : ℂ) + k)) atTop (𝓝 1) :=
  ((tendsto_dirichletLAway_atTop S χ).comp
    (tendsto_atTop_add_const_right atTop (k : ℝ) tendsto_id)).congr fun _ ↦ by
      simp [Function.comp_apply]

private lemma tendsto_two_cpow_mul_shifted_dirichletLAway_sub_one {N : ℕ} [NeZero N]
    (S : Finset ℕ) (χ : DirichletCharacter ℂ N) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ (2 : ℂ) ^ (x : ℂ) * (dirichletLAway S χ ((x : ℂ) + k) - 1))
      atTop (𝓝 (((2 : ℂ) ^ k)⁻¹ * (if 2 ∈ S then 0 else χ 2))) := by
  refine (Tendsto.const_mul (((2 : ℂ) ^ k)⁻¹)
    ((tendsto_two_cpow_mul_dirichletLAway_sub_one S χ).comp
      (tendsto_atTop_add_const_right atTop (k : ℝ) tendsto_id))).congr fun x ↦ ?_
  simp only [Function.comp_apply, id_eq, ofReal_add, ofReal_natCast]
  rw [cpow_add _ _ two_ne_zero, cpow_natCast,
    show ((2 : ℂ) ^ k)⁻¹ * ((2 : ℂ) ^ (x : ℂ) * (2 : ℂ) ^ k *
      (dirichletLAway S χ ((x : ℂ) + k) - 1)) = (((2 : ℂ) ^ k)⁻¹ * (2 : ℂ) ^ k) *
      ((2 : ℂ) ^ (x : ℂ) * (dirichletLAway S χ ((x : ℂ) + k) - 1)) by ring,
    inv_mul_cancel₀ (pow_ne_zero k two_ne_zero), one_mul]

/-- Prime-`2` asymptotic trace limit of `rankThreeNonSelfDualL` along the positive real axis. -/
theorem tendsto_two_cpow_mul_rankThreeNonSelfDualL_sub_one :
    Tendsto (fun x : ℝ ↦ (2 : ℂ) ^ (x : ℂ) * (rankThreeNonSelfDualL x - 1))
      atTop (𝓝 (-(1 / 4 : ℂ) + (1 / 2 : ℂ) * Complex.I)) := by
  have h2S : 2 ∉ rankThreeRamifiedSet := by decide
  have ht0 := tendsto_two_cpow_mul_dirichletLAway_sub_one rankThreeRamifiedSet quarticCharModFive
  have ht1 := tendsto_two_cpow_mul_shifted_dirichletLAway_sub_one rankThreeRamifiedSet
    quarticCharModFive⁻¹ 1
  have ht2 := tendsto_two_cpow_mul_shifted_dirichletLAway_sub_one rankThreeRamifiedSet
    primCharModThree 2
  have hb1 := tendsto_shifted_dirichletLAway_atTop rankThreeRamifiedSet quarticCharModFive⁻¹ 1
  have hb2 := tendsto_shifted_dirichletLAway_atTop rankThreeRamifiedSet primCharModThree 2
  simp only [h2S, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat, pow_one, quarticCharModFive_apply_two,
    quarticCharModFive_inv_apply_two, primCharModThree_apply_two] at ht0 ht1 ht2 hb1 hb2
  have hcomb := (((ht0.mul hb1).mul hb2).add (ht1.mul hb2)).add ht2
  rw [show Complex.I * 1 * 1 + ((2 : ℂ)⁻¹ * (-Complex.I)) * 1 + ((2 : ℂ) ^ 2)⁻¹ * (-1) =
    -(1 / 4 : ℂ) + (1 / 2 : ℂ) * Complex.I by ring] at hcomb
  refine hcomb.congr fun _ ↦ ?_
  unfold rankThreeNonSelfDualL
  ring

/-- Prime-`2` asymptotic trace limit of `rankThreeNonSelfDualDualL` along the positive real axis. -/
theorem tendsto_two_cpow_mul_rankThreeNonSelfDualDualL_sub_one :
    Tendsto (fun x : ℝ ↦ (2 : ℂ) ^ (x : ℂ) * (rankThreeNonSelfDualDualL x - 1))
      atTop (𝓝 (-(1 / 4 : ℂ) - (1 / 2 : ℂ) * Complex.I)) := by
  have hconj := Complex.continuous_conj.continuousAt.tendsto.comp
    tendsto_two_cpow_mul_rankThreeNonSelfDualL_sub_one
  have hval : starRingEnd ℂ (-(1 / 4 : ℂ) + (1 / 2 : ℂ) * Complex.I) =
      -(1 / 4 : ℂ) - (1 / 2 : ℂ) * Complex.I := by
    simp only [map_add, map_neg, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_I]
    ring
  rw [hval] at hconj
  refine hconj.congr fun x ↦ ?_
  have h2x : starRingEnd ℂ ((2 : ℂ) ^ (x : ℂ)) = (2 : ℂ) ^ (x : ℂ) := by
    simpa [Complex.conj_ofReal] using (natCast_cpow_conj 2 (x : ℂ)).symm
  simp only [Function.comp_apply, map_mul, map_sub, map_one, h2x,
    ← rankThreeNonSelfDualDualL_conj (x : ℂ), Complex.conj_ofReal]

/-- Genuine rank-`3` global non-self-duality `rankThreeNonSelfDualL ≠ rankThreeNonSelfDualDualL`. -/
theorem rankThreeNonSelfDualL_ne_dualL :
    rankThreeNonSelfDualL ≠ rankThreeNonSelfDualDualL := fun heq ↦ by
  have ht1 := tendsto_two_cpow_mul_rankThreeNonSelfDualL_sub_one
  rw [heq] at ht1
  have him := congr_arg Complex.im
    (tendsto_nhds_unique ht1 tendsto_two_cpow_mul_rankThreeNonSelfDualDualL_sub_one)
  norm_num at him

/-- `3 × 3` Rankin–Selberg Euler product for `rankThreeSimplePoleRankinL` when `1 < s.re`. -/
theorem eulerProduct_rankThreeSimplePoleRankinL {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes, (if p.1 ∈ rankThreeRamifiedSet then 1
      else ∏ j : Fin 3, ∏ k : Fin 3, (1 - rankThreeNonSelfDualSatake p.1 j *
        starRingEnd ℂ (rankThreeNonSelfDualSatake p.1 k) * (p.1 : ℂ) ^ (-s))⁻¹)) =
      rankThreeSimplePoleRankinL s := by
  have hs1 : 1 < (s + 1).re := by simpa using one_lt_add_nat_re hs 1
  have hs2 : 1 < (s + 2).re := by simpa using one_lt_add_nat_re hs 2
  have hs3 : 1 < (s + 3).re := by simpa using one_lt_add_nat_re hs 3
  have hs4 : 1 < (s + 4).re := by simpa using one_lt_add_nat_re hs 4
  have hp9 := (((((((((hasProd_dirichletLAway rankThreeRamifiedSet (1 : DirichletCharacter ℂ 1) hs
    |>.mul (hasProd_dirichletLAway rankThreeRamifiedSet (quarticCharModFive ^ 2) hs1))
    |>.mul (hasProd_dirichletLAway rankThreeRamifiedSet (quarticCharModFive ^ 2)⁻¹ hs1))
    |>.mul (hasProd_dirichletLAway rankThreeRamifiedSet crossCharModFifteen hs2))
    |>.mul (hasProd_dirichletLAway rankThreeRamifiedSet (1 : DirichletCharacter ℂ 1) hs2))
    |>.mul (hasProd_dirichletLAway rankThreeRamifiedSet crossCharModFifteen⁻¹ hs2))
    |>.mul (hasProd_dirichletLAway rankThreeRamifiedSet conjCrossCharModFifteen hs3))
    |>.mul (hasProd_dirichletLAway rankThreeRamifiedSet conjCrossCharModFifteen⁻¹ hs3))
    |>.mul (hasProd_dirichletLAway rankThreeRamifiedSet (1 : DirichletCharacter ℂ 1) hs4)))
  refine (hasProd_congr_fun hp9 fun p ↦ ?_).tprod_eq
  by_cases hpS : p.1 ∈ rankThreeRamifiedSet
  · simp [hpS]
  · rcases prime_not_dvd_fifteen_of_not_mem p.2 hpS with ⟨hnd3, hnd5, hnd15⟩
    rcases crossChar_apply_prime (by decide : 5 ∣ 15) (by decide : 3 ∣ 15) quarticCharModFive
      primCharModThree p.2 hnd15 with ⟨hc15, hc15_inv⟩
    rcases crossChar_apply_prime (by decide : 5 ∣ 15) (by decide : 3 ∣ 15) quarticCharModFive⁻¹
      primCharModThree p.2 hnd15 with ⟨hcc15, hcc15_inv⟩
    have h5self : quarticCharModFive p.1 * quarticCharModFive⁻¹ p.1 = 1 := by
      simpa [conj_dirichletChar_apply] using char_mul_conj_prime quarticCharModFive p.2 hnd5
    have h3self : primCharModThree p.1 * primCharModThree p.1 = 1 := by
      simpa [conj_dirichletChar_apply, primCharModThree_inv] using
        char_mul_conj_prime primCharModThree p.2 hnd3
    have h5sq : (quarticCharModFive ^ 2) p.1 = quarticCharModFive p.1 * quarticCharModFive p.1 := by
      rw [MulChar.pow_apply' _ two_ne_zero, sq]
    have h5sq_inv : (quarticCharModFive ^ 2)⁻¹ p.1 =
        quarticCharModFive⁻¹ p.1 * quarticCharModFive⁻¹ p.1 := by
      rw [MulChar.inv_apply_eq_inv', MulChar.pow_apply' _ two_ne_zero, sq, mul_inv,
        ← MulChar.inv_apply_eq_inv']
    have hs0 : rankThreeNonSelfDualSatake p.1 0 = quarticCharModFive p.1 := by
      simp [rankThreeNonSelfDualSatake, hpS]
    have hs1v : rankThreeNonSelfDualSatake p.1 1 = quarticCharModFive⁻¹ p.1 * (p.1 : ℂ)⁻¹ := by
      simp [rankThreeNonSelfDualSatake, hpS]
    have hs2v : rankThreeNonSelfDualSatake p.1 2 = primCharModThree p.1 * (p.1 : ℂ)⁻¹ ^ 2 := by
      simp [rankThreeNonSelfDualSatake, hpS, inv_pow]
    simp only [hpS, ↓reduceIte, Fin.prod_univ_three, hs0, hs1v, hs2v, crossCharModFifteen,
      conjCrossCharModFifteen, hc15, hc15_inv, hcc15, hcc15_inv, h5sq, h5sq_inv, map_mul, map_inv₀,
      map_pow, Complex.conj_natCast, conj_dirichletChar_apply, inv_inv, primCharModThree_inv,
      DirichletCharacter.modOne_eq_one', one_mul, prime_cpow_neg_add p.2 s 1 1 (by norm_num),
      prime_cpow_neg_add p.2 s 2 2 (by norm_num), prime_cpow_neg_add p.2 s 3 3 (by norm_num),
      prime_cpow_neg_add p.2 s 4 4 (by norm_num), pow_one]
    rw [h5self, one_mul, show quarticCharModFive⁻¹ p.1 * (p.1 : ℂ)⁻¹ *
      (quarticCharModFive p.1 * (p.1 : ℂ)⁻¹) = (quarticCharModFive p.1 * quarticCharModFive⁻¹ p.1) *
      (p.1 : ℂ)⁻¹ ^ 2 by ring, h5self, one_mul, show primCharModThree p.1 * (p.1 : ℂ)⁻¹ ^ 2 *
      (primCharModThree p.1 * (p.1 : ℂ)⁻¹ ^ 2) = (primCharModThree p.1 * primCharModThree p.1) *
      (p.1 : ℂ)⁻¹ ^ 4 by ring, h3self, one_mul]
    ring

/-- Away from `s = 1`, `rankThreeRegularizedRankinL s = (s - 1) * rankThreeSimplePoleRankinL s`. -/
theorem rankThreeRegularizedRankinL_eq_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    rankThreeRegularizedRankinL s = (s - 1) * rankThreeSimplePoleRankinL s := by
  rw [rankThreeRegularizedRankinL, rankThreeSimplePoleRankinL,
    mulSubOneDirichletLAway_eq_of_ne_one _ hs]
  ring

/-- Holomorphy of `rankThreeRegularizedRankinL` across `{s : ℂ | -1 < s.re}`. -/
theorem differentiableOn_rankThreeRegularizedRankinL_gt_neg_one :
    DifferentiableOn ℂ rankThreeRegularizedRankinL {s : ℂ | -1 < s.re} := fun s hs ↦
  (((((((((differentiable_mulSubOneDirichletLAway rankThreeRamifiedSet s).mul
    (differentiableAt_shifted_dirichletLAway rankThreeRamifiedSet
      quarticCharModFive_sq_ne_one 1 s)).mul
    (differentiableAt_shifted_dirichletLAway rankThreeRamifiedSet
      (inv_ne_one.mpr quarticCharModFive_sq_ne_one) 1 s)).mul
    (differentiableAt_shifted_dirichletLAway rankThreeRamifiedSet
      crossCharModFifteen_ne_one 2 s)).mul
    (differentiableAt_trivShift rankThreeRamifiedSet hs (by norm_num))).mul
    (differentiableAt_shifted_dirichletLAway rankThreeRamifiedSet
      (inv_ne_one.mpr crossCharModFifteen_ne_one) 2 s)).mul
    (differentiableAt_shifted_dirichletLAway rankThreeRamifiedSet
      conjCrossCharModFifteen_ne_one 3 s)).mul
    (differentiableAt_shifted_dirichletLAway rankThreeRamifiedSet
      (inv_ne_one.mpr conjCrossCharModFifteen_ne_one) 3 s)).mul
    (differentiableAt_trivShift rankThreeRamifiedSet hs (by norm_num))).differentiableWithinAt

/-- Holomorphy of `rankThreeRegularizedRankinL` across `{s : ℂ | -(1 / 2 : ℝ) < s.re}`. -/
theorem differentiableOn_rankThreeRegularizedRankinL :
    DifferentiableOn ℂ rankThreeRegularizedRankinL {s : ℂ | -(1 / 2 : ℝ) < s.re} :=
  differentiableOn_rankThreeRegularizedRankinL_gt_neg_one.mono fun _ hs ↦ by
    have h : -(1 / 2 : ℝ) < _ := hs
    change -1 < _
    linarith

/-- Holomorphy of `rankThreeRegularizedRankinL` at `s = 0 < 1 / (3 + 1)`. -/
theorem differentiableAt_rankThreeRegularizedRankinL_zero :
    DifferentiableAt ℂ rankThreeRegularizedRankinL 0 :=
  differentiableOn_rankThreeRegularizedRankinL.differentiableAt
    ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num))

/-- Nonvanishing of the residue `rankThreeRegularizedRankinL 1 ≠ 0` at `s = 1`. -/
theorem rankThreeRegularizedRankinL_apply_one_ne_zero : rankThreeRegularizedRankinL 1 ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mulSubOneDirichletLAway_apply_one_ne_zero _).1
      (dirichletLAway_one_add_ne_zero _ _ (by norm_num)))
      (dirichletLAway_one_add_ne_zero _ _ (by norm_num)))
      (dirichletLAway_one_add_ne_zero _ _ (by norm_num)))
      (dirichletLAway_one_add_ne_zero _ _ (by norm_num)))
      (dirichletLAway_one_add_ne_zero _ _ (by norm_num)))
      (dirichletLAway_one_add_ne_zero _ _ (by norm_num)))
      (dirichletLAway_one_add_ne_zero _ _ (by norm_num)))
    (dirichletLAway_one_add_ne_zero _ _ (by norm_num))

/-- Punctured-neighborhood residue limit of `(s - 1) * rankThreeSimplePoleRankinL s` at `s = 1`. -/
theorem tendsto_mul_sub_one_rankThreeSimplePoleRankinL :
    Tendsto (fun s ↦ (s - 1) * rankThreeSimplePoleRankinL s) (𝓝[≠] 1)
      (𝓝 (rankThreeRegularizedRankinL 1)) := by
  have hopen : IsOpen {s : ℂ | -(1 / 2 : ℝ) < s.re} := isOpen_lt continuous_const continuous_re
  refine Tendsto.congr' ?_ ((differentiableOn_rankThreeRegularizedRankinL.differentiableAt
    (hopen.mem_nhds (by norm_num))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with s hs using rankThreeRegularizedRankinL_eq_of_ne_one hs

/-! ### Strictly unitary Ramanujan `n = 2` & `n = 3` families and higher-pole sharpness -/

/-- Strictly unitary degree-`2` Ramanujan Satake family `p ↦ (ψ₅(p), ψ₅⁻¹(p))` away from `p = 5`. -/
noncomputable def unitaryRankTwoSatake (p : ℕ) : Fin 2 → ℂ :=
  if p = 5 then 0 else ![quarticCharModFive p, quarticCharModFive⁻¹ p]

/-- Global degree-`2` `L`-function of `unitaryRankTwoSatake`. -/
noncomputable def unitaryRankTwoL (s : ℂ) : ℂ :=
  dirichletLAway {5} quarticCharModFive s * dirichletLAway {5} quarticCharModFive⁻¹ s

/-- Strictly unitary degree-`3` Ramanujan Satake family away from `S₃ = {3, 5}`. -/
noncomputable def unitaryRankThreeSatake (p : ℕ) : Fin 3 → ℂ :=
  if p ∈ rankThreeRamifiedSet then 0
  else ![primCharModThree p, quarticCharModFive p, quarticCharModFive⁻¹ p]

/-- Global degree-`3` `L`-function of `unitaryRankThreeSatake`. -/
noncomputable def unitaryRankThreeL (s : ℂ) : ℂ :=
  dirichletLAway rankThreeRamifiedSet primCharModThree s *
    dirichletLAway rankThreeRamifiedSet quarticCharModFive s *
    dirichletLAway rankThreeRamifiedSet quarticCharModFive⁻¹ s

/-- Entire double-zero zeta modification `(s - 1) * mulSubOneRiemannZeta s`. -/
noncomputable def doubleZeroZetaProduct (s : ℂ) : ℂ := (s - 1) * mulSubOneRiemannZeta s

/-- Strict unitarity `‖unitaryRankTwoSatake p j‖ = 1` for every prime `p ≠ 5`. -/
theorem norm_unitaryRankTwoSatake_eq_one {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) :
    ∀ j : Fin 2, ‖unitaryRankTwoSatake p j‖ = 1 := by
  have hnd5 : ¬ p ∣ 5 := fun hd ↦ hp5 ((Nat.prime_five.dvd_iff_eq hp.ne_one).mp hd).symm
  refine forall_fin_two ?_ ?_
  · simp only [unitaryRankTwoSatake, hp5, ↓reduceIte, Matrix.cons_val_zero]
    exact norm_char_prime_eq_one quarticCharModFive hp hnd5
  · simp only [unitaryRankTwoSatake, hp5, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact norm_char_prime_eq_one quarticCharModFive⁻¹ hp hnd5

/-- Global Ramanujan bound `‖unitaryRankTwoSatake p j‖ ≤ 1` for all primes `p`. -/
theorem norm_unitaryRankTwoSatake_le_one {p : ℕ} (hp : p.Prime) (j : Fin 2) :
    ‖unitaryRankTwoSatake p j‖ ≤ 1 := by
  rcases eq_or_ne p 5 with rfl | hp5
  · simp [unitaryRankTwoSatake]
  · exact (norm_unitaryRankTwoSatake_eq_one hp hp5 j).le

/-- Entirety of `unitaryRankTwoL` on all of `ℂ`. -/
theorem differentiable_unitaryRankTwoL : Differentiable ℂ unitaryRankTwoL := fun s ↦
  (differentiable_dirichletLAway {5} quarticCharModFive_ne_one s).mul
    (differentiable_dirichletLAway {5} (inv_ne_one.mpr quarticCharModFive_ne_one) s)

/-- Edge-line nonvanishing of `unitaryRankTwoL` across `1 ≤ s.re`. -/
theorem unitaryRankTwoL_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : unitaryRankTwoL s ≠ 0 :=
  mul_ne_zero (dirichletLAway_ne_zero_of_one_le_re {5} _ (Or.inl quarticCharModFive_ne_one) hs)
    (dirichletLAway_ne_zero_of_one_le_re {5} _
      (Or.inl (inv_ne_one.mpr quarticCharModFive_ne_one)) hs)

/-- Degree-`2` Euler product identity for `unitaryRankTwoL` on `{s : ℂ | 1 < s.re}`. -/
theorem eulerProduct_unitaryRankTwoL {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes, (if p.1 = 5 then 1
      else ∏ j : Fin 2, (1 - unitaryRankTwoSatake p.1 j * (p.1 : ℂ) ^ (-s))⁻¹)) =
      unitaryRankTwoL s := by
  refine (hasProd_congr_fun ((hasProd_dirichletLAway {5} quarticCharModFive hs).mul
    (hasProd_dirichletLAway {5} quarticCharModFive⁻¹ hs)) fun p ↦ ?_).tprod_eq
  rcases eq_or_ne p.1 5 with hp5 | hp5
  · simp [hp5]
  · simp only [hp5, Finset.mem_singleton, ↓reduceIte, Fin.prod_univ_two, unitaryRankTwoSatake,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Strict unitarity `‖unitaryRankThreeSatake p j‖ = 1` for every prime `p ∉ {3, 5}`. -/
theorem norm_unitaryRankThreeSatake_eq_one {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ rankThreeRamifiedSet) : ∀ j : Fin 3, ‖unitaryRankThreeSatake p j‖ = 1 := by
  rcases prime_not_dvd_fifteen_of_not_mem hp hpS with ⟨hnd3, hnd5, _⟩
  refine forall_fin_three ?_ ?_ ?_
  · simp only [unitaryRankThreeSatake, hpS, ↓reduceIte, Matrix.cons_val_zero]
    exact norm_char_prime_eq_one primCharModThree hp hnd3
  · have hv1 : unitaryRankThreeSatake p 1 = quarticCharModFive p := by
      simp [unitaryRankThreeSatake, hpS]
    rw [hv1]
    exact norm_char_prime_eq_one quarticCharModFive hp hnd5
  · have hv2 : unitaryRankThreeSatake p 2 = quarticCharModFive⁻¹ p := by
      simp [unitaryRankThreeSatake, hpS]
    rw [hv2]
    exact norm_char_prime_eq_one quarticCharModFive⁻¹ hp hnd5

/-- Global Ramanujan bound `‖unitaryRankThreeSatake p j‖ ≤ 1` for all primes `p`. -/
theorem norm_unitaryRankThreeSatake_le_one {p : ℕ} (hp : p.Prime) (j : Fin 3) :
    ‖unitaryRankThreeSatake p j‖ ≤ 1 := by
  by_cases hpS : p ∈ rankThreeRamifiedSet
  · simp [unitaryRankThreeSatake, hpS]
  · exact (norm_unitaryRankThreeSatake_eq_one hp hpS j).le

/-- Entirety of `unitaryRankThreeL` on all of `ℂ`. -/
theorem differentiable_unitaryRankThreeL : Differentiable ℂ unitaryRankThreeL := fun s ↦
  ((differentiable_dirichletLAway rankThreeRamifiedSet primCharModThree_ne_one s).mul
    (differentiable_dirichletLAway rankThreeRamifiedSet quarticCharModFive_ne_one s)).mul
    (differentiable_dirichletLAway rankThreeRamifiedSet
      (inv_ne_one.mpr quarticCharModFive_ne_one) s)

/-- Edge-line nonvanishing of `unitaryRankThreeL` across `1 ≤ s.re`. -/
theorem unitaryRankThreeL_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : unitaryRankThreeL s ≠ 0 :=
  mul_ne_zero (mul_ne_zero
    (dirichletLAway_ne_zero_of_one_le_re _ _ (Or.inl primCharModThree_ne_one) hs)
    (dirichletLAway_ne_zero_of_one_le_re _ _ (Or.inl quarticCharModFive_ne_one) hs))
    (dirichletLAway_ne_zero_of_one_le_re _ _ (Or.inl (inv_ne_one.mpr quarticCharModFive_ne_one)) hs)

/-- Degree-`3` Euler product identity for `unitaryRankThreeL` on `{s : ℂ | 1 < s.re}`. -/
theorem eulerProduct_unitaryRankThreeL {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes, (if p.1 ∈ rankThreeRamifiedSet then 1
      else ∏ j : Fin 3, (1 - unitaryRankThreeSatake p.1 j * (p.1 : ℂ) ^ (-s))⁻¹)) =
      unitaryRankThreeL s := by
  refine (hasProd_congr_fun (((hasProd_dirichletLAway rankThreeRamifiedSet primCharModThree hs).mul
    (hasProd_dirichletLAway rankThreeRamifiedSet quarticCharModFive hs)).mul
    (hasProd_dirichletLAway rankThreeRamifiedSet quarticCharModFive⁻¹ hs)) fun p ↦ ?_).tprod_eq
  by_cases hpS : p.1 ∈ rankThreeRamifiedSet
  · simp [hpS]
  · simp only [hpS, ↓reduceIte, Fin.prod_univ_three, unitaryRankThreeSatake,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hv2 : (![primCharModThree p.1, quarticCharModFive p.1,
        quarticCharModFive⁻¹ p.1] : Fin 3 → ℂ) 2 = quarticCharModFive⁻¹ p.1 := rfl
    rw [hv2]

/-- Entirety of `doubleZeroZetaProduct` on all of `ℂ`. -/
theorem differentiable_doubleZeroZetaProduct : Differentiable ℂ doubleZeroZetaProduct := fun s ↦
  (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiable_mulSubOneRiemannZeta s)

/-- Away from `s = 1`, `doubleZeroZetaProduct s = (s - 1) ^ 2 * riemannZeta s`. -/
theorem doubleZeroZetaProduct_eq_sq_mul_riemannZeta {s : ℂ} (hs : s ≠ 1) :
    doubleZeroZetaProduct s = (s - 1) ^ 2 * riemannZeta s := by
  rw [doubleZeroZetaProduct, mulSubOneRiemannZeta_eq_of_ne_one hs]
  ring

/-- Vanishing `doubleZeroZetaProduct 1 = 0` on the edge line `s.re = 1`. -/
@[scoped simp] theorem doubleZeroZetaProduct_apply_one : doubleZeroZetaProduct 1 = 0 := by
  rw [doubleZeroZetaProduct, sub_self, zero_mul]

/-- Unbounded growth `‖doubleZeroZetaProduct x‖ → +∞` as `x → +∞` along `ℝ`. -/
theorem tendsto_norm_doubleZeroZetaProduct_atTop :
    Tendsto (fun x : ℝ ↦ ‖doubleZeroZetaProduct x‖) atTop atTop := by
  have hzeta : Tendsto (fun x : ℝ ↦ ‖riemannZeta x‖) atTop (𝓝 1) := by
    have ht := tendsto_LFunction_atTop (1 : DirichletCharacter ℂ 1)
    rw [DirichletCharacter.LFunction_modOne_eq] at ht
    simpa using ht.norm
  have hhalf : ∀ᶠ x : ℝ in atTop, (1 / 2 : ℝ) ≤ ‖riemannZeta x‖ :=
    hzeta.eventually (Ici_mem_nhds (by norm_num))
  have hlin : Tendsto (fun x : ℝ ↦ (x - 1) * (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).atTop_mul_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [hhalf, eventually_ge_atTop (2 : ℝ)] with x hzx hx2
  have hx_ne1 : (x : ℂ) ≠ 1 := fun h ↦ by
    have hre := congr_arg Complex.re h
    simp only [ofReal_re, one_re] at hre
    linarith
  rw [doubleZeroZetaProduct_eq_sq_mul_riemannZeta hx_ne1, norm_mul, norm_pow,
    ← ofReal_one, ← ofReal_sub, Complex.norm_of_nonneg (by linarith)]
  nlinarith

/-- No `LSeries f` with finite abscissa of absolute convergence equals `doubleZeroZetaProduct`. -/
theorem doubleZeroZetaProduct_ne_of_abscissaOfAbsConv_lt_top {f : ℕ → ℂ}
    (hf : LSeries.abscissaOfAbsConv f < ⊤) :
    ∃ s : ℂ, 1 < s.re ∧ doubleZeroZetaProduct s ≠ LSeries f s := by
  by_contra! hall
  have hbdd : ∀ᶠ x : ℝ in atTop, ‖LSeries f x‖ < ‖f 1‖ + 1 :=
    (LSeries.tendsto_atTop hf).norm.eventually (Iio_mem_nhds (lt_add_one ‖f 1‖))
  have hunbdd : ∀ᶠ x : ℝ in atTop, ‖f 1‖ + 1 ≤ ‖doubleZeroZetaProduct x‖ :=
    tendsto_norm_doubleZeroZetaProduct_atTop.eventually (eventually_ge_atTop (‖f 1‖ + 1))
  rcases (hbdd.and (hunbdd.and (eventually_gt_atTop (1 : ℝ)))).exists with ⟨x, hlt, hge, hx1⟩
  rw [hall x (by simpa using hx1)] at hge
  exact not_lt_of_ge hge hlt

end Automorphic.EdgeLineNonvanishing
