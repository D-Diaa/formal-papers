module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
public import TauCeti.NumberTheory.FundamentalDiscriminant

import PaperLib.NumberTheory.Analytic.PolyaVinogradov
import PaperLib.NumberTheory.QuadraticForm.GaussComposition
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import TauCeti.NumberTheory.NumberField.Global.Orders.Maximal
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.QuadraticOrder.Field

/-!
# Algebraic and Analytic Ingredients for Even-Order Imaginary Quadratic Class Group Elements

This file provides algebraic order witnesses and analytic bounds used in studying elements of exact
even order in ideal class groups of imaginary quadratic fields:

* **Form class group order witnesses**: `exists_orderOf_eq_case1` (for `4 ∣ g`, `g ≥ 4`) and
  `exists_orderOf_eq_case2` (for `g = 2 * g₀` with `g₀ ≥ 3` odd) construct negative fundamental
  discriminants `-4 * d` whose ideal class group contains an element of exact order `g`.
* **Elementary counting and divisor bound**: Cauchy–Schwarz multiplicity lower bound
  (`sq_card_le_card_image_mul_card_diag`) and the standard divisor bound `d(n) ≤ C_ε · n ^ ε`
  (`nat_divisors_card_le_rpow`).
* **Primes in arithmetic progressions**: Dirichlet's prime number theorem for `ℕ` primes
  (`tendsto_card_primes_modEq`) and a dyadic lower bound (`exists_card_primes_dyadic`).
* **Quadratic Pólya–Vinogradov inequalities**: character sum bounds for the Jacobi symbol on
  intervals (`abs_sum_Ioc_jacobiSym_le`) and coprime arithmetic progressions
  (`abs_sum_Ioc_jacobiSym_modEq_le`).
-/

public section

open Finset Filter Set
open scoped BigOperators NumberField MatrixGroups

namespace TauCeti.SoundararajanOrder

open TauCeti.BinaryQuadraticForm

/-! ### Part 1: Form Class Group Order Witnesses -/

/-- Multiplicative isomorphism between `PosDefProperClass Δ` and the ideal class group of
`ℚ(√(-Δ))` for a negative fundamental discriminant `-Δ`. -/
private noncomputable def posDefProperClassMulEquivClassGroup (Δ : ℕ) [NeZero Δ]
    (hfund : Int.IsFundamentalDiscr (-(Δ : ℤ))) :
    let _ : Fact ((-(Δ : ℤ)) % 4 = 0 ∨ (-(Δ : ℤ)) % 4 = 1) := ⟨hfund.emod_four_eq_zero_or_one⟩
    PosDefProperClass Δ ≃* ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)) := by
  intro _
  have hmax : QuadraticOrder.numberFieldOrder (-(Δ : ℤ)) Fact.out =
      GlobalNumberFields.maximalNumberFieldOrder (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0) :=
    (QuadraticOrder.numberFieldOrder_eq_maximal_iff (-(Δ : ℤ)) Fact.out).mpr hfund
  have h1 : PosDefProperClass Δ ≃*
      GlobalNumberFields.Pic (QuadraticOrder.numberFieldOrder (-(Δ : ℤ)) Fact.out) :=
    posDefProperClassMulEquivPic Δ
  rw [hmax] at h1
  exact h1.trans (GlobalNumberFields.maximalOrderPicEquiv _)

/-- Existence of an element of exact order `g` transfers from `PosDefProperClass Δ` to the ideal
class group of `ℚ(√(-Δ))` when `-Δ` is a negative fundamental discriminant. -/
private lemma exists_classGroup_orderOf_eq_of_posDefProperClass {Δ g : ℕ} [NeZero Δ]
    (hfund : Int.IsFundamentalDiscr (-(Δ : ℤ)))
    (h : let _ : Fact ((-(Δ : ℤ)) % 4 = 0 ∨ (-(Δ : ℤ)) % 4 = 1) := ⟨hfund.emod_four_eq_zero_or_one⟩
      ∃ q : PosDefProperClass Δ, orderOf q = g) :
    ∃ u : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)), orderOf u = g := by
  let _ : Fact ((-(Δ : ℤ)) % 4 = 0 ∨ (-(Δ : ℤ)) % 4 = 1) := ⟨hfund.emod_four_eq_zero_or_one⟩
  obtain ⟨q, hq⟩ := h
  exact ⟨posDefProperClassMulEquivClassGroup Δ hfund q, by rw [MulEquiv.orderOf_eq, hq]⟩

/-- For squarefree `d ≥ 1` with `d % 4 = 1`, `-4 * d` is a negative fundamental discriminant. -/
private lemma isFundamentalDiscr_neg_four_mul {d : ℕ} (hsf : Squarefree d) (hd4 : d % 4 = 1) :
    Int.IsFundamentalDiscr (-((4 * d : ℕ) : ℤ)) := by
  rw [Int.isFundamentalDiscr_iff_squarefree]
  right
  have hd_cast : -((4 * d : ℕ) : ℤ) / 4 = -(d : ℤ) := by omega
  refine ⟨by omega, ?_, by omega⟩
  rw [hd_cast]
  exact (Int.squarefree_natCast.mpr hsf).neg

/-- A positive definite primitive binary quadratic form of discriminant `-4 * d` with leading
coefficient `1 < a < d` is not in the principal class `1 : PosDefProperClass (4 * d)`. -/
private lemma posDefProperClass_mk_ne_one_of_lt {d : ℕ} [NeZero (4 * d)]
    (h4 : (-((4 * d : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * d : ℕ) : ℤ)) % 4 = 1)
    {f : ↥(posDef (4 * d) ⊓ primitiveForms (-((4 * d : ℕ) : ℤ)))}
    (ha1 : 1 < f.1.a) (had : f.1.a < (d : ℤ)) :
    let _ : Fact ((-((4 * d : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * d : ℕ) : ℤ)) % 4 = 1) := ⟨h4⟩
    (Quotient.mk _ f : PosDefProperClass (4 * d)) ≠ 1 := by
  intro _ heq
  rw [one_posDefProperClass_eq, Quotient.eq] at heq
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp heq)
  have ha_eq : f.1.a = (γ • principalForm (-((4 * d : ℕ) : ℤ))).a :=
    (congrArg (fun x : ↥(posDef (4 * d) ⊓ primitiveForms (-((4 * d : ℕ) : ℤ))) ↦ x.1.a) hγ).symm
  have hP : principalForm (-((4 * d : ℕ) : ℤ)) = ⟨1, 0, (d : ℤ)⟩ := by
    ext
    · rw [principalForm_a]
    · rw [principalForm_b]; dsimp; omega
    · rw [principalForm_c]; dsimp; omega
  rw [hP, smul_a] at ha_eq
  simp only [one_mul, zero_mul, sub_zero] at ha_eq
  by_cases hr : γ 1 0 = 0
  · have hdet := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two, hr, mul_zero, sub_zero] at hdet
    have hs1 : γ 1 1 ^ 2 = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    rw [hr, hs1] at ha_eq
    omega
  · have hr2 : 1 ≤ γ 1 0 ^ 2 := by
      have : 1 ≤ |γ 1 0| := Int.one_le_abs hr
      nlinarith [sq_abs (γ 1 0)]
    have hs2 : 0 ≤ γ 1 1 ^ 2 := sq_nonneg _
    nlinarith

/-- The form `⟨2, 2, (d + 1) / 2⟩` represents an element of exact order `2` in
`PosDefProperClass (4 * d)` whenever `5 ≤ d` and `d % 4 = 1`. -/
private lemma exists_orderTwo_form {d : ℕ} (hd5 : 5 ≤ d) (hd4 : d % 4 = 1) :
    let _ : NeZero (4 * d) := ⟨by omega⟩
    let _ : Fact ((-((4 * d : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * d : ℕ) : ℤ)) % 4 = 1) :=
      ⟨Or.inl (by omega)⟩
    let Q2 : BinaryQuadraticForm ℤ := ⟨2, 2, ((d + 1) / 2 : ℕ)⟩
    ∃ hQ2 : Q2 ∈ posDef (4 * d) ⊓ primitiveForms (-((4 * d : ℕ) : ℤ)),
      orderOf (Quotient.mk _ ⟨Q2, hQ2⟩ : PosDefProperClass (4 * d)) = 2 := by
  intro _ _ Q2
  have hQ2_disc : Q2.discrim = -((4 * d : ℕ) : ℤ) := by
    simp only [Q2, discrim_def, discrim]; omega
  have hQ2_prim : Q2.IsPrimitive := by
    refine isPrimitive_of_linearCombination_eq_one Q2 (-(((d + 1) / 2 - 1) / 2 : ℤ)) 0 1 ?_
    simp only [Q2]
    omega
  have hQ2_mem : Q2 ∈ posDef (4 * d) ⊓ primitiveForms (-((4 * d : ℕ) : ℤ)) :=
    (mem_posDef_inf_primitiveForms (4 * d)).mpr ⟨hQ2_disc, by dsimp [Q2]; norm_num, hQ2_prim⟩
  have hQ2_red : IsReducedForm Q2 := by
    rw [isReducedForm_iff]
    simp only [Q2]
    norm_num
    omega
  have hQ2_mem_red : Q2 ∈ primitiveReducedForms (4 * d) :=
    (mem_primitiveReducedForms (by omega)).mpr ⟨hQ2_disc, hQ2_red, hQ2_prim⟩
  have hsq : (Quotient.mk _ ⟨Q2, hQ2_mem⟩ : PosDefProperClass (4 * d)) ^ 2 = 1 := by
    exact (sq_posDefProperClass_mk_eq_one_iff_isAmbiguousBoundary (4 * d) ⟨Q2, hQ2_mem_red⟩).mpr
      (isAmbiguousBoundary_iff.mpr (Or.inr (Or.inl rfl)))
  have hne : (Quotient.mk _ ⟨Q2, hQ2_mem⟩ : PosDefProperClass (4 * d)) ≠ 1 :=
    posDefProperClass_mk_ne_one_of_lt (Or.inl (by omega)) (by dsimp [Q2]; norm_num)
      (by dsimp [Q2]; omega)
  refine ⟨hQ2_mem, (orderOf_eq_iff (by omega)).mpr ⟨hsq, fun m hm hm0 hpow ↦ ?_⟩⟩
  have hm1 : m = 1 := by omega
  subst hm1
  exact hne (by simpa using hpow)

/-- Power formula for concordant forms: if `a ≥ 1`, `a ^ K ∣ r ^ 2 + d`, and `gcd(a, 2 * r) = 1`,
then `[⟨a, 2*r, (r^2 + d)/a⟩] ^ k = [⟨a^k, 2*r, (r^2 + d)/a^k⟩]` in `PosDefProperClass (4 * d)`
for every `1 ≤ k ≤ K`. -/
private lemma pow_posDefProperClass_mk_eq {d a K : ℕ} {r : ℤ}
    (hd : 1 ≤ d) (ha : 1 ≤ a) (hK : 1 ≤ K)
    (hdvd : ((a : ℤ) ^ K) ∣ r ^ 2 + (d : ℤ))
    (hcop : Int.gcd (a : ℤ) (2 * r) = 1) :
    let _ : NeZero (4 * d) := ⟨by omega⟩
    let _ : Fact ((-((4 * d : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * d : ℕ) : ℤ)) % 4 = 1) :=
      ⟨Or.inl (by omega)⟩
    ∀ k : ℕ, 1 ≤ k → k ≤ K →
      ∃ hk : (⟨(a : ℤ) ^ k, 2 * r, (r ^ 2 + (d : ℤ)) / (a : ℤ) ^ k⟩ : BinaryQuadraticForm ℤ) ∈
          posDef (4 * d) ⊓ primitiveForms (-((4 * d : ℕ) : ℤ)),
      ∃ h1 : (⟨(a : ℤ), 2 * r, (r ^ 2 + (d : ℤ)) / (a : ℤ)⟩ : BinaryQuadraticForm ℤ) ∈
          posDef (4 * d) ⊓ primitiveForms (-((4 * d : ℕ) : ℤ)),
        (Quotient.mk _ ⟨⟨(a : ℤ), 2 * r, (r ^ 2 + (d : ℤ)) / (a : ℤ)⟩, h1⟩ :
          PosDefProperClass (4 * d)) ^ k =
        Quotient.mk _ ⟨⟨(a : ℤ) ^ k, 2 * r, (r ^ 2 + (d : ℤ)) / (a : ℤ) ^ k⟩, hk⟩ := by
  intro _ _
  have hmem : ∀ k : ℕ, 1 ≤ k → k ≤ K →
      (⟨(a : ℤ) ^ k, 2 * r, (r ^ 2 + (d : ℤ)) / (a : ℤ) ^ k⟩ : BinaryQuadraticForm ℤ) ∈
        posDef (4 * d) ⊓ primitiveForms (-((4 * d : ℕ) : ℤ)) := by
    intro k hk1 hkK
    have hkdvd : (a : ℤ) ^ k ∣ r ^ 2 + (d : ℤ) :=
      dvd_trans (pow_dvd_pow (a : ℤ) hkK) hdvd
    have hdisc : (⟨(a : ℤ) ^ k, 2 * r, (r ^ 2 + (d : ℤ)) / (a : ℤ) ^ k⟩ :
        BinaryQuadraticForm ℤ).discrim = -((4 * d : ℕ) : ℤ) := by
      simp only [discrim_def, discrim]
      have hmul := Int.mul_ediv_cancel' hkdvd
      push_cast
      linarith
    have hcopk : Int.gcd ((a : ℤ) ^ k) (2 * r) = 1 := by
      have hnat : Nat.Coprime (a ^ k) (2 * r).natAbs := by
        refine Nat.Coprime.pow_left k ?_
        have : Int.gcd (a : ℤ) (2 * r) = a.gcd (2 * r).natAbs := by
          simp [Int.gcd]
        rw [Nat.Coprime, ← this, hcop]
      simpa [Int.gcd] using hnat
    have hprim : (⟨(a : ℤ) ^ k, 2 * r, (r ^ 2 + (d : ℤ)) / (a : ℤ) ^ k⟩ :
        BinaryQuadraticForm ℤ).IsPrimitive := by
      refine isPrimitive_of_linearCombination_eq_one _
        (Int.gcdA ((a : ℤ) ^ k) (2 * r)) (Int.gcdB ((a : ℤ) ^ k) (2 * r)) 0 ?_
      have hbez := Int.gcd_eq_gcd_ab ((a : ℤ) ^ k) (2 * r)
      rw [hcopk, Nat.cast_one] at hbez
      linarith
    exact (mem_posDef_inf_primitiveForms (4 * d)).mpr
      ⟨hdisc, pow_pos (by omega : (0 : ℤ) < a) k, hprim⟩
  have h1 := hmem 1 le_rfl hK
  have h1' : (⟨(a : ℤ), 2 * r, (r ^ 2 + (d : ℤ)) / (a : ℤ)⟩ : BinaryQuadraticForm ℤ) ∈
      posDef (4 * d) ⊓ primitiveForms (-((4 * d : ℕ) : ℤ)) := by
    simpa [pow_one] using h1
  intro k hk1 hkK
  refine ⟨hmem k hk1 hkK, h1', ?_⟩
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [zero_add, pow_one]
    · have hm1 : 1 ≤ m := by omega
      have hmK : m ≤ K := by omega
      have hfm := hmem m hm1 hmK
      have hfm1 := hmem (m + 1) (by omega) hkK
      rw [pow_succ, ih hm1 hmK]
      set fm : ↥(posDef (4 * d) ⊓ primitiveForms (-((4 * d : ℕ) : ℤ))) := ⟨_, hfm⟩
      set f1 : ↥(posDef (4 * d) ⊓ primitiveForms (-((4 * d : ℕ) : ℤ))) := ⟨_, h1'⟩
      have hunited :
          IsDirichletUnited (fm : BinaryQuadraticForm ℤ) (f1 : BinaryQuadraticForm ℤ) := by
        rw [isDirichletUnited_iff]
        refine ⟨ne_of_gt (pow_pos (by omega : (0 : ℤ) < a) m), by dsimp only [f1]; omega, ?_, ?_⟩
        · exact ((mem_posDef_inf_primitiveForms (4 * d)).mp fm.2).1.trans
            ((mem_posDef_inf_primitiveForms (4 * d)).mp f1.2).1.symm
        · have hmid : ((fm : BinaryQuadraticForm ℤ).b + (f1 : BinaryQuadraticForm ℤ).b) / 2 =
              2 * r := by
            change (2 * r + 2 * r) / 2 = 2 * r
            omega
          rw [hmid]
          have hgcd_a : Int.gcd ((a : ℤ) ^ m) (a : ℤ) = a := by
            have hnat : Nat.gcd (a ^ m) a = a := Nat.gcd_eq_right (dvd_pow_self a hm0)
            simpa [Int.gcd] using hnat
          change Int.gcd (Int.gcd ((a : ℤ) ^ m) (a : ℤ) : ℤ) (2 * r) = 1
          rw [hgcd_a, hcop]
      rw [mul_posDefProperClass_mk_eq_unitedComp (4 * d) fm f1 hunited, Quotient.eq]
      have hmod : unitedMiddle (fm : BinaryQuadraticForm ℤ) (f1 : BinaryQuadraticForm ℤ) ≡
          2 * r [ZMOD 2 * (fm : BinaryQuadraticForm ℤ).a * (f1 : BinaryQuadraticForm ℤ).a] := by
        refine (modEq_unitedMiddle_of_arndt hunited (by rfl) (by rfl) ?_).symm
        have hdisc_fm : (fm : BinaryQuadraticForm ℤ).discrim = -((4 * d : ℕ) : ℤ) :=
          ((mem_posDef_inf_primitiveForms (4 * d)).mp fm.2).1
        rw [hdisc_fm]
        have hdiv : (a : ℤ) ^ (m + 1) ∣ r ^ 2 + (d : ℤ) :=
          dvd_trans (pow_dvd_pow (a : ℤ) hkK) hdvd
        rw [Int.modEq_iff_dvd]
        obtain ⟨q, hq⟩ := hdiv
        refine ⟨-q, ?_⟩
        dsimp only [fm, f1]
        rw [mul_assoc (4 : ℤ), ← pow_succ]
        push_cast
        linarith
      rw [Int.modEq_iff_dvd] at hmod
      obtain ⟨j, hj⟩ := hmod
      have hshift : ModularGroup.T ^ j •
          (⟨(a : ℤ) ^ (m + 1), 2 * r, (r ^ 2 + (d : ℤ)) / (a : ℤ) ^ (m + 1)⟩ :
            BinaryQuadraticForm ℤ) =
          unitedComp (fm : BinaryQuadraticForm ℤ) (f1 : BinaryQuadraticForm ℤ) := by
        have ha_eq : (unitedComp (fm : BinaryQuadraticForm ℤ) (f1 : BinaryQuadraticForm ℤ)).a =
            (a : ℤ) ^ (m + 1) := by
          simp only [unitedComp_a, fm, f1, pow_succ]
        have hfa : (fm : BinaryQuadraticForm ℤ).a * (f1 : BinaryQuadraticForm ℤ).a =
            (a : ℤ) ^ (m + 1) := by
          simp only [fm, f1, pow_succ]
        have hTa : (ModularGroup.T ^ j •
            (⟨(a : ℤ) ^ (m + 1), 2 * r, (r ^ 2 + (d : ℤ)) / (a : ℤ) ^ (m + 1)⟩ :
              BinaryQuadraticForm ℤ)).a =
            (unitedComp (fm : BinaryQuadraticForm ℤ) (f1 : BinaryQuadraticForm ℤ)).a := by
          rw [T_zpow_smul, ha_eq]
        have hTb : (ModularGroup.T ^ j •
            (⟨(a : ℤ) ^ (m + 1), 2 * r, (r ^ 2 + (d : ℤ)) / (a : ℤ) ^ (m + 1)⟩ :
              BinaryQuadraticForm ℤ)).b =
            (unitedComp (fm : BinaryQuadraticForm ℤ) (f1 : BinaryQuadraticForm ℤ)).b := by
          rw [T_zpow_smul, unitedComp_b]
          have hj' :
              2 * r - unitedMiddle (fm : BinaryQuadraticForm ℤ) (f1 : BinaryQuadraticForm ℤ) =
                2 * (a : ℤ) ^ (m + 1) * j := by
            rw [hj, ← hfa]; ring
          dsimp only
          linarith
        have hTdisc : (ModularGroup.T ^ j •
            (⟨(a : ℤ) ^ (m + 1), 2 * r, (r ^ 2 + (d : ℤ)) / (a : ℤ) ^ (m + 1)⟩ :
              BinaryQuadraticForm ℤ)).discrim = -((4 * d : ℕ) : ℤ) := by
          rw [discrim_smul]
          exact ((mem_posDef_inf_primitiveForms (4 * d)).mp hfm1).1
        have hUdisc : (unitedComp (fm : BinaryQuadraticForm ℤ)
            (f1 : BinaryQuadraticForm ℤ)).discrim = -((4 * d : ℕ) : ℤ) :=
          ((mem_posDef_inf_primitiveForms (4 * d)).mp
            (unitedComp_mem_posDef_inf_primitiveForms (4 * d) hunited)).1
        have hTc : (ModularGroup.T ^ j •
            (⟨(a : ℤ) ^ (m + 1), 2 * r, (r ^ 2 + (d : ℤ)) / (a : ℤ) ^ (m + 1)⟩ :
              BinaryQuadraticForm ℤ)).c =
            (unitedComp (fm : BinaryQuadraticForm ℤ) (f1 : BinaryQuadraticForm ℤ)).c := by
          have heq := hTdisc.trans hUdisc.symm
          simp only [discrim_def, discrim, hTa, hTb, ha_eq] at heq
          have ha_pos : (0 : ℤ) < 4 * (a : ℤ) ^ (m + 1) :=
            mul_pos (by decide) (pow_pos (by omega) _)
          nlinarith
        exact BinaryQuadraticForm.ext hTa hTb hTc
      exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
        ⟨ModularGroup.T ^ j, Subtype.ext hshift⟩)

/-- **Case 1 (`4 ∣ g`) algebraic witness**: if `4 ∣ g`, `g ≥ 4`, `ℓ` is an odd prime, `m` is odd
with `ℓ ∤ m`, `m ^ 2 < 2 * ℓ ^ (g / 2)`, `d = 2 * ℓ ^ (g / 2) - m ^ 2` is squarefree with
`ℓ ^ (g / 2) ≤ d`, then `-4 * d` is a negative fundamental discriminant whose class group has an
element of exact order `g`. -/
theorem exists_orderOf_eq_case1 {g ℓ m d : ℕ} (hg4 : 4 ≤ g) (h4g : 4 ∣ g)
    (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (hm_odd : Odd m) (hℓm : ¬ (ℓ ∣ m))
    (hsf : Squarefree d) (hd_eq : m ^ 2 + d = 2 * ℓ ^ (g / 2)) (hd_ge : ℓ ^ (g / 2) ≤ d) :
    Int.IsFundamentalDiscr (-((4 * d : ℕ) : ℤ)) ∧
      ∃ hΔ : 4 * d ≠ 0,
        let _ : NeZero (4 * d) := ⟨hΔ⟩
        ∃ u : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-(4 * d : ℕ) : ℤ) : ℚ) 0)),
          orderOf u = g := by
  have hh_ge : 2 ≤ g / 2 := by omega
  have h2h : 2 * (g / 2) = g := by omega
  have hℓ3 : 3 ≤ ℓ := by
    have := hℓ.two_le; rcases hℓ_odd with ⟨k, hk⟩; omega
  have hd5 : 5 ≤ d := by
    have : 9 ≤ ℓ ^ (g / 2) := calc
      9 = 3 ^ 2 := by norm_num
      _ ≤ ℓ ^ 2 := Nat.pow_le_pow_left hℓ3 2
      _ ≤ ℓ ^ (g / 2) := Nat.pow_le_pow_right (by omega) hh_ge
    omega
  have hd4 : d % 4 = 1 := by
    obtain ⟨k, rfl⟩ := hm_odd
    have hℓ_mod : ℓ ^ (g / 2) % 2 = 1 := by
      have : Odd (ℓ ^ (g / 2)) := hℓ_odd.pow
      exact Nat.odd_iff.mp this
    have : (2 * k + 1) ^ 2 % 4 = 1 := by ring_nf; omega
    omega
  have hfund : Int.IsFundamentalDiscr (-((4 * d : ℕ) : ℤ)) :=
    isFundamentalDiscr_neg_four_mul hsf hd4
  refine ⟨hfund, by omega, ?_⟩
  let _ : NeZero (4 * d) := ⟨by omega⟩
  apply exists_classGroup_orderOf_eq_of_posDefProperClass hfund
  let _ : Fact ((-((4 * d : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * d : ℕ) : ℤ)) % 4 = 1) :=
    ⟨hfund.emod_four_eq_zero_or_one⟩
  have hcop : Int.gcd (ℓ : ℤ) (2 * (m : ℤ)) = 1 := by
    have hℓ2 : ¬ (ℓ ∣ 2) := fun h ↦ by have := Nat.le_of_dvd (by norm_num) h; omega
    have hcop_nat : Nat.Coprime ℓ (2 * m) :=
      (hℓ.coprime_iff_not_dvd.mpr hℓ2).mul_right (hℓ.coprime_iff_not_dvd.mpr hℓm)
    have hcast : (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, Int.gcd_natCast_natCast]
    exact hcop_nat.gcd_eq_one
  have hdvd_h : ((ℓ : ℤ) ^ (g / 2)) ∣ (m : ℤ) ^ 2 + (d : ℤ) :=
    ⟨2, by exact_mod_cast (by linarith : m ^ 2 + d = ℓ ^ (g / 2) * 2)⟩
  have hpow := pow_posDefProperClass_mk_eq (d := d) (a := ℓ) (K := g / 2) (r := (m : ℤ))
    (by omega) (by omega) (by omega) hdvd_h hcop
  obtain ⟨hh_mem, h1_mem, hh_eq⟩ := hpow (g / 2) (by omega) le_rfl
  set q : PosDefProperClass (4 * d) :=
    Quotient.mk _ ⟨⟨(ℓ : ℤ), 2 * (m : ℤ), ((m : ℤ) ^ 2 + (d : ℤ)) / (ℓ : ℤ)⟩, h1_mem⟩
  obtain ⟨hQ2_mem, hQ2_ord⟩ := exists_orderTwo_form hd5 hd4
  set q2 : PosDefProperClass (4 * d) :=
    Quotient.mk _ ⟨⟨2, 2, ((d + 1) / 2 : ℕ)⟩, hQ2_mem⟩
  have hqh_eq_q2 : q ^ (g / 2) = q2 := by
    rw [hh_eq]
    rw [Quotient.eq]
    have hc_val : ((m : ℤ) ^ 2 + (d : ℤ)) / (ℓ : ℤ) ^ (g / 2) = 2 := by
      have hcast : (m : ℤ) ^ 2 + (d : ℤ) = (ℓ : ℤ) ^ (g / 2) * 2 := by
        exact_mod_cast (by linarith : m ^ 2 + d = ℓ ^ (g / 2) * 2)
      rw [hcast, Int.mul_ediv_cancel_left _ (ne_of_gt (pow_pos (by omega : (0 : ℤ) < ℓ) _))]
    obtain ⟨km, rfl⟩ := hm_odd
    let j : ℤ := -(km : ℤ) - 1
    refine MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
      ⟨(ModularGroup.T ^ j * ModularGroup.S)⁻¹, Subtype.ext ?_⟩)
    change (ModularGroup.T ^ j * ModularGroup.S)⁻¹ •
        (⟨2, 2, ((d + 1) / 2 : ℕ)⟩ : BinaryQuadraticForm ℤ) =
      ⟨(ℓ : ℤ) ^ (g / 2), 2 * ((2 * km + 1 : ℕ) : ℤ),
        (((2 * km + 1 : ℕ) : ℤ) ^ 2 + (d : ℤ)) / (ℓ : ℤ) ^ (g / 2)⟩
    rw [inv_smul_eq_iff, mul_smul, S_smul, T_zpow_smul]
    simp only [hc_val]
    ext
    · rfl
    · simp only [j]; push_cast; ring
    · simp only [j]
      have h2m : (2 * (km : ℤ) + 1) ^ 2 + (d : ℤ) = 2 * (ℓ : ℤ) ^ (g / 2) := by
        exact_mod_cast hd_eq
      have hd2 : 2 * (((d : ℤ) + 1) / 2) = (d : ℤ) + 1 := by omega
      apply Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0)
      push_cast
      linear_combination hd2 + h2m
  have hqg : q ^ g = 1 := by
    rw [← h2h, mul_comm 2 (g / 2), pow_mul, hqh_eq_q2, ← hQ2_ord, pow_orderOf_eq_one]
  have hqh_ne : q ^ (g / 2) ≠ 1 := by
    rw [hqh_eq_q2]
    intro h1
    rw [h1, orderOf_one] at hQ2_ord
    omega
  refine ⟨q, (orderOf_eq_iff (by omega)).mpr ⟨hqg, fun k hk_lt hk_pos hqk ↦ ?_⟩⟩
  by_cases hkh : k < g / 2
  · obtain ⟨hk_mem, _, hk_eq⟩ := hpow k hk_pos hkh.le
    have hlt_d : (ℓ : ℤ) ^ k < (d : ℤ) := by
      have hpow_lt : ℓ ^ k < ℓ ^ (g / 2) := Nat.pow_lt_pow_right (by omega) hkh
      exact_mod_cast lt_of_lt_of_le hpow_lt hd_ge
    have hgt1 : 1 < (ℓ : ℤ) ^ k := by
      have : 1 < ℓ ^ k := one_lt_pow₀ (by omega) (by omega)
      exact_mod_cast this
    exact posDefProperClass_mk_ne_one_of_lt (Or.inl (by omega)) hgt1 hlt_d (hk_eq.symm.trans hqk)
  · have hord_dvd_k : orderOf q ∣ k := orderOf_dvd_of_pow_eq_one hqk
    have hord_dvd_g : orderOf q ∣ g := orderOf_dvd_of_pow_eq_one hqg
    have hord_pos : 0 < orderOf q :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨g, by omega, hqg⟩)
    have hord_le_k : orderOf q ≤ k := Nat.le_of_dvd hk_pos hord_dvd_k
    have hord_lt_g : orderOf q < g := lt_of_le_of_lt hord_le_k hk_lt
    obtain ⟨t, ht⟩ := hord_dvd_g
    have ht2 : 2 ≤ t := by nlinarith
    rcases eq_or_lt_of_le ht2 with rfl | ht3
    · have hord_eq_h : orderOf q = g / 2 := by omega
      exact hqh_ne (hord_eq_h ▸ pow_orderOf_eq_one q)
    · have hord_lt_h : orderOf q < g / 2 := by nlinarith
      obtain ⟨hord_mem, _, hord_eq⟩ := hpow (orderOf q) hord_pos hord_lt_h.le
      have hlt_d : (ℓ : ℤ) ^ orderOf q < (d : ℤ) := by
        exact_mod_cast lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hord_lt_h) hd_ge
      have hgt1 : 1 < (ℓ : ℤ) ^ orderOf q := by
        exact_mod_cast one_lt_pow₀ (by omega : 1 < ℓ) (by omega)
      exact posDefProperClass_mk_ne_one_of_lt (Or.inl (by omega)) hgt1 hlt_d
        (hord_eq.symm.trans (pow_orderOf_eq_one q))

/-- **Case 2 (`g = 2 * g₀`, `g₀ ≥ 3` odd) algebraic witness**: if `n ≥ 5` is odd, `m` is even with
`Nat.Coprime m n`, `t' ≥ 1` is odd, `d₀` is squarefree with `d₀ ≥ 5`, `n ^ (g₀ / 3) < d₀`, and
`m ^ 2 + t' ^ 2 * d₀ = n ^ g₀`, then `-4 * d₀` is a negative fundamental discriminant whose class
group has an element of exact order `2 * g₀`. -/
theorem exists_orderOf_eq_case2 {g₀ n m t' d₀ : ℕ} (hg₀3 : 3 ≤ g₀) (hg₀_odd : Odd g₀)
    (hn5 : 5 ≤ n) (hn4 : n % 4 = 1) (hm_even : Even m) (hmn : Nat.Coprime m n)
    (ht'1 : 1 ≤ t') (hsf : Squarefree d₀) (hd₀5 : 5 ≤ d₀) (hnd₀ : n ^ (g₀ / 3) < d₀)
    (heq : m ^ 2 + t' ^ 2 * d₀ = n ^ g₀) :
    Int.IsFundamentalDiscr (-((4 * d₀ : ℕ) : ℤ)) ∧
      ∃ hΔ : 4 * d₀ ≠ 0,
        let _ : NeZero (4 * d₀) := ⟨hΔ⟩
        ∃ u : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-(4 * d₀ : ℕ) : ℤ) : ℚ) 0)),
          orderOf u = 2 * g₀ := by
  have hng₀4 : n ^ g₀ % 4 = 1 := by
    have : (n % 4) ^ g₀ % 4 = 1 := by rw [hn4, one_pow]; rfl
    rwa [Nat.pow_mod]
  have hm4 : m ^ 2 % 4 = 0 := by
    obtain ⟨k, rfl⟩ := hm_even; ring_nf; omega
  have ht'd4 : (t' ^ 2 * d₀) % 4 = 1 := by omega
  have ht'_odd : t' % 2 = 1 := by
    by_contra h
    have ht2 : t' % 2 = 0 := by omega
    have : (t' ^ 2 * d₀) % 4 = 0 := by
      have : 2 ∣ t' := Nat.dvd_of_mod_eq_zero ht2
      obtain ⟨k, rfl⟩ := this; ring_nf; omega
    omega
  have hd₀4 : d₀ % 4 = 1 := by
    have ht'2 : t' ^ 2 % 4 = 1 := by
      have : t' = 2 * (t' / 2) + 1 := by omega
      rw [this]; ring_nf; omega
    have hmul := Nat.mul_mod (t' ^ 2) d₀ 4
    rw [ht'2, one_mul, Nat.mod_mod] at hmul
    omega
  have hfund : Int.IsFundamentalDiscr (-((4 * d₀ : ℕ) : ℤ)) :=
    isFundamentalDiscr_neg_four_mul hsf hd₀4
  refine ⟨hfund, by omega, ?_⟩
  let _ : NeZero (4 * d₀) := ⟨by omega⟩
  apply exists_classGroup_orderOf_eq_of_posDefProperClass hfund
  let _ : Fact ((-((4 * d₀ : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * d₀ : ℕ) : ℤ)) % 4 = 1) :=
    ⟨hfund.emod_four_eq_zero_or_one⟩
  have hcop_t'n : Nat.Coprime t' n := by
    refine Nat.coprime_of_dvd fun p hp hpt' hpn ↦ ?_
    have hpm2 : p ∣ m ^ 2 := by
      have h1 : p ∣ t' ^ 2 * d₀ := dvd_mul_of_dvd_left (dvd_pow hpt' two_ne_zero) d₀
      have h2 : p ∣ n ^ g₀ := dvd_pow hpn (by omega)
      have h3 : m ^ 2 = n ^ g₀ - t' ^ 2 * d₀ := by omega
      rw [h3]; exact Nat.dvd_sub h2 h1
    exact hp.not_dvd_one (hmn.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpm2) hpn)
  have hcop_mt' : Nat.Coprime m t' := by
    refine Nat.coprime_of_dvd fun p hp hpm hpt' ↦ ?_
    have hpn : p ∣ n ^ g₀ := by
      rw [← heq]
      exact dvd_add (dvd_pow hpm two_ne_zero) (dvd_mul_of_dvd_left (dvd_pow hpt' two_ne_zero) d₀)
    exact hp.not_dvd_one (hmn.gcd_eq_one ▸ Nat.dvd_gcd hpm (hp.dvd_of_dvd_pow hpn))
  have hcop_t'ng : Nat.Coprime t' (n ^ g₀) := hcop_t'n.pow_right g₀
  -- Pick `r : ℤ` with `t' * r ≡ m [ZMOD n ^ g₀]` via Bézout coefficients for `(t', n ^ g₀)`
  let r : ℤ := (m : ℤ) * Nat.gcdA t' (n ^ g₀)
  have hr_mod : (t' : ℤ) * r ≡ (m : ℤ) [ZMOD ((n ^ g₀ : ℕ) : ℤ)] := by
    have hbez := Nat.gcd_eq_gcd_ab t' (n ^ g₀)
    rw [hcop_t'ng.gcd_eq_one, Nat.cast_one] at hbez
    rw [Int.modEq_iff_dvd]
    refine ⟨(m : ℤ) * Nat.gcdB t' (n ^ g₀), ?_⟩
    dsimp only [r]
    push_cast at hbez ⊢
    linear_combination (m : ℤ) * hbez
  have hdvd_ng : ((n : ℤ) ^ g₀) ∣ r ^ 2 + (d₀ : ℤ) := by
    have hmul_dvd : ((n : ℤ) ^ g₀) ∣ (t' : ℤ) ^ 2 * (r ^ 2 + (d₀ : ℤ)) := by
      have hcong : ((t' : ℤ) * r) ^ 2 + (t' : ℤ) ^ 2 * (d₀ : ℤ) ≡
          (m : ℤ) ^ 2 + (t' : ℤ) ^ 2 * (d₀ : ℤ) [ZMOD ((n ^ g₀ : ℕ) : ℤ)] :=
        (hr_mod.pow 2).add_right _
      have heqZ : (m : ℤ) ^ 2 + (t' : ℤ) ^ 2 * (d₀ : ℤ) = (n : ℤ) ^ g₀ := by exact_mod_cast heq
      rw [heqZ] at hcong
      have h0 : ((n : ℤ) ^ g₀) ≡ 0 [ZMOD ((n ^ g₀ : ℕ) : ℤ)] := by
        rw [Int.modEq_iff_dvd]; push_cast; simp
      have htr := hcong.trans h0
      rw [Int.modEq_iff_dvd] at htr
      obtain ⟨k, hk⟩ := htr
      refine ⟨-k, ?_⟩
      push_cast at hk
      linarith
    have hcopZ : IsCoprime ((n : ℤ) ^ g₀) ((t' : ℤ) ^ 2) := by
      have : Nat.Coprime (n ^ g₀) (t' ^ 2) := (hcop_t'ng.symm).pow_right 2
      exact_mod_cast this.isCoprime
    exact hcopZ.dvd_of_dvd_mul_left hmul_dvd
  have hcop_n2r : Int.gcd (n : ℤ) (2 * r) = 1 := by
    have hcop_nr : IsCoprime (n : ℤ) r := by
      have hr_mod_n : (t' : ℤ) * r ≡ (m : ℤ) [ZMOD (n : ℤ)] :=
        hr_mod.of_dvd (by exact_mod_cast dvd_pow_self n (by omega : g₀ ≠ 0))
      rw [Int.modEq_iff_dvd] at hr_mod_n
      obtain ⟨k, hk⟩ := hr_mod_n
      have hmnZ : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hmn
      obtain ⟨a, b, hab⟩ := hmnZ
      refine ⟨b + a * k, a * (t' : ℤ), ?_⟩
      linear_combination hab - a * hk
    have hcop_n2 : IsCoprime (n : ℤ) 2 := by
      have : Nat.Coprime n 2 := by
        rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr (by omega)
      exact_mod_cast this.isCoprime
    exact Int.isCoprime_iff_gcd_eq_one.mp (hcop_n2.mul_right hcop_nr)
  have hpow := pow_posDefProperClass_mk_eq (d := d₀) (a := n) (K := g₀) (r := r)
    (by omega) (by omega) (by omega) hdvd_ng hcop_n2r
  obtain ⟨hg₀_mem, h1_mem, hg₀_eq⟩ := hpow g₀ (by omega) le_rfl
  set q : PosDefProperClass (4 * d₀) :=
    Quotient.mk _ ⟨⟨(n : ℤ), 2 * r, (r ^ 2 + (d₀ : ℤ)) / (n : ℤ)⟩, h1_mem⟩
  have hqg₀ : q ^ g₀ = 1 := by
    rw [hg₀_eq, one_posDefProperClass_eq, Quotient.eq]
    have hbez := Nat.gcd_eq_gcd_ab m t'
    rw [hcop_mt'.gcd_eq_one, Nat.cast_one] at hbez
    let v : ℤ := Nat.gcdA m t'
    let u : ℤ := -Nat.gcdB m t'
    have huv : (m : ℤ) * v - (t' : ℤ) * u = 1 := by
      dsimp only [u, v]; linarith
    let γ : SL(2, ℤ) := ⟨!![v, u; (t' : ℤ), (m : ℤ)], by
      rw [Matrix.det_fin_two]; dsimp; linarith⟩
    have hP : principalForm (-((4 * d₀ : ℕ) : ℤ)) = ⟨1, 0, (d₀ : ℤ)⟩ := by
      ext
      · rw [principalForm_a]
      · rw [principalForm_b]; dsimp; omega
      · rw [principalForm_c]; dsimp; omega
    have hγP_a : (γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).a = (n : ℤ) ^ g₀ := by
      rw [hP, smul_a]; simp only [γ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, zero_mul, sub_zero]
      have : (m : ℤ) ^ 2 + (t' : ℤ) ^ 2 * (d₀ : ℤ) = (n : ℤ) ^ g₀ := by exact_mod_cast heq
      linarith
    have hγP_b_mod :
        (γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).b ≡ 2 * r [ZMOD 2 * (n : ℤ) ^ g₀] := by
      rw [hP, smul_b]
      simp only [γ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, zero_sub]
      have hmid_mod : -(u * (m : ℤ) + (d₀ : ℤ) * v * (t' : ℤ)) ≡ r [ZMOD ((n ^ g₀ : ℕ) : ℤ)] := by
        have hmul_mod : (t' : ℤ) * (-(u * (m : ℤ) + (d₀ : ℤ) * v * (t' : ℤ))) ≡
            (t' : ℤ) * r [ZMOD ((n ^ g₀ : ℕ) : ℤ)] := by
          have h1 : (t' : ℤ) * (-(u * (m : ℤ) + (d₀ : ℤ) * v * (t' : ℤ))) =
              (m : ℤ) - (n : ℤ) ^ g₀ * v := by
            have heqZ : (m : ℤ) ^ 2 + (t' : ℤ) ^ 2 * (d₀ : ℤ) = (n : ℤ) ^ g₀ := by
              exact_mod_cast heq
            linear_combination (m : ℤ) * huv - v * heqZ
          rw [h1]
          have h2 : (m : ℤ) - (n : ℤ) ^ g₀ * v ≡ (m : ℤ) [ZMOD ((n ^ g₀ : ℕ) : ℤ)] := by
            rw [Int.modEq_iff_dvd]; refine ⟨v, ?_⟩; push_cast; ring
          exact h2.trans hr_mod.symm
        rw [Int.modEq_iff_dvd] at hmul_mod ⊢
        have hcopZ : IsCoprime ((n ^ g₀ : ℕ) : ℤ) (t' : ℤ) := by
          exact_mod_cast hcop_t'ng.symm.isCoprime
        have hdvd_diff : ((n ^ g₀ : ℕ) : ℤ) ∣
            (t' : ℤ) * (r - -(u * (m : ℤ) + (d₀ : ℤ) * v * (t' : ℤ))) := by
          convert hmul_mod using 1; ring
        exact hcopZ.dvd_of_dvd_mul_left hdvd_diff
      rw [Int.modEq_iff_dvd] at hmid_mod ⊢
      obtain ⟨k, hk⟩ := hmid_mod
      refine ⟨k, ?_⟩
      push_cast at hk
      linarith
    rw [Int.modEq_iff_dvd] at hγP_b_mod
    obtain ⟨j, hj⟩ := hγP_b_mod
    refine MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
      ⟨ModularGroup.T ^ (-j) * γ, Subtype.ext ?_⟩)
    change (ModularGroup.T ^ (-j) * γ) • principalForm (-((4 * d₀ : ℕ) : ℤ)) =
      ⟨(n : ℤ) ^ g₀, 2 * r, (r ^ 2 + (d₀ : ℤ)) / (n : ℤ) ^ g₀⟩
    rw [mul_smul, T_zpow_smul]
    have hTa : (⟨(γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).a,
        (γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).b -
          2 * (γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).a * -j,
        (γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).a * (-j) ^ 2 -
          (γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).b * -j +
          (γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).c⟩ : BinaryQuadraticForm ℤ).a =
        (n : ℤ) ^ g₀ := hγP_a
    have hTb : (⟨(γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).a,
        (γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).b -
          2 * (γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).a * -j,
        (γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).a * (-j) ^ 2 -
          (γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).b * -j +
          (γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).c⟩ : BinaryQuadraticForm ℤ).b = 2 * r := by
      dsimp only; rw [hγP_a]; linarith
    have hdiscL : (ModularGroup.T ^ (-j) • γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).discrim =
        -((4 * d₀ : ℕ) : ℤ) := by
      rw [discrim_smul, discrim_smul]
      exact ((mem_posDef_inf_primitiveForms (4 * d₀)).mp
        (principalForm_mem_posDef_inf_primitiveForms (4 * d₀) Fact.out)).1
    have hdiscR : (⟨(n : ℤ) ^ g₀, 2 * r, (r ^ 2 + (d₀ : ℤ)) / (n : ℤ) ^ g₀⟩ :
        BinaryQuadraticForm ℤ).discrim = -((4 * d₀ : ℕ) : ℤ) :=
      ((mem_posDef_inf_primitiveForms (4 * d₀)).mp hg₀_mem).1
    rw [T_zpow_smul] at hdiscL
    have hTc : (γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).a * (-j) ^ 2 -
        (γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).b * -j +
        (γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).c = (r ^ 2 + (d₀ : ℤ)) / (n : ℤ) ^ g₀ := by
      have heq_disc := hdiscL.trans hdiscR.symm
      simp only [discrim_def, discrim] at heq_disc
      rw [hγP_a] at heq_disc ⊢
      have hsub : (γ • principalForm (-((4 * d₀ : ℕ) : ℤ))).b - 2 * (n : ℤ) ^ g₀ * -j = 2 * r := by
        linarith
      rw [hsub] at heq_disc
      have hpos : (0 : ℤ) < 4 * (n : ℤ) ^ g₀ := mul_pos (by decide) (pow_pos (by omega) _)
      apply Int.eq_of_mul_eq_mul_left (ne_of_gt hpos)
      linarith [heq_disc]
    exact BinaryQuadraticForm.ext hTa hTb hTc
  have hord_q : orderOf q = g₀ := by
    have hdvd_g₀ : orderOf q ∣ g₀ := orderOf_dvd_of_pow_eq_one hqg₀
    have hord_pos : 0 < orderOf q :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨g₀, by omega, hqg₀⟩)
    obtain ⟨t, ht⟩ := hdvd_g₀
    by_contra hne
    have ht_ne1 : t ≠ 1 := fun h1 ↦ hne (by rw [h1, mul_one] at ht; exact ht.symm)
    have ht_odd : Odd t := by
      rcases Nat.even_or_odd t with hev | hodd
      · exfalso
        have : Even g₀ := by rw [ht]; exact hev.mul_left _
        exact (Nat.not_even_iff_odd.mpr hg₀_odd) this
      · exact hodd
    have ht3 : 3 ≤ t := by rcases ht_odd with ⟨k, rfl⟩; omega
    have hord3 : 3 * orderOf q ≤ g₀ := by nlinarith
    have hord_le : orderOf q ≤ g₀ / 3 := by omega
    obtain ⟨hord_mem, _, hord_eq⟩ := hpow (orderOf q) hord_pos (by omega)
    have hgt1 : 1 < (n : ℤ) ^ orderOf q := by
      exact_mod_cast one_lt_pow₀ (by omega : 1 < n) (by omega)
    have hlt_d₀ : (n : ℤ) ^ orderOf q < (d₀ : ℤ) := by
      exact_mod_cast lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hord_le) hnd₀
    exact posDefProperClass_mk_ne_one_of_lt (Or.inl (by omega)) hgt1 hlt_d₀
      (hord_eq.symm.trans (pow_orderOf_eq_one q))
  obtain ⟨hQ2_mem, hQ2_ord⟩ := exists_orderTwo_form hd₀5 hd₀4
  set q2 : PosDefProperClass (4 * d₀) :=
    Quotient.mk _ ⟨⟨2, 2, ((d₀ + 1) / 2 : ℕ)⟩, hQ2_mem⟩
  refine ⟨q2 * q, ?_⟩
  have hcop_ord : Nat.Coprime (orderOf q2) (orderOf q) := by
    rw [hQ2_ord, hord_q, Nat.coprime_two_left]; exact hg₀_odd
  rw [(Commute.all q2 q).orderOf_mul_eq_mul_orderOf_of_coprime hcop_ord, hQ2_ord, hord_q]

/-! ### Part 2: Elementary Counting, Divisor Bound, Primes, and Quadratic Pólya–Vinogradov -/

/-- Cauchy–Schwarz multiplicity lower bound for finite sets:
`(#T)^2 ≤ #(T.image φ) * #{(x, y) ∈ T × T | φ x = φ y}`. -/
theorem sq_card_le_card_image_mul_card_diag {α β : Type*} [DecidableEq β]
    (T : Finset α) (φ : α → β) :
    (T.card : ℝ) ^ 2 ≤ ((T.image φ).card : ℝ) *
      (((T ×ˢ T).filter (fun p ↦ φ p.1 = φ p.2)).card : ℝ) := by
  classical
  have hT_eq : (T.card : ℝ) = ∑ b ∈ T.image φ, ((T.filter (fun x ↦ φ x = b)).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (f := φ) (s := T) (t := T.image φ)
      (fun x hx ↦ Finset.mem_image_of_mem φ hx)
    exact_mod_cast this
  have hdiag_eq : (((T ×ˢ T).filter (fun p ↦ φ p.1 = φ p.2)).card : ℝ) =
      ∑ b ∈ T.image φ, ((T.filter (fun x ↦ φ x = b)).card : ℝ) ^ 2 := by
    have hnat : ((T ×ˢ T).filter (fun p ↦ φ p.1 = φ p.2)).card =
        ∑ b ∈ T.image φ, (T.filter (fun x ↦ φ x = b)).card ^ 2 := by
      have hbi : (T ×ˢ T).filter (fun p ↦ φ p.1 = φ p.2) =
          (T.image φ).biUnion (fun b ↦ (T.filter (fun x ↦ φ x = b)) ×ˢ
            (T.filter (fun y ↦ φ y = b))) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨⟨hx, hy⟩, hxy⟩
          exact ⟨φ x, ⟨x, hx, rfl⟩, ⟨hx, rfl⟩, ⟨hy, hxy.symm⟩⟩
        · rintro ⟨b, _, ⟨hx, hxb⟩, ⟨hy, hyb⟩⟩
          exact ⟨⟨hx, hy⟩, hxb.trans hyb.symm⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.card_product, sq]
      · intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
        exact hne (h1.1.2.symm.trans h2.1.2)
    exact_mod_cast hnat
  rw [hT_eq, hdiag_eq]
  exact sq_sum_le_card_mul_sum_sq (s := T.image φ)
    (f := fun b ↦ ((T.filter (fun x ↦ φ x = b)).card : ℝ))

private lemma card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p ↦ p.1 * p.2) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd.1
    exact Finset.mem_image.mpr ⟨(d₁, d₂),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁, ha0⟩, Nat.mem_divisors.mpr ⟨hd₂, hb0⟩⟩,
      rfl⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (by rw [Finset.card_product]))

/-- Standard divisor bound `d(n) ≤ C_ε · n ^ ε` for every `ε > 0` and `n ≥ 1`. -/
theorem nat_divisors_card_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let P : ℕ := ⌈Real.exp (Real.log 2 / ε)⌉₊ + 2
  let B : ℝ := max 1 (1 / (ε * Real.log 2))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hfactor : ∀ (p e : ℕ), p.Prime →
      ((e + 1 : ℕ) : ℝ) ≤ (if p ≤ P then B else 1) * ((p : ℝ) ^ e) ^ ε := by
    intro p e hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hpow_eq : ((p : ℝ) ^ e) ^ ε = Real.exp ((e : ℝ) * (ε * Real.log (p : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, Real.rpow_def_of_pos hp_pos]
      ring_nf
    split_ifs with hle
    · have hlogp : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hεlog : 0 < ε * Real.log 2 := mul_pos hε hlog2
      have h1 : (e : ℝ) * (ε * Real.log 2) + 1 ≤ Real.exp ((e : ℝ) * (ε * Real.log (p : ℝ))) :=
        le_trans (by gcongr) (Real.add_one_le_exp _)
      have hBε : 1 ≤ B * (ε * Real.log 2) := by
        have hdiv : 1 / (ε * Real.log 2) ≤ B := le_max_right _ _
        have := mul_le_mul_of_nonneg_right hdiv hεlog.le
        rwa [one_div_mul_cancel hεlog.ne'] at this
      have h2 : ((e + 1 : ℕ) : ℝ) ≤ B * ((e : ℝ) * (ε * Real.log 2) + 1) := by
        push_cast
        have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
        nlinarith
      rw [hpow_eq]
      exact h2.trans (mul_le_mul_of_nonneg_left h1 hB_pos.le)
    · push Not at hle
      have hP : Real.exp (Real.log 2 / ε) < (p : ℝ) := by
        have h1 : (⌈Real.exp (Real.log 2 / ε)⌉₊ : ℝ) < (p : ℝ) := by
          exact_mod_cast (by omega : ⌈Real.exp (Real.log 2 / ε)⌉₊ < p)
        exact lt_of_le_of_lt (Nat.le_ceil _) h1
      have hlogp : Real.log 2 / ε < Real.log (p : ℝ) := by
        rw [← Real.log_exp (Real.log 2 / ε)]
        exact Real.log_lt_log (Real.exp_pos _) hP
      have h2_le : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        rw [Real.rpow_def_of_pos hp_pos]
        have : Real.log 2 ≤ Real.log (p : ℝ) * ε := by
          have := (div_lt_iff₀ hε).mp hlogp
          linarith
        calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp (Real.log (p : ℝ) * ε) := Real.exp_le_exp.mpr this
      have he_le : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := e))
      calc ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := he_le
        _ ≤ ((p : ℝ) ^ ε) ^ e := pow_le_pow_left₀ (by norm_num) h2_le e
        _ = 1 * ((p : ℝ) ^ e) ^ ε := by
            rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le, mul_comm]
  have hmain : ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤
        (∏ p ∈ n.primeFactors, (if p ≤ P then B else 1)) * (n : ℝ) ^ ε := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn1
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · simp
      · let p := n.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hpn : p ∣ n := Nat.minFac_dvd n
        obtain ⟨e, m, hpm, hne⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
        have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hne; omega
        have he1 : 1 ≤ e := by
          by_contra h0
          have he0 : e = 0 := by omega
          rw [he0, pow_zero, one_mul] at hne
          exact hpm (hne ▸ hpn)
        have hpe2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        have hmlt : m < n := by rw [hne]; nlinarith [Nat.pos_of_ne_zero hm0]
        have hdiv_le : (n.divisors.card : ℝ) ≤
            ((p ^ e).divisors.card : ℝ) * (m.divisors.card : ℝ) := by
          rw [hne]; exact_mod_cast card_divisors_mul_le (p ^ e) m
        have hdiv_pe : (p ^ e).divisors.card = e + 1 := by
          rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
        have hpf_eq : n.primeFactors = insert p m.primeFactors := by
          ext q
          simp only [Nat.mem_primeFactors, Finset.mem_insert]
          constructor
          · rintro ⟨hq, hqn, -⟩
            rw [hne] at hqn
            rcases hq.dvd_mul.mp hqn with hqp | hqm
            · left; exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
            · right; exact ⟨hq, hqm, hm0⟩
          · rintro (rfl | ⟨hq, hqm, -⟩)
            · exact ⟨hp, hpn, by omega⟩
            · exact ⟨hq, hne ▸ dvd_mul_of_dvd_right hqm _, by omega⟩
        have hp_not_mem : p ∉ m.primeFactors := by
          rw [Nat.mem_primeFactors]; rintro ⟨-, hdiv, -⟩; exact hpm hdiv
        have hprod_eq : (∏ q ∈ n.primeFactors, (if q ≤ P then B else 1)) =
            (if p ≤ P then B else 1) * (∏ q ∈ m.primeFactors, (if q ≤ P then B else 1)) := by
          rw [hpf_eq, Finset.prod_insert hp_not_mem]
        have hrpow_eq : (n : ℝ) ^ ε = ((p : ℝ) ^ e) ^ ε * (m : ℝ) ^ ε := by
          rw [hne, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), Nat.cast_pow]
        have hm_ih := ih m hmlt (Nat.pos_of_ne_zero hm0)
        have hfac := hfactor p e hp
        rw [hdiv_pe] at hdiv_le
        rw [hprod_eq, hrpow_eq]
        have hprod_nn : 0 ≤ (∏ q ∈ m.primeFactors, (if q ≤ P then B else 1)) * (m : ℝ) ^ ε :=
          mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity) (by positivity)
        have hfac_nn : 0 ≤ (if p ≤ P then B else 1) * ((p : ℝ) ^ e) ^ ε :=
          mul_nonneg (by split_ifs <;> positivity) (by positivity)
        calc (n.divisors.card : ℝ)
            ≤ ((e + 1 : ℕ) : ℝ) * (m.divisors.card : ℝ) := hdiv_le
          _ ≤ ((if p ≤ P then B else 1) * ((p : ℝ) ^ e) ^ ε) *
              ((∏ q ∈ m.primeFactors, (if q ≤ P then B else 1)) * (m : ℝ) ^ ε) :=
              mul_le_mul hfac hm_ih (Nat.cast_nonneg _) hfac_nn
          _ = ((if p ≤ P then B else 1) * ∏ q ∈ m.primeFactors, (if q ≤ P then B else 1)) *
              (((p : ℝ) ^ e) ^ ε * (m : ℝ) ^ ε) := by ring
  refine ⟨B ^ P, pow_pos hB_pos P, fun n hn1 ↦ (hmain n hn1).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  refine pow_le_pow_right₀ hB1 ?_
  have hsub : n.primeFactors.filter (fun p ↦ p ≤ P) ⊆ Finset.Icc 1 P := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.1.1.one_le, hp.2⟩
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Bridge from `TauCeti.primeCount` over `𝓞 ℚ` to the natural prime count in arithmetic
progressions: for `x ≥ 0`,
`#{p ≤ x prime | p % m = a % m} = primeCount ℚ {v | N(v) % m = a % m} x`. -/
private lemma card_primes_modEq_eq_primeCount (m a : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % m = a % m)).card : ℝ) =
      TauCeti.primeCount ℚ
        {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal % m = a % m} x := by
  classical
  rw [TauCeti.primeCount_eq_card]
  congr 1
  symm
  refine Finset.card_bij (fun v _ ↦ Ideal.absNorm v.asIdeal) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hv ⊢
    have hle : (Ideal.absNorm v.asIdeal : ℝ) ≤ x :=
      (TauCeti.mem_normLE
        (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm w.asIdeal)).mp hv.1
    have hp : (Ideal.absNorm v.asIdeal).Prime := by
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact Rat.HeightOneSpectrum.prime_natGenerator v
    exact ⟨Finset.mem_Icc.mpr ⟨hp.one_le, Nat.le_floor hle⟩, hp, hv.2⟩
  · intro v₁ _ v₂ _ heq
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at heq
    have hpeq : Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v₁ =
        Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v₂ := Subtype.ext heq
    exact (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective hpeq
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp.2.1
    refine ⟨v, Finset.mem_filter.mpr ⟨(TauCeti.mem_normLE
      (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm w.asIdeal)).mpr ?_, ?_⟩, hv⟩
    · rw [hv]; exact (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le hx)
    · change Ideal.absNorm v.asIdeal % m = a % m
      rw [hv]
      exact hp.2.2

/-- **Dirichlet PNT in arithmetic progressions for `ℕ` primes**:
`#{p ≤ x prime | p % m = a % m} / (x / log x) → 1 / φ(m)` whenever `IsUnit (a : ZMod m)`. -/
theorem tendsto_card_primes_modEq (m a : ℕ) [NeZero m] (ha : IsUnit (a : ZMod m)) :
    Tendsto
      (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % m = a % m)).card : ℝ) /
          (x / Real.log x))
      atTop (nhds (1 / (Nat.totient m : ℝ))) := by
  refine (NumberField.Chebotarev.tendsto_primeCount_primesCongruent m a ha).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  rw [card_primes_modEq_eq_primeCount m a hx]

/-- **Dyadic lower bound for primes in an invertible progression**: for any `m ≥ 1` and
`IsUnit (a : ZMod m)`, eventually `#{p ∈ [N/2, N] prime | p % m = a % m} ≥ N / (4 φ(m) log N)`. -/
theorem exists_card_primes_dyadic (m a : ℕ) [NeZero m] (ha : IsUnit (a : ZMod m)) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (1 / (4 * (Nat.totient m : ℝ))) * ((N : ℝ) / Real.log (N : ℝ)) ≤
        (((Finset.Icc (N / 2) N).filter (fun p ↦ p.Prime ∧ p % m = a % m)).card : ℝ) := by
  have hφ_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  set δ : ℝ := 1 / (Nat.totient m : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have htend := tendsto_card_primes_modEq m a ha
  have hhi := htend.eventually (Iio_mem_nhds (by linarith : δ < 9 * δ / 8))
  have hlo := htend.eventually (Ioi_mem_nhds (by linarith : 7 * δ / 8 < δ))
  rw [Filter.eventually_atTop] at hhi hlo
  obtain ⟨X₁, hX₁⟩ := hhi
  obtain ⟨X₂, hX₂⟩ := hlo
  let N₀ : ℕ := max (3 ^ 10) (max (⌈2 * X₁⌉₊ + 4) (⌈X₂⌉₊ + 4))
  refine ⟨N₀, le_trans (by norm_num) (le_max_left _ _), fun N hN ↦ ?_⟩
  have hN310 : 3 ^ 10 ≤ N := le_trans (le_max_left _ _) hN
  have hN16 : 16 ≤ N := by omega
  have hN_ge_X₂ : X₂ ≤ (N : ℝ) := by
    have : ⌈X₂⌉₊ ≤ N := le_trans (by omega)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
    exact (Nat.le_ceil X₂).trans (by exact_mod_cast this)
  have hhalf_ge_X₁ : X₁ ≤ ((N / 2 - 1 : ℕ) : ℝ) := by
    have h1 : ⌈2 * X₁⌉₊ + 4 ≤ N :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
    have h2 : 2 * X₁ ≤ (⌈2 * X₁⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈2 * X₁⌉₊ : ℝ) ≤ 2 * ((N / 2 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith
  have hN_real : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  set K : ℕ := N / 2 - 1
  have hK_ge7 : 7 ≤ K := by omega
  have hK_real : (7 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge7
  have hK_le : (K : ℝ) ≤ (N : ℝ) / 2 := by
    have : 2 * K ≤ N := by omega
    have hR : (2 : ℝ) * (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
    linarith
  have hN_le_3K : (N : ℝ) ≤ 3 * (K : ℝ) := by
    have : N ≤ 3 * K := by omega
    exact_mod_cast this
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by linarith)
  have hlog3_le : Real.log 3 ≤ (1 / 10) * Real.log (N : ℝ) := by
    have h310R : (3 : ℝ) ^ 10 ≤ (N : ℝ) := by exact_mod_cast hN310
    have hlog := Real.log_le_log (by positivity) h310R
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hlogK_ge : (9 / 10) * Real.log (N : ℝ) ≤ Real.log (K : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ Real.log (3 * (K : ℝ)) := Real.log_le_log (by linarith) hN_le_3K
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    linarith
  have hsplit : ((Finset.Icc 1 N).filter (fun p ↦ p.Prime ∧ p % m = a % m)).card ≤
      ((Finset.Icc 1 K).filter (fun p ↦ p.Prime ∧ p % m = a % m)).card +
      ((Finset.Icc (N / 2) N).filter (fun p ↦ p.Prime ∧ p % m = a % m)).card := by
    have hsub : (Finset.Icc 1 N).filter (fun p ↦ p.Prime ∧ p % m = a % m) ⊆
        (Finset.Icc 1 K).filter (fun p ↦ p.Prime ∧ p % m = a % m) ∪
        (Finset.Icc (N / 2) N).filter (fun p ↦ p.Prime ∧ p % m = a % m) := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      by_cases h : p ≤ K
      · left; exact ⟨⟨hp.1.1, h⟩, hp.2⟩
      · right; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hlow_N : (7 * δ / 8) * ((N : ℝ) / Real.log (N : ℝ)) <
      (((Finset.Icc 1 N).filter (fun p ↦ p.Prime ∧ p % m = a % m)).card : ℝ) := by
    have h := hX₂ (N : ℝ) hN_ge_X₂
    simp only [Nat.floor_natCast] at h
    exact (lt_div_iff₀ (div_pos (by linarith) hlogN)).mp h
  have hhi_K : (((Finset.Icc 1 K).filter (fun p ↦ p.Prime ∧ p % m = a % m)).card : ℝ) <
      (9 * δ / 8) * ((K : ℝ) / Real.log (K : ℝ)) := by
    have h := hX₁ (K : ℝ) hhalf_ge_X₁
    simp only [Nat.floor_natCast] at h
    exact (div_lt_iff₀ (div_pos (by linarith) hlogK)).mp h
  have hK_ratio : (K : ℝ) / Real.log (K : ℝ) ≤ (5 / 9) * ((N : ℝ) / Real.log (N : ℝ)) := by
    calc (K : ℝ) / Real.log (K : ℝ)
        ≤ ((N : ℝ) / 2) / ((9 / 10) * Real.log (N : ℝ)) := by
          exact div_le_div₀ (by linarith) hK_le (by positivity) hlogK_ge
      _ = (5 / 9) * ((N : ℝ) / Real.log (N : ℝ)) := by ring
  have hsplitR : (((Finset.Icc 1 N).filter (fun p ↦ p.Prime ∧ p % m = a % m)).card : ℝ) ≤
      (((Finset.Icc 1 K).filter (fun p ↦ p.Prime ∧ p % m = a % m)).card : ℝ) +
      (((Finset.Icc (N / 2) N).filter (fun p ↦ p.Prime ∧ p % m = a % m)).card : ℝ) := by
    exact_mod_cast hsplit
  have hdiff : (1 / (4 * (Nat.totient m : ℝ))) * ((N : ℝ) / Real.log (N : ℝ)) =
      (7 * δ / 8) * ((N : ℝ) / Real.log (N : ℝ)) -
      (9 * δ / 8) * ((5 / 9) * ((N : ℝ) / Real.log (N : ℝ))) := by
    dsimp only [δ]; ring
  nlinarith

/-- Construct a primitive complex Dirichlet character modulo odd squarefree `d ≥ 3` matching
`n ↦ jacobiSym n d`. -/
private lemma exists_primitive_jacobiChar {d : ℕ} (hd_odd : Odd d) (hd_sf : Squarefree d)
    (hd3 : 3 ≤ d) :
    let D : ℤ := if d % 4 = 1 then (d : ℤ) else -(d : ℤ)
    ∃ (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0),
      D.natAbs = d ∧
      (TauCeti.kroneckerChar ℂ D hD hD₀).IsPrimitive ∧
      ∀ n : ℤ, TauCeti.kroneckerChar ℂ D hD hD₀ n = (jacobiSym n d : ℂ) := by
  intro D
  have hd_mod : d % 4 = 1 ∨ d % 4 = 3 := by rcases hd_odd with ⟨k, rfl⟩; omega
  have hD1 : D ≡ 1 [ZMOD 4] := by
    dsimp only [D]
    rcases hd_mod with h | h <;> simp only [h, ↓reduceIte, Int.ModEq] <;> omega
  have hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4] := Or.inr hD1
  have hD₀ : D ≠ 0 := by dsimp only [D]; split_ifs <;> omega
  have hD_abs : D.natAbs = d := by dsimp only [D]; split_ifs <;> simp
  have hval : ∀ n : ℤ, TauCeti.kroneckerChar ℂ D hD hD₀ n = (jacobiSym n d : ℂ) := by
    intro n
    rw [TauCeti.kroneckerChar_intCast, TauCeti.kroneckerSym_eq_jacobiSym_natAbs hD1, hD_abs]
  refine ⟨hD, hD₀, hD_abs, ?_, hval⟩
  rw [DirichletCharacter.isPrimitive_def]
  set χ := TauCeti.kroneckerChar ℂ D hD hD₀
  have hc_dvd : χ.conductor ∣ D.natAbs := DirichletCharacter.conductor_dvd_level χ
  refine Nat.dvd_antisymm hc_dvd ?_
  -- Every prime `p ∣ d` divides `χ.conductor`
  have hp_dvd_c : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ χ.conductor := by
    intro p hp hpd
    by_contra hpc
    have hcop_pc : Nat.Coprime p χ.conductor := hp.coprime_iff_not_dvd.mpr hpc
    have hc_dvd_q : χ.conductor ∣ d / p := by
      have h1 : χ.conductor ∣ p * (d / p) := by rwa [Nat.mul_div_cancel' hpd, ← hD_abs]
      exact hcop_pc.symm.dvd_of_dvd_mul_left h1
    have hp_not_q : ¬ (p ∣ d / p) := by
      intro hdiv
      have hsq : p * p ∣ d := by
        obtain ⟨k, hk⟩ := hdiv
        exact ⟨k, by rw [← Nat.mul_div_cancel' hpd, hk]; ring⟩
      exact hp.not_isUnit (hd_sf p hsq)
    have hp_odd : p ≠ 2 := by
      rintro rfl
      have : 2 ∣ d := hpd
      rcases hd_odd with ⟨k, rfl⟩; omega
    have hcop_pM : Nat.Coprime p (2 * (d / p)) := by
      have hp2 : ¬ (p ∣ 2) := fun h ↦ hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      exact (hp.coprime_iff_not_dvd.mpr hp2).mul_right (hp.coprime_iff_not_dvd.mpr hp_not_q)
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare (F := ZMod p)
      (by rw [ZMod.ringChar_zmod_n]; exact hp_odd)
    let cr := Nat.chineseRemainder hcop_pM r.val 1
    let a : ℕ := cr.val
    have ha_p : a ≡ r.val [MOD p] := cr.property.1
    have ha_M : a ≡ 1 [MOD 2 * (d / p)] := cr.property.2
    have ha_odd : Odd a := by
      have h2 : a ≡ 1 [MOD 2] := ha_M.of_dvd (dvd_mul_right 2 _)
      rw [Nat.ModEq] at h2
      exact Nat.odd_iff.mpr (by omega)
    have ha_q : a ≡ 1 [MOD d / p] := ha_M.of_dvd (dvd_mul_left _ 2)
    have ha_c : a ≡ 1 [MOD χ.conductor] := ha_q.of_dvd hc_dvd_q
    have hr_ne0 : r ≠ 0 := fun h0 ↦ hr (h0 ▸ IsSquare.zero)
    have hpa : ¬ (p ∣ a) := by
      intro hdiv
      have : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hdiv
      have hmod : (a : ZMod p) = r := by
        rw [(ZMod.natCast_eq_natCast_iff a r.val p).mpr ha_p, ZMod.natCast_zmod_val]
      exact hr_ne0 (hmod.symm.trans this)
    have ha_cop_d : a.Coprime D.natAbs := by
      rw [hD_abs, ← Nat.mul_div_cancel' hpd]
      refine Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr hpa).symm ?_
      rw [Nat.coprime_comm]
      have : Nat.gcd (d / p) a = Nat.gcd (d / p) 1 := by
        rw [Nat.gcd_comm, Nat.ModEq.gcd_eq ha_q, Nat.gcd_comm]
      simpa [Nat.Coprime] using this
    have hkron_one : TauCeti.kroneckerSym D a = 1 :=
      (TauCeti.conductor_kroneckerChar_dvd_iff (R := ℂ) hD hD₀).mp dvd_rfl a ha_odd ha_cop_d ha_c
    have hkron_neg : TauCeti.kroneckerSym D a = -1 := by
      let _ : NeZero (d / p) := ⟨Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, Nat.le_of_dvd (by omega) hpd⟩⟩
      rw [TauCeti.kroneckerSym_eq_jacobiSym_natAbs hD1, hD_abs, ← Nat.mul_div_cancel' hpd,
        jacobiSym.mul_right]
      have hJ_q : jacobiSym (a : ℤ) (d / p) = 1 := by
        have hmodZ : ((a : ℤ) % ((d / p : ℕ) : ℤ)) = ((1 : ℤ) % ((d / p : ℕ) : ℤ)) := by
          exact_mod_cast ha_q
        rw [jacobiSym.mod_left' hmodZ, jacobiSym.one_left]
      have hJ_p : jacobiSym (a : ℤ) p = -1 := by
        rw [← jacobiSym.legendreSym.to_jacobiSym, (legendreSym.eq_neg_one_iff p).mpr]
        have hcast : ((a : ℤ) : ZMod p) = r := by
          rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff a r.val p).mpr ha_p,
            ZMod.natCast_zmod_val]
        rwa [hcast]
      rw [hJ_p, hJ_q, mul_one]
    omega
  -- Squarefree `D.natAbs` with `χ.conductor ∣ D.natAbs` and all primes dividing `χ.conductor`
  -- forces `D.natAbs ∣ χ.conductor`.
  obtain ⟨q, hq⟩ := hc_dvd
  rcases eq_or_ne q 1 with rfl | hq1
  · rw [mul_one] at hq; exact hq ▸ dvd_rfl
  · exfalso
    have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero, hD_abs] at hq; omega
    let p := q.minFac
    have hp : p.Prime := Nat.minFac_prime hq1
    have hpq : p ∣ q := Nat.minFac_dvd q
    have hpd : p ∣ d := by rw [← hD_abs, hq]; exact dvd_mul_of_dvd_right hpq _
    have hpc : p ∣ χ.conductor := hp_dvd_c p hp hpd
    have hpp : p * p ∣ d := by rw [← hD_abs, hq]; exact mul_dvd_mul hpc hpq
    exact hp.not_isUnit (hd_sf p hpp)

/-- **Pólya–Vinogradov inequality for the Jacobi symbol**: for odd squarefree `d ≥ 3` and any
integers `A, B`, `|∑ n ∈ Ioc A B, jacobiSym n d| ≤ √d · (1 + log d)`. -/
theorem abs_sum_Ioc_jacobiSym_le {d : ℕ} (hd_odd : Odd d) (hd_sf : Squarefree d) (hd3 : 3 ≤ d)
    (A B : ℤ) :
    |∑ n ∈ Finset.Ioc A B, (jacobiSym n d : ℝ)| ≤ Real.sqrt (d : ℝ) * (1 + Real.log (d : ℝ)) := by
  obtain ⟨hD, hD₀, hD_abs, hprim, hval⟩ := exists_primitive_jacobiChar hd_odd hd_sf hd3
  have hpv := DirichletCharacter.IsPrimitive.norm_sum_Ioc_le_polyaVinogradov
    (by omega : 2 ≤ (if d % 4 = 1 then (d : ℤ) else -(d : ℤ)).natAbs) hprim A B
  have hsum : ∑ n ∈ Finset.Ioc A B,
      TauCeti.kroneckerChar ℂ (if d % 4 = 1 then (d : ℤ) else -(d : ℤ)) hD hD₀ n =
      ((∑ n ∈ Finset.Ioc A B, (jacobiSym n d : ℝ) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact hval n
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, hD_abs] at hpv
  exact hpv

/-- **Pólya–Vinogradov for `jacobiSym` on coprime arithmetic progressions**: if `d ≥ 3` is odd
squarefree and `Nat.Coprime q d`, then
`|∑ k ∈ Ioc A B, jacobiSym (r + q * k) d| ≤ √d · (1 + log d)`. -/
theorem abs_sum_Ioc_jacobiSym_modEq_le {d q : ℕ} (hd_odd : Odd d) (hd_sf : Squarefree d)
    (hd3 : 3 ≤ d) (hcop : Nat.Coprime q d) (r A B : ℤ) :
    |∑ k ∈ Finset.Ioc A B, (jacobiSym (r + (q : ℤ) * k) d : ℝ)| ≤
      Real.sqrt (d : ℝ) * (1 + Real.log (d : ℝ)) := by
  let qinv : ℤ := Nat.gcdA q d
  have hbez : (q : ℤ) * qinv ≡ 1 [ZMOD (d : ℤ)] := by
    have h := Nat.gcd_eq_gcd_ab q d
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    rw [Int.modEq_iff_dvd]
    exact ⟨Nat.gcdB q d, by dsimp only [qinv]; linarith⟩
  have hJq : (jacobiSym (q : ℤ) d : ℝ) = 1 ∨ (jacobiSym (q : ℤ) d : ℝ) = -1 := by
    have hcopZ : Int.gcd (q : ℤ) d = 1 := by simpa [Int.gcd] using hcop.gcd_eq_one
    have hne0 : jacobiSym (q : ℤ) d ≠ 0 := by
      intro h0
      have := ((jacobiSym.eq_zero_iff).mp h0).2
      rw [hcopZ] at this
      exact this rfl
    rcases jacobiSym.trichotomy (q : ℤ) d with h | h | h
    · exact absurd h hne0
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  let s : ℤ := qinv * r
  have hterm : ∀ k : ℤ, (jacobiSym (r + (q : ℤ) * k) d : ℝ) =
      (jacobiSym (q : ℤ) d : ℝ) * (jacobiSym (s + k) d : ℝ) := by
    intro k
    have hcong : r + (q : ℤ) * k ≡ (q : ℤ) * (s + k) [ZMOD (d : ℤ)] := by
      have h1 : (q : ℤ) * s ≡ r [ZMOD (d : ℤ)] := by
        simpa [s, mul_assoc, one_mul] using hbez.mul_right r
      simpa [mul_add] using (h1.symm).add_right ((q : ℤ) * k)
    have hJ : jacobiSym (r + (q : ℤ) * k) d = jacobiSym (q : ℤ) d * jacobiSym (s + k) d := by
      rw [jacobiSym.mod_left' hcong.eq, jacobiSym.mul_left]
    exact_mod_cast hJ
  have hsum : ∑ k ∈ Finset.Ioc A B, (jacobiSym (r + (q : ℤ) * k) d : ℝ) =
      (jacobiSym (q : ℤ) d : ℝ) * ∑ m ∈ Finset.Ioc (A + s) (B + s), (jacobiSym m d : ℝ) := by
    calc ∑ k ∈ Finset.Ioc A B, (jacobiSym (r + (q : ℤ) * k) d : ℝ)
        = ∑ k ∈ Finset.Ioc A B, (jacobiSym (q : ℤ) d : ℝ) * (jacobiSym (s + k) d : ℝ) :=
            Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = (jacobiSym (q : ℤ) d : ℝ) * ∑ k ∈ Finset.Ioc A B, (jacobiSym (s + k) d : ℝ) :=
            (Finset.mul_sum _ _ _).symm
      _ = (jacobiSym (q : ℤ) d : ℝ) * ∑ m ∈ Finset.Ioc (A + s) (B + s), (jacobiSym m d : ℝ) := by
            congr 1
            refine Finset.sum_bij (fun k _ ↦ k + s) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_Ioc] at hk ⊢; omega
            · intro k₁ _ k₂ _ h; omega
            · intro m hm; refine ⟨m - s, ?_, by omega⟩
              simp only [Finset.mem_Ioc] at hm ⊢; omega
            · intro k _; rw [add_comm]
  rw [hsum, abs_mul]
  have habs_q : |(jacobiSym (q : ℤ) d : ℝ)| = 1 := by rcases hJq with h | h <;> simp [h]
  rw [habs_q, one_mul]
  exact abs_sum_Ioc_jacobiSym_le hd_odd hd_sf hd3 (A + s) (B + s)


end TauCeti.SoundararajanOrder
