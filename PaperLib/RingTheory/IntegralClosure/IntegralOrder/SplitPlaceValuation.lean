module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import PaperLib.Algebra.CentralSimple.ReducedCharpoly
public import TauCeti.RingTheory.IntegralOrder.Maximal

import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.NumberField.ClassNumber
import PaperLib.RingTheory.IntegralClosure.IntegralOrder.BaseChangeOrder
import PaperLib.RingTheory.IntegralOrder.RightOrder
import TauCeti.Algebra.CentralSimple.BaseChange
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Local Valuation Bounds, Matrix Density, and `p`-adic Logarithms

Supporting `v`-adic valuation, matrix density, finite-quotient congruence, and `p`-adic matrix
logarithm lemmas over `ℚ` for strong approximation in central simple algebras (proved under
standard Lean axioms):

## Main results
* `PaperLib.IntegralOrder.tmul_inv_mem_baseChange_of_reducedNorm_one`: local norm-`1` inverse in
  base-change orders.
* `PaperLib.IntegralOrder.exp_mul_exp`, `PaperLib.IntegralOrder.exp_pow`,
  `PaperLib.IntegralOrder.exp_inv`, `PaperLib.IntegralOrder.valued_natCast_le_one`,
  `PaperLib.IntegralOrder.exists_prime_asIdeal_eq_span_rat`,
  `PaperLib.IntegralOrder.valued_p_eq_exp_neg_one_rat`,
  `PaperLib.IntegralOrder.mem_maximalIdeal_pow_iff_valued_le_rat`,
  `PaperLib.IntegralOrder.exists_pow_maximalIdeal_le_span_nat_rat`,
  `PaperLib.IntegralOrder.nat_mem_maximalIdeal_pow_of_prime_pow_dvd`,
  `PaperLib.IntegralOrder.tendsto_iff_valued_lt_rat`,
  `PaperLib.IntegralOrder.exists_finset_exhaustion_rat`: `v`-adic valuation, maximal-ideal,
  convergence, and countable-exhaustion bridge over `ℚ`.
* `PaperLib.IntegralOrder.matVal_mul_le`, `PaperLib.IntegralOrder.matVal_exists_bound`,
  `PaperLib.IntegralOrder.matVal_adjugate_le`, `PaperLib.IntegralOrder.exists_unit_approx_gl`:
  matrix valuation bounds and density of `e₀(1 ⊗ Aˣ)` in `GL_n(ℚ_{v₀})`.
* `PaperLib.IntegralOrder.mul_mem_pow_smul_left`,
  `PaperLib.IntegralOrder.mul_mem_pow_smul_right`,
  `PaperLib.IntegralOrder.exists_pos_nat_smul_mem_order`,
  `PaperLib.IntegralOrder.exists_pow_sub_one_mem_nat_smul`: order congruences and finite-quotient
  pigeonhole.
* `PaperLib.IntegralOrder.exists_padic_log_limit`,
  `PaperLib.IntegralOrder.exists_gl_conj_one_zero_ne_zero`: `p₀`-adic matrix logarithm limit and
  non-scalar matrix conjugation.

## References
* I. Reiner, *Maximal Orders*, LMS Monogr. 28, Oxford Univ. Press, 2003, §34.
-/

public section

open Polynomial Matrix Module IsDedekindDomain NumberField IsDiscreteValuationRing
open TauCeti TauCeti.Algebra TauCeti.IntegralOrder
open scoped TensorProduct MatrixGroups ValuativeRel IsLocalRing Pointwise

namespace PaperLib.IntegralOrder

attribute [local instance low] DivisionRing.toRatAlgebra

/-! ### Part 1: Local norm-one inverse and `ℚ`-place valuation helpers -/

section GenericLocalNormOne

/-- If `x : Bˣ` has reduced norm `1` and `1 ⊗ₜ x` lies in
`Subalgebra.baseChange (v.adicCompletionIntegers K) Λ`, then so does `1 ⊗ₜ x⁻¹`. -/
theorem tmul_inv_mem_baseChange_of_reducedNorm_one
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {B : Type*} [Ring B] [Algebra R B] [Algebra K B] [IsScalarTower R K B]
    [Algebra.IsCentral K B] [IsSimpleRing B] [FiniteDimensional K B]
    {Λ : Subalgebra R B} (hΛ : TauCeti.IntegralOrder.IsOrder K Λ)
    (v : IsDedekindDomain.HeightOneSpectrum R)
    {x : Bˣ} (hx_norm : TauCeti.Algebra.reducedNorm K B (x : B) = 1)
    (hx_mem : (1 : v.adicCompletionIntegers K) ⊗ₜ[R] (x : B) ∈
      Subalgebra.baseChange (v.adicCompletionIntegers K) Λ) :
    (1 : v.adicCompletionIntegers K) ⊗ₜ[R] (↑x⁻¹ : B) ∈
      Subalgebra.baseChange (v.adicCompletionIntegers K) Λ := by
  have hy_mem : (1 : v.adicCompletion K) ⊗ₜ[K] (x : B) ∈ localBaseChangeOrder K v Λ :=
    (tmul_mem_localBaseChangeOrder_iff K v Λ (x : B)).mpr hx_mem
  have hnorm : TauCeti.Algebra.reducedNorm (v.adicCompletion K) ((v.adicCompletion K) ⊗[K] B)
      ((1 : v.adicCompletion K) ⊗ₜ[K] (x : B)) = 1 := by
    rw [TauCeti.Algebra.reducedNorm_includeRight, hx_norm, map_one]
  obtain ⟨u, hu⟩ := isUnit_of_mem_order_of_reducedNorm_one
    (isOrder_localBaseChangeOrder K v hΛ) hy_mem hnorm
  have hmul : ((1 : v.adicCompletion K) ⊗ₜ[K] (x : B)) *
      ((1 : v.adicCompletion K) ⊗ₜ[K] (↑x⁻¹ : B)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.mul_inv]; rfl
  have h1 : ((↑u⁻¹ : localBaseChangeOrder K v Λ) : (v.adicCompletion K) ⊗[K] B) *
      ((1 : v.adicCompletion K) ⊗ₜ[K] (x : B)) = 1 := by
    simpa [hu] using congrArg
      (fun z : localBaseChangeOrder K v Λ ↦ (z : (v.adicCompletion K) ⊗[K] B)) (Units.inv_mul u)
  have hinv_eq : ((1 : v.adicCompletion K) ⊗ₜ[K] (↑x⁻¹ : B)) =
      ((↑u⁻¹ : localBaseChangeOrder K v Λ) : (v.adicCompletion K) ⊗[K] B) := by
    calc ((1 : v.adicCompletion K) ⊗ₜ[K] (↑x⁻¹ : B))
        = (((↑u⁻¹ : localBaseChangeOrder K v Λ) : (v.adicCompletion K) ⊗[K] B) *
            ((1 : v.adicCompletion K) ⊗ₜ[K] (x : B))) *
            ((1 : v.adicCompletion K) ⊗ₜ[K] (↑x⁻¹ : B)) := by rw [h1, one_mul]
      _ = ((↑u⁻¹ : localBaseChangeOrder K v Λ) : (v.adicCompletion K) ⊗[K] B) := by
            rw [mul_assoc, hmul, mul_one]
  rw [← tmul_mem_localBaseChangeOrder_iff K v Λ (↑x⁻¹ : B), hinv_eq]
  exact (↑u⁻¹ : localBaseChangeOrder K v Λ).prop

end GenericLocalNormOne

section RatLocalValuation

/-- Product of `WithZero.exp` values adds the integer exponents. -/
theorem exp_mul_exp (a b : ℤ) :
    WithZero.exp a * WithZero.exp b = WithZero.exp (a + b) :=
  (WithZero.exp_add a b).symm

/-- Natural power of `WithZero.exp a` equals `WithZero.exp ((k : ℤ) * a)`. -/
theorem exp_pow (a : ℤ) (k : ℕ) :
    WithZero.exp a ^ k = WithZero.exp ((k : ℤ) * a) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, exp_mul_exp]; congr 1; push_cast; ring

/-- Inverse of `WithZero.exp a` equals `WithZero.exp (-a)`. -/
theorem exp_inv (a : ℤ) : (WithZero.exp a)⁻¹ = WithZero.exp (-a) := by
  simp [WithZero.exp]

private theorem exp_zpow (a k : ℤ) : WithZero.exp a ^ k = WithZero.exp (k * a) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, exp_pow]
  · rw [_root_.zpow_neg, zpow_natCast, exp_pow, exp_inv]; congr 1; ring

/-- Every natural number has `v`-adic valuation at most `1` at a finite place `v` of `ℚ`. -/
theorem valued_natCast_le_one (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℕ) :
    Valued.v (m : v.adicCompletion ℚ) ≤ 1 :=
  (m : v.adicCompletionIntegers ℚ).prop

/-- Every finite place `v` of `ℚ` has `v.asIdeal` generated by a rational prime `p : ℕ`. -/
theorem exists_prime_asIdeal_eq_span_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ p : ℕ, Nat.Prime p ∧ v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
  let e := Rat.ringOfIntegersEquiv
  let I : Ideal ℤ := v.asIdeal.map e.toRingHom
  have hI_prime : I.IsPrime := Ideal.map_isPrime_of_equiv e
  have hI_ne : I ≠ ⊥ := fun hbot ↦ v.ne_bot (eq_bot_iff.mpr fun x hx ↦ by
    have h1 : e x ∈ I := Ideal.mem_map_of_mem e.toRingHom hx
    rw [hbot, Ideal.mem_bot] at h1
    exact Ideal.mem_bot.mpr (e.injective (h1.trans (map_zero e).symm)))
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I
  have hg_ne : g ≠ 0 := fun h0 ↦ hI_ne (by rw [hg, h0, Ideal.span_singleton_eq_bot])
  have hg_prime : Prime g :=
    (Ideal.span_singleton_prime hg_ne).mp (by convert hI_prime using 1; exact hg.symm)
  refine ⟨g.natAbs, Int.prime_iff_natAbs_prime.mp hg_prime, ?_⟩
  have hI_eq : I = Ideal.span {(g.natAbs : ℤ)} := by
    rw [hg, Ideal.span_singleton_eq_span_singleton]; exact Int.associated_natAbs g
  ext x
  constructor
  · intro hx
    have h1 : e x ∈ I := Ideal.mem_map_of_mem e.toRingHom hx
    rw [hI_eq, Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    exact Ideal.mem_span_singleton.mpr
      ⟨e.symm c, e.injective (by simpa [map_mul, map_natCast] using hc)⟩
  · intro hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
    have h1 : e ((g.natAbs : 𝓞 ℚ) * c) ∈ I := by
      rw [hI_eq, Ideal.mem_span_singleton]; exact ⟨e c, by simp⟩
    rcases (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp h1 with ⟨y, hy, hyx⟩
    exact e.injective hyx ▸ hy

/-- If `v` is generated by a prime `p : ℕ`, `p` has `v`-adic valuation `WithZero.exp (-1)`. -/
theorem valued_p_eq_exp_neg_one_rat (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ}
    (hp : Nat.Prime p) (hv : v.asIdeal = Ideal.span {(p : 𝓞 ℚ)}) :
    Valued.v (p : v.adicCompletion ℚ) = WithZero.exp (-1) := by
  let E := v.adicCompletion ℚ
  have hle1 : Valued.v (p : E) ≤ WithZero.exp (-1) := by
    have h1 : (p : 𝓞 ℚ) ∈ v.asIdeal ^ 1 := by rw [pow_one, hv]; exact Ideal.subset_span rfl
    simpa [map_natCast] using (v.mem_asIdeal_pow_iff_valued_algebraMap_le (K := ℚ)).mp h1
  have hnot2 : ¬ Valued.v (p : E) ≤ WithZero.exp (-2) := fun hle2 ↦ by
    have hmem2 : (p : 𝓞 ℚ) ∈ v.asIdeal ^ 2 :=
      (v.mem_asIdeal_pow_iff_valued_algebraMap_le (K := ℚ)).mpr (by simpa [map_natCast] using hle2)
    rw [hv, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem2
    obtain ⟨d, hd⟩ := hmem2
    have h1 := congrArg Rat.ringOfIntegersEquiv hd
    simp only [map_natCast, map_mul, map_pow] at h1
    nlinarith [Nat.le_of_dvd hp.pos
      (Int.natCast_dvd_natCast.mp ⟨Rat.ringOfIntegersEquiv d, h1⟩), hp.two_le]
  obtain ⟨l, hl⟩ := WithZero.ne_zero_iff_exists.mp
    ((Valuation.ne_zero_iff (Valued.v (R := E))).mpr (Nat.cast_ne_zero.mpr hp.ne_zero))
  rw [← hl] at hle1 hnot2 ⊢
  have h1 : Multiplicative.toAdd l ≤ -1 := WithZero.coe_le_coe.mp hle1
  have h2 : ¬ Multiplicative.toAdd l ≤ -2 := fun h ↦ hnot2 (WithZero.coe_le_coe.mpr h)
  exact congrArg WithZero.coe
    (Multiplicative.toAdd.injective (by omega : Multiplicative.toAdd l = -1))

private theorem maximalIdeal_eq_span_prime_rat (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ}
    (hp : Nat.Prime p) (hv : v.asIdeal = Ideal.span {(p : 𝓞 ℚ)}) :
    IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) =
      Ideal.span {(p : v.adicCompletionIntegers ℚ)} := by
  have hvp := valued_p_eq_exp_neg_one_rat v hp hv
  rw [← IsDiscreteValuationRing.irreducible_iff_uniformizer]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨u, hu'⟩ := hu
    have h1 : (p : v.adicCompletion ℚ) * ((↑u⁻¹ : v.adicCompletionIntegers ℚ) : _) = 1 := by
      simpa [hu'] using congrArg Subtype.val (Units.mul_inv u)
    have h2 : Valued.v (1 : v.adicCompletion ℚ) ≤ WithZero.exp (-1) := by
      rw [← h1, map_mul, hvp]
      exact (mul_le_mul_of_nonneg_left (↑u⁻¹ : v.adicCompletionIntegers ℚ).prop zero_le).trans
        (by simp)
    rw [map_one] at h2
    exact not_lt_of_ge h2 (WithZero.coe_lt_coe.mpr (by decide : (-1 : ℤ) < 0))
  · have hval : Valued.v (a : v.adicCompletion ℚ) * Valued.v (b : v.adicCompletion ℚ) =
        WithZero.exp (-1) := by
      simpa [map_mul, hvp] using
        congrArg (fun z : v.adicCompletionIntegers ℚ ↦ Valued.v (z : v.adicCompletion ℚ)) hab.symm
    have ha_ne : Valued.v (a : v.adicCompletion ℚ) ≠ 0 :=
      fun h0 ↦ WithZero.zero_ne_coe (by rwa [h0, zero_mul] at hval)
    have hb_ne : Valued.v (b : v.adicCompletion ℚ) ≠ 0 :=
      fun h0 ↦ WithZero.zero_ne_coe (by rwa [h0, mul_zero] at hval)
    obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp ha_ne
    obtain ⟨eb, heb⟩ := WithZero.ne_zero_iff_exists.mp hb_ne
    have hea_le : Multiplicative.toAdd ea ≤ 0 := WithZero.coe_le_coe.mp (hea ▸ a.prop)
    have heb_le : Multiplicative.toAdd eb ≤ 0 := WithZero.coe_le_coe.mp (heb ▸ b.prop)
    have hsum : Multiplicative.toAdd ea + Multiplicative.toAdd eb = -1 := by
      rw [← hea, ← heb, ← WithZero.coe_mul] at hval
      exact congrArg Multiplicative.toAdd (WithZero.coe_inj.mp hval)
    have hunit_of_val_one : ∀ x : v.adicCompletionIntegers ℚ,
        Valued.v (x : v.adicCompletion ℚ) = 1 → IsUnit x := fun x hx ↦ by
      have hx_ne : (x : v.adicCompletion ℚ) ≠ 0 :=
        fun h0 ↦ zero_ne_one (by rwa [h0, map_zero] at hx)
      have hinv_mem : (x : v.adicCompletion ℚ)⁻¹ ∈ v.adicCompletionIntegers ℚ := by
        change Valued.v (x : v.adicCompletion ℚ)⁻¹ ≤ 1; rw [map_inv₀, hx, inv_one]
      exact isUnit_iff_exists.mpr ⟨⟨(x : v.adicCompletion ℚ)⁻¹, hinv_mem⟩,
        Subtype.ext (mul_inv_cancel₀ hx_ne), Subtype.ext (inv_mul_cancel₀ hx_ne)⟩
    rcases (by omega : Multiplicative.toAdd ea = 0 ∨ Multiplicative.toAdd eb = 0) with
      ha0 | hb0
    · exact Or.inl (hunit_of_val_one a (by
        rw [← hea]; exact congrArg WithZero.coe (Multiplicative.toAdd.injective ha0)))
    · exact Or.inr (hunit_of_val_one b (by
        rw [← heb]; exact congrArg WithZero.coe (Multiplicative.toAdd.injective hb0)))

/-- An element `y : v.adicCompletion ℚ` lies in `maximalIdeal (v.adicCompletionIntegers ℚ) ^ k`
iff `Valued.v y ≤ WithZero.exp (-(k : ℤ))`. -/
theorem mem_maximalIdeal_pow_iff_valued_le_rat (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ)
    (y : v.adicCompletion ℚ) :
    (∃ z ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k,
      (z : v.adicCompletion ℚ) = y) ↔
      Valued.v y ≤ WithZero.exp (-(k : ℤ)) := by
  obtain ⟨p, hp, hv⟩ := exists_prime_asIdeal_eq_span_rat v
  have hvp := valued_p_eq_exp_neg_one_rat v hp hv
  have hmax := maximalIdeal_eq_span_prime_rat v hp hv
  have hp_ne : (p : v.adicCompletion ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpk_val : Valued.v ((p : v.adicCompletion ℚ) ^ k) = WithZero.exp (-(k : ℤ)) := by
    rw [map_pow, hvp, exp_pow]; congr 1; ring
  rw [hmax, Ideal.span_singleton_pow]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hz
    have h1 : (z : v.adicCompletion ℚ) =
        (p : v.adicCompletion ℚ) ^ k * (a : v.adicCompletion ℚ) := by
      simpa using congrArg Subtype.val ha
    rw [h1, map_mul, hpk_val]
    exact (mul_le_mul_of_nonneg_left a.prop zero_le).trans (by simp)
  · intro hle
    have hq_mem : y / (p : v.adicCompletion ℚ) ^ k ∈ v.adicCompletionIntegers ℚ := by
      change Valued.v (y / (p : v.adicCompletion ℚ) ^ k) ≤ 1
      rw [map_div₀, hpk_val]
      exact div_le_one_of_le₀ hle zero_le
    let a : v.adicCompletionIntegers ℚ := ⟨y / (p : v.adicCompletion ℚ) ^ k, hq_mem⟩
    refine ⟨(p : v.adicCompletionIntegers ℚ) ^ k * a, Ideal.mem_span_singleton.mpr ⟨a, rfl⟩, ?_⟩
    change (p : v.adicCompletion ℚ) ^ k * (y / (p : v.adicCompletion ℚ) ^ k) = y
    exact mul_div_cancel₀ y (pow_ne_zero k hp_ne)

/-- For `N > 0`, some power of the maximal ideal of `v.adicCompletionIntegers ℚ` is contained
in `Ideal.span {(N : v.adicCompletionIntegers ℚ)}`. -/
theorem exists_pow_maximalIdeal_le_span_nat_rat (v : HeightOneSpectrum (𝓞 ℚ))
    {N : ℕ} (hN : 0 < N) :
    ∃ e : ℕ, IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ e ≤
      Ideal.span {(N : v.adicCompletionIntegers ℚ)} := by
  have hN_ne : (N : v.adicCompletion ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp
    ((Valuation.ne_zero_iff (Valued.v (R := v.adicCompletion ℚ))).mpr hN_ne)
  have ha_le : Multiplicative.toAdd a ≤ 0 :=
    WithZero.coe_le_coe.mp (ha ▸ (N : v.adicCompletionIntegers ℚ).prop)
  refine ⟨(-Multiplicative.toAdd a).toNat, fun x hx ↦ Ideal.mem_span_singleton.mpr ?_⟩
  have hx_val : Valued.v (x : v.adicCompletion ℚ) ≤
      WithZero.exp (-(((-Multiplicative.toAdd a).toNat : ℕ) : ℤ)) :=
    (mem_maximalIdeal_pow_iff_valued_le_rat v _ _).mp ⟨x, hx, rfl⟩
  have hval_le : Valued.v (x : v.adicCompletion ℚ) ≤ Valued.v (N : v.adicCompletion ℚ) := by
    rw [← ha]
    exact hx_val.trans (WithZero.coe_le_coe.mpr (by
      change -(((-Multiplicative.toAdd a).toNat : ℕ) : ℤ) ≤ Multiplicative.toAdd a; omega))
  have hq_mem : (x : v.adicCompletion ℚ) / (N : v.adicCompletion ℚ) ∈
      v.adicCompletionIntegers ℚ := by
    change Valued.v ((x : v.adicCompletion ℚ) / (N : v.adicCompletion ℚ)) ≤ 1
    rw [map_div₀]; exact div_le_one_of_le₀ hval_le zero_le
  refine ⟨⟨(x : v.adicCompletion ℚ) / (N : v.adicCompletion ℚ), hq_mem⟩, Subtype.ext ?_⟩
  change (x : v.adicCompletion ℚ) =
    (N : v.adicCompletion ℚ) * ((x : v.adicCompletion ℚ) / (N : v.adicCompletion ℚ))
  exact (mul_div_cancel₀ _ hN_ne).symm

/-- If `p ^ k ∣ Q` for the prime generator `p` of `v`, then `(Q : v.adicCompletionIntegers ℚ)`
lies in `maximalIdeal (v.adicCompletionIntegers ℚ) ^ k`. -/
theorem nat_mem_maximalIdeal_pow_of_prime_pow_dvd (v : HeightOneSpectrum (𝓞 ℚ))
    {p k Q : ℕ} (hp : Nat.Prime p) (hv : v.asIdeal = Ideal.span {(p : 𝓞 ℚ)})
    (hdvd : p ^ k ∣ Q) :
    (Q : v.adicCompletionIntegers ℚ) ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k := by
  rw [maximalIdeal_eq_span_prime_rat v hp hv, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨r, rfl⟩ := hdvd
  exact ⟨(r : v.adicCompletionIntegers ℚ), by push_cast; rfl⟩

/-- Open `v`-adic balls of radius `WithZero.exp k` belong to `nhds c` in `v.adicCompletion ℚ`. -/
private theorem valued_ball_mem_nhds_rat (v : HeightOneSpectrum (𝓞 ℚ))
    (c : v.adicCompletion ℚ) (k : ℤ) :
    {y : v.adicCompletion ℚ | Valued.v (y - c) < WithZero.exp k} ∈ nhds c := by
  obtain ⟨p, hp, hv⟩ := exists_prime_asIdeal_eq_span_rat v
  have hvp := valued_p_eq_exp_neg_one_rat v hp hv
  let x₀ : v.adicCompletion ℚ := (p : v.adicCompletion ℚ) ^ (-k)
  have hx₀_val : Valued.v x₀ = WithZero.exp k := by
    dsimp only [x₀]
    rw [map_zpow₀, hvp, exp_zpow]; congr 1; ring
  have hx₀_ne : Valued.v.restrict x₀ ≠ 0 := by
    intro h0
    have h1 : x₀ = 0 := (Valuation.zero_iff Valued.v.restrict).mp h0
    rw [h1, map_zero] at hx₀_val
    exact WithZero.coe_ne_zero hx₀_val.symm
  rw [Valued.mem_nhds]
  refine ⟨Units.mk0 (Valued.v.restrict x₀) hx₀_ne, fun y hy ↦ ?_⟩
  change Valued.v (y - c) < WithZero.exp k
  rw [← hx₀_val, ← Valuation.restrict_lt_iff (Valued.v (R := v.adicCompletion ℚ))]
  exact hy

/-- Convergence `f m → L` in `v.adicCompletion ℚ` in terms of `WithZero.exp k` valuation balls. -/
theorem tendsto_iff_valued_lt_rat (v : HeightOneSpectrum (𝓞 ℚ))
    (f : ℕ → v.adicCompletion ℚ) (L : v.adicCompletion ℚ) :
    Filter.Tendsto f Filter.atTop (nhds L) ↔
      ∀ k : ℤ, ∃ N : ℕ, ∀ m ≥ N, Valued.v (f m - L) < WithZero.exp k := by
  constructor
  · intro hf k
    exact Filter.eventually_atTop.mp (hf (valued_ball_mem_nhds_rat v L k))
  · intro h U hU
    rw [Valued.mem_nhds] at hU
    obtain ⟨γ, hγ⟩ := hU
    have he_ne : MonoidWithZeroHom.ValueGroup₀.embedding
        (γ : (Valued.v (R := v.adicCompletion ℚ)).ValueGroup₀) ≠ 0 := by
      intro h0
      exact γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective
        (h0.trans (map_zero _).symm))
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp he_ne
    obtain ⟨N, hN⟩ := h (Multiplicative.toAdd a)
    exact Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ hγ (by
      change Valued.v.restrict (f m - L) < (γ : _)
      rw [Valuation.restrict_lt_iff_lt_embedding, ← ha]
      exact hN m hm)⟩

/-- A sequence `f : ℕ → v.adicCompletion ℚ` satisfying
`Valued.v (f m₂ - f m₁) ≤ WithZero.exp (-(m₁ : ℤ))` for `m₁ ≤ m₂` is Cauchy. -/
theorem cauchySeq_of_valued_diff_rat (v : HeightOneSpectrum (𝓞 ℚ))
    (f : ℕ → v.adicCompletion ℚ)
    (hf : ∀ m₁ m₂, m₁ ≤ m₂ → Valued.v (f m₂ - f m₁) ≤ WithZero.exp (-(m₁ : ℤ))) :
    CauchySeq f := by
  rw [cauchySeq_iff]
  intro U hU
  rw [(Valued.hasBasis_uniformity (v.adicCompletion ℚ)
    (WithZero (Multiplicative ℤ))).mem_iff] at hU
  obtain ⟨γ, _, hγ⟩ := hU
  have he_ne : MonoidWithZeroHom.ValueGroup₀.embedding
      (γ : (Valued.v (R := v.adicCompletion ℚ)).ValueGroup₀) ≠ 0 := by
    intro h0
    exact γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective
      (h0.trans (map_zero _).symm))
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp he_ne
  let N : ℕ := (-Multiplicative.toAdd a).toNat + 1
  refine ⟨N, fun i hi j hj ↦ hγ ?_⟩
  change Valued.v.restrict (f j - f i) < (γ : _)
  rw [Valuation.restrict_lt_iff_lt_embedding, ← ha]
  have hle : Valued.v (f j - f i) ≤ WithZero.exp (-(N : ℤ)) := by
    rcases le_total i j with hij | hji
    · exact (hf i j hij).trans (WithZero.exp_le_exp.mpr (by omega))
    · rw [← neg_sub, Valuation.map_neg]
      exact (hf j i hji).trans (WithZero.exp_le_exp.mpr (by omega))
  exact lt_of_le_of_lt hle (WithZero.coe_lt_coe.mpr (by
    change -(N : ℤ) < Multiplicative.toAdd a; omega))

/-- Monotone exhaustion by finite sets of all finite places of `ℚ` distinct from `v₀`. -/
theorem exists_finset_exhaustion_rat (v₀ : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ S : ℕ → Finset (HeightOneSpectrum (𝓞 ℚ)),
      (∀ t, v₀ ∉ S t) ∧ Monotone S ∧ ∀ v, v ≠ v₀ → ∃ t, v ∈ S t := by
  classical
  have hcnt : Countable (HeightOneSpectrum (𝓞 ℚ)) := by
    choose p _ hv using exists_prime_asIdeal_eq_span_rat
    exact Function.Injective.countable (f := p) fun v₁ v₂ h12 ↦
      HeightOneSpectrum.ext (by rw [hv v₁, hv v₂, h12])
  have : Nonempty (HeightOneSpectrum (𝓞 ℚ)) := ⟨v₀⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (HeightOneSpectrum (𝓞 ℚ))
  refine ⟨fun t ↦ ((Finset.range t).image f).erase v₀, fun _ ↦ Finset.notMem_erase _ _,
    fun _ _ hab ↦ Finset.erase_subset_erase _ (Finset.image_subset_image (Finset.range_mono hab)),
    fun v hv ↦ ?_⟩
  obtain ⟨n, rfl⟩ := hf v
  exact ⟨n + 1, Finset.mem_erase.mpr
    ⟨hv, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩⟩⟩

end RatLocalValuation

/-! ### Part 2: Matrix valuation bounds, `GL_n` density, and finite-quotient congruence -/

section MatrixValuationAndDensity

private theorem valued_finset_sum_le {E : Type*} [Field E] [Valued E (WithZero (Multiplicative ℤ))]
    {ι : Type*} (s : Finset ι) (f : ι → E) {γ : WithZero (Multiplicative ℤ)}
    (hf : ∀ i ∈ s, Valued.v (f i) ≤ γ) : Valued.v (∑ i ∈ s, f i) ≤ γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Valuation.map_add _ _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Entrywise valuation bound for matrix multiplication over a `ℤ`-valued field. -/
theorem matVal_mul_le {E : Type*} [Field E] [Valued E (WithZero (Multiplicative ℤ))]
    {n : ℕ} {M N : Matrix (Fin n) (Fin n) E} {γ₁ γ₂ : WithZero (Multiplicative ℤ)}
    (hM : ∀ i j, Valued.v (M i j) ≤ γ₁) (hN : ∀ i j, Valued.v (N i j) ≤ γ₂) :
    ∀ i j, Valued.v ((M * N) i j) ≤ γ₁ * γ₂ := fun i j ↦ by
  rw [Matrix.mul_apply]
  exact valued_finset_sum_le _ _ fun l _ ↦ by rw [map_mul]; exact mul_le_mul' (hM i l) (hN l j)

private theorem matVal_pow_le {E : Type*} [Field E] [Valued E (WithZero (Multiplicative ℤ))]
    {n : ℕ} {M : Matrix (Fin n) (Fin n) E} {γ : WithZero (Multiplicative ℤ)}
    (hM : ∀ i j, Valued.v (M i j) ≤ γ) (k : ℕ) (hk : 1 ≤ k) :
    ∀ i j, Valued.v ((M ^ k) i j) ≤ γ ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simpa using hM
    · rw [pow_succ M (k + 1), pow_succ γ (k + 1)]
      exact matVal_mul_le (ih (by omega)) hM

/-- Every matrix over a `ℤ`-valued field has entries bounded by `WithZero.exp (m : ℤ)` for some
`m : ℕ`. -/
theorem matVal_exists_bound {E : Type*} [Field E] [Valued E (WithZero (Multiplicative ℤ))]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) E) :
    ∃ m : ℕ, ∀ i j, Valued.v (M i j) ≤ WithZero.exp (m : ℤ) := by
  let b : Fin n × Fin n → ℕ := fun p ↦
    if h : Valued.v (M p.1 p.2) = 0 then 0
    else (Multiplicative.toAdd (WithZero.unzero h)).toNat
  let m : ℕ := Finset.univ.sup b
  refine ⟨m, fun i j ↦ ?_⟩
  by_cases h0 : Valued.v (M i j) = 0
  · rw [h0]; exact zero_le
  · have hle : b (i, j) ≤ m := Finset.le_sup (Finset.mem_univ (i, j))
    rw [← WithZero.coe_unzero h0]
    refine WithZero.coe_le_coe.mpr ?_
    change Multiplicative.toAdd (WithZero.unzero h0) ≤ (m : ℤ)
    have h2 : (b (i, j) : ℤ) ≤ (m : ℤ) := Nat.cast_le.mpr hle
    simp only [b, h0, ↓reduceDIte] at h2
    omega

private theorem valued_det_le {E : Type*} [Field E] [Valued E (WithZero (Multiplicative ℤ))]
    {n : ℕ} {M : Matrix (Fin n) (Fin n) E} {m : ℕ}
    (hM : ∀ i j, Valued.v (M i j) ≤ WithZero.exp (m : ℤ)) :
    Valued.v M.det ≤ WithZero.exp ((m * n : ℕ) : ℤ) := by
  rw [Matrix.det_apply]
  refine valued_finset_sum_le _ _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, map_mul]
  have hsign : Valued.v ((Equiv.Perm.sign σ : ℤ) : E) ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hprod : Valued.v (∏ i : Fin n, M (σ i) i) ≤ WithZero.exp ((m * n : ℕ) : ℤ) := by
    rw [map_prod]
    calc ∏ i : Fin n, Valued.v (M (σ i) i)
        ≤ ∏ _i : Fin n, WithZero.exp (m : ℤ) :=
          Finset.prod_le_prod fun i _ ↦ hM (σ i) i
      _ = WithZero.exp (m : ℤ) ^ n := by simp
      _ = WithZero.exp ((m * n : ℕ) : ℤ) := by rw [exp_pow]; congr 1; push_cast; ring
  exact (mul_le_mul' hsign hprod).trans (by simp)

/-- Entrywise valuation bound for the adjugate matrix over a `ℤ`-valued field. -/
theorem matVal_adjugate_le {E : Type*} [Field E] [Valued E (WithZero (Multiplicative ℤ))]
    {n : ℕ} {M : Matrix (Fin n) (Fin n) E} {m : ℕ}
    (hM : ∀ i j, Valued.v (M i j) ≤ WithZero.exp (m : ℤ)) :
    ∀ i j, Valued.v (M.adjugate i j) ≤ WithZero.exp ((m * n : ℕ) : ℤ) := fun i j ↦ by
  rw [Matrix.adjugate_apply]
  refine valued_det_le fun r s ↦ ?_
  by_cases hr : r = j
  · subst hr; rw [Matrix.updateRow_self]
    by_cases hs : s = i
    · subst hs; rw [Pi.single_eq_same, map_one]
      exact WithZero.coe_le_coe.mpr (by change (0 : ℤ) ≤ (m : ℤ); omega)
    · rw [Pi.single_eq_of_ne hs, map_zero]; exact zero_le
  · rw [Matrix.updateRow_ne hr]; exact hM r s

private theorem valued_det_one_add_eq_one {E : Type*} [Field E]
    [Valued E (WithZero (Multiplicative ℤ))] {n : ℕ} {Δ : Matrix (Fin n) (Fin n) E}
    (hΔ : ∀ i j, Valued.v (Δ i j) ≤ WithZero.exp (-1)) :
    Valued.v ((1 + Δ).det - 1) ≤ WithZero.exp (-1) ∧ Valued.v (1 + Δ).det = 1 := by
  have h1 : Valued.v ((1 + Δ).det - 1) ≤ WithZero.exp (-1) := by
    rw [Matrix.det_apply]
    have hsplit : (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, (1 + Δ) (σ i) i) - 1 =
        ((∏ i : Fin n, (1 + Δ i i)) - 1) +
        ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
          Equiv.Perm.sign σ • ∏ i : Fin n, (1 + Δ) (σ i) i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
      simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
      have hdiag : (∏ i : Fin n, (1 + Δ) i i) = ∏ i : Fin n, (1 + Δ i i) :=
        Finset.prod_congr rfl fun i _ ↦ by simp
      rw [hdiag]; ring
    rw [hsplit]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · have hprod_sub : ∀ s : Finset (Fin n),
          Valued.v ((∏ i ∈ s, (1 + Δ i i)) - 1) ≤ WithZero.exp (-1) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha,
            show (1 + Δ a a) * (∏ i ∈ s, (1 + Δ i i)) - 1 =
              ((∏ i ∈ s, (1 + Δ i i)) - 1) + Δ a a * (∏ i ∈ s, (1 + Δ i i)) by ring]
          refine (Valuation.map_add _ _ _).trans (max_le ih ?_)
          rw [map_mul]
          have hple : Valued.v (∏ i ∈ s, (1 + Δ i i)) ≤ 1 := by
            rw [map_prod]
            exact Finset.prod_le_one fun i _ ↦
              (Valuation.map_add _ _ _).trans (max_le (by simp)
                ((hΔ i i).trans (WithZero.exp_le_exp.mpr (by omega))))
          exact (mul_le_mul' (hΔ a a) hple).trans (by simp)
      exact hprod_sub Finset.univ
    · refine valued_finset_sum_le _ _ fun σ hσ ↦ ?_
      have hσ_ne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
      have hex : ∃ i₀ : Fin n, σ i₀ ≠ i₀ := by
        by_contra hall; push Not at hall; exact hσ_ne (Equiv.ext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      rw [Units.smul_def, zsmul_eq_mul, map_mul]
      have hsign : Valued.v ((Equiv.Perm.sign σ : ℤ) : E) ≤ 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      have hprod : Valued.v (∏ i : Fin n, (1 + Δ) (σ i) i) ≤ WithZero.exp (-1) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), map_mul]
        have hf0 : Valued.v ((1 + Δ) (σ i₀) i₀) ≤ WithZero.exp (-1) := by
          simp [Matrix.one_apply_ne hi₀, hΔ]
        have hrest : Valued.v (∏ i ∈ Finset.univ.erase i₀, (1 + Δ) (σ i) i) ≤ 1 := by
          rw [map_prod]
          refine Finset.prod_le_one fun i _ ↦ ?_
          have h1le : Valued.v ((1 : Matrix (Fin n) (Fin n) E) (σ i) i) ≤ 1 := by
            by_cases h : σ i = i <;> simp [Matrix.one_apply, h]
          exact (Valuation.map_add _ _ _).trans (max_le h1le
            ((hΔ _ _).trans (WithZero.exp_le_exp.mpr (by omega))))
        exact (mul_le_mul' hf0 hrest).trans (by simp)
      exact (mul_le_mul' hsign hprod).trans (by simp)
  refine ⟨h1, ?_⟩
  have hlt : Valued.v ((1 + Δ).det - 1) < Valued.v (1 : E) := by
    rw [map_one]
    exact lt_of_le_of_lt h1 (WithZero.coe_lt_coe.mpr (by decide : (-1 : ℤ) < 0))
  simpa using Valuation.map_add_eq_of_lt_right (Valued.v (R := E)) hlt

/-- Density of `ℚ` in `v₀.adicCompletion ℚ` to arbitrary valuation precision `WithZero.exp (-k)`. -/
theorem exists_rat_approx (v₀ : HeightOneSpectrum (𝓞 ℚ)) (c : v₀.adicCompletion ℚ)
    (k : ℕ) :
    ∃ q : ℚ, Valued.v (algebraMap ℚ (v₀.adicCompletion ℚ) q - c) ≤ WithZero.exp (-(k : ℤ)) := by
  let E₀ := v₀.adicCompletion ℚ
  let ofRing : (v₀.valuation ℚ).Completion →+* E₀ :=
    { toFun := HeightOneSpectrum.adicCompletion.ofCompletion
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let U : Set E₀ := interior {y : E₀ | Valued.v (y - c) < WithZero.exp (-(k : ℤ))}
  have hU_open : IsOpen (ofRing ⁻¹' U) :=
    isOpen_interior.preimage (HeightOneSpectrum.adicCompletion.continuous_ofCompletion ℚ v₀)
  have hU_ne : (ofRing ⁻¹' U).Nonempty :=
    ⟨c.toCompletion, mem_interior_iff_mem_nhds.mpr (valued_ball_mem_nhds_rat v₀ c (-(k : ℤ)))⟩
  have hdense := UniformSpace.Completion.denseRange_coe (α := WithVal (v₀.valuation ℚ))
  obtain ⟨q₀, hq₀⟩ := hdense.exists_mem_open hU_open hU_ne
  let q : ℚ := WithVal.equiv (v₀.valuation ℚ) q₀
  refine ⟨q, ?_⟩
  have hcoe : algebraMap ℚ E₀ q = ofRing (UniformSpace.Completion.coe' q₀) := by
    let φ : ℚ →+* E₀ :=
      ofRing.comp ((UniformSpace.Completion.coeRingHom (α := WithVal (v₀.valuation ℚ))).comp
        (WithVal.equiv (v₀.valuation ℚ)).symm.toRingHom)
    have heq : algebraMap ℚ E₀ = φ := Subsingleton.elim _ _
    rw [heq]
    dsimp only [φ, q]
    rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
    rfl
  rw [hcoe]
  exact le_of_lt (interior_subset hq₀)

private theorem exists_alg_approx_matrix
    (A : Type*) [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A] {n : ℕ}
    (v₀ : HeightOneSpectrum (𝓞 ℚ))
    (e₀ : (v₀.adicCompletion ℚ) ⊗[ℚ] A ≃ₐ[v₀.adicCompletion ℚ]
      Matrix (Fin n) (Fin n) (v₀.adicCompletion ℚ))
    (M : Matrix (Fin n) (Fin n) (v₀.adicCompletion ℚ)) (k : ℕ) :
    ∃ a : A, ∀ i j,
      Valued.v ((e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] a) - M) i j) ≤ WithZero.exp (-(k : ℤ)) := by
  let E₀ := v₀.adicCompletion ℚ
  let b := Module.finBasis ℚ A
  let bE : Basis (Fin (Module.finrank ℚ A)) E₀ (Matrix (Fin n) (Fin n) E₀) :=
    (b.baseChange E₀).map e₀.toLinearEquiv
  have hbE : ∀ l, bE l = e₀ ((1 : E₀) ⊗ₜ[ℚ] b l) := fun l ↦ by
    simp [bE, Basis.baseChange_apply]
  choose ms hms using fun l ↦ matVal_exists_bound (bE l)
  let m : ℕ := Finset.univ.sup ms
  choose qs hqs using fun l ↦ exists_rat_approx v₀ (bE.repr M l) (k + m)
  refine ⟨∑ l, qs l • b l, fun i j ↦ ?_⟩
  have hdiff : e₀ ((1 : E₀) ⊗ₜ[ℚ] (∑ l, qs l • b l)) - M =
      ∑ l, (algebraMap ℚ E₀ (qs l) - bE.repr M l) • bE l := by
    conv_lhs => rw [← bE.sum_repr M]
    rw [TensorProduct.tmul_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [TensorProduct.tmul_smul, ← algebraMap_smul E₀ (qs l), map_smul, ← hbE l, ← sub_smul]
  rw [hdiff, Matrix.sum_apply]
  refine valued_finset_sum_le _ _ fun l _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  have hle_m : Valued.v (bE l i j) ≤ WithZero.exp (m : ℤ) :=
    (hms l i j).trans
      (WithZero.exp_le_exp.mpr (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ l))))
  exact (mul_le_mul' (hqs l) hle_m).trans (by
    rw [exp_mul_exp]; exact WithZero.exp_le_exp.mpr (by omega))

/-- Density of `e₀(1 ⊗ Aˣ)` in `GL_n(v₀.adicCompletion ℚ)` together with inverses to arbitrary
`v₀`-adic precision `WithZero.exp (-k)`. -/
theorem exists_unit_approx_gl
    (A : Type*) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] (hn : 1 ≤ TauCeti.Algebra.deg ℚ A)
    (v₀ : HeightOneSpectrum (𝓞 ℚ))
    (e₀ : (v₀.adicCompletion ℚ) ⊗[ℚ] A ≃ₐ[v₀.adicCompletion ℚ]
      Matrix (Fin (TauCeti.Algebra.deg ℚ A)) (Fin (TauCeti.Algebra.deg ℚ A))
        (v₀.adicCompletion ℚ))
    (U : GL (Fin (TauCeti.Algebra.deg ℚ A)) (v₀.adicCompletion ℚ)) (k : ℕ) :
    ∃ a : Aˣ,
      (∀ i j, Valued.v ((e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (a : A)) - U.val) i j) ≤
        WithZero.exp (-(k : ℤ))) ∧
      (∀ i j, Valued.v ((e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑a⁻¹ : A)) - U.inv) i j) ≤
        WithZero.exp (-(k : ℤ))) := by
  let E₀ := v₀.adicCompletion ℚ
  let n := TauCeti.Algebra.deg ℚ A
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, hm⟩ := matVal_exists_bound U.inv
  obtain ⟨a, ha⟩ := exists_alg_approx_matrix A v₀ e₀ U.val (k + 2 * m + 1)
  let Δ : Matrix (Fin n) (Fin n) E₀ := U.inv * (e₀ ((1 : E₀) ⊗ₜ[ℚ] a) - U.val)
  have hΔ_le : ∀ i j, Valued.v (Δ i j) ≤ WithZero.exp (-((k + m + 1 : ℕ) : ℤ)) := fun i j ↦
    (matVal_mul_le hm ha i j).trans (by
      rw [exp_mul_exp]; exact WithZero.exp_le_exp.mpr (by omega))
  have hΔ_le1 : ∀ i j, Valued.v (Δ i j) ≤ WithZero.exp (-1) := fun i j ↦
    (hΔ_le i j).trans (WithZero.exp_le_exp.mpr (by omega))
  have h1Δ_eq : U.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] a) = 1 + Δ := by
    dsimp only [Δ]; rw [mul_sub, U.inv_val]; abel
  have hdet1Δ : Valued.v (1 + Δ).det = 1 := (valued_det_one_add_eq_one hΔ_le1).2
  have hdet1Δ_ne : (1 + Δ).det ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, map_zero] at hdet1Δ)
  have hdet_a_ne : (e₀ ((1 : E₀) ⊗ₜ[ℚ] a)).det ≠ 0 := fun h0 ↦
    hdet1Δ_ne (by
      have h1 := congrArg Matrix.det h1Δ_eq; rw [Matrix.det_mul, h0, mul_zero] at h1; exact h1.symm)
  have hnorm_ne : TauCeti.Algebra.reducedNorm ℚ A a ≠ 0 := fun h0 ↦ hdet_a_ne (by
    have h1 : (e₀ ((1 : E₀) ⊗ₜ[ℚ] a)).det =
        TauCeti.Algebra.reducedNorm E₀ (Matrix (Fin n) (Fin n) E₀) (e₀ ((1 : E₀) ⊗ₜ[ℚ] a)) :=
      (TauCeti.Algebra.reducedNorm_matrix E₀ _).symm
    rw [h1, TauCeti.Algebra.reducedNorm_algEquiv, TauCeti.Algebra.reducedNorm_includeRight, h0,
      map_zero])
  obtain ⟨u, hu⟩ := (TauCeti.Algebra.isUnit_iff_reducedNorm_ne_zero ℚ a).mpr hnorm_ne
  refine ⟨u, fun i j ↦ by
    rw [hu]; exact (ha i j).trans (WithZero.exp_le_exp.mpr (by omega)), fun i j ↦ ?_⟩
  let Binv : Matrix (Fin n) (Fin n) E₀ := (1 + Δ).det⁻¹ • (1 + Δ).adjugate
  have hBinv_mul : Binv * (1 + Δ) = 1 := by
    dsimp only [Binv]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet1Δ_ne, one_smul]
  have he_inv : e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑u⁻¹ : A)) = Binv * U.inv := by
    have hmul1 : e₀ ((1 : E₀) ⊗ₜ[ℚ] (u : A)) * e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑u⁻¹ : A)) = 1 := by
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.mul_inv]; exact map_one e₀
    have hmul2 : (Binv * U.inv) * e₀ ((1 : E₀) ⊗ₜ[ℚ] (u : A)) = 1 := by
      rw [mul_assoc, hu, h1Δ_eq, hBinv_mul]
    calc e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑u⁻¹ : A))
        = ((Binv * U.inv) * e₀ ((1 : E₀) ⊗ₜ[ℚ] (u : A))) *
            e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑u⁻¹ : A)) := by rw [hmul2, one_mul]
      _ = Binv * U.inv := by rw [mul_assoc, hmul1, mul_one]
  have hBinv_le : ∀ r s, Valued.v (Binv r s) ≤ 1 := fun r s ↦ by
    dsimp only [Binv]
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hdet1Δ, inv_one, one_mul]
    have h1Δ_le0 : ∀ a' b', Valued.v ((1 + Δ) a' b') ≤ WithZero.exp ((0 : ℕ) : ℤ) := fun a' b' ↦ by
      have h1le : Valued.v ((1 : Matrix (Fin n) (Fin n) E₀) a' b') ≤ 1 := by
        by_cases h : a' = b' <;> simp [Matrix.one_apply, h]
      exact (Valuation.map_add _ _ _).trans (max_le h1le
        ((hΔ_le1 a' b').trans (WithZero.exp_le_exp.mpr (by omega))))
    simpa using matVal_adjugate_le h1Δ_le0 r s
  have hdiff_inv : e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑u⁻¹ : A)) - U.inv = -(Binv * Δ * U.inv) := by
    rw [he_inv]
    have h1 : Binv - 1 = -(Binv * Δ) := by
      have := hBinv_mul; rw [mul_add, mul_one] at this
      exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, this, sub_self])
    rw [← sub_one_mul, h1, neg_mul]
  rw [hdiff_inv, Matrix.neg_apply, Valuation.map_neg]
  have hBD : ∀ r s, Valued.v ((Binv * Δ) r s) ≤ WithZero.exp (-((k + m + 1 : ℕ) : ℤ)) :=
    fun r s ↦ (matVal_mul_le hBinv_le hΔ_le r s).trans (by simp)
  exact (matVal_mul_le hBD hm i j).trans (by
    rw [exp_mul_exp]; exact WithZero.exp_le_exp.mpr (by omega))

end MatrixValuationAndDensity

section OrderCongruenceAndPigeonhole

/-- `I • Subalgebra.toSubmodule Λ` is closed under left multiplication by elements of `Λ`. -/
theorem mul_mem_pow_smul_left {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (Λ : Subalgebra R A) (I : Ideal R) {x u : A} (hx : x ∈ Λ)
    (hu : u ∈ I • Subalgebra.toSubmodule Λ) : x * u ∈ I • Subalgebra.toSubmodule Λ :=
  Submodule.smul_induction_on hu
    (fun _ hr _ hy ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem_smul hr (Λ.mul_mem hx hy))
    (fun _ _ hu₁ hu₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ hu₁ hu₂)

/-- `I • Subalgebra.toSubmodule Λ` is closed under right multiplication by elements of `Λ`. -/
theorem mul_mem_pow_smul_right {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (Λ : Subalgebra R A) (I : Ideal R) {u x : A}
    (hu : u ∈ I • Subalgebra.toSubmodule Λ) (hx : x ∈ Λ) :
    u * x ∈ I • Subalgebra.toSubmodule Λ :=
  Submodule.smul_induction_on hu
    (fun _ hr _ hy ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem_smul hr (Λ.mul_mem hy hx))
    (fun _ _ hu₁ hu₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ hu₁ hu₂)

/-- Every `x : A` is carried into an `𝓞 ℚ`-order `Λ` by some positive natural multiplier `N`. -/
theorem exists_pos_nat_smul_mem_order {A : Type*} [Ring A] [Algebra ℚ A]
    {Λ : Subalgebra (𝓞 ℚ) A} (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ) (x : A) :
    ∃ N : ℕ, 0 < N ∧ (N : ℚ) • x ∈ Λ := by
  have hx : x ∈ Submodule.span ℚ (Λ : Set A) := hΛ.span_eq_top.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, one_pos, by simpa using hy⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨N₁, hN₁, hx₁⟩ := ih₁; obtain ⟨N₂, hN₂, hx₂⟩ := ih₂
    refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, ?_⟩
    rw [smul_add, Nat.cast_mul]
    exact Λ.add_mem (by rw [mul_comm, mul_smul]; exact Λ.smul_mem hx₁ (N₂ : 𝓞 ℚ))
      (by rw [mul_smul]; exact Λ.smul_mem hx₂ (N₁ : 𝓞 ℚ))
  | smul q _ _ ih =>
    obtain ⟨N, hN, hy⟩ := ih
    refine ⟨q.den * N, Nat.mul_pos q.pos hN, ?_⟩
    rw [Nat.cast_mul, mul_smul, smul_comm (N : ℚ) q, smul_smul,
      mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]
    exact Λ.smul_mem hy (q.num : 𝓞 ℚ)

/-- In a ring `S` finitely generated over `ℤ`, any `a : S` invertible modulo `Q • ⊤` (`Q > 0`)
satisfies `a ^ M - 1 ∈ Q • ⊤` for some `M > 0`. -/
theorem exists_pow_sub_one_mem_nat_smul {S : Type*} [Ring S] [Module.Finite ℤ S]
    {Q : ℕ} (hQ : 0 < Q) {a b : S} (hab : ∃ y : S, a * b - 1 = (Q : ℤ) • y) :
    ∃ M : ℕ, 0 < M ∧ ∃ z : S, a ^ M - 1 = (Q : ℤ) • z := by
  let I : Submodule ℤ S := (Q : ℤ) • (⊤ : Submodule ℤ S)
  have hmemI : ∀ x : S, x ∈ I ↔ ∃ y : S, x = (Q : ℤ) • y := fun x ↦ by
    rw [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, Submodule.mem_top, hy.symm⟩⟩
  have hfin : Finite (S ⧸ I) := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := S)
    have : NeZero Q := ⟨hQ.ne'⟩
    let φ : (s → ZMod Q) → (S ⧸ I) := fun f ↦
      Submodule.Quotient.mk (∑ x : s, ((f x).val : ℤ) • (x : S))
    refine Finite.of_surjective φ fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I q
    obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp (hs.symm ▸ Submodule.mem_top : x ∈ _)
    refine ⟨fun u ↦ (c u.1 : ZMod Q), (Submodule.Quotient.eq I).mpr ?_⟩
    have hdiff : (∑ u : s, (((c u.1 : ZMod Q).val : ℤ) • (u : S))) - x =
        ∑ u : s, ((((c u.1 : ZMod Q).val : ℤ) - c u.1) • (u : S)) := by
      rw [← hc, ← Finset.sum_coe_sort s (fun a ↦ c a • a), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ (sub_smul _ _ _).symm
    rw [hdiff]
    refine Submodule.sum_mem I fun u _ ↦ ?_
    have hdvd : (Q : ℤ) ∣ (((c u.1 : ZMod Q).val : ℤ) - c u.1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mp (by push_cast; simp)
    obtain ⟨d, hd⟩ := hdvd
    exact (hmemI _).mpr ⟨d • (u : S), by rw [hd, mul_smul]⟩
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ ↦ (Submodule.Quotient.mk (a ^ k) : S ⧸ I))
  have hpair : ∃ u v : ℕ, u < v ∧ a ^ v - a ^ u ∈ I := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, (Submodule.Quotient.eq I).mp heq.symm⟩
    · exact ⟨j, i, h, (Submodule.Quotient.eq I).mp heq⟩
  obtain ⟨u, v, huv, hvu⟩ := hpair
  have hab_pow : ∀ k : ℕ, a ^ k * b ^ k - 1 ∈ I := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show a ^ (k + 1) * b ^ (k + 1) - 1 =
          a ^ k * (a * b - 1) * b ^ k + (a ^ k * b ^ k - 1) by
        rw [pow_succ, pow_succ']; noncomm_ring]
      obtain ⟨y, hy⟩ := hab
      exact Submodule.add_mem I ((hmemI _).mpr ⟨a ^ k * y * b ^ k, by
        rw [hy, mul_smul_comm, smul_mul_assoc]⟩) ih
  refine ⟨v - u, Nat.sub_pos_of_lt huv, (hmemI _).mp ?_⟩
  rw [show a ^ (v - u) - 1 =
      (a ^ v - a ^ u) * b ^ u - a ^ (v - u) * (a ^ u * b ^ u - 1) + (a ^ u * b ^ u - 1) by
    have hsplit : a ^ v = a ^ (v - u) * a ^ u := by rw [← pow_add, Nat.sub_add_cancel huv.le]
    rw [hsplit]; noncomm_ring]
  obtain ⟨y₁, hy₁⟩ := (hmemI _).mp hvu
  obtain ⟨y₂, hy₂⟩ := (hmemI _).mp (hab_pow u)
  exact Submodule.add_mem I (Submodule.sub_mem I
    ((hmemI _).mpr ⟨y₁ * b ^ u, by rw [hy₁, smul_mul_assoc]⟩)
    ((hmemI _).mpr ⟨a ^ (v - u) * y₂, by rw [hy₂, mul_smul_comm]⟩)) (hab_pow u)

end OrderCongruenceAndPigeonhole

/-! ### Part 3: `p`-adic logarithm, non-scalar conjugation, and strong approximation -/

section PadicLogAndConj

private theorem pow_one_add_sub_one_sub_smul {E : Type*} [Field E] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) E) (k : ℕ) :
    (1 + M) ^ k - 1 - (k : E) • M =
      ∑ t ∈ Finset.Icc 2 k, ((k.choose t : ℕ) : E) • M ^ t := by
  have h2 : (1 + M) ^ k = ∑ t ∈ Finset.range (k + 1), ((k.choose t : ℕ) : E) • M ^ t := by
    have hcomm : Commute M (1 : Matrix (Fin n) (Fin n) E) := Commute.one_right _
    rw [add_comm, hcomm.add_pow]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [one_pow, mul_one, ← nsmul_eq_mul', Nat.cast_smul_eq_nsmul]
  rcases k with _ | k'
  · simp
  · rcases k' with _ | k''
    · simp
    · have hsplit : Finset.range (k'' + 3) = insert 0 (insert 1 (Finset.Icc 2 (k'' + 2))) := by
        ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h01 : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 (k'' + 2)) := by simp
      have h12 : (1 : ℕ) ∉ Finset.Icc 2 (k'' + 2) := by simp
      rw [h2, hsplit, Finset.sum_insert h01, Finset.sum_insert h12]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_smul,
        Nat.choose_one_right, pow_one]
      abel

private theorem tendsto_finset_sum_rat {v₀ : HeightOneSpectrum (𝓞 ℚ)} {ι : Type*}
    (s : Finset ι) (f : ι → ℕ → v₀.adicCompletion ℚ) (L : ι → v₀.adicCompletion ℚ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun m ↦ ∑ i ∈ s, f i m) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Existence of the `p₀`-adic matrix logarithm limit `L₀ ≠ 0` with `L₀.trace = 0` for
`Y ∈ SL_n(v₀.adicCompletion ℚ)` satisfying `Y ≠ 1` and `Y - 1 ≡ 0 (mod p₀^2)`. -/
theorem exists_padic_log_limit
    (v₀ : HeightOneSpectrum (𝓞 ℚ)) {p₀ : ℕ} (hp₀ : Nat.Prime p₀)
    (hv₀ : v₀.asIdeal = Ideal.span {(p₀ : 𝓞 ℚ)})
    {n : ℕ} (hn : 2 ≤ n) (Y : Matrix (Fin n) (Fin n) (v₀.adicCompletion ℚ))
    (hdet : Y.det = 1) (hYne : Y ≠ 1)
    (hY2 : ∀ i j, Valued.v ((Y - 1) i j) ≤ WithZero.exp (-2)) :
    ∃ L₀ : Matrix (Fin n) (Fin n) (v₀.adicCompletion ℚ),
      L₀ ≠ 0 ∧ L₀.trace = 0 ∧
      ∀ N₂ : ℕ, 0 < N₂ → ∀ i j,
        Filter.Tendsto (fun m ↦ ((Y ^ (N₂ * p₀ ^ m) - 1) i j) / (p₀ : v₀.adicCompletion ℚ) ^ m)
          Filter.atTop (nhds ((N₂ : v₀.adicCompletion ℚ) * L₀ i j)) := by
  classical
  let E₀ := v₀.adicCompletion ℚ
  have hvp : Valued.v (p₀ : E₀) = WithZero.exp (-1) := valued_p_eq_exp_neg_one_rat v₀ hp₀ hv₀
  have hp₀_ne : (p₀ : E₀) ≠ 0 := Nat.cast_ne_zero.mpr hp₀.ne_zero
  have hex_ne : ∃ p : Fin n × Fin n, (Y - 1) p.1 p.2 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hYne (sub_eq_zero.mp (Matrix.ext fun i j ↦ hall (i, j)))
  let valSet : Finset (WithZero (Multiplicative ℤ)) :=
    Finset.univ.image fun p : Fin n × Fin n ↦ Valued.v ((Y - 1) p.1 p.2)
  have hvalSet_ne : valSet.Nonempty := ⟨_, Finset.mem_image.mpr ⟨(⟨0, by omega⟩, ⟨0, by omega⟩),
    Finset.mem_univ _, rfl⟩⟩
  let Mv := valSet.max' hvalSet_ne
  obtain ⟨⟨i₀, j₀⟩, _, hMv_eq⟩ := Finset.mem_image.mp (Finset.max'_mem valSet hvalSet_ne)
  have hMv_ne : Mv ≠ 0 := by
    obtain ⟨p, hp_ne⟩ := hex_ne
    have hle : Valued.v ((Y - 1) p.1 p.2) ≤ Mv :=
      Finset.le_max' valSet _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
    intro h0; rw [h0] at hle
    exact hp_ne ((Valuation.zero_iff _).mp (le_antisymm hle zero_le))
  obtain ⟨a₀, ha₀⟩ := WithZero.ne_zero_iff_exists.mp hMv_ne
  have ha₀_le : Multiplicative.toAdd a₀ ≤ -2 := by
    have hle : Mv ≤ WithZero.exp (-2) := by dsimp only [Mv]; rw [← hMv_eq]; exact hY2 i₀ j₀
    rw [← ha₀] at hle; exact WithZero.coe_le_coe.mp hle
  let r₀ : ℕ := (-Multiplicative.toAdd a₀).toNat
  have hr₀_ge : 2 ≤ r₀ := by omega
  have ha₀_eq : WithZero.exp (-(r₀ : ℤ)) = Mv := by
    rw [← ha₀]; exact congrArg WithZero.coe (Multiplicative.toAdd.injective (by
      change -(r₀ : ℤ) = Multiplicative.toAdd a₀; omega))
  have hY_le : ∀ i j, Valued.v ((Y - 1) i j) ≤ WithZero.exp (-(r₀ : ℤ)) := fun i j ↦ by
    rw [ha₀_eq]
    exact Finset.le_max' valSet _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hY_exact : Valued.v ((Y - 1) i₀ j₀) = WithZero.exp (-(r₀ : ℤ)) := hMv_eq.trans ha₀_eq.symm
  let X : ℕ → Matrix (Fin n) (Fin n) E₀ := fun m ↦ Y ^ (p₀ ^ m) - 1
  let s : ℕ → Matrix (Fin n) (Fin n) E₀ := fun m ↦ ((p₀ : E₀) ^ m)⁻¹ • X m
  have hpow_sum_le : ∀ (M : Matrix (Fin n) (Fin n) E₀) (k e : ℕ),
      (∀ i j, Valued.v (M i j) ≤ WithZero.exp (-(e : ℤ))) →
      ∀ i j, Valued.v (((1 + M) ^ k - 1 - (k : E₀) • M) i j) ≤
        WithZero.exp (-((2 * e : ℕ) : ℤ)) := fun M k e hM i j ↦ by
    rw [pow_one_add_sub_one_sub_smul, Matrix.sum_apply]
    refine valued_finset_sum_le _ _ fun t ht ↦ ?_
    rw [Finset.mem_Icc] at ht
    rw [Matrix.smul_apply, smul_eq_mul, map_mul]
    have hpow : Valued.v ((M ^ t) i j) ≤ WithZero.exp (-((2 * e : ℕ) : ℤ)) :=
      (matVal_pow_le hM t (by omega) i j).trans (by
        rw [exp_pow]; exact WithZero.exp_le_exp.mpr (by
          have hte : (2 * e : ℤ) ≤ (t : ℤ) * (e : ℤ) := by
            exact_mod_cast Nat.mul_le_mul_right e ht.1
          push_cast; linarith))
    exact (mul_le_mul' (valued_natCast_le_one v₀ _) hpow).trans (by simp)
  have hX_le : ∀ m i j, Valued.v (X m i j) ≤ WithZero.exp (-((m + r₀ : ℕ) : ℤ)) := by
    intro m
    induction m with
    | zero => simpa [X] using hY_le
    | succ m ih =>
      intro i j
      have hrew : X (m + 1) = (p₀ : E₀) • X m + ((1 + X m) ^ p₀ - 1 - (p₀ : E₀) • X m) := by
        have h1 : (1 + X m) ^ p₀ = Y ^ (p₀ ^ (m + 1)) := by
          simp only [X, add_sub_cancel, ← pow_mul, pow_succ]
        rw [h1]; dsimp only [X]; abel
      rw [hrew, Matrix.add_apply]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [Matrix.smul_apply, smul_eq_mul, map_mul, hvp]
        exact (mul_le_mul' le_rfl (ih i j)).trans (by
          rw [exp_mul_exp]; exact WithZero.exp_le_exp.mpr (by omega))
      · exact (hpow_sum_le (X m) p₀ (m + r₀) ih i j).trans
          (WithZero.exp_le_exp.mpr (by omega))
  have hs_step : ∀ m i j, Valued.v (s (m + 1) i j - s m i j) ≤
      WithZero.exp (-((m + 2 * r₀ - 1 : ℕ) : ℤ)) := fun m i j ↦ by
    have hdiff : s (m + 1) i j - s m i j =
        ((p₀ : E₀) ^ (m + 1))⁻¹ * ((1 + X m) ^ p₀ - 1 - (p₀ : E₀) • X m) i j := by
      have h1 : (1 + X m) ^ p₀ = Y ^ (p₀ ^ (m + 1)) := by
        simp only [X, add_sub_cancel, ← pow_mul, pow_succ]
      rw [h1]
      simp only [s, X, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, pow_succ]
      field_simp [hp₀_ne]
    rw [hdiff, map_mul, map_inv₀, map_pow, hvp, exp_pow, exp_inv]
    exact (mul_le_mul' le_rfl (hpow_sum_le (X m) p₀ (m + r₀) (hX_le m) i j)).trans (by
      rw [exp_mul_exp]; exact WithZero.exp_le_exp.mpr (by omega))
  have hs_diff : ∀ m₁ m₂, m₁ ≤ m₂ → ∀ i j,
      Valued.v (s m₂ i j - s m₁ i j) ≤ WithZero.exp (-((m₁ + 2 * r₀ - 1 : ℕ) : ℤ)) := by
    intro m₁ m₂ hle i j
    induction m₂, hle using Nat.le_induction with
    | base => simp
    | succ k hlk ih =>
      rw [show s (k + 1) i j - s m₁ i j = (s (k + 1) i j - s k i j) + (s k i j - s m₁ i j) by ring]
      exact (Valuation.map_add _ _ _).trans (max_le
        ((hs_step k i j).trans (WithZero.exp_le_exp.mpr (by omega))) ih)
  have hs_cauchy : ∀ i j, CauchySeq (fun m ↦ s m i j) := fun i j ↦
    cauchySeq_of_valued_diff_rat v₀ _ fun m₁ m₂ hle ↦
      (hs_diff m₁ m₂ hle i j).trans (WithZero.exp_le_exp.mpr (by omega))
  choose L_ent hL_ent using fun p : Fin n × Fin n ↦
    cauchySeq_tendsto_of_complete (hs_cauchy p.1 p.2)
  let L₀ : Matrix (Fin n) (Fin n) E₀ := Matrix.of fun i j ↦ L_ent (i, j)
  have hL_ne : L₀ ≠ 0 := fun h0 ↦ by
    have hzero : L_ent (i₀, j₀) = 0 := by
      simpa [L₀] using congrArg (fun M : Matrix (Fin n) (Fin n) E₀ ↦ M i₀ j₀) h0
    obtain ⟨m, hm⟩ :=
      (tendsto_iff_valued_lt_rat v₀ _ _).mp (hzero ▸ hL_ent (i₀, j₀)) (-(r₀ : ℤ))
    have hm' := hm m le_rfl; rw [sub_zero] at hm'
    have hs0_val : Valued.v (s 0 i₀ j₀) = WithZero.exp (-(r₀ : ℤ)) := by
      have hs0 : s 0 i₀ j₀ = (Y - 1) i₀ j₀ := by simp [s, X]
      rw [hs0, hY_exact]
    have hdiff0 : Valued.v (s m i₀ j₀ - s 0 i₀ j₀) < Valued.v (s 0 i₀ j₀) := by
      rw [hs0_val]
      exact lt_of_le_of_lt (hs_diff 0 m (Nat.zero_le m) i₀ j₀)
        (WithZero.exp_lt_exp.mpr (by omega))
    have hsm_val : Valued.v (s m i₀ j₀) = WithZero.exp (-(r₀ : ℤ)) := by
      have h1 := Valuation.map_add_eq_of_lt_right (Valued.v (R := E₀)) hdiff0
      rw [sub_add_cancel, hs0_val] at h1; exact h1
    exact lt_irrefl _ (hsm_val ▸ hm')
  have hL_trace : L₀.trace = 0 := by
    have htr_tend : Filter.Tendsto (fun m ↦ (s m).trace) Filter.atTop (nhds L₀.trace) :=
      tendsto_finset_sum_rat Finset.univ (fun i m ↦ s m i i) (fun i ↦ L₀ i i)
        fun i _ ↦ hL_ent (i, i)
    have htr_zero : Filter.Tendsto (fun m ↦ (s m).trace) Filter.atTop (nhds 0) := by
      rw [tendsto_iff_valued_lt_rat]
      intro k
      refine ⟨(-k).toNat + 1, fun m hm ↦ ?_⟩
      rw [sub_zero]
      have hXtr : Valued.v (X m).trace ≤ WithZero.exp (-((2 * (m + r₀) : ℕ) : ℤ)) := by
        have hdet1 : (1 + X m).det = 1 := by
          rw [show 1 + X m = Y ^ (p₀ ^ m) by simp [X], Matrix.det_pow, hdet, one_pow]
        have hXm := hX_le m
        have hXm_le0 : ∀ i j, Valued.v (X m i j) ≤ 1 := fun i j ↦
          (hXm i j).trans (WithZero.exp_le_exp.mpr (by omega))
        have h1Xm_le0 : ∀ i j, Valued.v ((1 + X m) i j) ≤ 1 := fun i j ↦ by
          have h1le : Valued.v ((1 : Matrix (Fin n) (Fin n) E₀) i j) ≤ 1 := by
            by_cases h : i = j <;> simp [Matrix.one_apply, h]
          exact (Valuation.map_add _ _ _).trans (max_le h1le (hXm_le0 i j))
        have hdet_exp : (X m).trace =
            -((∏ i : Fin n, (1 + X m i i)) - 1 - ∑ i : Fin n, X m i i) -
            ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
              Equiv.Perm.sign σ • ∏ i : Fin n, (1 + X m) (σ i) i := by
          have h0 : (1 + X m).det - 1 = 0 := by rw [hdet1, sub_self]
          rw [Matrix.det_apply,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))] at h0
          simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq] at h0
          have hdiag : (∏ i : Fin n, (1 + X m) i i) = ∏ i : Fin n, (1 + X m i i) :=
            Finset.prod_congr rfl fun i _ ↦ by simp
          rw [hdiag] at h0
          have h0' : (∏ i : Fin n, (1 + X m i i)) +
              ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
                Equiv.Perm.sign σ • ∏ i : Fin n, (1 + X m) (σ i) i = 1 := sub_eq_zero.mp h0
          change (∑ i : Fin n, X m i i) = _
          rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero]
          have h1 : (∑ i : Fin n, X m i i) +
              ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
                Equiv.Perm.sign σ • ∏ i : Fin n, (1 + X m) (σ i) i +
              ((∏ i : Fin n, (1 + X m i i)) - 1 - ∑ i : Fin n, X m i i) = 0 := by
            calc _ = ((∏ i : Fin n, (1 + X m i i)) +
                    ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
                      Equiv.Perm.sign σ • ∏ i : Fin n, (1 + X m) (σ i) i) - 1 := by abel
              _ = 1 - 1 := by rw [h0']
              _ = 0 := sub_self 1
          exact h1
        rw [hdet_exp]
        refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
        · rw [Valuation.map_neg]
          have hprod_tr : ∀ t : Finset (Fin n),
              Valued.v ((∏ i ∈ t, (1 + X m i i)) - 1 - ∑ i ∈ t, X m i i) ≤
                WithZero.exp (-((2 * (m + r₀) : ℕ) : ℤ)) := fun t ↦ by
            induction t using Finset.induction_on with
            | empty => simp
            | insert a t ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha,
                show (1 + X m a a) * (∏ i ∈ t, (1 + X m i i)) - 1 -
                    (X m a a + ∑ i ∈ t, X m i i) =
                  ((∏ i ∈ t, (1 + X m i i)) - 1 - ∑ i ∈ t, X m i i) +
                  X m a a * ((∏ i ∈ t, (1 + X m i i)) - 1) by ring]
              refine (Valuation.map_add _ _ _).trans (max_le ih ?_)
              rw [map_mul]
              have hps : Valued.v ((∏ i ∈ t, (1 + X m i i)) - 1) ≤
                  WithZero.exp (-((m + r₀ : ℕ) : ℤ)) := by
                clear ih ha
                induction t using Finset.induction_on with
                | empty => simp
                | insert b t' hb ih' =>
                  rw [Finset.prod_insert hb,
                    show (1 + X m b b) * (∏ i ∈ t', (1 + X m i i)) - 1 =
                      ((∏ i ∈ t', (1 + X m i i)) - 1) +
                      X m b b * (∏ i ∈ t', (1 + X m i i)) by ring]
                  refine (Valuation.map_add _ _ _).trans (max_le ih' ?_)
                  rw [map_mul]
                  have hple : Valued.v (∏ i ∈ t', (1 + X m i i)) ≤ 1 := by
                    rw [map_prod]
                    exact Finset.prod_le_one fun i _ ↦
                      (Valuation.map_add _ _ _).trans (max_le (by simp) (hXm_le0 i i))
                  exact (mul_le_mul' (hXm b b) hple).trans (by simp)
              exact (mul_le_mul' (hXm a a) hps).trans (by
                rw [exp_mul_exp]; exact WithZero.exp_le_exp.mpr (by omega))
          exact hprod_tr Finset.univ
        · refine valued_finset_sum_le _ _ fun σ hσ ↦ ?_
          have hσ_ne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
          have hex : ∃ i₁ : Fin n, σ i₁ ≠ i₁ := by
            by_contra hall; push Not at hall; exact hσ_ne (Equiv.ext hall)
          obtain ⟨i₁, hi₁⟩ := hex
          let i₂ := σ i₁
          have hσi₂ : σ i₂ ≠ i₂ := fun h ↦ hi₁ (σ.injective h)
          rw [Units.smul_def, zsmul_eq_mul, map_mul]
          have hsign : Valued.v ((Equiv.Perm.sign σ : ℤ) : E₀) ≤ 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          have hprod : Valued.v (∏ i : Fin n, (1 + X m) (σ i) i) ≤
              WithZero.exp (-((2 * (m + r₀) : ℕ) : ℤ)) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁),
              ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hi₁, Finset.mem_univ i₂⟩),
              map_mul, map_mul]
            have hf1 : Valued.v ((1 + X m) (σ i₁) i₁) ≤ WithZero.exp (-((m + r₀ : ℕ) : ℤ)) := by
              rw [Matrix.add_apply, Matrix.one_apply_ne hi₁, zero_add]; exact hXm _ _
            have hf2 : Valued.v ((1 + X m) (σ i₂) i₂) ≤ WithZero.exp (-((m + r₀ : ℕ) : ℤ)) := by
              rw [Matrix.add_apply, Matrix.one_apply_ne hσi₂, zero_add]; exact hXm _ _
            have hrest : Valued.v (∏ i ∈ (Finset.univ.erase i₁).erase i₂, (1 + X m) (σ i) i) ≤ 1 :=
              by rw [map_prod]; exact Finset.prod_le_one fun i _ ↦ h1Xm_le0 _ _
            exact (mul_le_mul' hf1 (mul_le_mul' hf2 hrest)).trans (by
              rw [mul_one, exp_mul_exp]; exact WithZero.exp_le_exp.mpr (by omega))
          exact (mul_le_mul' hsign hprod).trans (by simp)
      have hstr : Valued.v (s m).trace ≤ WithZero.exp (-((m + 2 * r₀ : ℕ) : ℤ)) := by
        rw [show (s m).trace = ((p₀ : E₀) ^ m)⁻¹ * (X m).trace by simp [s, Matrix.trace_smul],
          map_mul, map_inv₀, map_pow, hvp, exp_pow, exp_inv]
        exact (mul_le_mul' le_rfl hXtr).trans (by
          rw [exp_mul_exp]; exact WithZero.exp_le_exp.mpr (by omega))
      exact lt_of_le_of_lt hstr (WithZero.coe_lt_coe.mpr (by
        change -((m + 2 * r₀ : ℕ) : ℤ) < k; omega))
    exact tendsto_nhds_unique htr_tend htr_zero
  refine ⟨L₀, hL_ne, hL_trace, fun N₂ _ i j ↦ ?_⟩
  have hmain : Filter.Tendsto (fun m ↦ (N₂ : E₀) * s m i j) Filter.atTop
      (nhds ((N₂ : E₀) * L₀ i j)) := Filter.Tendsto.const_mul (N₂ : E₀) (hL_ent (i, j))
  have herr : Filter.Tendsto
      (fun m ↦ ((Y ^ (N₂ * p₀ ^ m) - 1) i j) / (p₀ : E₀) ^ m - (N₂ : E₀) * s m i j)
      Filter.atTop (nhds 0) := by
    rw [tendsto_iff_valued_lt_rat]
    intro k
    refine ⟨(-k).toNat + 1, fun m hm ↦ ?_⟩
    rw [sub_zero]
    have hdiff_eq : ((Y ^ (N₂ * p₀ ^ m) - 1) i j) / (p₀ : E₀) ^ m - (N₂ : E₀) * s m i j =
        ((p₀ : E₀) ^ m)⁻¹ * ((1 + X m) ^ N₂ - 1 - (N₂ : E₀) • X m) i j := by
      rw [show (1 + X m) ^ N₂ = Y ^ (N₂ * p₀ ^ m) by
        simp only [X, add_sub_cancel, ← pow_mul, mul_comm]]
      simp only [s, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, div_eq_inv_mul]; ring
    rw [hdiff_eq]
    have hle : Valued.v (((p₀ : E₀) ^ m)⁻¹ * ((1 + X m) ^ N₂ - 1 - (N₂ : E₀) • X m) i j) ≤
        WithZero.exp (-((m + 2 * r₀ : ℕ) : ℤ)) := by
      rw [map_mul, map_inv₀, map_pow, hvp, exp_pow, exp_inv]
      exact (mul_le_mul' le_rfl (hpow_sum_le (X m) N₂ (m + r₀) (hX_le m) i j)).trans (by
        rw [exp_mul_exp]; exact WithZero.exp_le_exp.mpr (by omega))
    exact lt_of_le_of_lt hle (WithZero.exp_lt_exp.mpr (by omega))
  simpa using herr.add hmain

private def permGL {F : Type*} [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n)) : GL (Fin n) F where
  val := Matrix.of fun r s ↦ if r = σ s then (1 : F) else 0
  inv := Matrix.of fun r s ↦ if σ r = s then (1 : F) else 0
  val_inv := by
    ext r s; simp only [Matrix.mul_apply, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm r)]
    · by_cases h : r = s <;> simp [h]
    · intro k _ hk; simp [show r ≠ σ k from fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  inv_val := by
    ext r s; simp only [Matrix.mul_apply, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ r)]
    · by_cases h : r = s
      · subst h; simp
      · simp [h, show σ r ≠ σ s from fun h' ↦ h (σ.injective h')]
    · exact fun k _ hk ↦ by simp [Ne.symm hk]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

private theorem permGL_conj_apply {F : Type*} [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    ((permGL σ : GL (Fin n) F).val * M * (permGL σ : GL (Fin n) F).inv) i j =
      M (σ.symm i) (σ.symm j) := by
  simp only [Matrix.mul_apply, permGL, of_apply]
  rw [Finset.sum_eq_single (σ.symm j)]
  · rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro k _ hk; simp [show i ≠ σ k from fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro k _ hk; simp [show σ k ≠ j from fun h ↦ hk (by rw [← h, Equiv.symm_apply_apply])]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private theorem exists_perm_pair {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm (Fin n), σ a = c ∧ σ b = d := by
  let τ₁ := Equiv.swap a c
  have hτ₁b : τ₁ b ≠ c :=
    fun h ↦ hab (τ₁.injective (h.trans (Equiv.swap_apply_left a c).symm)).symm
  let τ₂ := Equiv.swap (τ₁ b) d
  refine ⟨τ₁.trans τ₂, ?_, ?_⟩
  · simp only [Equiv.trans_apply, τ₁, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hτ₁b.symm hcd
  · simp only [Equiv.trans_apply, τ₂, Equiv.swap_apply_left]

/-- Any nonzero trace-zero `n × n` matrix (`n ≥ 2`) over a characteristic-zero field is
`GL_n`-conjugate to a matrix with nonzero `(1, 0)`-entry. -/
theorem exists_gl_conj_one_zero_ne_zero {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (hn : 2 ≤ n) {L₀ : Matrix (Fin n) (Fin n) F} (hLne : L₀ ≠ 0) (hLtr : L₀.trace = 0) :
    ∃ P : GL (Fin n) F, (P.val * L₀ * P.inv) ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
  have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
  by_cases hoff : ∃ a b : Fin n, a ≠ b ∧ L₀ a b ≠ 0
  · obtain ⟨a, b, hab, hne⟩ := hoff
    obtain ⟨σ, hσa, hσb⟩ := exists_perm_pair hab h10
    refine ⟨permGL σ, ?_⟩
    rw [permGL_conj_apply, ← hσa, ← hσb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hne
  · push Not at hoff
    have hdiag_ne : ∃ a b : Fin n, a ≠ b ∧ L₀ a a ≠ L₀ b b := by
      by_contra hsame; push Not at hsame
      let c := L₀ ⟨0, by omega⟩ ⟨0, by omega⟩
      have hdiag : ∀ i : Fin n, L₀ i i = c := fun i ↦ by
        by_cases h : i = ⟨0, by omega⟩
        · subst h; rfl
        · exact hsame i ⟨0, by omega⟩ h
      have hc0 : c = 0 := (mul_eq_zero.mp (by
        simpa [Matrix.trace, Matrix.diag, hdiag] using hLtr)).resolve_left
          (Nat.cast_ne_zero.mpr (by omega))
      exact hLne (Matrix.ext fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simp [hdiag i, hc0]
        · simp [hoff i j hij])
    obtain ⟨a, b, hab, hne⟩ := hdiag_ne
    obtain ⟨σ, hσa, hσb⟩ := exists_perm_pair hab h10.symm
    let D : Matrix (Fin n) (Fin n) F :=
      (permGL σ : GL (Fin n) F).val * L₀ * (permGL σ : GL (Fin n) F).inv
    have hD_off : ∀ i j, i ≠ j → D i j = 0 := fun i j hij ↦ by
      rw [show D i j = L₀ (σ.symm i) (σ.symm j) from permGL_conj_apply σ L₀ i j]
      exact hoff _ _ (fun h ↦ hij (σ.symm.injective h))
    have hD01 : D ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ D ⟨1, by omega⟩ ⟨1, by omega⟩ := by
      rw [show D ⟨0, by omega⟩ ⟨0, by omega⟩ = L₀ (σ.symm ⟨0, by omega⟩) (σ.symm ⟨0, by omega⟩)
          from permGL_conj_apply σ L₀ _ _,
        show D ⟨1, by omega⟩ ⟨1, by omega⟩ = L₀ (σ.symm ⟨1, by omega⟩) (σ.symm ⟨1, by omega⟩)
          from permGL_conj_apply σ L₀ _ _,
        ← hσa, ← hσb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hne
    let T : GL (Fin n) F :=
      { val := Matrix.transvection ⟨1, by omega⟩ ⟨0, by omega⟩ (1 : F)
        inv := Matrix.transvection ⟨1, by omega⟩ ⟨0, by omega⟩ (-1 : F)
        val_inv := by rw [Matrix.transvection_mul_transvection_same _ _ h10, add_neg_cancel,
          Matrix.transvection_zero]
        inv_val := by rw [Matrix.transvection_mul_transvection_same _ _ h10, neg_add_cancel,
          Matrix.transvection_zero] }
    refine ⟨T * permGL σ, ?_⟩
    have hconj : ((T * permGL σ).val * L₀ * (T * permGL σ).inv : Matrix (Fin n) (Fin n) F) =
        T.val * D * T.inv := by
      have hinv : (T * permGL σ).inv = (permGL σ).inv * T.inv := by
        change (((T * permGL σ)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
          ((permGL σ)⁻¹ : GL (Fin n) F).val * (T⁻¹ : GL (Fin n) F).val
        rw [_root_.mul_inv_rev, Units.val_mul]
      rw [Units.val_mul, hinv]
      simp only [D, mul_assoc]
    rw [hconj]
    have hTD : ∀ k : Fin n, (T.val * D) ⟨1, by omega⟩ k = D ⟨1, by omega⟩ k + D ⟨0, by omega⟩ k :=
      fun k ↦ by
        rw [show T.val = 1 + Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ (1 : F) from rfl,
          Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
        congr 1
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hcalc : (T.val * D * T.inv) ⟨1, by omega⟩ ⟨0, by omega⟩ =
        D ⟨0, by omega⟩ ⟨0, by omega⟩ - D ⟨1, by omega⟩ ⟨1, by omega⟩ := by
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin n, (T.val * D) ⟨1, by omega⟩ k * T.inv k ⟨0, by omega⟩ =
          if k = ⟨0, by omega⟩ then D ⟨0, by omega⟩ ⟨0, by omega⟩
          else if k = ⟨1, by omega⟩ then -D ⟨1, by omega⟩ ⟨1, by omega⟩ else 0 := fun k ↦ by
        rw [hTD k]
        by_cases hk0 : k = ⟨0, by omega⟩
        · subst hk0
          simp [T, Matrix.transvection, h10, hD_off ⟨1, by omega⟩ ⟨0, by omega⟩ h10]
        · by_cases hk1 : k = ⟨1, by omega⟩
          · subst hk1
            simp [T, Matrix.transvection, h10, hD_off ⟨0, by omega⟩ ⟨1, by omega⟩ h10.symm]
          · simp [T, Matrix.transvection, hk0, hk1, Ne.symm hk1]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ (⟨1, by omega⟩ : Fin n)⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase ⟨1, by omega⟩,
          (if x = ⟨0, by omega⟩ then D ⟨0, by omega⟩ ⟨0, by omega⟩
           else if x = ⟨1, by omega⟩ then -D ⟨1, by omega⟩ ⟨1, by omega⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx1 : x ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hx).1
          have hx0 : x ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [hx0, hx1]
      rw [hrest]; simp [h10]; ring
    rw [hcalc]
    exact sub_ne_zero.mpr hD01

end PadicLogAndConj

section SplitPlaceCompactAndConj

/-- If `v` has ideal `Ideal.span {(p : 𝓞 ℚ)}` and `¬ p ∣ m`, then `m` has `v`-adic valuation `1`
and is a unit in `v.adicCompletionIntegers ℚ`. -/
theorem valued_val_one_of_not_dvd_rat (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ}
    (hv : v.asIdeal = Ideal.span {(p : 𝓞 ℚ)}) {m : ℕ} (hm : ¬ p ∣ m) :
    Valued.v (m : v.adicCompletion ℚ) = 1 ∧ IsUnit (m : v.adicCompletionIntegers ℚ) := by
  let E := v.adicCompletion ℚ
  have hm0 : m ≠ 0 := fun h0 ↦ hm (h0 ▸ dvd_zero p)
  have hle1 : Valued.v (m : E) ≤ 1 := valued_natCast_le_one v m
  have hnot_lt : ¬ Valued.v (m : E) ≤ WithZero.exp (-1) := fun hlt ↦ by
    have hmem : (m : 𝓞 ℚ) ∈ v.asIdeal ^ 1 :=
      (v.mem_asIdeal_pow_iff_valued_algebraMap_le (K := ℚ)).mpr (by simpa [map_natCast] using hlt)
    rw [pow_one, hv, Ideal.mem_span_singleton] at hmem
    obtain ⟨d, hd⟩ := hmem
    have h1 := congrArg Rat.ringOfIntegersEquiv hd
    simp only [map_natCast, map_mul] at h1
    exact hm (Int.natCast_dvd_natCast.mp ⟨Rat.ringOfIntegersEquiv d, h1⟩)
  obtain ⟨l, hl⟩ := WithZero.ne_zero_iff_exists.mp
    ((Valuation.ne_zero_iff (Valued.v (R := E))).mpr (Nat.cast_ne_zero.mpr hm0))
  have hval : Valued.v (m : E) = 1 := by
    rw [← hl] at hle1 hnot_lt ⊢
    have h1 : Multiplicative.toAdd l ≤ 0 := WithZero.coe_le_coe.mp hle1
    have h2 : ¬ Multiplicative.toAdd l ≤ -1 := fun h ↦ hnot_lt (WithZero.coe_le_coe.mpr h)
    exact congrArg WithZero.coe
      (Multiplicative.toAdd.injective (by omega : Multiplicative.toAdd l = 0))
  refine ⟨hval, ?_⟩
  have hinv_mem : (m : E)⁻¹ ∈ v.adicCompletionIntegers ℚ := by
    change Valued.v (m : E)⁻¹ ≤ 1; rw [map_inv₀, hval, inv_one]
  exact isUnit_iff_exists.mpr ⟨⟨(m : E)⁻¹, hinv_mem⟩,
    Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm0)),
    Subtype.ext (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm0))⟩

/-- Conjugating `1 + maximalIdeal Rv ^ (k + 2 * e) • Λv` by `w : Aˣ` with `N • w, N • w⁻¹ ∈ Λ`
and `maximalIdeal Rv ^ e ≤ Ideal.span {N}` lands in `1 + maximalIdeal Rv ^ k • Λv`. -/
theorem conj_mem_pow_smul_of_nat_smul {A : Type*} [Ring A] [Algebra ℚ A]
    (Λ : Subalgebra (𝓞 ℚ) A) (v : HeightOneSpectrum (𝓞 ℚ)) {N : ℕ}
    (w : Aˣ) (hw : (N : ℚ) • (w : A) ∈ Λ) (hwinv : (N : ℚ) • (↑w⁻¹ : A) ∈ Λ)
    {e k : ℕ} (he : IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ e ≤
      Ideal.span {(N : v.adicCompletionIntegers ℚ)})
    {y : A} (hy : (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] y - 1 ∈
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ (k + 2 * e)) •
        Subalgebra.toSubmodule (Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ)) :
    (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] ((w : A) * y * (↑w⁻¹ : A)) - 1 ∈
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k) •
        Subalgebra.toSubmodule (Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ) := by
  let Rv := v.adicCompletionIntegers ℚ
  let Λv := Subalgebra.baseChange Rv Λ
  have hpow_sq : IsLocalRing.maximalIdeal Rv ^ (2 * e) ≤ Ideal.span {((N : Rv) ^ 2)} := by
    rw [two_mul, pow_add, Ideal.mul_le]
    intro a ha b hb
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (he ha)
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (he hb)
    exact Ideal.mem_span_singleton.mpr ⟨c * d, by rw [hc, hd]; ring⟩
  have hpow_tot : IsLocalRing.maximalIdeal Rv ^ (k + 2 * e) ≤
      IsLocalRing.maximalIdeal Rv ^ k * Ideal.span {((N : Rv) ^ 2)} := by
    rw [pow_add, Ideal.mul_le]
    exact fun a ha b hb ↦ Ideal.mul_mem_mul ha (hpow_sq hb)
  have hy' := Submodule.smul_mono_left hpow_tot hy
  have hN1 : (N : Rv) • ((1 : Rv) ⊗ₜ[𝓞 ℚ] (w : A)) ∈ Λv := by
    have hmem : (1 : Rv) ⊗ₜ[𝓞 ℚ] ((N : ℚ) • (w : A)) ∈
        Subalgebra.toSubmodule Λv := by
      rw [show Subalgebra.toSubmodule Λv = Submodule.baseChange Rv (Subalgebra.toSubmodule Λ) from
        Subalgebra.toSubmodule_baseChange Rv Λ]
      exact Submodule.tmul_mem_baseChange_of_mem (p := Λ.toSubmodule) 1 hw
    rwa [show (N : ℚ) • (w : A) = (N : 𝓞 ℚ) • (w : A) by
        rw [← IsScalarTower.algebraMap_smul ℚ (N : 𝓞 ℚ)]; simp,
      TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul Rv (N : 𝓞 ℚ),
      show algebraMap (𝓞 ℚ) Rv (N : 𝓞 ℚ) = (N : Rv) by simp] at hmem
  have hN2 : (N : Rv) • ((1 : Rv) ⊗ₜ[𝓞 ℚ] (↑w⁻¹ : A)) ∈ Λv := by
    have hmem : (1 : Rv) ⊗ₜ[𝓞 ℚ] ((N : ℚ) • (↑w⁻¹ : A)) ∈
        Subalgebra.toSubmodule Λv := by
      rw [show Subalgebra.toSubmodule Λv = Submodule.baseChange Rv (Subalgebra.toSubmodule Λ) from
        Subalgebra.toSubmodule_baseChange Rv Λ]
      exact Submodule.tmul_mem_baseChange_of_mem (p := Λ.toSubmodule) 1 hwinv
    rwa [show (N : ℚ) • (↑w⁻¹ : A) = (N : 𝓞 ℚ) • (↑w⁻¹ : A) by
        rw [← IsScalarTower.algebraMap_smul ℚ (N : 𝓞 ℚ)]; simp,
      TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul Rv (N : 𝓞 ℚ),
      show algebraMap (𝓞 ℚ) Rv (N : 𝓞 ℚ) = (N : Rv) by simp] at hmem
  have hrew : (1 : Rv) ⊗ₜ[𝓞 ℚ] ((w : A) * y * (↑w⁻¹ : A)) - 1 =
      ((1 : Rv) ⊗ₜ[𝓞 ℚ] (w : A)) * ((1 : Rv) ⊗ₜ[𝓞 ℚ] y - 1) *
        ((1 : Rv) ⊗ₜ[𝓞 ℚ] (↑w⁻¹ : A)) := by
    rw [show (1 : Rv) ⊗ₜ[𝓞 ℚ] ((w : A) * y * (↑w⁻¹ : A)) =
        ((1 : Rv) ⊗ₜ[𝓞 ℚ] (w : A)) * ((1 : Rv) ⊗ₜ[𝓞 ℚ] y) *
          ((1 : Rv) ⊗ₜ[𝓞 ℚ] (↑w⁻¹ : A)) by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
    have hww : ((1 : Rv) ⊗ₜ[𝓞 ℚ] (w : A)) * ((1 : Rv) ⊗ₜ[𝓞 ℚ] (↑w⁻¹ : A)) = 1 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.mul_inv]; rfl
    calc ((1 : Rv) ⊗ₜ[𝓞 ℚ] (w : A)) * ((1 : Rv) ⊗ₜ[𝓞 ℚ] y) *
              ((1 : Rv) ⊗ₜ[𝓞 ℚ] (↑w⁻¹ : A)) - 1
        = ((1 : Rv) ⊗ₜ[𝓞 ℚ] (w : A)) * ((1 : Rv) ⊗ₜ[𝓞 ℚ] y) *
              ((1 : Rv) ⊗ₜ[𝓞 ℚ] (↑w⁻¹ : A)) -
            ((1 : Rv) ⊗ₜ[𝓞 ℚ] (w : A)) * 1 * ((1 : Rv) ⊗ₜ[𝓞 ℚ] (↑w⁻¹ : A)) := by
          rw [mul_one, hww]
      _ = _ := by rw [mul_sub, sub_mul]
  rw [hrew]
  rw [mul_smul] at hy'
  refine Submodule.smul_induction_on hy' (fun r hr z hz ↦ ?_) (fun z₁ z₂ hz₁ hz₂ ↦ ?_)
  · rw [mul_smul_comm, smul_mul_assoc]
    refine Submodule.smul_mem_smul hr ?_
    refine Submodule.smul_induction_on (hz : z ∈ Ideal.span {((N : Rv) ^ 2)} •
        Subalgebra.toSubmodule Λv) (fun s hs u hu ↦ ?_) (fun u₁ u₂ hu₁ hu₂ ↦ ?_)
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hs
      have h1 : (c * (N : Rv) ^ 2) • (((1 : Rv) ⊗ₜ[𝓞 ℚ] (w : A)) * u *
            ((1 : Rv) ⊗ₜ[𝓞 ℚ] (↑w⁻¹ : A))) =
          c • (((N : Rv) • ((1 : Rv) ⊗ₜ[𝓞 ℚ] (w : A))) * u *
            ((N : Rv) • ((1 : Rv) ⊗ₜ[𝓞 ℚ] (↑w⁻¹ : A)))) := by
        rw [mul_smul, sq, mul_smul]
        simp only [smul_mul_assoc, mul_smul_comm]
      rw [hc, mul_comm ((N : Rv) ^ 2), mul_smul_comm, smul_mul_assoc, h1]
      exact Λv.smul_mem (Λv.mul_mem (Λv.mul_mem hN1 hu) hN2) c
    · rw [mul_add, add_mul]; exact Λv.add_mem hu₁ hu₂
  · rw [mul_add, add_mul]; exact Submodule.add_mem _ hz₁ hz₂

/-- Sequential compactness of unit-valuation elements in `v₀.adicCompletionIntegers ℚ`: every
sequence `c t` with `Valued.v (c t) = 1` has a subsequence converging to a nonzero `c₀`. -/
theorem exists_unit_subseq_tendsto_rat
    (v₀ : HeightOneSpectrum (𝓞 ℚ)) {p₀ : ℕ} (hp₀ : Nat.Prime p₀)
    (hv₀_p : v₀.asIdeal = Ideal.span {(p₀ : 𝓞 ℚ)})
    (c : ℕ → v₀.adicCompletionIntegers ℚ)
    (hc : ∀ t, Valued.v (c t : v₀.adicCompletion ℚ) = 1) :
    ∃ (c₀ : v₀.adicCompletion ℚ) (φ : ℕ → ℕ),
      StrictMono φ ∧ c₀ ≠ 0 ∧
      Filter.Tendsto (fun t ↦ (c (φ t) : v₀.adicCompletion ℚ)) Filter.atTop (nhds c₀) := by
  classical
  let E₀ := v₀.adicCompletion ℚ
  have hvp₀ : Valued.v (p₀ : E₀) = WithZero.exp (-1) := valued_p_eq_exp_neg_one_rat v₀ hp₀ hv₀_p
  have hpart : ∀ m : ℕ, ∃ f : v₀.adicCompletionIntegers ℚ → Fin (p₀ ^ m),
      ∀ x y : v₀.adicCompletionIntegers ℚ, f x = f y →
        Valued.v ((x : E₀) - (y : E₀)) ≤ WithZero.exp (-(m : ℤ)) := fun m ↦ by
    have hpm_pos : 0 < p₀ ^ m := pow_pos hp₀.pos m
    have : NeZero (p₀ ^ m) := ⟨hpm_pos.ne'⟩
    have happrox : ∀ x : v₀.adicCompletionIntegers ℚ,
        ∃ r : Fin (p₀ ^ m), Valued.v ((r.val : E₀) - (x : E₀)) ≤ WithZero.exp (-(m : ℤ)) := by
      intro x
      obtain ⟨q, hq⟩ := exists_rat_approx v₀ (x : E₀) m
      have hq_le1 : Valued.v (algebraMap ℚ E₀ q) ≤ 1 := by
        rw [show algebraMap ℚ E₀ q = (algebraMap ℚ E₀ q - (x : E₀)) + (x : E₀) by ring]
        exact (Valuation.map_add _ _ _).trans (max_le
          (hq.trans (WithZero.exp_le_exp.mpr (by omega))) x.prop)
      have hnot_dvd : ¬ p₀ ∣ q.den := fun hdvd ↦ by
        have hnot_num : ¬ p₀ ∣ q.num.natAbs := fun hnum ↦
          hp₀.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hnum hdvd)
        have habs_val : Valued.v (q.num.natAbs : E₀) = 1 :=
          (valued_val_one_of_not_dvd_rat v₀ hv₀_p hnot_num).1
        have hnum_val : Valued.v (q.num : E₀) = 1 := by
          rcases Int.natAbs_eq q.num with h | h
          · rw [h, Int.cast_natCast]; exact habs_val
          · rw [h, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact habs_val
        have hden_val : Valued.v (q.den : E₀) ≤ WithZero.exp (-1) := by
          obtain ⟨r, hr⟩ := hdvd
          rw [hr, Nat.cast_mul, map_mul, hvp₀]
          exact (mul_le_mul_of_nonneg_left (valued_natCast_le_one v₀ r) zero_le).trans (by simp)
        have hden_ne : (q.den : E₀) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have hq_eq : algebraMap ℚ E₀ q = (q.num : E₀) / (q.den : E₀) := by
          conv_lhs => rw [← q.num_div_den]
          rw [map_div₀, map_intCast, map_natCast]
        have hden_vne : Valued.v (q.den : E₀) ≠ 0 :=
          (Valuation.ne_zero_iff (Valued.v (R := E₀))).mpr hden_ne
        have hmul_lt : 1 * Valued.v (q.den : E₀) <
            Valued.v (algebraMap ℚ E₀ q) * Valued.v (q.den : E₀) := by
          rw [hq_eq, map_div₀, hnum_val, div_mul_cancel₀ _ hden_vne, one_mul]
          exact lt_of_le_of_lt hden_val (WithZero.coe_lt_coe.mpr (by decide : (-1 : ℤ) < 0))
        exact not_lt_of_ge hq_le1 (lt_of_mul_lt_mul_right hmul_lt zero_le)
      have hcop : Nat.Coprime (p₀ ^ m) q.den :=
        Nat.Coprime.pow_left m (hp₀.coprime_iff_not_dvd.mpr hnot_dvd)
      let r : Fin (p₀ ^ m) :=
        ⟨((q.num : ZMod (p₀ ^ m)) * ((q.den : ZMod (p₀ ^ m))⁻¹)).val, ZMod.val_lt _⟩
      refine ⟨r, ?_⟩
      have hdvd : ((p₀ ^ m : ℕ) : ℤ) ∣ ((r.val : ℤ) * (q.den : ℤ) - q.num) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have hunit : IsUnit ((q.den : ℕ) : ZMod (p₀ ^ m)) :=
          (ZMod.isUnit_iff_coprime _ _).mpr hcop.symm
        simp only [r, ZMod.natCast_zmod_val]
        rw [mul_assoc, ZMod.inv_mul_of_unit _ hunit, mul_one, sub_self]
      obtain ⟨s, hs⟩ := hdvd
      have hdiff_q : (r.val : E₀) - algebraMap ℚ E₀ q =
          (p₀ : E₀) ^ m * ((s : E₀) / (q.den : E₀)) := by
        have hq_eq : algebraMap ℚ E₀ q = (q.num : E₀) / (q.den : E₀) := by
          conv_lhs => rw [← q.num_div_den]
          rw [map_div₀, map_intCast, map_natCast]
        have hden_ne : (q.den : E₀) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have hs' : (r.val : E₀) * (q.den : E₀) - (q.num : E₀) = (p₀ : E₀) ^ m * (s : E₀) := by
          exact_mod_cast hs
        rw [hq_eq]; field_simp [hden_ne]; linear_combination hs'
      have hval_q : Valued.v ((r.val : E₀) - algebraMap ℚ E₀ q) ≤ WithZero.exp (-(m : ℤ)) := by
        rw [hdiff_q, map_mul, map_pow, hvp₀, exp_pow]
        have hden_val : Valued.v (q.den : E₀) = 1 :=
          (valued_val_one_of_not_dvd_rat v₀ hv₀_p hnot_dvd).1
        have hs_le : Valued.v ((s : E₀) / (q.den : E₀)) ≤ 1 := by
          rw [map_div₀, hden_val, div_one]
          rcases Int.natAbs_eq s with h | h
          · rw [h, Int.cast_natCast]; exact valued_natCast_le_one v₀ s.natAbs
          · rw [h, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
            exact valued_natCast_le_one v₀ s.natAbs
        exact (mul_le_mul_of_nonneg_left hs_le zero_le).trans (by
          rw [mul_one]; exact WithZero.exp_le_exp.mpr (by omega))
      rw [show (r.val : E₀) - (x : E₀) =
          ((r.val : E₀) - algebraMap ℚ E₀ q) + (algebraMap ℚ E₀ q - (x : E₀)) by ring]
      exact (Valuation.map_add _ _ _).trans (max_le hval_q hq)
    choose f hf using happrox
    refine ⟨f, fun x y hxy ↦ ?_⟩
    rw [show (x : E₀) - (y : E₀) =
        -((f x).val : E₀) + (x : E₀) + (((f y).val : E₀) - (y : E₀)) by rw [hxy]; ring]
    rw [show -((f x).val : E₀) + (x : E₀) = -(((f x).val : E₀) - (x : E₀)) by ring]
    exact (Valuation.map_add _ _ _).trans (max_le
      (by rw [Valuation.map_neg]; exact hf x) (hf y))
  choose f hf using hpart
  let build : ℕ → {A : ℕ → ℕ // StrictMono A} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev ↦
      let g : ℕ → Fin (p₀ ^ (m + 1)) := fun t ↦ f (m + 1) (c (prev.1 t))
      let y := (Finite.exists_infinite_fiber g).choose
      let _ : Infinite ↑(g ⁻¹' {y}) := (Finite.exists_infinite_fiber g).choose_spec
      let ι : ℕ → ℕ := fun t ↦ (Nat.Subtype.orderIsoOfNat (g ⁻¹' {y}) t : ℕ)
      ⟨prev.1 ∘ ι,
        prev.2.comp (fun _ _ hab ↦ (Nat.Subtype.orderIsoOfNat (g ⁻¹' {y})).strictMono hab)⟩
  have hbuild_const : ∀ m t₁ t₂, m ≥ 1 →
      f m (c ((build m).1 t₁)) = f m (c ((build m).1 t₂)) := fun m t₁ t₂ hm ↦ by
    cases m with
    | zero => omega
    | succ m =>
      let g : ℕ → Fin (p₀ ^ (m + 1)) := fun t ↦ f (m + 1) (c ((build m).1 t))
      let y := (Finite.exists_infinite_fiber g).choose
      let _ : Infinite ↑(g ⁻¹' {y}) := (Finite.exists_infinite_fiber g).choose_spec
      exact (Nat.Subtype.orderIsoOfNat (g ⁻¹' {y}) t₁).prop.trans
        (Nat.Subtype.orderIsoOfNat (g ⁻¹' {y}) t₂).prop.symm
  have hbuild_sub : ∀ m k t, m ≤ k → ∃ s, (build k).1 t = (build m).1 s := fun m k t hle ↦ by
    induction k, hle using Nat.le_induction generalizing t with
    | base => exact ⟨t, rfl⟩
    | succ k _ ih =>
      let g : ℕ → Fin (p₀ ^ (k + 1)) := fun u ↦ f (k + 1) (c ((build k).1 u))
      let _ : Infinite ↑(g ⁻¹' {(Finite.exists_infinite_fiber g).choose}) :=
        (Finite.exists_infinite_fiber g).choose_spec
      exact ih (Nat.Subtype.orderIsoOfNat _ t : ℕ)
  let φ : ℕ → ℕ := fun m ↦ (build m).1 m
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦ by
    dsimp only [φ]
    let g : ℕ → Fin (p₀ ^ (m + 1)) := fun u ↦ f (m + 1) (c ((build m).1 u))
    let y := (Finite.exists_infinite_fiber g).choose
    let _ : Infinite ↑(g ⁻¹' {y}) := (Finite.exists_infinite_fiber g).choose_spec
    let ι : ℕ → ℕ := fun u ↦ (Nat.Subtype.orderIsoOfNat (g ⁻¹' {y}) u : ℕ)
    have hι_mono : StrictMono ι :=
      fun _ _ hab ↦ (Nat.Subtype.orderIsoOfNat (g ⁻¹' {y})).strictMono hab
    exact (build m).2 (lt_of_lt_of_le (Nat.lt_succ_self m) (hι_mono.id_le (m + 1)))
  have hφ_cauchy : CauchySeq (fun t ↦ (c (φ t) : E₀)) := by
    refine cauchySeq_of_valued_diff_rat v₀ _ fun m₁ m₂ hle ↦ ?_
    rcases m₁ with _ | m₁'
    · exact (Valuation.map_sub _ _ _).trans (max_le (c (φ m₂)).prop (c (φ 0)).prop)
    · obtain ⟨s, hs⟩ := hbuild_sub (m₁' + 1) m₂ m₂ hle
      have heq : f (m₁' + 1) (c (φ m₂)) = f (m₁' + 1) (c (φ (m₁' + 1))) := by
        dsimp only [φ]; rw [hs]; exact hbuild_const (m₁' + 1) s (m₁' + 1) (by omega)
      exact (hf (m₁' + 1) _ _ heq).trans (WithZero.exp_le_exp.mpr (by omega))
  obtain ⟨c₀, hc₀⟩ := cauchySeq_tendsto_of_complete hφ_cauchy
  have hc₀_val : Valued.v c₀ = 1 := by
    obtain ⟨t, ht⟩ := (tendsto_iff_valued_lt_rat v₀ _ c₀).mp hc₀ 0
    have hlt : Valued.v ((c (φ t) : E₀) - c₀) < Valued.v (c (φ t) : E₀) := by
      rw [hc (φ t)]; exact ht t le_rfl
    have h1 : Valued.v (-((c (φ t) : E₀) - c₀) + (c (φ t) : E₀)) = Valued.v (c (φ t) : E₀) :=
      Valuation.map_add_eq_of_lt_right (Valued.v (R := E₀)) (by rwa [Valuation.map_neg])
    simpa [hc (φ t)] using h1
  exact ⟨c₀, φ, hφ_mono, fun h0 ↦ zero_ne_one (by rwa [h0, map_zero] at hc₀_val), hc₀⟩

end SplitPlaceCompactAndConj

end PaperLib.IntegralOrder
