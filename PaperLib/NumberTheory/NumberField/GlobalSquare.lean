/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.RamificationInertia.Inertia

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.RamificationInertia.Inertia
import TauCeti.NumberTheory.Chebotarev.Density.SplitsCompletely
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import TauCeti.NumberTheory.QuadraticForm.Global.Localization
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.Norm.Quadratic

/-!
# The Global Square Theorem and Nonsquare Prime-Splitting over Number Fields

This module proves the Global Square Theorem and arithmetic prime-splitting consequences for
nonsquares over any algebraic number field `K : Type*`, unconditionally under standard Lean axioms.

1. **Infinitely many local nonsquare places**: For any nonsquare `a ∈ K`, clearing denominators
   yields an integral representative `b ∈ 𝓞 K` with the same local squareness behavior at every
   finite place. The quadratic Galois extension `K(√b) / K` has completely split prime set of
   Dirichlet density `1 / 2`, so its complement is infinite. Away from the finitely many dyadic
   places and places where `b` is not a unit, local squareness in `v.adicCompletion K` forces `v`
   to split completely in `K(√b)`. Consequently, `a` fails to be a square in infinitely many finite
   completions `v.adicCompletion K`, and outside any finite set `S` there is a non-dyadic
   unit-valuation place `v ∉ S` where `a` is not a local square.
2. **Global Square Theorem**: An element `a ∈ K` is a global square if and only if it is a square in
   every finite completion `v.adicCompletion K` (equivalently, in every finite completion and
   nonnegative at every real place).
3. **Unramified primes `p ≡ 3 (mod 4)` witnessing `-1 ∉ Kˣ²`**: When `-1` is not a square in `K`,
   avoiding the finitely many dyadic places and places dividing `NumberField.discr K` produces an
   unramified rational prime `p ≡ 3 (mod 4)` and a height-one prime `v | p` of odd inertia degree
   with `multiplicity v.asIdeal (Ideal.span {(p : 𝓞 K)}) = 1` and
   `¬ IsSquare (-1 : v.adicCompletion K)`.

## Main results

- `PaperLib.NumberField.infinite_not_isSquare_adicCompletion_of_not_isSquare`: a nonsquare in `K`
  is a nonsquare in infinitely many finite completions `v.adicCompletion K`.
- `PaperLib.NumberField.exists_nonDyadic_valuation_eq_one_not_isSquare_adicCompletion`: existence
  of a non-dyadic unit-valuation finite place outside any finite set where a nonsquare remains a
  nonsquare.
- `PaperLib.NumberField.isSquare_iff_forall_adicCompletion` and
  `PaperLib.NumberField.isSquare_iff_forall_places`: the Global Square Theorem over number fields.
- `PaperLib.NumberField.exists_unramified_prime_mod_four_eq_three_not_isSquare_neg_one` and
  `PaperLib.NumberField.exists_prime_mod_four_eq_three_odd_val_and_not_isSquare_neg_one`: existence
  of a rational prime `p ≡ 3 (mod 4)` and prime ideal `v | p` of odd multiplicity where `-1` is
  not a local square whenever `-1` is not a square in `K`.

## References

- T.-Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  American Mathematical Society, 2005, Chapter VI, §3 (Theorem VI.3.7), ISBN 0-8218-1095-2,
  doi:10.1090/gsm/067.
- J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322,
  Springer, 1999, Chapter VI, §4 & Chapter VII, §13, ISBN 3-540-65399-6,
  doi:10.1007/978-3-662-03983-0.
- J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics 7, Springer, 1973,
  doi:10.1007/978-1-4684-9884-4.

## Tags

number field, global square theorem, local-global principle, adic completion, quadratic extension
-/

public section

open scoped NumberField Pointwise ValuativeRel
open NumberField

namespace PaperLib.NumberField

section GlobalSquare

private lemma finite_setOf_valuation_ne_one {K : Type*} [Field K] [NumberField K] {x : K}
    (hx : x ≠ 0) :
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | v.valuation K x ≠ 1}.Finite := by
  have hfin := FinitePlace.hasFiniteMulSupport hx
  refine (hfin.image FinitePlace.equivHeightOneSpectrum).subset fun v hv ↦ ?_
  refine ⟨FinitePlace.equivHeightOneSpectrum.symm v, ?_, by simp⟩
  simp only [Function.mem_mulSupport, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  intro hnorm
  apply hv
  exact (WithZeroMulInt.toNNReal_eq_one_iff (v.valuation K x)
    (HeightOneSpectrum.absNorm_ne_zero v)
    (HeightOneSpectrum.one_lt_absNorm_nnreal v).ne').mp (NNReal.coe_eq_one.mp hnorm)

private lemma isSquare_quotient_of_isSquare_adicCompletion {K : Type*} [Field K] [NumberField K]
    {b₀ : 𝓞 K} (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hbv : b₀ ∉ v.asIdeal)
    (hsq : IsSquare (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K b₀))) :
    ∃ c₀ : 𝓞 K, b₀ - c₀ ^ 2 ∈ v.asIdeal := by
  obtain ⟨z, hz⟩ := hsq
  have hb0_ne : b₀ ≠ 0 := fun h0 ↦ hbv (h0 ▸ v.asIdeal.zero_mem)
  have hbK_ne : algebraMap (𝓞 K) K b₀ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hb0_ne
  have hval_b : v.valuation K (algebraMap (𝓞 K) K b₀) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) _).mpr hbv
  have hval_z2 : Valued.v (z * z) = (1 : WithZero (Multiplicative ℤ)) := by
    have hu := v.valued_unitAtFinitePlace (Units.mk0 (algebraMap (𝓞 K) K b₀) hbK_ne)
    rw [v.unitAtFinitePlace_apply] at hu
    rw [← hz]
    exact hu.trans hval_b
  have hval_le : Valued.v z ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have hgt : (1 : WithZero (Multiplicative ℤ)) < Valued.v z * Valued.v z :=
      one_lt_mul'' hlt hlt
    rw [← map_mul, hval_z2] at hgt
    exact lt_irrefl _ hgt
  let z_int : 𝒪[v.adicCompletion K] := ⟨z, by
    rw [v.integer_eq_adicCompletionIntegers (K := K)]
    exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ K v).mpr hval_le⟩
  let b_int : 𝒪[v.adicCompletion K] :=
    ⟨algebraMap (𝓞 K) (v.adicCompletion K) b₀, v.algebraMap_mem_integer_adicCompletion b₀⟩
  have hb_eq : b_int = z_int * z_int := Subtype.ext (by
    change algebraMap (𝓞 K) (v.adicCompletion K) b₀ = z * z
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K), hz])
  let e_res := v.residueFieldEquivAdicCompletion (K := K)
  obtain ⟨c₀, hc₀⟩ :=
    Ideal.Quotient.mk_surjective (e_res.symm (IsLocalRing.residue 𝒪[v.adicCompletion K] z_int))
  refine ⟨c₀, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hc₀, pow_two]
  apply e_res.injective
  rw [map_zero, map_sub, map_mul, e_res.apply_symm_apply,
    v.residueFieldEquivAdicCompletion_apply_mk (K := K) b₀]
  change IsLocalRing.residue 𝒪[v.adicCompletion K] b_int -
    IsLocalRing.residue 𝒪[v.adicCompletion K] z_int *
      IsLocalRing.residue 𝒪[v.adicCompletion K] z_int = 0
  rw [← map_mul, ← hb_eq, sub_self]

/-- **Nonsquares fail locally at infinitely many finite places**: if `a ∈ K` is not a square in
a number field `K`, then `algebraMap K (v.adicCompletion K) a` is not a square in infinitely many
finite completions `v.adicCompletion K`. -/
theorem infinite_not_isSquare_adicCompletion_of_not_isSquare {K : Type*} [Field K]
    [NumberField K] {a : K} (ha : ¬ IsSquare a) :
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      ¬ IsSquare (algebraMap K (v.adicCompletion K) a)}.Infinite := by
  -- Step 1: Clear denominators to an integral nonsquare `b = a * s^2` with `b₀ ∈ 𝓞 K`.
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) a
  dsimp only at hrs
  have hs0 : (s : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero s.2
  have hsK : algebraMap (𝓞 K) K (s : 𝓞 K) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hs0
  let b₀ : 𝓞 K := r * s
  let b : K := algebraMap (𝓞 K) K b₀
  have hb_eq : b = a * (algebraMap (𝓞 K) K (s : 𝓞 K)) ^ 2 := by
    simp only [b, b₀, map_mul, ← hrs]
    ring
  have hb_nsq : ¬ IsSquare b := by
    rintro ⟨u, hu⟩
    apply ha
    refine ⟨u / algebraMap (𝓞 K) K (s : 𝓞 K), ?_⟩
    field_simp [hsK]
    rw [← hb_eq, hu, pow_two]
  have hb0 : b ≠ 0 := fun h0 ↦ hb_nsq (h0 ▸ IsSquare.zero)
  have hiff_v (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
      IsSquare (algebraMap K (v.adicCompletion K) b) ↔
        IsSquare (algebraMap K (v.adicCompletion K) a) := by
    have hsv : algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (s : 𝓞 K)) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K (v.adicCompletion K)).injective).mpr hsK
    rw [hb_eq, map_mul, map_pow]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z / algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (s : 𝓞 K)), ?_⟩
      rw [← pow_two] at hz
      field_simp [hsv]
      linear_combination hz
    · rintro ⟨z, hz⟩
      refine ⟨z * algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (s : 𝓞 K)), ?_⟩
      rw [hz]
      ring
  suffices hinf_b : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      ¬ IsSquare (algebraMap K (v.adicCompletion K) b)}.Infinite by
    simpa only [hiff_v] using hinf_b
  -- Step 2: Construct the quadratic Galois extension `K(√b) / K` and integral generator `ϑ`.
  have : Fact (¬ IsSquare b) := ⟨hb_nsq⟩
  let L := QuadraticAlgebra K b 0
  have : NumberField L := NumberField.of_module_finite K L
  have hfinrank : Module.finrank K L = 2 := QuadraticAlgebra.finrank_eq_two b 0
  have : Algebra.IsQuadraticExtension K L := ⟨hfinrank⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one (K := K) (L := L)
  have : IsGalois K L := Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one K L hσ
  let θ : L := QuadraticAlgebra.omega
  have hθ_not_mem : θ ∉ Set.range (algebraMap K L) := by
    rintro ⟨x, hx⟩
    have him : (algebraMap K (QuadraticAlgebra K b 0) x).im =
        (QuadraticAlgebra.omega : QuadraticAlgebra K b 0).im :=
      congrArg QuadraticAlgebra.im hx
    simp at him
  have hθ2 : θ ^ 2 = algebraMap K L b := by
    change QuadraticAlgebra.omega ^ 2 = algebraMap K L b
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  have hσθ : σ θ = -θ := by
    have htr := Algebra.IsQuadraticExtension.trace_eq_zero_of_sq_eq hθ_not_mem hθ2
    have hadd := Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K L hσ θ
    rw [htr, map_zero] at hadd
    linear_combination -hadd
  have hθ_int : IsIntegral ℤ θ := by
    have hθ_OK : IsIntegral (𝓞 K) θ :=
      ⟨Polynomial.X ^ 2 - Polynomial.C b₀, Polynomial.monic_X_pow_sub_C b₀ two_ne_zero, by
        simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
          Polynomial.eval₂_C, hθ2, b, ← IsScalarTower.algebraMap_apply]⟩
    exact @isIntegral_trans ℤ (𝓞 K) L _ _ _ _ _ _
      (IsScalarTower.of_algebraMap_eq fun z ↦ by simp) _ θ hθ_OK
  let ϑ : 𝓞 L := ⟨θ, hθ_int⟩
  have hϑ2 : ϑ ^ 2 = algebraMap (𝓞 K) (𝓞 L) b₀ := Subtype.ext (by
    change θ ^ 2 = algebraMap (𝓞 K) L b₀
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K L]
    exact hθ2)
  have hσϑ : σ • ϑ = -ϑ := Subtype.ext hσθ
  -- Step 3: Remove finitely many bad places from the non-split set and rule out local squares.
  have hdens := Chebotarev.hasDirichletDensity_frobeniusPrimeSet_one K L
  rw [hfinrank] at hdens
  have hcompl_inf : (Chebotarev.frobeniusPrimeSet K L 1)ᶜ.Infinite :=
    hdens.compl.infinite (by norm_num)
  let Bad : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
    {v | v.valuation K 2 ≠ 1} ∪ {v | v.valuation K b ≠ 1}
  have hBad : Bad.Finite :=
    (finite_setOf_valuation_ne_one two_ne_zero).union (finite_setOf_valuation_ne_one hb0)
  refine (hcompl_inf.sdiff hBad).mono ?_
  rintro v ⟨hv_not_split, hv_good⟩ hv_sq
  simp only [Bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hv_good
  have hv2 : (2 : 𝓞 K) ∉ v.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K), map_ofNat]
    exact hv_good.1
  have hvb : b₀ ∉ v.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K)]
    exact hv_good.2
  obtain ⟨c₀, hc₀⟩ := isSquare_quotient_of_isSquare_adicCompletion v hvb hv_sq
  obtain ⟨Q, _, hQ_prime, hQ_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal (⊥ : Ideal (𝓞 L))
      (by
        rw [Ideal.under_def,
          Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))]
        exact bot_le)
  have : Q.IsPrime := hQ_prime
  have hQ_over : Q.LiesOver v.asIdeal := ⟨hQ_under.symm⟩
  have hprod_mem : (ϑ - algebraMap (𝓞 K) (𝓞 L) c₀) * (ϑ + algebraMap (𝓞 K) (𝓞 L) c₀) ∈ Q := by
    have hdiff : (ϑ - algebraMap (𝓞 K) (𝓞 L) c₀) * (ϑ + algebraMap (𝓞 K) (𝓞 L) c₀) =
        algebraMap (𝓞 K) (𝓞 L) (b₀ - c₀ ^ 2) := by
      rw [map_sub, map_pow, ← hϑ2]
      ring
    rw [hdiff, ← Ideal.mem_comap, ← Ideal.under_def, hQ_under]
    exact hc₀
  have hσ_not_stab : σ ∉ MulAction.stabilizer (L ≃ₐ[K] L) Q := by
    intro hstab
    have hstab_eq : σ • Q = Q := hstab
    have hfix : σ • algebraMap (𝓞 K) (𝓞 L) c₀ = algebraMap (𝓞 K) (𝓞 L) c₀ := Subtype.ext (by
      change σ (algebraMap (𝓞 K) L c₀) = algebraMap (𝓞 K) L c₀
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K L]
      exact σ.commutes _)
    have h2ϑ : 2 * ϑ ∈ Q := by
      rcases hQ_prime.mem_or_mem hprod_mem with hminus | hplus
      · have hsmul : σ • (ϑ - algebraMap (𝓞 K) (𝓞 L) c₀) ∈ σ • Q :=
          Ideal.smul_mem_pointwise_smul_iff.mpr hminus
        rw [hstab_eq, smul_sub, hσϑ, hfix] at hsmul
        convert Q.sub_mem hminus hsmul using 1
        ring
      · have hsmul : σ • (ϑ + algebraMap (𝓞 K) (𝓞 L) c₀) ∈ σ • Q :=
          Ideal.smul_mem_pointwise_smul_iff.mpr hplus
        rw [hstab_eq, smul_add, hσϑ, hfix] at hsmul
        convert Q.sub_mem hplus hsmul using 1
        ring
    rcases hQ_prime.mem_or_mem h2ϑ with h2Q | hϑQ
    · apply hv2
      rw [← hQ_under, Ideal.under_def, Ideal.mem_comap, map_ofNat]
      exact h2Q
    · apply hvb
      rw [← hQ_under, Ideal.under_def, Ideal.mem_comap, ← hϑ2, pow_two]
      exact Q.mul_mem_left ϑ hϑQ
  have hstab_bot : MulAction.stabilizer (L ≃ₐ[K] L) Q = ⊥ := by
    rw [eq_bot_iff]
    intro τ hτ
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq K L hσ τ with rfl | rfl
    · exact Subgroup.one_mem ⊥
    · exact absurd hτ hσ_not_stab
  apply hv_not_split
  rw [Chebotarev.mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank,
    ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot K L v.asIdeal Q]
  exact hstab_bot

/-- Given a nonsquare `a ∈ K` and any finite set `S` of height-one primes of `𝓞 K`, there exists a
non-dyadic finite place `v ∉ S` at which `a` has valuation `1` and fails to be a square in
`v.adicCompletion K`. -/
theorem exists_nonDyadic_valuation_eq_one_not_isSquare_adicCompletion {K : Type*} [Field K]
    [NumberField K] {a : K} (ha : ¬ IsSquare a)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      v ∉ S ∧ v.valuation K 2 = 1 ∧ v.valuation K a = 1 ∧
        ¬ IsSquare (algebraMap K (v.adicCompletion K) a) := by
  have ha0 : a ≠ 0 := fun h0 ↦ ha (h0 ▸ IsSquare.zero)
  have hfin : ((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) ∪
      {v | v.valuation K 2 ≠ 1} ∪ {v | v.valuation K a ≠ 1}).Finite :=
    (S.finite_toSet.union (finite_setOf_valuation_ne_one two_ne_zero)).union
      (finite_setOf_valuation_ne_one ha0)
  obtain ⟨v, hv_nsq, hv_good⟩ :=
    ((infinite_not_isSquare_adicCompletion_of_not_isSquare ha).sdiff hfin).nonempty
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, not_or, not_not] at hv_good
  exact ⟨v, hv_good.1.1, hv_good.1.2, hv_good.2, hv_nsq⟩

/-- **Global Square Theorem (finite places)**: an element `a` of a number field `K` is a square in
`K` if and only if its image in `v.adicCompletion K` is a square for every finite place `v`. -/
theorem isSquare_iff_forall_adicCompletion {K : Type*} [Field K] [NumberField K] (a : K) :
    IsSquare a ↔ ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      IsSquare (algebraMap K (v.adicCompletion K) a) := by
  refine ⟨fun h v ↦ h.map (algebraMap K (v.adicCompletion K)), fun h ↦ ?_⟩
  by_contra ha
  obtain ⟨v, hv⟩ := (infinite_not_isSquare_adicCompletion_of_not_isSquare ha).nonempty
  exact hv (h v)

/-- **Global Square Theorem (all places)**: an element `a` of a number field `K` is a square in `K`
if and only if it is a square in every finite completion and nonnegative at every real place. -/
theorem isSquare_iff_forall_places {K : Type*} [Field K] [NumberField K] (a : K) :
    IsSquare a ↔
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        IsSquare (algebraMap K (v.adicCompletion K) a)) ∧
      ∀ w : {w : InfinitePlace K // w.IsReal},
        0 ≤ InfinitePlace.embedding_of_isReal w.2 a := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨fun v ↦ ⟨algebraMap K _ r, by simp [hr]⟩, fun w ↦ ?_⟩,
    fun h ↦ (isSquare_iff_forall_adicCompletion a).mpr h.1⟩
  rw [hr, map_mul]
  exact mul_self_nonneg _

private lemma prime_and_odd_of_pow_mod_four_eq_three {p f : ℕ} (hp : p.Prime)
    (hmod : (p ^ f) % 4 = 3) : p % 4 = 3 ∧ Odd f := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases f with _ | _ | f
    · simp at hmod
    · simp at hmod
    · have : 4 ∣ 2 ^ (f + 2) := ⟨2 ^ f, by ring⟩
      omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hf_odd : Odd f := by
    by_contra hfe
    rw [Nat.not_odd_iff_even] at hfe
    obtain ⟨k, rfl⟩ := hfe
    have hp2_mod : (p ^ 2) % 4 = 1 := by
      rcases hp_mod4 with h1 | h3
      · rw [pow_two, Nat.mul_mod, h1]
      · rw [pow_two, Nat.mul_mod, h3]
    have hpow : (p ^ (k + k)) % 4 = 1 := by
      rw [← two_mul, pow_mul, Nat.pow_mod, hp2_mod, one_pow]
      norm_num
    rw [hpow] at hmod
    omega
  refine ⟨?_, hf_odd⟩
  rcases hp_mod4 with h1 | h3
  · exfalso
    have hpow : (p ^ f) % 4 = 1 := by
      rw [Nat.pow_mod, h1, one_pow]
      norm_num
    rw [hpow] at hmod
    omega
  · exact h3

/-- If `-1` is not a square in a number field `K`, there exist a rational prime `p ≡ 3 (mod 4)`
and an unramified height-one prime `v` of `𝓞 K` lying over `p` of odd inertia degree (so
`Ideal.absNorm v.asIdeal % 4 = 3` and `multiplicity v.asIdeal (Ideal.span {(p : 𝓞 K)}) = 1`) such
that `-1` is not a square in `v.adicCompletion K`. -/
theorem exists_unramified_prime_mod_four_eq_three_not_isSquare_neg_one {K : Type*} [Field K]
    [NumberField K] (hnsq : ¬ IsSquare (-1 : K)) :
    ∃ (p : ℕ) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
      p.Prime ∧ p % 4 = 3 ∧ (p : 𝓞 K) ∈ v.asIdeal ∧
        multiplicity v.asIdeal (Ideal.span {(p : 𝓞 K)}) = 1 ∧
        Ideal.absNorm v.asIdeal % 4 = 3 ∧
        Odd (Ideal.inertiaDeg v.asIdeal ℤ) ∧
        ¬ IsSquare (-1 : v.adicCompletion K) := by
  -- Step 1: Choose a non-dyadic nonsquare place for `-1` avoiding divisors of `discr K`.
  have hdisc0 : (NumberField.discr K : K) ≠ 0 :=
    Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)
  have hfin_disc : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      v.valuation K (NumberField.discr K : K) ≠ 1}.Finite :=
    finite_setOf_valuation_ne_one hdisc0
  obtain ⟨v, hv_not_disc, hv2, _, hv_nsq⟩ :=
    exists_nonDyadic_valuation_eq_one_not_isSquare_adicCompletion hnsq hfin_disc.toFinset
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv_not_disc
  have hdisc_not_mem : (NumberField.discr K : 𝓞 K) ∉ v.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K), map_intCast]
    exact hv_not_disc
  have h2_not_mem : (2 : 𝓞 K) ∉ v.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K), map_ofNat]
    exact hv2
  -- Step 2: Extract the underlying unramified prime `p` and verify multiplicity `1`.
  obtain ⟨a_ne, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have hunder_ne_bot : v.asIdeal.under ℤ ≠ ⊥ :=
    Ideal.under_ne_bot_of_algebraic_mem ha_ne ha_mem
      (Algebra.IsIntegral.isIntegral a_ne).isAlgebraic
  let n : ℤ := Submodule.IsPrincipal.generator (v.asIdeal.under ℤ)
  have hn : Ideal.span ({n} : Set ℤ) = v.asIdeal.under ℤ :=
    Submodule.IsPrincipal.span_singleton_generator (v.asIdeal.under ℤ)
  let p : ℕ := n.natAbs
  have hspan_p : v.asIdeal.under ℤ = Ideal.span ({(p : ℤ)} : Set ℤ) := by
    rw [← hn]
    rcases Int.natAbs_eq n with hpos | hneg
    · rw [hpos]
    · rw [hneg, Ideal.span_singleton_neg]
  have hlies : v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := ⟨hspan_p.symm⟩
  have hp0 : (p : ℤ) ≠ 0 := by
    intro hpz
    apply hunder_ne_bot
    simp [hspan_p, hpz]
  have hp : p.Prime := Nat.prime_iff_prime_int.mpr
    ((Ideal.span_singleton_prime hp0).mp (hspan_p ▸ v.isPrime.comap _))
  have hp_mem : (p : 𝓞 K) ∈ v.asIdeal := by
    have hpZ : (p : ℤ) ∈ v.asIdeal.under ℤ := by
      rw [hspan_p]
      exact Ideal.subset_span rfl
    simpa only [Ideal.under_def, Ideal.mem_comap, eq_intCast, Int.cast_natCast] using hpZ
  have hp_not_dvd_discr : ¬ (p : ℤ) ∣ NumberField.discr K := by
    rintro ⟨k, hk⟩
    apply hdisc_not_mem
    rw [hk, Int.cast_mul, Int.cast_natCast]
    exact v.asIdeal.mul_mem_right _ hp_mem
  have : Algebra.IsUnramifiedAt ℤ v.asIdeal :=
    (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K)
      (Nat.prime_iff_prime_int.mp hp)).mp hp_not_dvd_discr v.asIdeal v.isPrime
      (by simpa only [eq_intCast, Int.cast_natCast] using hp_mem)
  have : Algebra.FiniteType ℤ (𝓞 K) := Module.Finite.finiteType (𝓞 K)
  have hram1 : Ideal.ramificationIdx v.asIdeal ℤ = 1 :=
    Ideal.ramificationIdx_eq_one v.asIdeal ℤ
  have hmult1 : multiplicity v.asIdeal (Ideal.span {(p : 𝓞 K)}) = 1 := by
    have hmap : (Ideal.span ({(p : ℤ)} : Set ℤ)).map (algebraMap ℤ (𝓞 K)) =
        Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) := by simp [Ideal.map_span]
    have hne_span : (Ideal.span ({(p : ℤ)} : Set ℤ)) ≠ ⊥ := hspan_p ▸ hunder_ne_bot
    have hmap_ne : (Ideal.span ({(p : ℤ)} : Set ℤ)).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ :=
      Ideal.map_ne_bot_of_ne_bot hne_span
    have hspan_OK_ne : Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) ≠ ⊥ := hmap ▸ hmap_ne
    rw [← IsDedekindDomain.HeightOneSpectrum.count_normalizedFactors_eq_multiplicity hspan_OK_ne,
      ← hmap,
      ← Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hmap_ne v.isPrime
        v.ne_bot,
      Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span ({(p : ℤ)} : Set ℤ)) v.asIdeal
        hne_span,
      hram1]
  -- Step 3: Lift residue squareness via Hensel's lemma to deduce `p % 4 = 3` and odd inertia.
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have h2_unit : IsUnit (2 : 𝒪[v.adicCompletion K]) :=
    (v.isUnit_natCast_integer_adicCompletion_iff (K := K) 2).mpr h2_not_mem
  have hv_nsq' : ¬ IsSquare (-1 : v.adicCompletion K) := by
    simpa only [map_neg, map_one] using hv_nsq
  have hcard_mod : Nat.card 𝓀[v.adicCompletion K] % 4 = 3 := by
    have : Fintype 𝓀[v.adicCompletion K] := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    by_contra hne3
    have hsq_res : IsSquare (-1 : 𝓀[v.adicCompletion K]) :=
      FiniteField.isSquare_neg_one_iff.mpr hne3
    apply hv_nsq'
    have hsq_u : IsSquare (Units.map
        (IsLocalRing.residue 𝒪[v.adicCompletion K] :
          𝒪[v.adicCompletion K] →* 𝓀[v.adicCompletion K]) (-1 : 𝒪[v.adicCompletion K]ˣ)) := by
      simpa using (Units.isSquare_coe_iff (a := (-1 : 𝓀[v.adicCompletion K]ˣ))).mp
        (by simpa using hsq_res)
    have hsq_L := (TauCeti.isSquare_unitsMap_subtype_iff h2_unit (-1)).mpr hsq_u
    exact (Units.isSquare_coe_iff (a := (-1 : (v.adicCompletion K)ˣ))).mpr (by simpa using hsq_L)
  rw [v.natCard_residueField_adicCompletion_eq_absNorm (K := K)] at hcard_mod
  have habs : Ideal.absNorm v.asIdeal = p ^ Ideal.inertiaDeg v.asIdeal ℤ :=
    (Ideal.pow_inertiaDeg p v.asIdeal).symm
  obtain ⟨hp_mod4, hf_odd⟩ :=
    prime_and_odd_of_pow_mod_four_eq_three hp (habs ▸ hcard_mod)
  exact ⟨p, v, hp, hp_mod4, hp_mem, hmult1, hcard_mod, hf_odd, hv_nsq'⟩

/-- If `-1` is not a square in a number field `K`, there exist a rational prime `p ≡ 3 (mod 4)`
and a height-one prime `v` of `𝓞 K` lying over `p` with odd `v`-adic multiplicity on `(p)` such
that `-1` is not a square in `v.adicCompletion K`. -/
theorem exists_prime_mod_four_eq_three_odd_val_and_not_isSquare_neg_one {K : Type*} [Field K]
    [NumberField K] (hnsq : ¬ IsSquare (-1 : K)) :
    ∃ (p : ℕ) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
      p.Prime ∧ p % 4 = 3 ∧ (p : 𝓞 K) ∈ v.asIdeal ∧
        Odd (multiplicity v.asIdeal (Ideal.span {(p : 𝓞 K)})) ∧
        ¬ IsSquare (-1 : v.adicCompletion K) := by
  obtain ⟨p, v, hp, hp4, hp_mem, hmult1, _, _, hv_nsq⟩ :=
    exists_unramified_prime_mod_four_eq_three_not_isSquare_neg_one hnsq
  exact ⟨p, v, hp, hp4, hp_mem, hmult1 ▸ odd_one, hv_nsq⟩

end GlobalSquare

end PaperLib.NumberField
