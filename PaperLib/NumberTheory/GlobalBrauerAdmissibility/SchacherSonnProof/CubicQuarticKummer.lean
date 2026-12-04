module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SylowMetacyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.GroupTheory.Perm.DihedralFour
public import TauCeti.GroupTheory.Perm.FinFour.Alternating
public import TauCeti.NumberTheory.NumberField.LocalGlobal.RamificationGroup
public import TauCeti.NumberTheory.NumberField.TotallyPositive

import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Splitting
import TauCeti.NumberTheory.LocalField.SquareClass
import TauCeti.NumberTheory.Multiquadratic.Galois.Basic
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Kummer.Ramification
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Approximation
import TauCeti.RingTheory.DedekindDomain.AdicValuation.FieldNorm

/-!
# Cubic-to-Quartic Galois Kummer Base Helpers for Sonn's Theorem

This module constructs the real quadratic base fields $\mathbb{Q}(\sqrt{\ell_1 \ell_2})$ and the
narrow ray-class / Chebotarev principal-generator existence theorem used in the cubic-to-quartic
Galois Kummer constructions for J. Sonn's rational admissibility theorem (1983).

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.exists_real_quadratic_base`
- `TauCeti.Algebra.SchacherSonnProof.exists_totallyPositive_generator_mul_prime`
-/

public section

open IntermediateField IsDedekindDomain Module Polynomial
open scoped NumberField AdicCompletionExtension Pointwise nonZeroDivisors

namespace TauCeti.Algebra.SchacherSonnProof

/-! ### 1. Real Quadratic Base Fields `ℚ(√(ℓ₁ ℓ₂))` -/

private lemma exists_prime_gt_mod_eight_and_three (n : ℕ) {ε : ℕ} (hε : ε = 3 ∨ ε = 7) :
    ∃ ℓ > n, ℓ.Prime ∧ ℓ % 8 = ε ∧ ℓ % 3 = 1 := by
  rcases hε with rfl | rfl
  · obtain ⟨ℓ, hgt, hp, hm⟩ :=
      Nat.forall_exists_prime_gt_and_modEq n (q := 24) (a := 19) (by decide) (by decide)
    have h24 : ℓ % 24 = 19 := hm
    exact ⟨ℓ, hgt, hp, by omega, by omega⟩
  · obtain ⟨ℓ, hgt, hp, hm⟩ :=
      Nat.forall_exists_prime_gt_and_modEq n (q := 24) (a := 7) (by decide) (by decide)
    have h24 : ℓ % 24 = 7 := hm
    exact ⟨ℓ, hgt, hp, by omega, by omega⟩

private lemma squarefree_mul_distinct_primes {ℓ₁ ℓ₂ : ℕ} (hp₁ : ℓ₁.Prime) (hp₂ : ℓ₂.Prime)
    (hne : ℓ₁ ≠ ℓ₂) : Squarefree ((ℓ₁ * ℓ₂ : ℕ) : ℤ) :=
  Int.squarefree_natCast.mpr <|
    Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hp₁ hp₂).mpr hne,
      hp₁.squarefree, hp₂.squarefree⟩

private lemma not_isSquare_rat_mul_distinct_primes {ℓ₁ ℓ₂ : ℕ} (hp₁ : ℓ₁.Prime) (hp₂ : ℓ₂.Prime)
    (hne : ℓ₁ ≠ ℓ₂) : ¬ IsSquare (((ℓ₁ * ℓ₂ : ℕ) : ℤ) : ℚ) := by
  intro hsq
  obtain ⟨m, hm⟩ := Rat.isSquare_intCast_iff.mp hsq
  have hsf := squarefree_mul_distinct_primes hp₁ hp₂ hne
  have hu : IsUnit m := hsf m ⟨1, by rw [mul_one]; exact hm⟩
  have hm2 : m * m = 1 := by rcases Int.isUnit_iff.mp hu with rfl | rfl <;> norm_num
  have hprod : ℓ₁ * ℓ₂ = 1 := by exact_mod_cast hm.trans hm2
  have := hp₁.two_le
  have := hp₂.two_le
  nlinarith

/-- **Real quadratic base field construction** (`ℚ(√(ℓ₁ ℓ₂))`): for any finite set `B : Finset ℕ`
of excluded primes and `ε ∈ {3, 7}`, there exist two distinct primes `ℓ₁ ≠ ℓ₂` outside `B` with
`3 < ℓᵢ`, `ℓᵢ % 8 = ε`, and `ℓᵢ % 3 = 1` such that `E₂ = ℚ(√(ℓ₁ * ℓ₂))` inside
`SeparableClosure ℚ` is a totally real Galois quadratic extension in which `2` and `3` split
completely, every prime outside `{ℓ₁, ℓ₂}` is unramified, and both `ℓ₁` and `ℓ₂` are totally
ramified of degree `2`. -/
theorem exists_real_quadratic_base (B : Finset ℕ) {ε : ℕ} (hε : ε = 3 ∨ ε = 7) :
    ∃ (ℓ₁ ℓ₂ : ℕ) (E₂ : IntermediateField ℚ (SeparableClosure ℚ))
      (_ : FiniteDimensional ℚ E₂) (_ : IsGalois ℚ E₂),
      ℓ₁.Prime ∧ ℓ₂.Prime ∧ ℓ₁ ≠ ℓ₂ ∧ 3 < ℓ₁ ∧ 3 < ℓ₂ ∧ ℓ₁ ∉ B ∧ ℓ₂ ∉ B ∧
      ℓ₁ % 8 = ε ∧ ℓ₂ % 8 = ε ∧ ℓ₁ % 3 = 1 ∧ ℓ₂ % 3 = 1 ∧
      (∃ θ : E₂, (θ : SeparableClosure ℚ) ^ 2 = ((ℓ₁ * ℓ₂ : ℕ) : SeparableClosure ℚ) ∧
        IntermediateField.adjoin ℚ {(θ : SeparableClosure ℚ)} = E₂) ∧
      Module.finrank ℚ E₂ = 2 ∧
      (let _ : NumberField E₂ := NumberField.of_module_finite ℚ E₂
       (∀ v : NumberField.InfinitePlace E₂, v.IsReal) ∧
       ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 E₂)).ncard = 2 ∧
       ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 E₂)).ncard = 2 ∧
       (∀ p : ℕ, p.Prime → p ≠ ℓ₁ → p ≠ ℓ₂ →
         _root_.Algebra.IsUnramifiedIn (𝓞 E₂) (Ideal.span {(p : ℤ)})) ∧
       (∀ p ∈ ({ℓ₁, ℓ₂} : Finset ℕ),
         ¬ _root_.Algebra.IsUnramifiedIn (𝓞 E₂) (Ideal.span {(p : ℤ)}) ∧
         ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 E₂))
           [w.asIdeal.LiesOver v.asIdeal],
           v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
           w.asIdeal.ramificationIdx ℤ = 2 ∧ w.asIdeal.inertiaDeg ℤ = 1 ∧
           Module.finrank (v.adicCompletion ℚ) (w.adicCompletion E₂) = 2)) := by
  obtain ⟨ℓ₁, hgt₁, hp₁, h8₁, h3₁⟩ :=
    exists_prime_gt_mod_eight_and_three (max (B.sup id) 3) hε
  obtain ⟨ℓ₂, hgt₂, hp₂, h8₂, h3₂⟩ :=
    exists_prime_gt_mod_eight_and_three ℓ₁ hε
  have hne : ℓ₁ ≠ ℓ₂ := hgt₂.ne
  have hℓ₁3 : 3 < ℓ₁ := (le_max_right _ _).trans_lt hgt₁
  have hℓ₂3 : 3 < ℓ₂ := hℓ₁3.trans hgt₂
  have hℓ₁B : ℓ₁ ∉ B := fun h ↦
    ((Finset.le_sup (f := id) h).trans (le_max_left _ _)).not_gt hgt₁
  have hℓ₂B : ℓ₂ ∉ B := fun h ↦
    ((Finset.le_sup (f := id) h).trans (le_max_left _ 3)).not_gt (hgt₁.trans hgt₂)
  set d : ℤ := ((ℓ₁ * ℓ₂ : ℕ) : ℤ)
  have hd8 : d % 8 = 1 := by
    have hnat : (ℓ₁ * ℓ₂) % 8 = 1 := by
      rw [Nat.mul_mod, h8₁, h8₂]
      rcases hε with rfl | rfl <;> decide
    change (((ℓ₁ * ℓ₂ : ℕ) : ℤ)) % ((8 : ℕ) : ℤ) = ((1 : ℕ) : ℤ)
    exact_mod_cast hnat
  have hd4 : d % 4 = 1 := by omega
  have hd3 : d % 3 = 1 := by
    have hnat : (ℓ₁ * ℓ₂) % 3 = 1 := by rw [Nat.mul_mod, h3₁, h3₂]
    change (((ℓ₁ * ℓ₂ : ℕ) : ℤ)) % ((3 : ℕ) : ℤ) = ((1 : ℕ) : ℤ)
    exact_mod_cast hnat
  have hsf : Squarefree d := squarefree_mul_distinct_primes hp₁ hp₂ hne
  have hnsq : ¬ IsSquare ((d : ℤ) : ℚ) := not_isSquare_rat_mul_distinct_primes hp₁ hp₂ hne
  have hd_ne : ((d : ℚ) : SeparableClosure ℚ) ≠ 0 := by
    have hd0 : (d : ℚ) ≠ 0 := by simp [d, hp₁.ne_zero, hp₂.ne_zero]
    exact_mod_cast hd0
  obtain ⟨θ₀, hθ₀⟩ := IsSepClosed.exists_root
    (X ^ 2 - C ((d : ℚ) : SeparableClosure ℚ))
    (by rw [degree_X_pow_sub_C two_pos]; decide)
    (Polynomial.separable_X_pow_sub_C _ (by norm_num) hd_ne)
  have hθ₀_sq : θ₀ ^ 2 = ((ℓ₁ * ℓ₂ : ℕ) : SeparableClosure ℚ) := by
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hθ₀
    simpa [d] using hθ₀
  let root : Unit → SeparableClosure ℚ := fun _ ↦ θ₀
  have hroot : ∀ i : Unit, root i ^ 2 = algebraMap ℚ (SeparableClosure ℚ) (d : ℚ) :=
    fun _ ↦ by simpa [root, d] using hθ₀_sq
  let E₂ : IntermediateField ℚ (SeparableClosure ℚ) :=
    IntermediateField.adjoin ℚ (Set.range root)
  have hE₂_eq : IntermediateField.adjoin ℚ {θ₀} = E₂ := by
    simp [E₂, root]
  have _ : FiniteDimensional ℚ E₂ := TauCeti.Multiquadratic.finiteDimensional_adjoin_range hroot
  have _ : IsGalois ℚ E₂ := TauCeti.Multiquadratic.isGalois hroot
  let _ : NumberField E₂ := NumberField.of_module_finite ℚ E₂
  let θE : E₂ := ⟨θ₀, hE₂_eq ▸ IntermediateField.mem_adjoin_simple_self ℚ θ₀⟩
  have hθE_sq : (θE : E₂) ^ 2 = algebraMap ℤ E₂ d := by
    apply Subtype.ext
    simpa [θE, d] using hθ₀_sq
  let θ_int : 𝓞 E₂ := NumberField.integralSqrt hθE_sq
  have hmin : minpoly ℤ θ_int = X ^ 2 - C d := NumberField.minpoly_integralSqrt hθE_sq hnsq
  have hgen : Algebra.adjoin ℚ {(θ_int : E₂)} = ⊤ := by
    have hadj : IntermediateField.adjoin ℚ {(θ_int : E₂)} = ⊤ := by
      apply IntermediateField.map_injective E₂.val
      have hθ_coe : E₂.val (θ_int : E₂) = θ₀ :=
        congrArg E₂.val (NumberField.algebraMap_integralSqrt hθE_sq)
      rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
        IntermediateField.fieldRange_val, hθ_coe, hE₂_eq]
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _), hadj, IntermediateField.top_toSubalgebra]
  have hfinrank : Module.finrank ℚ E₂ = 2 := NumberField.finrank_rat_eq_two hmin hgen
  have hreal : ∀ v : NumberField.InfinitePlace E₂, v.IsReal :=
    (NumberField.isTotallyReal_iff (K := E₂)).mp
      (NumberField.isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen (by positivity))
  have hsplit2 : ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 E₂)).ncard = 2 := by
    rw [← hfinrank]
    exact (NumberField.ncard_primesOver_two_eq_finrank_iff_of_mod_four_eq_one hmin hgen hd4).mpr hd8
  have hsplit3 : ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 E₂)).ncard = 2 := by
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hndvd3 : ¬ ((3 : ℕ) : ℤ) ∣ d := by
      intro hdvd
      have hdvd' : 3 ∣ ℓ₁ * ℓ₂ := Int.natCast_dvd_natCast.mp hdvd
      omega
    rw [← hfinrank]
    have hiff := NumberField.ncard_primesOver_quadratic_iff (p := 3) hmin hgen (by decide) hndvd3
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, hiff,
      legendreSym.eq_one_iff 3 (by rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hndvd3)]
    refine ⟨1, ?_⟩
    have hd3z : (d : ZMod 3) = 1 := by
      rw [show d = 3 * (d / 3) + 1 by omega]
      push_cast
      have h30 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
      rw [h30, zero_mul, zero_add]
    simp [hd3z]
  have hunr : ∀ p : ℕ, p.Prime → p ≠ ℓ₁ → p ≠ ℓ₂ →
      _root_.Algebra.IsUnramifiedIn (𝓞 E₂) (Ideal.span {(p : ℤ)}) := by
    intro p hp hp1 hp2
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact (TauCeti.Multiquadratic.isUnramifiedIn_two_iff_mod_four_eq_one hmin hgen hsf).mpr hd4
    · have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hpnot2 : ¬ (p : ℤ) ∣ 2 := by
        intro h
        have h2 : p ∣ 2 := Int.natCast_dvd_natCast.mp h
        rcases (Nat.dvd_prime Nat.prime_two).mp h2 with rfl | rfl
        · exact hp.ne_one rfl
        · simp at hodd
      rw [TauCeti.Multiquadratic.isUnramifiedIn_iff_not_dvd_of_not_dvd_two hmin hgen hsf hpz hpnot2]
      intro hdvd
      have hdvd' : p ∣ ℓ₁ * ℓ₂ := Int.natCast_dvd_natCast.mp hdvd
      rcases hp.dvd_mul.mp hdvd' with h | h
      · exact hp1 ((Nat.prime_dvd_prime_iff_eq hp hp₁).mp h)
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp hp₂).mp h)
  refine ⟨ℓ₁, ℓ₂, E₂, inferInstance, inferInstance, hp₁, hp₂, hne, hℓ₁3, hℓ₂3, hℓ₁B, hℓ₂B,
    h8₁, h8₂, h3₁, h3₂, ⟨θE, hθ₀_sq, hE₂_eq⟩, hfinrank, hreal, hsplit2, hsplit3, hunr, ?_⟩
  intro p hp_mem
  have hp_cases : p = ℓ₁ ∨ p = ℓ₂ := by simpa using hp_mem
  have hp : p.Prime := by rcases hp_cases with rfl | rfl <;> assumption
  have hp_gt3 : 3 < p := by rcases hp_cases with rfl | rfl <;> assumption
  have hpdvd : (p : ℤ) ∣ d := by
    change (p : ℤ) ∣ (ℓ₁ * ℓ₂ : ℕ)
    exact Int.natCast_dvd_natCast.mpr
      (by rcases hp_cases with rfl | rfl; exacts [dvd_mul_right _ _, dvd_mul_left _ _])
  have hpnot2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have h2 : p ∣ 2 := Int.natCast_dvd_natCast.mp h
    have := Nat.le_of_dvd two_pos h2
    omega
  have hnot_unr : ¬ _root_.Algebra.IsUnramifiedIn (𝓞 E₂) (Ideal.span {(p : ℤ)}) := by
    rw [TauCeti.Multiquadratic.isUnramifiedIn_iff_not_dvd_of_not_dvd_two
        hmin hgen hsf (Nat.prime_iff_prime_int.mp hp) hpnot2, not_not]
    exact hpdvd
  have hram_mem : p ∈ NumberField.ramifiedPrimes E₂ :=
    NumberField.mem_ramifiedPrimes_iff.mpr ⟨hp, hnot_unr⟩
  refine ⟨hnot_unr, fun v w _ hv ↦ ?_⟩
  have _ : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hv
  have _ : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    Ideal.LiesOver.trans w.asIdeal v.asIdeal (Ideal.span {(p : ℤ)})
  have he2 : w.asIdeal.ramificationIdx ℤ = 2 :=
    NumberField.ramificationIdx_eq_two_of_mem_ramifiedPrimes hfinrank hram_mem w.asIdeal
  have hf1 : w.asIdeal.inertiaDeg ℤ = 1 :=
    NumberField.inertiaDeg_eq_one_of_mem_ramifiedPrimes hfinrank hram_mem w.asIdeal
  have _ : Finite (𝓞 E₂ ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have hloc : Module.finrank (v.adicCompletion ℚ) (w.adicCompletion E₂) = 2 := by
    rw [HeightOneSpectrum.finrank_adicCompletion v w,
      Ideal.ramificationIdx_ringOfIntegers_rat_eq_int,
      Ideal.inertiaDeg_ringOfIntegers_rat_eq_int, he2, hf1, mul_one]
  exact ⟨he2, hf1, hloc⟩

/-! ### 2. Narrow Ray-Class + Chebotarev Principal Generator Lemma -/

/-- **Narrow ray-class and Chebotarev principal generator existence**: given a nonzero totally
positive algebraic integer `c₀ : 𝓞 E`, nonzero ideals `I₀ ∣ (c₀)` and `M₀` coprime to `(c₀)`, and a
finite set `S_bad : Finset ℕ` of excluded rational primes, there exist a nonzero totally positive
`β : 𝓞 E` congruent to `c₀` modulo `M₀` and a prime ideal `𝔮` of `𝓞 E` prime to `I₀`, `M₀`, and
`S_bad` such that `(β) = I₀ * 𝔮`. -/
theorem exists_totallyPositive_generator_mul_prime
    {E : Type} [Field E] [NumberField E]
    {c₀ : 𝓞 E} (hc₀ : c₀ ≠ 0) (hc₀_pos : NumberField.IsTotallyPositive (c₀ : E))
    {I₀ M₀ : Ideal (𝓞 E)} (hM₀ : M₀ ≠ ⊥) (hI₀ : I₀ ≠ ⊥) (hdvd : I₀ ∣ Ideal.span {c₀})
    (hcop : Ideal.span {c₀} ⊔ M₀ = ⊤) (S_bad : Finset ℕ) :
    ∃ (β : 𝓞 E) (𝔮 : HeightOneSpectrum (𝓞 E)),
      β ≠ 0 ∧ NumberField.IsTotallyPositive (β : E) ∧ β - c₀ ∈ M₀ ∧
      ¬ 𝔮.asIdeal ∣ I₀ ∧ ¬ 𝔮.asIdeal ∣ M₀ ∧
      (∀ p ∈ S_bad, ¬ 𝔮.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) ∧
      Ideal.span {β} = I₀ * 𝔮.asIdeal := by
  classical
  obtain ⟨J, hJ_eq⟩ := hdvd
  have hspan_ne : Ideal.span {c₀} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hc₀
  have hJ_ne : J ≠ ⊥ := fun h ↦ hspan_ne (by rw [hJ_eq, h, Ideal.mul_bot])
  let 𝔪 : TauCeti.GlobalNumberFields.Modulus E :=
    ⟨M₀, hM₀, (Set.finite_univ (α := {w : NumberField.InfinitePlace E // w.IsReal})).toFinset⟩
  have h𝔪_inf : ∀ w : {w : NumberField.InfinitePlace E // w.IsReal}, w ∈ 𝔪.infinitePart :=
    fun w ↦ (Set.Finite.mem_toFinset _).mpr (Set.mem_univ w)
  have hJ_cop : 𝔪.IsCoprimeTo J := by
    rw [TauCeti.GlobalNumberFields.Modulus.isCoprimeTo_iff]
    refine ⟨hJ_ne, fun v hv hvJ ↦ v.isPrime.ne_top (top_le_iff.mp ?_)⟩
    rw [← hcop]
    exact sup_le (Ideal.le_of_dvd (hvJ.trans ⟨I₀, by rw [hJ_eq, mul_comm]⟩))
      (Ideal.le_of_dvd ((TauCeti.GlobalNumberFields.Modulus.mem_support_iff 𝔪 v).mp hv))
  let J_p : TauCeti.GlobalNumberFields.integralIdealsPrimeTo 𝔪 :=
    ⟨J, TauCeti.GlobalNumberFields.Modulus.mem_integralIdealsPrimeTo.mpr hJ_cop⟩
  set L := TauCeti.ClassFieldTheory.rayClassField 𝔪
  let gJ : L ≃ₐ[E] L :=
    TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪 (TauCeti.GlobalNumberFields.idealClass 𝔪 J_p)
  have hinf := NumberField.Chebotarev.infinite_frobeniusPrimeSet E L (ConjClasses.mk gJ)
  have hex_fin : {v : HeightOneSpectrum (𝓞 E) |
      v ∈ 𝔪.support ∨ v.asIdeal ∣ I₀ ∨ ∃ p ∈ S_bad, p ≠ 0 ∧ (p : 𝓞 E) ∈ v.asIdeal}.Finite := by
    have hfin_bad :
        (⋃ p ∈ S_bad.filter (· ≠ 0),
          {v : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∈ v.asIdeal}).Finite := by
      refine (S_bad.filter (· ≠ 0)).finite_toSet.biUnion fun p hp ↦ ?_
      have hp_ne : p ≠ 0 := (Finset.mem_filter.mp hp).2
      have hp0 : (p : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
      have hne : Ideal.span {(p : 𝓞 E)} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hp0
      refine (Ideal.finite_factors hne).subset fun v hv ↦ ?_
      have hv' : (p : 𝓞 E) ∈ v.asIdeal := hv
      exact Ideal.dvd_span_singleton.mpr hv'
    refine (𝔪.support.finite_toSet.union ((Ideal.finite_factors hI₀).union hfin_bad)).subset ?_
    rintro v (hv | hv | ⟨p, hp, hp0, hvp⟩)
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hp, hp0⟩) hvp))
  obtain ⟨𝔮, h𝔮_frob, h𝔮_not⟩ := (hinf.sdiff hex_fin).nonempty
  simp only [Set.mem_ofPred_eq, not_or, not_exists, not_and] at h𝔮_not
  obtain ⟨h𝔮_supp, h𝔮_I₀, h𝔮_bad⟩ := h𝔮_not
  have h𝔮_M₀ : ¬ 𝔮.asIdeal ∣ M₀ := fun h ↦
    h𝔮_supp ((TauCeti.GlobalNumberFields.Modulus.mem_support_iff 𝔪 𝔮).mpr h)
  have h𝔮_cop : 𝔪.IsCoprimeTo 𝔮.asIdeal := by
    rw [TauCeti.GlobalNumberFields.Modulus.isCoprimeTo_iff]
    refine ⟨𝔮.ne_bot, fun v hv hdvd ↦ h𝔮_supp ?_⟩
    exact HeightOneSpectrum.ext (𝔮.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hdvd)) ▸ hv
  let Q_p : TauCeti.GlobalNumberFields.integralIdealsPrimeTo 𝔪 :=
    ⟨𝔮.asIdeal, TauCeti.GlobalNumberFields.Modulus.mem_integralIdealsPrimeTo.mpr h𝔮_cop⟩
  have _ : (Q_p : Ideal (𝓞 E)).IsMaximal := 𝔮.isMaximal
  obtain ⟨hur, hartin⟩ := NumberField.Chebotarev.mem_frobeniusPrimeSet_iff.mp h𝔮_frob
  have hconj : ConjClasses.mk (TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪
      (TauCeti.GlobalNumberFields.idealClass 𝔪 Q_p)) = ConjClasses.mk gJ := by
    rw [TauCeti.ClassFieldTheory.rayClassArtinEquiv_apply,
      TauCeti.ClassFieldTheory.rayClassArtinMap_idealClass _ Q_p hur]
    exact hartin
  have hisConj : IsConj (TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪
      (TauCeti.GlobalNumberFields.idealClass 𝔪 Q_p)) gJ :=
    ConjClasses.mk_eq_mk_iff_isConj.mp hconj
  obtain ⟨u, hu⟩ := isConj_iff.mp hisConj
  have hgal_eq : TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪
      (TauCeti.GlobalNumberFields.idealClass 𝔪 Q_p) = gJ := by
    have hcomm : IsAbelianGalois E L := inferInstance
    have hc : u * TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪
        (TauCeti.GlobalNumberFields.idealClass 𝔪 Q_p) =
        TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪
        (TauCeti.GlobalNumberFields.idealClass 𝔪 Q_p) * u :=
      IsMulCommutative.is_comm.comm _ _
    rw [← hu, hc, mul_assoc, mul_inv_cancel, mul_one]
  have hcl_eq : TauCeti.GlobalNumberFields.idealClass 𝔪 Q_p =
      TauCeti.GlobalNumberFields.idealClass 𝔪 J_p :=
    (TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪).injective hgal_eq
  let U_Q := TauCeti.NumberFieldArithmetic.integralIdealsAwayHom E 𝔪.support Q_p
  let U_J := TauCeti.NumberFieldArithmetic.integralIdealsAwayHom E 𝔪.support J_p
  have hray_one : TauCeti.GlobalNumberFields.rayClassMk 𝔪 (U_Q * U_J⁻¹) = 1 := by
    rw [map_mul, map_inv, ← TauCeti.GlobalNumberFields.idealClass_apply,
      ← TauCeti.GlobalNumberFields.idealClass_apply, hcl_eq, mul_inv_cancel]
  obtain ⟨x, hx_congr, hx_prin⟩ := TauCeti.GlobalNumberFields.mem_ray_iff.mp
    ((TauCeti.GlobalNumberFields.rayClassMk_eq_one_iff).mp hray_one)
  have hc₀E_ne : (c₀ : E) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hc₀
  have hxJ : FractionalIdeal.spanSingleton (𝓞 E)⁰ (x : E) * (J : FractionalIdeal (𝓞 E)⁰ E) =
      (𝔮.asIdeal : FractionalIdeal (𝓞 E)⁰ E) := by
    have hval := congrArg Units.val hx_prin
    simp only [coe_toPrincipalIdeal, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul] at hval
    have hUQ : ((U_Q : (FractionalIdeal (𝓞 E)⁰ E)ˣ) : FractionalIdeal (𝓞 E)⁰ E) =
        (𝔮.asIdeal : FractionalIdeal (𝓞 E)⁰ E) := by
      simp [U_Q, Q_p]
    have hUJ : ((U_J : (FractionalIdeal (𝓞 E)⁰ E)ˣ) : FractionalIdeal (𝓞 E)⁰ E) =
        (J : FractionalIdeal (𝓞 E)⁰ E) :=
      TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support J_p
    have hinv : ((U_J⁻¹ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) : FractionalIdeal (𝓞 E)⁰ E) *
        (J : FractionalIdeal (𝓞 E)⁰ E) = 1 := by
      rw [← hUJ, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc FractionalIdeal.spanSingleton (𝓞 E)⁰ (x : E) * (J : FractionalIdeal (𝓞 E)⁰ E)
        = ((U_Q : (FractionalIdeal (𝓞 E)⁰ E)ˣ) : FractionalIdeal (𝓞 E)⁰ E) *
            (((U_J : (FractionalIdeal (𝓞 E)⁰ E)ˣ)⁻¹ : _) *
            (J : FractionalIdeal (𝓞 E)⁰ E)) := by rw [hval, mul_assoc]
      _ = (𝔮.asIdeal : FractionalIdeal (𝓞 E)⁰ E) := by
          rw [hUQ, hinv, mul_one]
  have hspan_βE : FractionalIdeal.spanSingleton (𝓞 E)⁰ ((c₀ : E) * (x : E)) =
      ((I₀ * 𝔮.asIdeal : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) := by
    have hc₀_frac : FractionalIdeal.spanSingleton (𝓞 E)⁰ (c₀ : E) =
        ((I₀ : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) * (J : FractionalIdeal (𝓞 E)⁰ E) := by
      rw [← FractionalIdeal.coeIdeal_mul, ← hJ_eq, FractionalIdeal.coeIdeal_span_singleton]
    calc FractionalIdeal.spanSingleton (𝓞 E)⁰ ((c₀ : E) * (x : E))
        = FractionalIdeal.spanSingleton (𝓞 E)⁰ (c₀ : E) *
            FractionalIdeal.spanSingleton (𝓞 E)⁰ (x : E) := by rw [map_mul]
      _ = (I₀ : FractionalIdeal (𝓞 E)⁰ E) *
            (FractionalIdeal.spanSingleton (𝓞 E)⁰ (x : E) * (J : FractionalIdeal (𝓞 E)⁰ E)) := by
          rw [hc₀_frac]; ring
      _ = ((I₀ * 𝔮.asIdeal : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) := by
          rw [hxJ, FractionalIdeal.coeIdeal_mul]
  obtain ⟨β, -, hβ_eq⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 E)⁰).mp
    (hspan_βE ▸ FractionalIdeal.mem_spanSingleton_self (𝓞 E)⁰ ((c₀ : E) * (x : E)))
  have hβ_coe : (β : E) = (c₀ : E) * (x : E) := hβ_eq
  have hβ_ne : β ≠ 0 := by
    rw [← NumberField.RingOfIntegers.coe_ne_zero_iff (K := E)]
    change (β : E) ≠ 0
    rw [hβ_coe]
    exact mul_ne_zero hc₀E_ne x.ne_zero
  have hx_pos : NumberField.IsTotallyPositive (x : E) :=
    NumberField.isTotallyPositive_iff.mpr fun w hw ↦ hx_congr.pos (h𝔪_inf ⟨w, hw⟩)
  have hβ_pos : NumberField.IsTotallyPositive (β : E) := by
    rw [hβ_coe]; exact hc₀_pos.mul hx_pos
  have hβ_congr : β - c₀ ∈ M₀ := by
    refine 𝔪.mem_finitePart_of_forall_mem_pow_exponent fun v hv ↦ ?_
    rw [← Ideal.dvd_span_singleton, ← v.intValuation_le_pow_iff_dvd,
      ← v.valuation_of_algebraMap (K := E)]
    have hsub : ((β - c₀ : 𝓞 E) : E) = (c₀ : E) * ((x : E) - 1) := by
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_sub,
        ← NumberField.RingOfIntegers.coe_eq_algebraMap,
        ← NumberField.RingOfIntegers.coe_eq_algebraMap, hβ_coe]
      ring
    change v.valuation E ((β - c₀ : 𝓞 E) : E) ≤ WithZero.exp (-(𝔪.exponent v : ℤ))
    rw [hsub, map_mul]
    calc v.valuation E (c₀ : E) * v.valuation E ((x : E) - 1)
        ≤ 1 * WithZero.exp (-(𝔪.exponent v : ℤ)) :=
          mul_le_mul' (v.valuation_le_one c₀) (hx_congr.valuation_sub_one_le hv)
      _ = WithZero.exp (-(𝔪.exponent v : ℤ)) := one_mul _
  have hβ_span : Ideal.span {β} = I₀ * 𝔮.asIdeal := by
    apply (FractionalIdeal.coeIdeal_inj (K := E)).mp
    rw [FractionalIdeal.coeIdeal_span_singleton, ← NumberField.RingOfIntegers.coe_eq_algebraMap,
      hβ_coe, hspan_βE]
  refine ⟨β, 𝔮, hβ_ne, hβ_pos, hβ_congr, h𝔮_I₀, h𝔮_M₀, fun p hp hover ↦ ?_, hβ_span⟩
  by_cases hp0 : p = 0
  · subst hp0
    have hbot : Ideal.under ℤ 𝔮.asIdeal = ⊥ := by
      rw [← hover.over]
      simp
    exact (Ideal.under_ne_bot ℤ 𝔮.ne_bot) hbot
  · have hmem := (Ideal.mem_of_liesOver 𝔮.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.mem_span_singleton_self _)
    exact h𝔮_bad p hp hp0 (by simpa using hmem)

end TauCeti.Algebra.SchacherSonnProof
