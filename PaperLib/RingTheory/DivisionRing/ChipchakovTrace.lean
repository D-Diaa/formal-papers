module

public import PaperLib.Algebra.CentralSimple.ReducedCharpoly
public import PaperLib.Algebra.DivisionRing.LocallyBoundedDegree

import PaperLib.RingTheory.DivisionRing.GenericMinpolyLift
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Algebra.CentralSimple.MaximalSubfield.Separable
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic

/-!
# Trace Additivity, Degree Domination, and Prime-Power Bounds in Division Algebras

In a finite-dimensional central division `K`-algebra `D` of degree `d = deg K D` over an arbitrary
field `K`, every element `x : D` generates a subfield `K[x]` of dimension `[K[x] : K] ∣ d`, and the
reduced trace satisfies `reducedTrace K D x = (d / [K[x] : K]) • elementTrace K x`. Together with
the existence of a separable maximal subfield, this gives an unconditional proof under standard Lean
axioms of degree domination and weighted element-trace additivity in every finite-dimensional
central division algebra.

For an arbitrary (possibly infinite-dimensional or non-central) division `K`-algebra `D` of locally
bounded degree over an infinite field `K`, we prove unconditionally under standard Lean axioms
Chipchakov's local degree-domination theorem and weighted element-trace additivity theorem
(Chipchakov 1993, Propositions 3.1 and 3.2), together with their finite-family corollaries. The
proof works uniformly in all characteristics by constructing a monic polynomial `F ∈ K[T][Y]`
annihilating `x + T • y ∈ D[T]` via determinant minors, adjugate divisibility bounds, and
Weierstrass/Hensel lifting modulo powers of irreducibles in `K[T]`.

We also prove an unconditional prime-power bound on minimal-polynomial degrees in any
finite-dimensional division `K`-algebra, and establish via Eisenstein polynomials over `ℚ` that the
centrality assumption is sharp for infinite-dimensional division algebras of locally bounded degree
over number fields, using `AlgebraicClosure ℚ`.

## Main results

In `namespace PaperLib.RingTheory.DivisionRing`:
- `finrank_adjoin_dvd_deg_and_reducedTrace_eq`:
  in a finite-dimensional central division `K`-algebra `D`, every `x : D` satisfies
  `[K[x] : K] ∣ deg K D` and `reducedTrace K D x = (deg K D / [K[x] : K]) • elementTrace K x`.
- `exists_finrank_adjoin_eq_deg_and_elementTrace_add_of_finiteDimensional`:
  simultaneous degree domination and weighted element-trace additivity in any finite-dimensional
  central division `K`-algebra via a primitive element of a separable maximal subfield.
- `pow_prime_not_dvd_natDegree_minpoly_of_finiteDimensional` and
  `exists_pow_prime_not_dvd_natDegree_minpoly_of_finiteDimensional`:
  uniform prime-power non-divisibility bound for minimal-polynomial degrees in any
  finite-dimensional division `K`-algebra.
- `isLocallyBoundedDegree_rat_algebraicClosure` and
  `exists_natDegree_minpoly_eq_pow_prime_algebraicClosure_rat`:
  `AlgebraicClosure ℚ` has locally bounded degree over `ℚ` yet contains elements of minimal
  polynomial degree `p ^ (k + 1)` for every prime `p` and every `k : ℕ`, showing centrality cannot
  be omitted in uniform prime-power degree bounds over number fields.
- `exists_finrank_adjoin_dvd_of_isLocallyBoundedDegree` and `exists_finrank_adjoin_dvd_finset`:
  Chipchakov's local degree-domination theorem (Proposition 3.1) and its finite-family corollary
  for division `K`-algebras of locally bounded degree over an infinite field `K`.
- `exists_finrank_adjoin_dvd_and_elementTrace_add` and
  `exists_finrank_adjoin_dvd_and_elementTrace_sum`:
  Chipchakov's weighted element-trace additivity theorem (Proposition 3.2) and its finite-sum
  corollary for division `K`-algebras of locally bounded degree over an infinite field `K`.

## References

- I. D. Chipchakov, *On the classification of central division algebras of linearly bounded degree
  over global fields and local fields*, J. Algebra **160** (1993), no. 2, 342–379.
  DOI: 10.1006/jabr.1993.1191.
- P. M. Cohn, *Skew Fields*, Encyclopedia of Mathematics and its Applications **57**, Cambridge
  University Press, 1995. DOI: 10.1017/CBO9781139087193.
- T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics
  **131**, Springer, 2001. DOI: 10.1007/978-1-4419-8616-0.

## Tags

division ring, central simple algebra, reduced trace, minimal polynomial, locally bounded degree,
Eisenstein criterion, Hensel lifting
-/

public section

open Polynomial

universe u v

namespace PaperLib.RingTheory.DivisionRing

/-- In any finite-dimensional central division `K`-algebra `D` over an arbitrary field `K`, every
element `x : D` satisfies `[K[x] : K] ∣ deg K D` and
`reducedTrace K D x = (deg K D / [K[x] : K]) • elementTrace K x`. -/
theorem finrank_adjoin_dvd_deg_and_reducedTrace_eq
    {K : Type u} {D : Type v} [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (x : D) :
    Module.finrank K (Algebra.adjoin K ({x} : Set D)) ∣ TauCeti.Algebra.deg K D ∧
      TauCeti.Algebra.reducedTrace K D x =
        (TauCeti.Algebra.deg K D / Module.finrank K (Algebra.adjoin K ({x} : Set D))) •
          Algebra.elementTrace K x := by
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  let B : Subalgebra K D := Algebra.adjoin K ({x} : Set D)
  have : IsMulCommutative B :=
    ⟨⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
      have hu' : u ∈ (aeval x : K[X] →ₐ[K] D).range := by
        rwa [← Algebra.adjoin_singleton_eq_range_aeval]
      have hv' : v ∈ (aeval x : K[X] →ₐ[K] D).range := by
        rwa [← Algebra.adjoin_singleton_eq_range_aeval]
      obtain ⟨p, rfl⟩ := hu'
      obtain ⟨q, rfl⟩ := hv'
      exact Subtype.ext
        (by rw [Subalgebra.coe_mul, Subalgebra.coe_mul, ← map_mul, mul_comm p q, map_mul])⟩⟩
  have hfield : IsField B := IsField.of_isDomain_of_finite K B
  let _ : Field B := hfield.toField
  let x₀ : B := ⟨x, Algebra.self_mem_adjoin_singleton K x⟩
  have hmin : minpoly K x₀ = minpoly K x :=
    (minpoly.algHom_eq B.val Subtype.coe_injective x₀).symm
  have hdvd : Module.finrank K B ∣ TauCeti.Algebra.deg K D :=
    TauCeti.Algebra.finrank_dvd_deg_of_algHom K B.val
  refine ⟨hdvd, ?_⟩
  have hred_char :
      TauCeti.Algebra.reducedCharpoly K x =
        (minpoly K x) ^ (TauCeti.Algebra.deg K D / (minpoly K x).natDegree) := by
    have hsub := TauCeti.Algebra.reducedCharpoly_algHom_subfield_minpoly K B.val x₀
    simpa [x₀, hmin] using hsub
  rw [TauCeti.Algebra.reducedTrace_eq_neg_nextCoeff_reducedCharpoly, hred_char,
    (minpoly.monic hx).nextCoeff_pow, ← smul_neg, ← Algebra.elementTrace_eq_neg_nextCoeff K x,
    Algebra.finrank_adjoin_singleton_eq_natDegree_minpoly K x]

/-- In any finite-dimensional central division `K`-algebra `D` over an arbitrary field `K`, there
exists an element `θ : D` generating a separable maximal subfield of dimension
`[K[θ] : K] = deg K D` that simultaneously witnesses degree domination and weighted element-trace
additivity for all pairs `θ₁, θ₂ : D`. -/
theorem exists_finrank_adjoin_eq_deg_and_elementTrace_add_of_finiteDimensional
    {K : Type u} {D : Type v} [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] :
    ∃ θ : D,
      Module.finrank K (Algebra.adjoin K ({θ} : Set D)) = TauCeti.Algebra.deg K D ∧
      ∀ θ₁ θ₂ : D,
        Module.finrank K (Algebra.adjoin K ({θ₁} : Set D)) ∣
          Module.finrank K (Algebra.adjoin K ({θ} : Set D)) ∧
        Module.finrank K (Algebra.adjoin K ({θ₂} : Set D)) ∣
          Module.finrank K (Algebra.adjoin K ({θ} : Set D)) ∧
        Module.finrank K (Algebra.adjoin K ({θ₁ + θ₂} : Set D)) ∣
          Module.finrank K (Algebra.adjoin K ({θ} : Set D)) ∧
        (Module.finrank K (Algebra.adjoin K ({θ} : Set D)) /
            Module.finrank K (Algebra.adjoin K ({θ₁} : Set D))) •
          Algebra.elementTrace K θ₁ +
        (Module.finrank K (Algebra.adjoin K ({θ} : Set D)) /
            Module.finrank K (Algebra.adjoin K ({θ₂} : Set D))) •
          Algebra.elementTrace K θ₂ =
        (Module.finrank K (Algebra.adjoin K ({θ} : Set D)) /
            Module.finrank K (Algebra.adjoin K ({θ₁ + θ₂} : Set D))) •
          Algebra.elementTrace K (θ₁ + θ₂) := by
  obtain ⟨L, hFieldL, hAlgL, j, hFinL, hSepL, hdegL, _⟩ :=
    TauCeti.Algebra.exists_isSplittingField_isSeparable_finrank_eq_deg K D
  let _ : Field L := hFieldL
  let _ : Algebra K L := hAlgL
  obtain ⟨α₀, hprim⟩ := Field.exists_primitive_element K L
  let θ : D := j α₀
  have hθ_deg : Module.finrank K (Algebra.adjoin K ({θ} : Set D)) = TauCeti.Algebra.deg K D := by
    rw [Algebra.finrank_adjoin_singleton_eq_natDegree_minpoly K θ,
      minpoly.algHom_eq j j.injective α₀,
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α₀), hprim,
      (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv.finrank_eq, hdegL]
  refine ⟨θ, hθ_deg, fun θ₁ θ₂ ↦ ?_⟩
  obtain ⟨hd₁, htr₁⟩ := finrank_adjoin_dvd_deg_and_reducedTrace_eq (K := K) θ₁
  obtain ⟨hd₂, htr₂⟩ := finrank_adjoin_dvd_deg_and_reducedTrace_eq (K := K) θ₂
  obtain ⟨hd₁₂, htr₁₂⟩ := finrank_adjoin_dvd_deg_and_reducedTrace_eq (K := K) (θ₁ + θ₂)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [hθ_deg]
  · rwa [hθ_deg]
  · rwa [hθ_deg]
  · rw [hθ_deg, ← htr₁, ← htr₂, ← htr₁₂, ← map_add]

/-- In any finite-dimensional division `K`-algebra `D`, no element `ρ : D` has minimal-polynomial
degree divisible by `p ^ (finrank K D + 1)` for any prime `p`. -/
theorem pow_prime_not_dvd_natDegree_minpoly_of_finiteDimensional
    {K : Type u} {D : Type v} [Field K] [DivisionRing D] [Algebra K D] [FiniteDimensional K D]
    {p : ℕ} (hp : p.Prime) (ρ : D) :
    ¬ (p ^ (Module.finrank K D + 1) ∣ (minpoly K ρ).natDegree) := by
  intro hdvd
  have hpos : 0 < (minpoly K ρ).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral ρ)
  have hle : (minpoly K ρ).natDegree ≤ Module.finrank K D := by
    rw [← Algebra.finrank_adjoin_singleton_eq_natDegree_minpoly K ρ]
    exact Submodule.finrank_le (Algebra.adjoin K ({ρ} : Set D)).toSubmodule
  have hlt : Module.finrank K D < p ^ (Module.finrank K D + 1) :=
    (Nat.lt_succ_self _).trans_le (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt))
  exact not_lt_of_ge (Nat.le_of_dvd hpos hdvd) (hle.trans_lt hlt)

/-- Existential form of the prime-power minimal-polynomial degree bound for finite-dimensional
division `K`-algebras. -/
theorem exists_pow_prime_not_dvd_natDegree_minpoly_of_finiteDimensional
    {K : Type u} {D : Type v} [Field K] [DivisionRing D] [Algebra K D] [FiniteDimensional K D]
    {p : ℕ} (hp : p.Prime) :
    ∃ k : ℕ, ∀ ρ : D, ¬ (p ^ (k + 1) ∣ (minpoly K ρ).natDegree) :=
  ⟨Module.finrank K D, pow_prime_not_dvd_natDegree_minpoly_of_finiteDimensional hp⟩

/-- `AlgebraicClosure ℚ` is a division `ℚ`-algebra of locally bounded degree over `ℚ`. -/
theorem isLocallyBoundedDegree_rat_algebraicClosure :
    Algebra.IsLocallyBoundedDegree ℚ (AlgebraicClosure ℚ) :=
  Algebra.IsLocallyBoundedDegree.of_commRing

/-- Sharpness of centrality in uniform prime-power degree bounds over number fields: although
`AlgebraicClosure ℚ` is a division `ℚ`-algebra of locally bounded degree over `ℚ`, omitting
`[Algebra.IsCentral ℚ D]` allows elements of minimal-polynomial degree `p ^ (k + 1)` for every
prime `p` and every `k : ℕ`. -/
theorem exists_natDegree_minpoly_eq_pow_prime_algebraicClosure_rat
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∃ ρ : AlgebraicClosure ℚ, (minpoly ℚ ρ).natDegree = p ^ (k + 1) := by
  let n : ℕ := p ^ (k + 1)
  have hn_pos : 0 < n := pow_pos hp.pos (k + 1)
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : P.IsPrime := Ideal.span_singleton_prime hp_int_prime.ne_zero |>.mpr hp_int_prime
  have hmem : (p : ℤ) ∈ P := Ideal.mem_span_singleton_self (p : ℤ)
  have hnotmem : (p : ℤ) ∉ P ^ 2 := by
    dsimp only [P]
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro hdvd
    have hnat : p ^ 2 ∣ p := Int.natCast_dvd_natCast.mp (by simpa [sq] using hdvd)
    exact absurd (Nat.le_of_dvd hp.pos hnat) (by nlinarith [hp.two_le])
  let fℤ : ℤ[X] := X ^ n - C (p : ℤ)
  have hf_eis : fℤ.IsEisensteinAt P := TauCeti.isEisensteinAt_X_pow_sub_C hmem hnotmem hn_pos
  have hf_monic : fℤ.Monic := Polynomial.monic_X_pow_sub_C (p : ℤ) hn_pos.ne'
  have hf_deg : fℤ.natDegree = n := Polynomial.natDegree_X_pow_sub_C (n := n) (a := (p : ℤ))
  have hf_irrℤ : Irreducible fℤ :=
    hf_eis.irreducible inferInstance hf_monic.isPrimitive (hf_deg ▸ hn_pos)
  let fℚ : ℚ[X] := fℤ.map (Int.castRingHom ℚ)
  have hf_irrℚ : Irreducible fℚ :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_monic.isPrimitive).mp
      hf_irrℤ
  have hf_monicℚ : fℚ.Monic := hf_monic.map (Int.castRingHom ℚ)
  have hf_degℚ : fℚ.natDegree = n := by rw [hf_monic.natDegree_map, hf_deg]
  have hf_degree_ne : (fℚ.map (algebraMap ℚ (AlgebraicClosure ℚ))).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ (AlgebraicClosure ℚ)).injective,
      Polynomial.degree_eq_natDegree hf_monicℚ.ne_zero, hf_degℚ]
    exact Nat.cast_ne_zero.mpr hn_pos.ne'
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root _ hf_degree_ne
  have haeval : aeval ρ fℚ = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact hρ.eq_zero
  have hmin : minpoly ℚ ρ = fℚ :=
    (minpoly.eq_of_irreducible_of_monic hf_irrℚ haeval hf_monicℚ).symm
  exact ⟨ρ, by rw [hmin, hf_degℚ]⟩

/-! ### Local Degree Domination and Weighted Trace Additivity -/

private lemma poly_ext {R : Type*} [Semiring R] {p q : R[X]}
    (h : ∀ n : ℕ, p.coeff n = q.coeff n) : p = q := by
  ext n; exact h n

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma eval_finset_sum {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (c : R) : (∑ i ∈ s, f i).eval c = ∑ i ∈ s, (f i).eval c := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] (s : Finset ℕ) (a : ℕ → R) (n : ℕ) :
    (∑ i ∈ s, C (a i) * X ^ i).coeff n = if n ∈ s then a n else 0 := by
  classical
  rw [coeff_finset_sum]
  split_ifs with hn
  · rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hin; simp [hin.symm]
    · intro hmem; exact absurd hn hmem
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : n ≠ i := fun h ↦ hn (h ▸ hi)
    simp [hne]

private lemma eq_of_monic_dvd_monic_of_natDegree_eq {R : Type*} [CommRing R] [IsDomain R]
    {p q : R[X]} (hp : p.Monic) (hq : q.Monic) (hdvd : p ∣ q) (hdeg : p.natDegree = q.natDegree) :
    q = p := by
  obtain ⟨r, hr⟩ := hdvd
  have hr_monic : r.Monic := by
    have hlc := congr_arg Polynomial.leadingCoeff hr
    rw [hq.leadingCoeff, Polynomial.leadingCoeff_mul, hp.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hr_deg0 : r.natDegree = 0 := by
    have hmul := hr ▸ hp.natDegree_mul' hr_monic.ne_zero
    omega
  rw [hr, Polynomial.eq_one_of_monic_natDegree_zero hr_monic hr_deg0, mul_one]

private lemma minpoly_smul_natDegree_and_nextCoeff {K : Type u} {D : Type v}
    [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsAlgebraic K D]
    {c : K} (hc : c ≠ 0) (w : D) :
    (minpoly K (c • w)).natDegree = (minpoly K w).natDegree ∧
      (minpoly K (c • w)).nextCoeff = c * (minpoly K w).nextCoeff := by
  have scale_poly : ∀ (u : K) (z : D), u ≠ 0 →
      let p := minpoly K z
      let d := p.natDegree
      let q : K[X] := ∑ k ∈ Finset.range (d + 1), C (u ^ (d - k) * p.coeff k) * X ^ k
      q.Monic ∧ q.natDegree = d ∧ aeval (u • z) q = 0 ∧ q.nextCoeff = u * p.nextCoeff := by
    intro u z _ p d q
    have hp_int := Algebra.IsIntegral.isIntegral (R := K) z
    have hp_monic : p.Monic := minpoly.monic hp_int
    have hd_pos : 0 < d := minpoly.natDegree_pos hp_int
    have hq_coeff : ∀ k : ℕ, q.coeff k = if k < d + 1 then u ^ (d - k) * p.coeff k else 0 :=
      fun k ↦ by simpa [q, Finset.mem_range] using
        coeff_sum_C_mul_X_pow (Finset.range (d + 1)) (fun i ↦ u ^ (d - i) * p.coeff i) k
    have hq_deg_le : q.natDegree ≤ d :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [hq_coeff, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by omega)]
    have hq_coeff_d : q.coeff d = 1 := by
      rw [hq_coeff, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_self d) h,
        Nat.sub_self, pow_zero, one_mul]
      exact hp_monic.leadingCoeff
    have hq_deg : q.natDegree = d :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hq_deg_le
        (by rw [hq_coeff_d]; exact one_ne_zero)
    have hq_monic : q.Monic := by
      rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hq_deg, hq_coeff_d]
    have hq_aeval : aeval (u • z) q = 0 := by
      have hp_aeval : aeval z p = 0 := minpoly.aeval K z
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d)] at hp_aeval
      calc aeval (u • z) q
          = ∑ k ∈ Finset.range (d + 1), (u ^ (d - k) * p.coeff k) • (u • z) ^ k := by
            simp [q, map_sum, Polynomial.aeval_C, Algebra.smul_def]
        _ = ∑ k ∈ Finset.range (d + 1), u ^ d • (p.coeff k • z ^ k) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            rw [smul_pow, smul_smul, smul_smul]
            congr 1
            rw [mul_assoc, mul_comm (p.coeff k) (u ^ k), ← mul_assoc, ← pow_add,
              Nat.sub_add_cancel (by omega)]
        _ = u ^ d • ∑ k ∈ Finset.range (d + 1), p.coeff k • z ^ k := Finset.smul_sum.symm
        _ = 0 := by rw [hp_aeval, smul_zero]
    have hq_next : q.nextCoeff = u * p.nextCoeff := by
      rw [Polynomial.nextCoeff_of_natDegree_pos (hq_deg ▸ hd_pos),
        Polynomial.nextCoeff_of_natDegree_pos hd_pos, hq_deg, hq_coeff,
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, show d - (d - 1) = 1 by omega, pow_one]
    exact ⟨hq_monic, hq_deg, hq_aeval, hq_next⟩
  obtain ⟨hq_monic, hq_deg, hq_aeval, hq_next⟩ := scale_poly c w hc
  obtain ⟨hq'_monic, hq'_deg, hq'_aeval, _⟩ := scale_poly c⁻¹ (c • w) (inv_ne_zero hc)
  have hcw_le : (minpoly K (c • w)).natDegree ≤ (minpoly K w).natDegree :=
    hq_deg ▸ Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ hq_aeval) hq_monic.ne_zero
  have hw_le : (minpoly K w).natDegree ≤ (minpoly K (c • w)).natDegree := by
    rw [show c⁻¹ • (c • w) = w by simp [hc]] at hq'_aeval
    exact hq'_deg ▸ Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ hq'_aeval) hq'_monic.ne_zero
  have hdeg_eq := le_antisymm hcw_le hw_le
  have hmin_eq := eq_of_monic_dvd_monic_of_natDegree_eq
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) (c • w))) hq_monic
    (minpoly.dvd K _ hq_aeval) (hdeg_eq.trans hq_deg.symm)
  exact ⟨hdeg_eq, hmin_eq ▸ hq_next⟩

/-- Chipchakov's weighted element-trace additivity theorem (Chipchakov 1993, Proposition 3.2):
for any `θ₁ θ₂ : D` in a division `K`-algebra of locally bounded degree over an infinite field `K`,
there exists `θ : D` such that `[K[θ₁] : K]`, `[K[θ₂] : K]`, and `[K[θ₁ + θ₂] : K]` all divide
`[K[θ] : K]`, and the `[K[θ] : K]`-weighted element traces satisfy additivity. -/
theorem exists_finrank_adjoin_dvd_and_elementTrace_add
    {K : Type u} {D : Type v} [Field K] [Infinite K] [DivisionRing D] [Algebra K D]
    [Algebra.IsLocallyBoundedDegree K D] (θ₁ θ₂ : D) :
    ∃ θ : D,
      Module.finrank K (Algebra.adjoin K ({θ₁} : Set D)) ∣
        Module.finrank K (Algebra.adjoin K ({θ} : Set D)) ∧
      Module.finrank K (Algebra.adjoin K ({θ₂} : Set D)) ∣
        Module.finrank K (Algebra.adjoin K ({θ} : Set D)) ∧
      Module.finrank K (Algebra.adjoin K ({θ₁ + θ₂} : Set D)) ∣
        Module.finrank K (Algebra.adjoin K ({θ} : Set D)) ∧
      (Module.finrank K (Algebra.adjoin K ({θ} : Set D)) /
          Module.finrank K (Algebra.adjoin K ({θ₁} : Set D))) •
        Algebra.elementTrace K θ₁ +
      (Module.finrank K (Algebra.adjoin K ({θ} : Set D)) /
          Module.finrank K (Algebra.adjoin K ({θ₂} : Set D))) •
        Algebra.elementTrace K θ₂ =
      (Module.finrank K (Algebra.adjoin K ({θ} : Set D)) /
          Module.finrank K (Algebra.adjoin K ({θ₁ + θ₂} : Set D))) •
        Algebra.elementTrace K (θ₁ + θ₂) := by
  classical
  let V : Submodule K D := Submodule.span K ({θ₁, θ₂} : Set D)
  obtain ⟨B, hB⟩ := Algebra.IsLocallyBoundedDegree.exists_natDegree_minpoly_le_of_fg
    (K := K) (A := D) (M := V) (Submodule.fg_span (Set.toFinite ({θ₁, θ₂} : Set D)))
  let S_deg : Finset ℕ := (Finset.range (B + 1)).filter fun d ↦
    ∃ v ∈ V, (minpoly K v).natDegree = d
  have hS_ne : S_deg.Nonempty := ⟨(minpoly K (0 : D)).natDegree, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hB 0 V.zero_mem)), ⟨0, V.zero_mem, rfl⟩⟩⟩
  let m := S_deg.max' hS_ne
  obtain ⟨v, hv_mem, hv_deg⟩ := (Finset.mem_filter.mp (S_deg.max'_mem hS_ne)).2
  have hm_pos : 1 ≤ m := by
    dsimp only [m]
    rw [← hv_deg]
    exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := K) v)
  have hm_V : ∀ w ∈ V, (minpoly K w).natDegree ≤ m := fun w hw ↦
    S_deg.le_max' _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hB w hw)), ⟨w, hw, rfl⟩⟩)
  have hm_le_12 : ∀ c : K, (minpoly K (θ₁ + c • θ₂)).natDegree ≤ m := fun c ↦
    hm_V _ (V.add_mem (Submodule.subset_span (by simp))
      (V.smul_mem c (Submodule.subset_span (by simp))))
  have hm_le_21 : ∀ c : K, (minpoly K (θ₂ + c • θ₁)).natDegree ≤ m := fun c ↦
    hm_V _ (V.add_mem (Submodule.subset_span (by simp))
      (V.smul_mem c (Submodule.subset_span (by simp))))
  have hm_le_sum : ∀ c : K, (minpoly K ((θ₁ + θ₂) + c • θ₂)).natDegree ≤ m := fun c ↦ by
    rw [show (θ₁ + θ₂) + c • θ₂ = θ₁ + (1 + c) • θ₂ by rw [add_assoc, add_smul, one_smul]]
    exact hm_le_12 (1 + c)
  have hv_span : ∃ a b : K, v = a • θ₁ + b • θ₂ := by
    rw [show V = Submodule.span K (insert θ₁ ({θ₂} : Set D)) from rfl,
      Submodule.mem_span_insert] at hv_mem
    obtain ⟨a, w, hw, hvw⟩ := hv_mem
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨a, b, by rw [hvw, add_comm]⟩
  obtain ⟨a₀, b₀, rfl⟩ := hv_span
  have swap_line : ∀ (u w : D),
      (∀ c : K, (minpoly K (u + c • w)).natDegree ≤ m) →
      (∃ c : K, (minpoly K (u + c • w)).natDegree = m) →
      ∃ c : K, (minpoly K (w + c • u)).natDegree = m := fun u w hle hex ↦ by
    obtain ⟨F, Δ, _, hFm, hFd, hΔ_ne, _, hF_eval⟩ :=
      exists_generic_minpoly_of_degree_le u w m hle hex
    have hroot : ∃ c : K, (X * Δ).eval c ≠ 0 := by
      by_contra hall; push Not at hall
      exact mul_ne_zero Polynomial.X_ne_zero hΔ_ne (Polynomial.funext fun c ↦ by simp [hall c])
    obtain ⟨c, hc_ne⟩ := hroot
    rw [Polynomial.eval_mul, Polynomial.eval_X, mul_ne_zero_iff] at hc_ne
    have hc_deg : (minpoly K (u + c • w)).natDegree = m := by
      rw [← hF_eval c hc_ne.2, hFm.natDegree_map, hFd]
    refine ⟨c⁻¹, ?_⟩
    rw [show w + c⁻¹ • u = c⁻¹ • (u + c • w) by simp [smul_add, smul_smul, hc_ne.1, add_comm],
      (minpoly_smul_natDegree_and_nextCoeff (inv_ne_zero hc_ne.1) _).1, hc_deg]
  have h_exists_c12_c21 : (∃ c₁ : K, (minpoly K (θ₁ + c₁ • θ₂)).natDegree = m) ∧
      (∃ c₂ : K, (minpoly K (θ₂ + c₂ • θ₁)).natDegree = m) := by
    by_cases ha : a₀ ≠ 0
    · have hc₁ : ∃ c₁ : K, (minpoly K (θ₁ + c₁ • θ₂)).natDegree = m := ⟨a₀⁻¹ * b₀, by
        rw [show θ₁ + (a₀⁻¹ * b₀) • θ₂ = a₀⁻¹ • (a₀ • θ₁ + b₀ • θ₂) by
          simp [smul_add, smul_smul, ha],
          (minpoly_smul_natDegree_and_nextCoeff (inv_ne_zero ha) _).1, hv_deg]⟩
      exact ⟨hc₁, swap_line θ₁ θ₂ hm_le_12 hc₁⟩
    · by_cases hb : b₀ ≠ 0
      · have hc₂ : ∃ c₂ : K, (minpoly K (θ₂ + c₂ • θ₁)).natDegree = m := ⟨b₀⁻¹ * a₀, by
          rw [show θ₂ + (b₀⁻¹ * a₀) • θ₁ = b₀⁻¹ • (a₀ • θ₁ + b₀ • θ₂) by
            simp [smul_add, smul_smul, hb, add_comm],
            (minpoly_smul_natDegree_and_nextCoeff (inv_ne_zero hb) _).1, hv_deg]⟩
        exact ⟨swap_line θ₂ θ₁ hm_le_21 hc₂, hc₂⟩
      · have hm1 : m = 1 := by
          rw [not_ne_iff.mp ha, not_ne_iff.mp hb, zero_smul, zero_smul, add_zero, minpoly.zero,
            Polynomial.natDegree_X] at hv_deg
          exact hv_deg.symm
        exact ⟨⟨0, le_antisymm (hm_le_12 0) (hm1 ▸
            minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := K) _))⟩,
          ⟨0, le_antisymm (hm_le_21 0) (hm1 ▸
            minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := K) _))⟩⟩
  obtain ⟨⟨c₁, hc₁_deg⟩, ⟨c₂, hc₂_deg⟩⟩ := h_exists_c12_c21
  have hc₃_deg : (minpoly K ((θ₁ + θ₂) + (c₁ - 1) • θ₂)).natDegree = m := by
    rw [show (θ₁ + θ₂) + (c₁ - 1) • θ₂ = θ₁ + c₁ • θ₂ by
      rw [add_assoc, sub_smul, one_smul, add_sub_cancel]]
    exact hc₁_deg
  obtain ⟨F, Δ₁, e₁, hFm, hFd, hΔ₁_ne, hF0, hF_eval⟩ :=
    exists_generic_minpoly_of_degree_le θ₁ θ₂ m hm_le_12 ⟨c₁, hc₁_deg⟩
  obtain ⟨G, Δ₂, e₂, hGm, hGd, hΔ₂_ne, hG0, hG_eval⟩ :=
    exists_generic_minpoly_of_degree_le θ₂ θ₁ m hm_le_21 ⟨c₂, hc₂_deg⟩
  obtain ⟨H, Δ₃, e₃, hHm, hHd, hΔ₃_ne, hH0, hH_eval⟩ :=
    exists_generic_minpoly_of_degree_le (θ₁ + θ₂) θ₂ m hm_le_sum ⟨c₁ - 1, hc₃_deg⟩
  let a : K[X] := F.coeff (m - 1)
  let b : K[X] := G.coeff (m - 1)
  let h : K[X] := H.coeff (m - 1)
  have h_sum_deg : h.eval 0 = a.eval 1 := by
    let Q₁ := Δ₁.comp (X + 1) * Δ₃
    have hQ₁_ne : Q₁ ≠ 0 := mul_ne_zero (fun hcomp0 ↦ hΔ₁_ne <| Polynomial.funext fun c ↦ by
      have := congr_arg (fun p : K[X] ↦ p.eval (c - 1)) hcomp0
      simpa [Polynomial.eval_comp] using this) hΔ₃_ne
    have hprod0 : Q₁ * (h - a.comp (X + 1)) = 0 := by
      refine Polynomial.funext fun c ↦ ?_
      rw [Polynomial.eval_zero, Polynomial.eval_mul]
      by_cases hQc : Q₁.eval c = 0
      · rw [hQc, zero_mul]
      · have hΔ₁c : Δ₁.eval (c + 1) ≠ 0 := fun h0 ↦ hQc (by simp [Q₁, Polynomial.eval_comp, h0])
        have hΔ₃c : Δ₃.eval c ≠ 0 := fun h0 ↦ hQc (by simp [Q₁, h0])
        have hHc := hH_eval c hΔ₃c
        rw [show (θ₁ + θ₂) + c • θ₂ = θ₁ + (c + 1) • θ₂ by
          rw [add_assoc, add_smul, one_smul, add_comm (c • θ₂)], ← hF_eval (c + 1) hΔ₁c] at hHc
        have hcoeff := congr_arg (fun p : K[X] ↦ p.coeff (m - 1)) hHc
        simp only [Polynomial.coeff_map, coe_evalRingHom] at hcoeff
        rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_one]
        change Q₁.eval c * (h.eval c - a.eval (c + 1)) = 0
        rw [hcoeff, sub_self, mul_zero]
    have h_eq_poly : h = a.comp (X + 1) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hQ₁_ne)
    rw [h_eq_poly, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, zero_add]
  have h_add_eval : a.eval 1 = a.eval 0 + b.eval 0 := by
    let d := b.natDegree
    let d₂ := Δ₂.natDegree
    let revΔ₂ : K[X] := ∑ i ∈ Finset.range (d₂ + 1), C (Δ₂.coeff i) * X ^ (d₂ - i)
    have hrevΔ₂_ne : revΔ₂ ≠ 0 := fun h0 ↦ by
      have hc0 := congr_arg (fun p : K[X] ↦ p.coeff 0) h0
      rw [Polynomial.coeff_zero, coeff_finset_sum, Finset.sum_eq_single d₂] at hc0
      · exact Polynomial.leadingCoeff_ne_zero.mpr hΔ₂_ne (by simpa [d₂] using hc0)
      · intro i hi hid₂
        rw [Finset.mem_range] at hi
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d₂)) hmem
    have hrevΔ₂_eval : ∀ c : K, c ≠ 0 → revΔ₂.eval c = c ^ d₂ * Δ₂.eval c⁻¹ := fun c hc ↦ by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self d₂), Finset.mul_sum, eval_finset_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [mul_left_comm (c ^ d₂), inv_pow, ← pow_sub₀ c hc (by omega)]
    let Q₂ := X * Δ₁ * revΔ₂
    have hQ₂_ne : Q₂ ≠ 0 := mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hΔ₁_ne) hrevΔ₂_ne
    let LHS : K[X] := X ^ d * a
    let RHS : K[X] := ∑ i ∈ Finset.range (d + 1), C (b.coeff i) * X ^ (d + 1 - i)
    have hprod0 : Q₂ * (LHS - RHS) = 0 := by
      refine Polynomial.funext fun c ↦ ?_
      rw [Polynomial.eval_zero, Polynomial.eval_mul]
      by_cases hQc : Q₂.eval c = 0
      · rw [hQc, zero_mul]
      · have hc0 : c ≠ 0 := fun h0 ↦ hQc (by simp [Q₂, h0])
        have hΔ₁c : Δ₁.eval c ≠ 0 := fun h0 ↦ hQc (by simp [Q₂, h0])
        have hrevΔ₂c : revΔ₂.eval c ≠ 0 := fun h0 ↦ hQc (by simp [Q₂, h0])
        have hΔ₂c : Δ₂.eval c⁻¹ ≠ 0 := fun h0 ↦ hrevΔ₂c (by rw [hrevΔ₂_eval c hc0, h0, mul_zero])
        have hnext := (minpoly_smul_natDegree_and_nextCoeff hc0 (θ₂ + c⁻¹ • θ₁)).2
        rw [show c • (θ₂ + c⁻¹ • θ₁) = θ₁ + c • θ₂ by simp [smul_add, smul_smul, hc0, add_comm],
          ← hF_eval c hΔ₁c, ← hG_eval c⁻¹ hΔ₂c] at hnext
        have hF_next : (F.map (evalRingHom c)).nextCoeff = a.eval c := by
          rw [Polynomial.nextCoeff_of_natDegree_pos
              (hFm.natDegree_map (evalRingHom c) ▸ hFd ▸ hm_pos),
            hFm.natDegree_map, hFd, Polynomial.coeff_map, coe_evalRingHom]
        have hG_next : (G.map (evalRingHom c⁻¹)).nextCoeff = b.eval c⁻¹ := by
          rw [Polynomial.nextCoeff_of_natDegree_pos
              (hGm.natDegree_map (evalRingHom c⁻¹) ▸ hGd ▸ hm_pos),
            hGm.natDegree_map, hGd, Polynomial.coeff_map, coe_evalRingHom]
        rw [hF_next, hG_next] at hnext
        have hLHS_eval : LHS.eval c = c ^ (d + 1) * b.eval c⁻¹ := by
          rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hnext, pow_succ]; ring
        have hRHS_eval : RHS.eval c = c ^ (d + 1) * b.eval c⁻¹ := by
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self d), Finset.mul_sum, eval_finset_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          rw [mul_left_comm (c ^ (d + 1)), inv_pow, ← pow_sub₀ c hc0 (by omega)]
        rw [Polynomial.eval_sub, hLHS_eval, hRHS_eval, sub_self, mul_zero]
    have hLR : LHS = RHS := sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hQ₂_ne)
    have ha_coeff1 : a.coeff 1 = b.eval 0 := by
      have h1 := congr_arg (fun p : K[X] ↦ p.coeff (d + 1)) hLR
      rw [show LHS.coeff (d + 1) = a.coeff 1 by simp [LHS, add_comm]] at h1
      rw [h1, coeff_finset_sum, Finset.sum_eq_single 0]
      · simp [Polynomial.coeff_zero_eq_eval_zero]
      · intro i hi hi0
        rw [Finset.mem_range] at hi
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) hmem
    have ha_coeff_ge2 : ∀ k ≥ 2, a.coeff k = 0 := fun k hk ↦ by
      have h1 := congr_arg (fun p : K[X] ↦ p.coeff (d + k)) hLR
      rw [show LHS.coeff (d + k) = a.coeff k by simp [LHS, add_comm]] at h1
      rw [h1, coeff_finset_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    have ha_lin : a = C (a.eval 0) + C (b.eval 0) * X := by
      apply poly_ext; intro k
      rcases k with _ | _ | k
      · simp [Polynomial.coeff_zero_eq_eval_zero]
      · simpa using ha_coeff1
      · simp [ha_coeff_ge2 (k + 2) (by omega)]
    rw [ha_lin]; simp
  have extract_trace : ∀ (w : D) (P : K[X][X]) (e : ℕ),
      P.Monic → P.natDegree = m → P.map (evalRingHom 0) = (minpoly K w) ^ e →
      Module.finrank K (Algebra.adjoin K ({w} : Set D)) ∣ m ∧
        (P.coeff (m - 1)).eval 0 = -((m / Module.finrank K (Algebra.adjoin K ({w} : Set D))) •
          Algebra.elementTrace K w) := fun w P e hPm hPd hP0 ↦ by
    have hw_int := Algebra.IsIntegral.isIntegral (R := K) w
    have hpw_monic := minpoly.monic hw_int
    have hfin_eq : Module.finrank K (Algebra.adjoin K ({w} : Set D)) = (minpoly K w).natDegree :=
      Algebra.finrank_adjoin_singleton_eq_natDegree_minpoly K w
    have hm_eq : m = e * (minpoly K w).natDegree := by
      rw [← hPd, ← hPm.natDegree_map (evalRingHom 0), hP0, hpw_monic.natDegree_pow]
    have he_eq : e = m / Module.finrank K (Algebra.adjoin K ({w} : Set D)) := by
      rw [hfin_eq, hm_eq, Nat.mul_div_cancel e (minpoly.natDegree_pos hw_int)]
    refine ⟨by rw [hfin_eq, hm_eq]; exact dvd_mul_left _ _, ?_⟩
    have hnext : (P.coeff (m - 1)).eval 0 = (P.map (evalRingHom 0)).nextCoeff := by
      rw [Polynomial.nextCoeff_of_natDegree_pos (hPm.natDegree_map (evalRingHom 0) ▸ hPd ▸ hm_pos),
        hPm.natDegree_map, hPd, Polynomial.coeff_map, coe_evalRingHom]
    rw [hnext, hP0, hpw_monic.nextCoeff_pow, he_eq, ← smul_neg,
      Algebra.elementTrace_eq_neg_nextCoeff K w, neg_neg]
  obtain ⟨hd₁, ha0⟩ := extract_trace θ₁ F e₁ hFm hFd hF0
  obtain ⟨hd₂, hb0⟩ := extract_trace θ₂ G e₂ hGm hGd hG0
  obtain ⟨hd₁₂, hh0⟩ := extract_trace (θ₁ + θ₂) H e₃ hHm hHd hH0
  let θ := θ₁ + c₁ • θ₂
  have hθ_fin : Module.finrank K (Algebra.adjoin K ({θ} : Set D)) = m := by
    rw [Algebra.finrank_adjoin_singleton_eq_natDegree_minpoly K θ, hc₁_deg]
  refine ⟨θ, hθ_fin ▸ hd₁, hθ_fin ▸ hd₂, hθ_fin ▸ hd₁₂, ?_⟩
  rw [hθ_fin]
  have hneg := congr_arg Neg.neg (h_sum_deg.trans h_add_eval)
  rw [neg_add, hh0, ha0, hb0, neg_neg, neg_neg, neg_neg] at hneg
  exact hneg.symm

/-- Chipchakov's local degree-domination theorem (Chipchakov 1993, Proposition 3.1):
for any `α β : D` in a division `K`-algebra of locally bounded degree over an infinite field `K`,
there exists `γ : D` whose generated subfield dimension `[K[γ] : K]` is divisible by both
`[K[α] : K]` and `[K[β] : K]`. -/
theorem exists_finrank_adjoin_dvd_of_isLocallyBoundedDegree
    {K : Type u} {D : Type v} [Field K] [Infinite K] [DivisionRing D] [Algebra K D]
    [Algebra.IsLocallyBoundedDegree K D] (α β : D) :
    ∃ γ : D,
      Module.finrank K (Algebra.adjoin K ({α} : Set D)) ∣
        Module.finrank K (Algebra.adjoin K ({γ} : Set D)) ∧
      Module.finrank K (Algebra.adjoin K ({β} : Set D)) ∣
        Module.finrank K (Algebra.adjoin K ({γ} : Set D)) := by
  obtain ⟨γ, hα, hβ, _, _⟩ := exists_finrank_adjoin_dvd_and_elementTrace_add (K := K) α β
  exact ⟨γ, hα, hβ⟩

/-- Finite-family degree domination in a division `K`-algebra of locally bounded degree over an
infinite field `K`: any finite family `f : ι → D` indexed by `s : Finset ι` has a common
degree-dominating element `γ : D`. -/
theorem exists_finrank_adjoin_dvd_finset
    {K : Type u} {D : Type v} {ι : Type*} [Field K] [Infinite K] [DivisionRing D] [Algebra K D]
    [Algebra.IsLocallyBoundedDegree K D] (s : Finset ι) (f : ι → D) :
    ∃ γ : D, ∀ i ∈ s,
      Module.finrank K (Algebra.adjoin K ({f i} : Set D)) ∣
        Module.finrank K (Algebra.adjoin K ({γ} : Set D)) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    obtain ⟨γ₀, hγ₀⟩ := ih
    obtain ⟨γ, ha_dvd, hγ₀_dvd⟩ :=
      exists_finrank_adjoin_dvd_of_isLocallyBoundedDegree (K := K) (f a) γ₀
    refine ⟨γ, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact ha_dvd
    · exact (hγ₀ i his).trans hγ₀_dvd

/-- Finite-sum weighted element-trace additivity in a division `K`-algebra of locally bounded
degree over an infinite field `K`: for any `s : Finset ι` and `f : ι → D`, there exists `θ : D`
dominating `[K[f i] : K]` for all `i ∈ s` and `[K[∑ i ∈ s, f i] : K]` such that the weighted
element traces sum to the weighted element trace of `∑ i ∈ s, f i`. -/
theorem exists_finrank_adjoin_dvd_and_elementTrace_sum
    {K : Type u} {D : Type v} {ι : Type*} [Field K] [Infinite K] [DivisionRing D] [Algebra K D]
    [Algebra.IsLocallyBoundedDegree K D] (s : Finset ι) (f : ι → D) :
    ∃ θ : D,
      (∀ i ∈ s,
        Module.finrank K (Algebra.adjoin K ({f i} : Set D)) ∣
          Module.finrank K (Algebra.adjoin K ({θ} : Set D))) ∧
      Module.finrank K (Algebra.adjoin K ({∑ i ∈ s, f i} : Set D)) ∣
        Module.finrank K (Algebra.adjoin K ({θ} : Set D)) ∧
      (∑ i ∈ s,
        (Module.finrank K (Algebra.adjoin K ({θ} : Set D)) /
            Module.finrank K (Algebra.adjoin K ({f i} : Set D))) •
          Algebra.elementTrace K (f i)) =
        (Module.finrank K (Algebra.adjoin K ({θ} : Set D)) /
            Module.finrank K (Algebra.adjoin K ({∑ i ∈ s, f i} : Set D))) •
          Algebra.elementTrace K (∑ i ∈ s, f i) := by
  classical
  have hpos_dim : ∀ w : D, 0 < Module.finrank K (Algebra.adjoin K ({w} : Set D)) := fun w ↦ by
    rw [Algebra.finrank_adjoin_singleton_eq_natDegree_minpoly K w]
    exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := K) w)
  have hdiv_mul : ∀ {u v w : ℕ}, 0 < u → 0 < v → u ∣ v → v ∣ w →
      w / u = (w / v) * (v / u) := fun {u v w} hu hv huv hvw ↦ by
    rcases huv with ⟨a, rfl⟩
    rcases hvw with ⟨b, rfl⟩
    rw [mul_assoc, Nat.mul_div_cancel_left _ hu, ← mul_assoc, Nat.mul_div_cancel_left _ hv,
      Nat.mul_div_cancel_left _ hu, mul_comm]
  induction s using Finset.induction with
  | empty =>
    refine ⟨0, fun i hi ↦ absurd hi (Finset.notMem_empty i), dvd_rfl, ?_⟩
    simp [Algebra.elementTrace_zero]
  | insert a s ha ih =>
    obtain ⟨θ_s, hθ_s_mem, hθ_s_sum, hθ_s_tr⟩ := ih
    obtain ⟨θ₁, ha_dvd₁, hs_dvd₁, hins_dvd₁, htr₁⟩ :=
      exists_finrank_adjoin_dvd_and_elementTrace_add (K := K) (f a) (∑ i ∈ s, f i)
    obtain ⟨θ, hθ_s_dvd, hθ₁_dvd⟩ :=
      exists_finrank_adjoin_dvd_of_isLocallyBoundedDegree (K := K) θ_s θ₁
    let d (w : D) := Module.finrank K (Algebra.adjoin K ({w} : Set D))
    refine ⟨θ, fun i hi ↦ ?_, ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | his
      · exact ha_dvd₁.trans hθ₁_dvd
      · exact (hθ_s_mem i his).trans hθ_s_dvd
    · rw [Finset.sum_insert ha]
      exact hins_dvd₁.trans hθ₁_dvd
    · rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hscale_s : (∑ i ∈ s, (d θ / d (f i)) • Algebra.elementTrace K (f i)) =
          (d θ / d (∑ i ∈ s, f i)) • Algebra.elementTrace K (∑ i ∈ s, f i) := by
        calc ∑ i ∈ s, (d θ / d (f i)) • Algebra.elementTrace K (f i)
            = ∑ i ∈ s, ((d θ / d θ_s) * (d θ_s / d (f i))) • Algebra.elementTrace K (f i) :=
              Finset.sum_congr rfl fun i his ↦ by
                rw [hdiv_mul (hpos_dim (f i)) (hpos_dim θ_s) (hθ_s_mem i his) hθ_s_dvd]
          _ = (d θ / d θ_s) • ∑ i ∈ s, (d θ_s / d (f i)) • Algebra.elementTrace K (f i) := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ (smul_smul ..).symm
          _ = (d θ / d θ_s) • ((d θ_s / d (∑ i ∈ s, f i)) •
                Algebra.elementTrace K (∑ i ∈ s, f i)) := by rw [hθ_s_tr]
          _ = (d θ / d (∑ i ∈ s, f i)) • Algebra.elementTrace K (∑ i ∈ s, f i) := by
              rw [smul_smul, ← hdiv_mul (hpos_dim (∑ i ∈ s, f i)) (hpos_dim θ_s) hθ_s_sum hθ_s_dvd]
      have hscale_1 : (d θ / d (f a)) • Algebra.elementTrace K (f a) +
          (d θ / d (∑ i ∈ s, f i)) • Algebra.elementTrace K (∑ i ∈ s, f i) =
          (d θ / d (f a + ∑ i ∈ s, f i)) • Algebra.elementTrace K (f a + ∑ i ∈ s, f i) := by
        have h1 := congr_arg ((d θ / d θ₁) • ·) htr₁
        rw [smul_add, smul_smul, smul_smul, smul_smul] at h1
        rw [← hdiv_mul (hpos_dim (f a)) (hpos_dim θ₁) ha_dvd₁ hθ₁_dvd,
          ← hdiv_mul (hpos_dim (∑ i ∈ s, f i)) (hpos_dim θ₁) hs_dvd₁ hθ₁_dvd,
          ← hdiv_mul (hpos_dim (f a + ∑ i ∈ s, f i)) (hpos_dim θ₁) hins_dvd₁ hθ₁_dvd] at h1
        exact h1
      rw [hscale_s]
      exact hscale_1

end PaperLib.RingTheory.DivisionRing
