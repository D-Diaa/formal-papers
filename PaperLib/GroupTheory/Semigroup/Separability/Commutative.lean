/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import PaperLib.GroupTheory.Semigroup.Separability.Basic
public import PaperLib.GroupTheory.Semigroup.Stability

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Group.WithOne.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.WellQuasiOrder
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import PaperLib.GroupTheory.Semigroup.Separability.Golubov

/-!
# Separability of Finitely Generated Commutative Semigroups

This module establishes the separability theory of finitely generated commutative monoids and
commutative semigroups unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with all public declarations living in `namespace PaperLib`:

1. **Carlisle--Lallement theorem**: every finitely generated commutative monoid (and more
   generally every finitely generated commutative semigroup) is residually finite
   (`PaperLib.CommMonoid.isResiduallyFinite_of_fg`,
   `PaperLib.CommSemigroup.isResiduallyFinite_of_isMulFG`), proved via the integer monoid algebra
   `MonoidAlgebra ℤ M`, Hilbert's basis theorem, Zariski's lemma over the Jacobson ring `ℤ`, and
   Krull's intersection theorem.
2. **Miller--O'Reilly--Quick--Ruškuc theorem**: a finitely generated commutative monoid (or
   commutative semigroup) is completely separable if and only if all of its Green
   $\mathcal{H}$-classes are finite
   (`PaperLib.CommMonoid.isCompletelySeparable_iff_forall_finite_greenHClass`,
   `PaperLib.CommSemigroup.isCompletelySeparable_iff_forall_finite_greenHClass`), with the forward
   implication holding unconditionally without finite generation
   (`PaperLib.CommSemigroup.finite_greenHClass_of_isCompletelySeparable`,
   `PaperLib.CommMonoid.finite_greenHClass_of_isCompletelySeparable`).
3. **Concrete `[Nontrivial]` separation examples**: complete separability of `Multiplicative ℕ`
   (`PaperLib.CommMonoid.freeMonogenic_isCompletelySeparable`) and
   `Multiplicative (Fin n → ℕ)`, together with `Multiplicative (ℤ × ℕ)` witnessing a finitely
   generated commutative monoid that is residually finite yet fails complete separability.

## Main results

- `PaperLib.CommMonoid.isResiduallyFinite_of_fg`,
  `PaperLib.CommSemigroup.isResiduallyFinite_of_isMulFG`: Carlisle--Lallement residual finiteness
  for finitely generated commutative monoids and semigroups.
- `PaperLib.CommSemigroup.finite_greenHClass_of_isCompletelySeparable`,
  `PaperLib.CommMonoid.finite_greenHClass_of_isCompletelySeparable`: finiteness of
  $\mathcal{H}$-classes in completely separable commutative semigroups and monoids.
- `PaperLib.CommMonoid.isCompletelySeparable_iff_forall_finite_greenHClass`,
  `PaperLib.CommSemigroup.isCompletelySeparable_iff_forall_finite_greenHClass`:
  Miller--O'Reilly--Quick--Ruškuc complete separability criterion.
- `PaperLib.CommMonoid.isCompletelySeparable_multiplicative_fin_nat`,
  `PaperLib.CommMonoid.freeMonogenic_isCompletelySeparable`,
  `PaperLib.CommMonoid.isResiduallyFinite_multiplicative_int_prod_nat`,
  `PaperLib.CommMonoid.not_isCompletelySeparable_multiplicative_int_prod_nat`,
  `PaperLib.CommMonoid.exists_nontrivial_fg_isCompletelySeparable`,
  `PaperLib.CommMonoid.exists_nontrivial_fg_isResiduallyFinite_not_isCompletelySeparable`:
  concrete `[Nontrivial]` positive and separation examples.

## References

- W. H. Carlisle, *Residual finiteness of finitely generated commutative semigroups*,
  Pacific J. Math. **36** (1971), 99–101, `doi:10.2140/pjm.1971.36.99`.
- Gérard Lallement, *On a theorem of Malcev*, Proc. Amer. Math. Soc. **30** (1971), 49–54,
  `doi:10.1090/s0002-9939-1971-0285646-8`.
- Gérard Lallement, *On nilpotency and residual finiteness in semigroups*,
  Pacific J. Math. **42** (1972), 693–700, `doi:10.2140/pjm.1972.42.693`.
- John M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs,
  New Series 12, Oxford University Press, 1995, ISBN `0-19-851194-9`,
  `doi:10.1093/oso/9780198511946.001.0001`.
- Jorge Almeida, *Finite Semigroups and Universal Algebra*, Series in Algebra 3,
  World Scientific Publishing Co., Singapore, 1995, `doi:10.1142/2481`.
- C. Miller, G. O'Reilly, M. Quick, and N. Ruškuc, *Separability properties of finitely
  generated commutative semigroups* (Theorem 4.3).

## Tags

commutative semigroup, commutative monoid, residual finiteness, complete separability,
Green's relations
-/

public section

namespace PaperLib

universe u

/-! ### 1. Lallement's Theorem for Finitely Generated Commutative Monoids and Semigroups -/

namespace CommMonoid

section LallementHelpers

private lemma int_isJacobsonRing : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_sInf_maximal]
  intro I hI
  by_cases hbot : I = ⊥
  · refine ⟨{J : Ideal ℤ | J.IsMaximal}, fun _ hJ ↦ Or.inl hJ, ?_⟩
    rw [hbot]
    refine (eq_bot_iff.mpr fun n hn ↦ ?_).symm
    by_contra hn0
    obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
    let J : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hJprime : J.IsPrime := (Ideal.span_singleton_prime hpInt.ne_zero).mpr hpInt
    have hJbot : J ≠ ⊥ := fun h ↦ hpInt.ne_zero (Ideal.span_singleton_eq_bot.mp h)
    have hJmax : J.IsMaximal := Ring.HasFiniteQuotients.maximalOfPrime hJbot
    have hnJ : n ∈ J := Ideal.mem_sInf.mp hn hJmax
    have hdvd : p ∣ n.natAbs := Int.natCast_dvd.mp (Ideal.mem_span_singleton.mp hnJ)
    have hle : p ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) hdvd
    omega
  · exact ⟨{I}, fun _ hJ ↦ Or.inl (hJ ▸ Ring.HasFiniteQuotients.maximalOfPrime hbot),
      sInf_singleton.symm⟩

private lemma monoidAlgebra_finiteType_and_noetherian (M : Type u) [CommMonoid M] [Monoid.FG M] :
    Algebra.FiniteType ℤ (MonoidAlgebra ℤ M) ∧ IsNoetherianRing (MonoidAlgebra ℤ M) := by
  classical
  obtain ⟨S, hS⟩ := Monoid.exists_of_isMulFG M
  let n : ℕ := Fintype.card S
  let eS : Fin n ≃ S := (Fintype.equivFin S).symm
  let φ : MvPolynomial (Fin n) ℤ →ₐ[ℤ] MonoidAlgebra ℤ M :=
    MvPolynomial.aeval fun i ↦ MonoidAlgebra.single (eS i).1 1
  have hsingle : ∀ m : M, ∃ p : MvPolynomial (Fin n) ℤ, φ p = MonoidAlgebra.single m 1 := by
    intro m
    have hm : m ∈ Submonoid.closure (S : Set M) := hS ▸ Submonoid.mem_top m
    induction hm using Submonoid.closure_induction with
    | mem s hs =>
      refine ⟨MvPolynomial.X (eS.symm ⟨s, hs⟩), ?_⟩
      simp [φ]
    | one =>
      refine ⟨1, ?_⟩
      rw [map_one]
      rfl
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨px, hpx⟩
      rcases ihy with ⟨py, hpy⟩
      refine ⟨px * py, ?_⟩
      rw [map_mul, hpx, hpy, MonoidAlgebra.single_mul_single, one_mul]
  have hφ_surj : Function.Surjective φ := by
    intro f
    induction f using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero φ⟩
    | add g h ihg ihh =>
      rcases ihg with ⟨pg, rfl⟩
      rcases ihh with ⟨ph, rfl⟩
      exact ⟨pg + ph, map_add φ pg ph⟩
    | single m r =>
      obtain ⟨p, hp⟩ := hsingle m
      refine ⟨r • p, ?_⟩
      rw [map_smul, hp, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have : IsNoetherianRing (MvPolynomial (Fin n) ℤ) := MvPolynomial.isNoetherianRing_fin
  exact ⟨Algebra.FiniteType.of_surjective φ hφ_surj,
    isNoetherianRing_of_surjective _ _ φ.toRingHom hφ_surj⟩

private lemma finite_field_of_finiteType_int {K : Type u} [Field K] [Algebra ℤ K]
    [Algebra.FiniteType ℤ K] : Finite K := by
  have : IsJacobsonRing ℤ := int_isJacobsonRing
  have hmodAlg := finite_of_finite_type_of_isJacobsonRing ℤ K
  have hmod : Module.Finite ℤ K :=
    @Eq.subst (Module ℤ K) (fun m ↦ @Module.Finite ℤ K _ _ m) Algebra.toModule
      (AddCommGroup.toIntModule K) (Subsingleton.elim _ _) hmodAlg
  have hker : RingHom.ker (algebraMap ℤ K) ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective (algebraMap ℤ K) :=
      (RingHom.injective_iff_ker_eq_bot _).mpr hbot
    have h2ne : (2 : K) ≠ 0 := by
      intro h0
      have h20 : algebraMap ℤ K (2 : ℤ) = algebraMap ℤ K 0 := by
        simpa only [map_ofNat, map_zero] using h0
      exact absurd (hinj h20) (by decide)
    have hint : IsIntegral ℤ ((2 : K)⁻¹) := @IsIntegral.of_finite ℤ K _ _ _ hmodAlg _
    rcases hint with ⟨P, hPmonic, hPeval⟩
    let n : ℕ := P.natDegree
    by_cases hn0 : n = 0
    · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPmonic hn0
      rw [hP1, Polynomial.eval₂_one] at hPeval
      exact one_ne_zero hPeval
    · have hsum :
          ∑ i ∈ Finset.range (n + 1), algebraMap ℤ K (P.coeff i) * (2 : K)⁻¹ ^ i = 0 := by
        rwa [Polynomial.eval₂_eq_sum_range] at hPeval
      have hmul :
          (∑ i ∈ Finset.range (n + 1), algebraMap ℤ K (P.coeff i) * (2 : K)⁻¹ ^ i) *
            (2 : K) ^ n = 0 := by
        rw [hsum, zero_mul]
      rw [Finset.sum_mul] at hmul
      have h2inv : (2 : K)⁻¹ * (2 : K) = 1 := inv_mul_cancel₀ h2ne
      have hterm : ∀ i ∈ Finset.range (n + 1),
          algebraMap ℤ K (P.coeff i) * (2 : K)⁻¹ ^ i * (2 : K) ^ n =
            algebraMap ℤ K (P.coeff i * (2 : ℤ) ^ (n - i)) := by
        intro i hi
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsplit : (2 : K) ^ n = (2 : K) ^ i * (2 : K) ^ (n - i) := by
          rw [← pow_add, Nat.add_sub_of_le hin]
        rw [mul_assoc, hsplit, ← mul_assoc ((2 : K)⁻¹ ^ i), ← mul_pow, h2inv,
          one_pow, one_mul, map_mul, map_pow, map_ofNat]
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
        hPmonic.coeff_natDegree, ← map_sum, ← map_add] at hmul
      have hz0 : (∑ i ∈ Finset.range n, P.coeff i * (2 : ℤ) ^ (n - i)) + 1 = 0 :=
        hinj (hmul.trans (map_zero (algebraMap ℤ K)).symm)
      have hdvd_sum : (2 : ℤ) ∣ ∑ i ∈ Finset.range n, P.coeff i * (2 : ℤ) ^ (n - i) := by
        refine Finset.dvd_sum fun i hi ↦ dvd_mul_of_dvd_right ?_ _
        have hin : i < n := Finset.mem_range.mp hi
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hin
        have hsub : n - i = m + 1 := by omega
        rw [hsub, pow_succ]
        exact dvd_mul_left 2 _
      rcases hdvd_sum with ⟨q, hq⟩
      rw [hq] at hz0
      omega
  have : Finite (ℤ ⧸ RingHom.ker (algebraMap ℤ K)) :=
    Ring.HasFiniteQuotients.finiteQuotient hker
  obtain ⟨d, f, hf⟩ := Module.Finite.exists_fin' ℤ K
  let Ψ : (Fin d → ℤ ⧸ RingHom.ker (algebraMap ℤ K)) → K :=
    fun v ↦ ∑ i : Fin d, RingHom.kerLift (algebraMap ℤ K) (v i) * f (Pi.single i 1)
  have hΨ : Function.Surjective Ψ := by
    intro y
    obtain ⟨c, rfl⟩ := hf y
    refine ⟨fun i ↦ Ideal.Quotient.mk _ (c i), ?_⟩
    have hc : c = ∑ i : Fin d, c i • Pi.single i (1 : ℤ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hc]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, zsmul_eq_mul]
    dsimp only [Ψ]
    rw [RingHom.kerLift_mk, eq_intCast]
  exact Finite.of_surjective Ψ hΨ

private lemma finite_of_fg_of_isMaximal_monoidAlgebra {M : Type u} [CommMonoid M] [Monoid.FG M]
    (𝔪 : Ideal (MonoidAlgebra ℤ M)) [𝔪.IsMaximal] :
    Finite (MonoidAlgebra ℤ M ⧸ 𝔪) := by
  have : Algebra.FiniteType ℤ (MonoidAlgebra ℤ M) :=
    (monoidAlgebra_finiteType_and_noetherian M).1
  have : Algebra.FiniteType ℤ (MonoidAlgebra ℤ M ⧸ 𝔪) :=
    Algebra.FiniteType.quotient ℤ 𝔪
  let := Ideal.Quotient.field 𝔪
  exact finite_field_of_finiteType_int

private lemma finite_quotient_pow_of_isMaximal {A : Type u} [CommRing A] [IsNoetherianRing A]
    (𝔪 : Ideal A) (hfin : Finite (A ⧸ 𝔪)) : ∀ k : ℕ, Finite (A ⧸ 𝔪 ^ k)
  | 0 => by
    rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (A ⧸ (⊤ : Ideal A)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    infer_instance
  | k + 1 => by
    classical
    have : Finite (A ⧸ 𝔪 ^ k) := finite_quotient_pow_of_isMaximal 𝔪 hfin k
    have : Finite (A ⧸ 𝔪) := hfin
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian (𝔪 ^ k)
    let Ψ : (A ⧸ 𝔪 ^ k) × (s → (A ⧸ 𝔪)) → A ⧸ 𝔪 ^ (k + 1) :=
      fun p ↦ Ideal.Quotient.mk (𝔪 ^ (k + 1))
        (Quotient.out p.1 + ∑ g : s, Quotient.out (p.2 g) * g.1)
    have hΨ : Function.Surjective Ψ := by
      intro y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      let q : A ⧸ 𝔪 ^ k := Ideal.Quotient.mk (𝔪 ^ k) a
      have hdiff0 : a - Quotient.out q ∈ 𝔪 ^ k := by
        rw [← Ideal.Quotient.eq]
        exact (Quotient.out_eq q).symm
      have hdiff : a - Quotient.out q ∈ Submodule.span A (s : Set A) := (le_of_eq hs.symm) hdiff0
      obtain ⟨c, _, hcsum⟩ := Submodule.mem_span_finset.mp hdiff
      let v : s → (A ⧸ 𝔪) := fun g ↦ Ideal.Quotient.mk 𝔪 (c g.1)
      refine ⟨(q, v), Ideal.Quotient.eq.mpr ?_⟩
      have hsum_s : ∑ g : s, c g.1 * g.1 = a - Quotient.out q := by
        rw [Finset.sum_coe_sort s (fun g ↦ c g * g)]
        simpa only [smul_eq_mul] using hcsum
      have hmem : ∀ g : s, (Quotient.out (v g) - c g.1) * g.1 ∈ 𝔪 ^ (k + 1) := by
        intro g
        have hcg : Quotient.out (v g) - c g.1 ∈ 𝔪 :=
          Ideal.Quotient.eq.mp (Quotient.out_eq (v g))
        have hg : g.1 ∈ 𝔪 ^ k := (le_of_eq hs) (Submodule.subset_span g.2)
        rw [pow_succ']
        exact Ideal.mul_mem_mul hcg hg
      have hdiff_eq :
          (Quotient.out q + ∑ g : s, Quotient.out (v g) * g.1) - a =
            ∑ g : s, (Quotient.out (v g) - c g.1) * g.1 := by
        simp only [sub_mul, Finset.sum_sub_distrib, hsum_s]
        ring
      rw [hdiff_eq]
      exact (𝔪 ^ (k + 1)).sum_mem fun g _ ↦ hmem g
    exact Finite.of_surjective Ψ hΨ

end LallementHelpers

/-- **Lallement's theorem (1971, Theorem 3)**: every finitely generated commutative monoid is
residually finite. -/
theorem isResiduallyFinite_of_fg {M : Type u} [CommMonoid M] [Monoid.FG M] :
    Semigroup.IsResiduallyFinite M := by
  classical
  intro m₁ m₂ hm
  let A := MonoidAlgebra ℤ M
  have : IsNoetherianRing A := (monoidAlgebra_finiteType_and_noetherian M).2
  -- Step 1: separate `m₁ ≠ m₂` by a maximal ideal `𝔪` containing `Ann(m₁ - m₂)`.
  let x : A := MonoidAlgebra.single m₁ (1 : ℤ) - MonoidAlgebra.single m₂ 1
  have hx0 : x ≠ 0 := by
    intro hx
    have hcoeff : x.coeff m₁ = 0 := by rw [hx]; rfl
    change (MonoidAlgebra.single m₁ (1 : ℤ) - MonoidAlgebra.single m₂ 1).coeff m₁ = 0 at hcoeff
    rw [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hm, sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  let J : Ideal A :=
    { carrier := {r : A | r * x = 0}
      zero_mem' := zero_mul x
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b) * x = 0
        rw [add_mul, ha, hb, add_zero]
      smul_mem' := fun c {a} ha ↦ by
        change (c * a) * x = 0
        rw [mul_assoc, ha, mul_zero] }
  have hJtop : J ≠ ⊤ := fun htop ↦ hx0 <| by
    have h1 : (1 : A) ∈ J := (Ideal.eq_top_iff_one J).mp htop
    simpa [J] using h1
  obtain ⟨𝔪, h𝔪_max, hJ𝔪⟩ := Ideal.exists_le_maximal J hJtop
  -- Step 2: apply Krull's intersection theorem to obtain `k` with `x ∉ 𝔪 ^ k`.
  have hnot_iInf : ¬ (∀ k : ℕ, x ∈ 𝔪 ^ k) := by
    intro hall
    have hx_iInf : x ∈ (⨅ k : ℕ, 𝔪 ^ k • (⊤ : Submodule A A) : Submodule A A) := by
      rw [Submodule.mem_iInf]
      intro k
      rw [smul_eq_mul, Ideal.mul_top]
      exact hall k
    obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff 𝔪 x).mp hx_iInf
    have hrx : (r : A) * x = x := hr
    have h1r : 1 - (r : A) ∈ J := by
      change (1 - (r : A)) * x = 0
      rw [sub_mul, one_mul, hrx, sub_self]
    have h1𝔪 : (1 : A) ∈ 𝔪 := by
      have hsum := 𝔪.add_mem (hJ𝔪 h1r) r.2
      rwa [sub_add_cancel] at hsum
    exact h𝔪_max.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 h1𝔪 isUnit_one)
  push Not at hnot_iInf
  obtain ⟨k, hxk⟩ := hnot_iInf
  -- Step 3: conclude `A ⧸ 𝔪 ^ k` is finite and separates `m₁` from `m₂`.
  have hfinK : Finite (A ⧸ 𝔪) := finite_of_fg_of_isMaximal_monoidAlgebra 𝔪
  have hfinQ : Finite (A ⧸ 𝔪 ^ k) := finite_quotient_pow_of_isMaximal 𝔪 hfinK k
  let φ : M →ₙ* (A ⧸ 𝔪 ^ k) :=
    { toFun := fun m ↦ Ideal.Quotient.mk (𝔪 ^ k) (MonoidAlgebra.single m 1)
      map_mul' := fun a b ↦ by
        rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul] }
  refine Semigroup.isSeparableFrom_iff_exists_hom.{u, u}.mpr
    ⟨A ⧸ 𝔪 ^ k, inferInstance, hfinQ, φ, Semigroup.separatesHom_iff.mpr fun y hy hEq ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hy] at hEq
  have hx_mk : Ideal.Quotient.mk (𝔪 ^ k) x = 0 := by
    change Ideal.Quotient.mk (𝔪 ^ k) (MonoidAlgebra.single m₁ 1 - MonoidAlgebra.single m₂ 1) = 0
    rw [map_sub, sub_eq_zero]
    exact hEq
  exact hxk (Ideal.Quotient.eq_zero_iff_mem.mp hx_mk)

end CommMonoid

namespace CommSemigroup

private lemma fg_withOne {S : Type u} [Semigroup S] [IsMulFG S] : Monoid.FG (WithOne S) := by
  classical
  obtain ⟨A, hA⟩ := Semigroup.exists_of_isMulFG S
  refine Monoid.isMulFG_iff.mpr ⟨A.image WithOne.coe, eq_top_iff.mpr fun z _ ↦ ?_⟩
  have hcoe : ∀ s : S,
      (s : WithOne S) ∈ Submonoid.closure (A.image WithOne.coe : Set (WithOne S)) := by
    intro s
    have hs : s ∈ Subsemigroup.closure (A : Set S) := hA ▸ Subsemigroup.mem_top s
    induction hs using Subsemigroup.closure_induction with
    | mem a ha =>
      exact Submonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
    | mul _ _ _ _ ihx ihy =>
      rw [WithOne.coe_mul]
      exact Submonoid.mul_mem _ ihx ihy
  induction z using WithOne.cases_on with
  | one => exact Submonoid.one_mem _
  | coe s => exact hcoe s

/-- **Lallement's theorem for commutative semigroups**: every finitely generated commutative
semigroup is residually finite. -/
theorem isResiduallyFinite_of_isMulFG {S : Type u} [CommSemigroup S] [IsMulFG S] :
    Semigroup.IsResiduallyFinite S := by
  have : Monoid.FG (WithOne S) := fg_withOne
  exact Semigroup.IsResiduallyFinite.of_injective WithOne.coeMulHom WithOne.coe_injective
    CommMonoid.isResiduallyFinite_of_fg

end CommSemigroup

/-! ### 2. Miller--O'Reilly--Quick--Ruškuc Complete Separability Criterion -/

namespace CommSemigroup

open Semigroup

/-- In any completely separable commutative semigroup `S` (without requiring finite generation),
every Green $\mathcal{H}$-class `Semigroup.greenHClass a` is finite. -/
theorem finite_greenHClass_of_isCompletelySeparable {S : Type u} [CommSemigroup S]
    (hCS : IsCompletelySeparable S) (a : S) :
    Finite (greenHClass a) := by
  have hrange : (Set.range (golubovContext a)).Finite :=
    isCompletelySeparable_iff_finite_range_golubovContext.mp hCS a
  have : Finite (Set.range (golubovContext a)) := hrange.to_subtype
  let f : greenHClass a → Set.range (golubovContext a) :=
    fun x ↦ ⟨golubovContext a x.1, x.1, rfl⟩
  refine Finite.of_injective f fun x y hxy ↦ Subtype.ext ?_
  have hctx : golubovContext a x.1 = golubovContext a y.1 := congrArg Subtype.val hxy
  obtain ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ := x.2.2
  obtain ⟨⟨t, ht⟩, ⟨w, hw⟩⟩ := y.2.2
  have huy : (y.1 : WithOne S) * u = (a : WithOne S) := by
    have hmem : (1, u) ∈ golubovContext a y.1 := by
      rw [← hctx, mem_golubovContext_iff_mul_eq, one_mul]
      exact hu
    rwa [mem_golubovContext_iff_mul_eq, one_mul] at hmem
  have hwx : (x.1 : WithOne S) * w = (a : WithOne S) := by
    have hmem : (1, w) ∈ golubovContext a x.1 := by
      rw [hctx, mem_golubovContext_iff_mul_eq, one_mul]
      exact hw
    rwa [mem_golubovContext_iff_mul_eq, one_mul] at hmem
  apply WithOne.coe_injective
  calc
    (x.1 : WithOne S) = (a : WithOne S) * v := hv.symm
    _ = ((y.1 : WithOne S) * u) * v := by rw [huy]
    _ = (((a : WithOne S) * t) * u) * v := by rw [ht]
    _ = ((((x.1 : WithOne S) * w) * t) * u) * v := by rw [hwx]
    _ = (((x.1 : WithOne S) * u) * v) * (w * t) := by ac_rfl
    _ = ((a : WithOne S) * v) * (w * t) := by rw [hu]
    _ = (x.1 : WithOne S) * (w * t) := by rw [hv]
    _ = ((x.1 : WithOne S) * w) * t := by rw [mul_assoc]
    _ = (a : WithOne S) * t := by rw [hwx]
    _ = (y.1 : WithOne S) := ht

end CommSemigroup

namespace CommMonoid

open Semigroup

/-- In any completely separable commutative monoid `M` (without requiring finite generation), every
Green $\mathcal{H}$-class `Semigroup.greenHClass a` is finite. -/
theorem finite_greenHClass_of_isCompletelySeparable {M : Type u} [CommMonoid M]
    (hCS : IsCompletelySeparable M) (a : M) :
    Finite (greenHClass a) :=
  CommSemigroup.finite_greenHClass_of_isCompletelySeparable hCS a

section MORQHelpers

private lemma golubovContext_eq_iff_annihilator_eq {M : Type u} [CommMonoid M] (a b₁ b₂ : M) :
    golubovContext a b₁ = golubovContext a b₂ ↔ {m : M | b₁ * m = a} = {m : M | b₂ * m = a} := by
  let fold : WithOne M →* M := WithOne.lift (MonoidHom.id M).toMulHom
  have hfold_coe (m : M) : fold (m : WithOne M) = m := WithOne.lift_coe _ m
  have hmem_iff (b : M) (u v : WithOne M) :
      (u, v) ∈ golubovContext a b ↔ b * (fold u * fold v) = a := by
    rw [mem_golubovContext_iff_mul_eq]
    have hmul : u * (b : WithOne M) * v = ((fold u * b * fold v : M) : WithOne M) := by
      induction u using WithOne.cases_on <;> induction v using WithOne.cases_on
      · simp [fold]
      · simp [fold]
      · simp [fold]
      · simp only [← WithOne.coe_mul, hfold_coe]
    rw [hmul, WithOne.coe_inj, mul_comm (fold u) b, mul_assoc]
  constructor
  · intro h
    ext m
    have h1 := Set.ext_iff.mp h (1, (m : WithOne M))
    simpa only [Set.mem_ofPred_eq, mem_golubovContext_iff_mul_eq, one_mul, ← WithOne.coe_mul,
      WithOne.coe_inj] using h1
  · intro h
    ext ⟨u, v⟩
    rw [hmem_iff, hmem_iff]
    exact Set.ext_iff.mp h (fold u * fold v)

private lemma greenH_mul_right_comm {M : Type u} [CommMonoid M] {x a c : M}
    (hx : GreenH x a) : GreenH (x * c) (a * c) :=
  ⟨hx.1.mul_right c, by rw [mul_comm x c, mul_comm a c]; exact hx.2.mul_left c⟩

private lemma exists_pow_mul_eq_self_of_greenH {M : Type u} [CommMonoid M]
    {a x : M} (hfin : Finite (greenHClass a)) (hx : GreenH (a * x) a) :
    ∃ r : ℕ, 0 < r ∧ a * x ^ r = a := by
  obtain ⟨-, ⟨d, hd⟩⟩ := (greenR_monoid_iff (a := a * x) (b := a)).mp hx.2
  have hmem : ∀ k : ℕ, a * x ^ k ∈ greenHClass a := by
    intro k
    induction k with
    | zero => simpa only [pow_zero, mul_one] using mem_greenHClass_self a
    | succ k ih =>
      rw [pow_succ, ← mul_assoc]
      exact (greenH_mul_right_comm ih).trans hx
  let f : ℕ → greenHClass a := fun k ↦ ⟨a * x ^ k, hmem k⟩
  have hnotInj : ¬ Function.Injective f := fun hinj ↦
    (Infinite.of_injective f hinj).not_finite hfin
  rw [Function.Injective] at hnotInj
  push Not at hnotInj
  obtain ⟨k₁, k₂, heq, hne⟩ := hnotInj
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this k₂ k₁ heq.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hpow : a * x ^ k₁ = a * x ^ k₂ := congrArg Subtype.val heq
  have hcancel : ∀ k : ℕ, (a * x ^ k) * d ^ k = a := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ']
      calc a * (x ^ k * x) * (d * d ^ k) = (a * x ^ k * d ^ k) * (x * d) := by ac_rfl
        _ = a * (x * d) := by rw [ih]
        _ = a * x * d := by rw [mul_assoc]
        _ = a := hd
  refine ⟨k₂ - k₁, Nat.sub_pos_of_lt hlt, Eq.symm ?_⟩
  calc
    a = (a * x ^ k₁) * d ^ k₁ := (hcancel k₁).symm
    _ = (a * x ^ k₂) * d ^ k₁ := by rw [hpow]
    _ = (a * (x ^ k₁ * x ^ (k₂ - k₁))) * d ^ k₁ := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le]
    _ = ((a * x ^ k₁) * d ^ k₁) * x ^ (k₂ - k₁) := by
      rw [← mul_assoc a (x ^ k₁), mul_assoc (a * x ^ k₁) (x ^ (k₂ - k₁)) (d ^ k₁),
        mul_comm (x ^ (k₂ - k₁)) (d ^ k₁), ← mul_assoc]
    _ = a * x ^ (k₂ - k₁) := by rw [hcancel k₁]

private lemma bounded_coord_of_not_greenH {M : Type u} [CommMonoid M] {n : ℕ}
    {x : Fin n → M} {a : M}
    (π : (Fin n → ℕ) → M)
    (hπ_zero : π 0 = 1)
    (hπ_add : ∀ u v : Fin n → ℕ, π (u + v) = π u * π v)
    (hπ_single : ∀ i : Fin n, π (Pi.single i 1) = x i)
    (hπ_surj : Function.Surjective π)
    {j : Fin n} (hj : ¬ GreenH (a * x j) a) :
    ∃ B : ℕ, ∀ v w : Fin n → ℕ, π v * π w = a → v j ≤ B := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨v₀, hv₀⟩ := hπ_surj a
  have hstep : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      ∃ q : (Fin n → ℕ) × (Fin n → ℕ), π q.1 * π q.2 = a ∧ p.1 j < q.1 j :=
    fun p ↦ let ⟨v, w, hvw, hlt⟩ := hnot (p.1 j); ⟨(v, w), hvw, hlt⟩
  let seq : ℕ → (Fin n → ℕ) × (Fin n → ℕ) :=
    Nat.rec (v₀, 0) fun _ p ↦ Classical.choose (hstep p)
  have hseq_eq : ∀ k : ℕ, π (seq k).1 * π (seq k).2 = a := by
    intro k
    induction k with
    | zero => simp [seq, hv₀, hπ_zero]
    | succ k _ => exact (Classical.choose_spec (hstep (seq k))).1
  have hseq_lt : ∀ k : ℕ, (seq k).1 j < (seq (k + 1)).1 j :=
    fun k ↦ (Classical.choose_spec (hstep (seq k))).2
  have hmono : StrictMono (fun k ↦ (seq k).1 j) := strictMono_nat_of_lt_succ hseq_lt
  obtain ⟨k₁, k₂, hlt, hle⟩ := wellQuasiOrdered_le (α := (Fin n → ℕ) × (Fin n → ℕ)) seq
  let v₁ : Fin n → ℕ := (seq k₁).1
  let w₁ : Fin n → ℕ := (seq k₁).2
  let v₂ : Fin n → ℕ := (seq k₂).1
  let w₂ : Fin n → ℕ := (seq k₂).2
  have hv_le : v₁ ≤ v₂ := hle.1
  have hw_le : w₁ ≤ w₂ := hle.2
  have hv_lt_j : v₁ j < v₂ j := hmono hlt
  let d₁ : Fin n → ℕ := (v₂ - v₁) - Pi.single j 1
  let d₂ : Fin n → ℕ := w₂ - w₁
  have hv₂ : v₂ = v₁ + Pi.single j 1 + d₁ := by
    ext i
    by_cases hij : i = j
    · subst hij
      have : v₁ i < v₂ i := hv_lt_j
      simp only [d₁, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      omega
    · have hle_i : v₁ i ≤ v₂ i := hv_le i
      simp only [d₁, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hij]
      omega
  have hw₂ : w₂ = w₁ + d₂ := by
    ext i
    have hle_i : w₁ i ≤ w₂ i := hw_le i
    simp only [d₂, Pi.add_apply, Pi.sub_apply]
    omega
  have ha_eq : a * x j * (π d₁ * π d₂) = a := by
    calc
      a * x j * (π d₁ * π d₂)
        = (π v₁ * π w₁) * π (Pi.single j 1) * (π d₁ * π d₂) := by
          rw [hseq_eq k₁, hπ_single]
      _ = (π v₁ * π (Pi.single j 1) * π d₁) * (π w₁ * π d₂) := by ac_rfl
      _ = π v₂ * π w₂ := by rw [← hπ_add, ← hπ_add, ← hv₂, ← hπ_add, ← hw₂]
      _ = a := hseq_eq k₂
  apply hj
  refine ⟨⟨greenLLE_monoid_iff.mpr ⟨x j, mul_comm (x j) a⟩,
      greenLLE_monoid_iff.mpr ⟨π d₁ * π d₂, by rw [mul_comm _ (a * x j), ha_eq]⟩⟩,
    ⟨greenRLE_monoid_iff.mpr ⟨x j, rfl⟩,
      greenRLE_monoid_iff.mpr ⟨π d₁ * π d₂, ha_eq⟩⟩⟩

private lemma mul_pi_eq_self {M : Type u} [CommMonoid M] {n : ℕ}
    {x : Fin n → M} {a : M} (r : Fin n → ℕ)
    (hr : ∀ i : Fin n, GreenH (a * x i) a → a * x i ^ r i = a)
    {d : Fin n → ℕ}
    (hd0 : ∀ i : Fin n, ¬ GreenH (a * x i) a → d i = 0)
    (hdr : ∀ i : Fin n, GreenH (a * x i) a → r i ∣ d i) :
    a * (∏ i : Fin n, x i ^ d i) = a := by
  classical
  have hprod : ∀ s : Finset (Fin n), a * (∏ i ∈ s, x i ^ d i) = a := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      rw [Finset.prod_insert his, ← mul_assoc]
      have hi_eq : a * x i ^ d i = a := by
        by_cases hH : GreenH (a * x i) a
        · obtain ⟨q, hq⟩ := hdr i hH
          rw [hq]
          clear hq
          induction q with
          | zero => simp
          | succ q ihq =>
            rw [mul_add, mul_one, pow_add, ← mul_assoc, ihq, hr i hH]
        · rw [hd0 i hH, pow_zero, mul_one]
      rw [hi_eq, ih]
  exact hprod Finset.univ

end MORQHelpers

/-- **Miller--O'Reilly--Quick--Ruškuc theorem (2021, Theorem 4.3)**: a finitely generated
commutative monoid `M` is completely separable if and only if every Green $\mathcal{H}$-class
`Semigroup.greenHClass a` (`a : M`) is finite. -/
theorem isCompletelySeparable_iff_forall_finite_greenHClass {M : Type u} [CommMonoid M]
    [Monoid.FG M] :
    IsCompletelySeparable M ↔ ∀ a : M, Finite (greenHClass a) := by
  classical
  refine ⟨fun hCS a ↦ finite_greenHClass_of_isCompletelySeparable hCS a, fun hfin ↦ ?_⟩
  rw [isCompletelySeparable_iff_finite_range_golubovContext]
  intro a
  -- Step 1: surject `ℕⁿ → M` from finite generators and extract periods `r` and bounds `B`.
  obtain ⟨S, hS⟩ := Monoid.exists_of_isMulFG M
  let n : ℕ := Fintype.card S
  let eS : Fin n ≃ S := (Fintype.equivFin S).symm
  let x : Fin n → M := fun i ↦ (eS i).1
  let π : (Fin n → ℕ) → M := fun v ↦ ∏ i : Fin n, x i ^ v i
  have hπ_zero : π 0 = 1 := by simp [π]
  have hπ_add (u v : Fin n → ℕ) : π (u + v) = π u * π v := by
    simp only [π, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  have hπ_single (i : Fin n) : π (Pi.single i 1) = x i := by
    dsimp only [π]
    rw [Finset.prod_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same, pow_one]
  have hπ_surj : Function.Surjective π := by
    intro m
    have hm : m ∈ Submonoid.closure (S : Set M) := hS ▸ Submonoid.mem_top m
    induction hm using Submonoid.closure_induction with
    | mem s hs =>
      refine ⟨Pi.single (eS.symm ⟨s, hs⟩) 1, ?_⟩
      rw [hπ_single]
      simp [x]
    | one => exact ⟨0, hπ_zero⟩
    | mul _ _ _ _ ihx ihy =>
      rcases ihx with ⟨ux, rfl⟩
      rcases ihy with ⟨uy, rfl⟩
      exact ⟨ux + uy, hπ_add ux uy⟩
  let r : Fin n → ℕ := fun i ↦
    if h : GreenH (a * x i) a then
      Classical.choose (exists_pow_mul_eq_self_of_greenH (hfin a) h)
    else 1
  have hr_pos (i : Fin n) : 0 < r i := by
    dsimp only [r]
    split_ifs with h
    · exact (Classical.choose_spec (exists_pow_mul_eq_self_of_greenH (hfin a) h)).1
    · exact Nat.one_pos
  have hr_eq (i : Fin n) (h : GreenH (a * x i) a) : a * x i ^ r i = a := by
    simp only [r, h, ↓reduceDIte]
    exact (Classical.choose_spec (exists_pow_mul_eq_self_of_greenH (hfin a) h)).2
  let B : Fin n → ℕ := fun j ↦
    if hj : GreenH (a * x j) a then 0
    else Classical.choose (bounded_coord_of_not_greenH π hπ_zero hπ_add hπ_single hπ_surj hj)
  have hB_bound (j : Fin n) (hj : ¬ GreenH (a * x j) a) :
      ∀ v w : Fin n → ℕ, π v * π w = a → v j ≤ B j := by
    simp only [B, hj, ↓reduceDIte]
    exact Classical.choose_spec
      (bounded_coord_of_not_greenH π hπ_zero hπ_add hπ_single hπ_surj hj)
  -- Step 2: assume infinitely many contexts, yielding distinct nonempty annihilators `L(b k)`.
  by_contra hInfCtx
  let L : M → Set M := fun b ↦ {m : M | b * m = a}
  have hInfL : (Set.range L).Infinite := by
    intro hFinL
    have : Finite (Set.range L) := hFinL.to_subtype
    let toL : Set.range (golubovContext a) → Set.range L :=
      fun C ↦ ⟨L C.2.choose, C.2.choose, rfl⟩
    have hinj : Function.Injective toL := fun C₁ C₂ hEq ↦ Subtype.ext <| by
      have hL : L C₁.2.choose = L C₂.2.choose := congrArg Subtype.val hEq
      have hctx : golubovContext a C₁.2.choose = golubovContext a C₂.2.choose :=
        (golubovContext_eq_iff_annihilator_eq a _ _).mpr hL
      exact C₁.2.choose_spec.symm.trans (hctx.trans C₂.2.choose_spec)
    exact hInfCtx (Set.finite_coe_iff.mp (Finite.of_injective toL hinj))
  have hInfLne : (Set.range L \ {∅}).Infinite := hInfL.sdiff (Set.finite_singleton ∅)
  let emb := hInfLne.natEmbedding
  have hb_ex (k : ℕ) : ∃ b : M, L b = (emb k).1 := (emb k).2.1
  let b : ℕ → M := fun k ↦ Classical.choose (hb_ex k)
  have hb_eq (k : ℕ) : L (b k) = (emb k).1 := Classical.choose_spec (hb_ex k)
  have hb_ne {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) : L (b k₁) ≠ L (b k₂) := by
    rw [hb_eq k₁, hb_eq k₂]
    exact fun h ↦ hne (emb.injective (Subtype.ext h))
  have hb_nonempty (k : ℕ) : (L (b k)).Nonempty := by
    rw [hb_eq k, Set.nonempty_iff_ne_empty]
    exact (emb k).2.2
  have hvw_ex (k : ℕ) : ∃ p : (Fin n → ℕ) × (Fin n → ℕ),
      π p.1 = b k ∧ π p.1 * π p.2 = a := by
    obtain ⟨m, hm⟩ := hb_nonempty k
    obtain ⟨v, hv⟩ := hπ_surj (b k)
    obtain ⟨w, hw⟩ := hπ_surj m
    exact ⟨(v, w), hv, by rw [hv, hw]; exact hm⟩
  let v : ℕ → Fin n → ℕ := fun k ↦ (Classical.choose (hvw_ex k)).1
  let w : ℕ → Fin n → ℕ := fun k ↦ (Classical.choose (hvw_ex k)).2
  have hv_eq (k : ℕ) : π (v k) = b k := (Classical.choose_spec (hvw_ex k)).1
  have hvw_mul (k : ℕ) : π (v k) * π (w k) = a := (Classical.choose_spec (hvw_ex k)).2
  -- Step 3: use Dickson's lemma + finite signature for an ascending chain `L(b (g m))`.
  let Sig := (j : {j : Fin n // ¬ GreenH (a * x j) a}) → Fin (B j.1 + 1)
  let Mod := (i : {i : Fin n // GreenH (a * x i) a}) → Fin (r i.1)
  let sig : (Fin n → ℕ) → Sig × Mod := fun u ↦
    (fun j ↦ ⟨min (u j.1) (B j.1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
     fun i ↦ ⟨u i.1 % r i.1, Nat.mod_lt _ (hr_pos i.1)⟩)
  have hstep_diff : ∀ {u₁ u₂ : Fin n → ℕ}, u₁ ≤ u₂ → sig u₁ = sig u₂ →
      (∀ j : Fin n, ¬ GreenH (a * x j) a → u₁ j ≤ B j ∧ u₂ j ≤ B j) →
      ∃ c : M, a * c = a ∧ π u₂ = π u₁ * c := by
    intro u₁ u₂ hle hsig hbd
    let d : Fin n → ℕ := u₂ - u₁
    have hd0 : ∀ j : Fin n, ¬ GreenH (a * x j) a → d j = 0 := by
      intro j hj
      have hmin := congrArg (fun p : Sig × Mod ↦ (p.1 ⟨j, hj⟩).1) hsig
      dsimp only [sig] at hmin
      have h1 : u₁ j ≤ B j := (hbd j hj).1
      have h2 : u₂ j ≤ B j := (hbd j hj).2
      rw [Nat.min_eq_left h1, Nat.min_eq_left h2] at hmin
      change u₂ j - u₁ j = 0
      rw [hmin, Nat.sub_self]
    have hdr : ∀ i : Fin n, GreenH (a * x i) a → r i ∣ d i := by
      intro i hi
      have hmod := congrArg (fun p : Sig × Mod ↦ (p.2 ⟨i, hi⟩).1) hsig
      dsimp only [sig] at hmod
      exact (Nat.modEq_iff_dvd' (hle i)).mp hmod
    have hu₂ : u₂ = u₁ + d := by
      ext i
      have hle_i : u₁ i ≤ u₂ i := hle i
      change u₂ i = u₁ i + (u₂ i - u₁ i)
      omega
    refine ⟨π d, mul_pi_eq_self r (fun i hi ↦ hr_eq i hi) hd0 hdr, ?_⟩
    rw [hu₂, hπ_add]
  let rel : (Sig × Mod) × (Fin n → ℕ) → (Sig × Mod) × (Fin n → ℕ) → Prop :=
    fun p q ↦ p.1 = q.1 ∧ p.2 ≤ q.2
  have hrel_wqo : WellQuasiOrdered rel :=
    (Finite.wellQuasiOrdered (· = · : Sig × Mod → Sig × Mod → Prop)).prod wellQuasiOrdered_le
  have hrel_pre : IsPreorder ((Sig × Mod) × (Fin n → ℕ)) rel :=
    { refl := fun p ↦ ⟨rfl, le_rfl⟩
      trans := fun _ _ _ hpq hqr ↦ ⟨hpq.1.trans hqr.1, hpq.2.trans hqr.2⟩ }
  obtain ⟨g, hg⟩ := hrel_wqo.exists_monotone_subseq (fun k ↦ (sig (v k), v k))
  have hL_mono : ∀ {m k : ℕ}, m ≤ k → L (b (g m)) ⊆ L (b (g k)) := by
    intro m k hmk z hz
    have hgm := hg m k hmk
    have hbd : ∀ j : Fin n, ¬ GreenH (a * x j) a → v (g m) j ≤ B j ∧ v (g k) j ≤ B j :=
      fun j hj ↦ ⟨hB_bound j hj _ _ (hvw_mul (g m)), hB_bound j hj _ _ (hvw_mul (g k))⟩
    obtain ⟨c, hca, hpi⟩ := hstep_diff hgm.2 hgm.1 hbd
    change b (g k) * z = a
    rw [← hv_eq (g k), hpi, hv_eq (g m), mul_assoc, mul_comm c z, ← mul_assoc,
      show b (g m) * z = a from hz, hca]
  -- Step 4: extract separating witnesses `z m` and apply Dickson's lemma a second time.
  have hz_ex : ∀ m : ℕ, ∃ z : Fin n → ℕ,
      b (g (m + 1)) * π z = a ∧ b (g m) * π z ≠ a := by
    intro m
    have hss : L (b (g m)) ⊂ L (b (g (m + 1))) :=
      ssubset_iff_subset_ne.mpr
        ⟨hL_mono (Nat.le_succ m), hb_ne (g.strictMono (Nat.lt_succ_self m)).ne⟩
    obtain ⟨y, hy1, hy0⟩ := Set.exists_of_ssubset hss
    obtain ⟨z, rfl⟩ := hπ_surj y
    exact ⟨z, hy1, hy0⟩
  let z : ℕ → Fin n → ℕ := fun m ↦ Classical.choose (hz_ex m)
  have hz_in (m : ℕ) : b (g (m + 1)) * π (z m) = a := (Classical.choose_spec (hz_ex m)).1
  have hz_out (m : ℕ) : b (g m) * π (z m) ≠ a := (Classical.choose_spec (hz_ex m)).2
  obtain ⟨p, q, hpq, hpq_rel⟩ := hrel_wqo (fun m ↦ (sig (z m), z m))
  have hbd_z : ∀ j : Fin n, ¬ GreenH (a * x j) a → z p j ≤ B j ∧ z q j ≤ B j := by
    intro j hj
    refine ⟨hB_bound j hj (z p) (v (g (p + 1))) ?_,
      hB_bound j hj (z q) (v (g (q + 1))) ?_⟩
    · rw [mul_comm, hv_eq (g (p + 1))]; exact hz_in p
    · rw [mul_comm, hv_eq (g (q + 1))]; exact hz_in q
  obtain ⟨c, hca, hpi_z⟩ := hstep_diff hpq_rel.2 hpq_rel.1 hbd_z
  have hmem_q : b (g q) * π (z p) = a :=
    hL_mono (Nat.succ_le_of_lt hpq) (hz_in p)
  have hcontra : b (g q) * π (z q) = a := by
    rw [hpi_z, ← mul_assoc, hmem_q, hca]
  exact hz_out q hcontra

end CommMonoid

namespace CommSemigroup

open Semigroup

private lemma withOne_mul_coe_ne_one {S : Type u} [Semigroup S] (u : WithOne S) (a : S) :
    u * (a : WithOne S) ≠ 1 := by
  cases u using WithOne.cases_on with
  | one => rw [one_mul]; exact WithOne.coe_ne_one
  | coe t => rw [← WithOne.coe_mul]; exact WithOne.coe_ne_one

private lemma withOne_eq_one_of_greenH_one {S : Type u} [Semigroup S] {x : WithOne S}
    (hx : GreenH x (1 : WithOne S)) : x = 1 := by
  obtain ⟨⟨u, hu⟩, -⟩ := (greenL_monoid_iff (a := (1 : WithOne S)) (b := x)).mp hx.1.symm
  rcases eq_or_ne x 1 with rfl | hx1
  · rfl
  · obtain ⟨s, hs⟩ := WithOne.ne_one_iff_exists.mp hx1
    rw [← hs] at hu
    exact (withOne_mul_coe_ne_one u s hu).elim

private lemma withOne_ne_one_of_mem_greenHClass_coe {S : Type u} [Semigroup S] {a : S}
    {z : WithOne S} (hz : z ∈ greenHClass (a : WithOne S)) : z ≠ 1 := by
  intro hz1
  obtain ⟨u, hu⟩ := greenLLE_monoid_iff.mp hz.1.1
  rw [hz1] at hu
  exact withOne_mul_coe_ne_one u a hu

/-- **Miller--O'Reilly--Quick--Ruškuc theorem for commutative semigroups**: a finitely generated
commutative semigroup `S` is completely separable if and only if every Green $\mathcal{H}$-class
`Semigroup.greenHClass a` (`a : S`) is finite. -/
theorem isCompletelySeparable_iff_forall_finite_greenHClass {S : Type u} [CommSemigroup S]
    [IsMulFG S] :
    IsCompletelySeparable S ↔ ∀ a : S, Finite (greenHClass a) := by
  classical
  refine ⟨fun hCS a ↦ finite_greenHClass_of_isCompletelySeparable hCS a, fun hfin ↦ ?_⟩
  have : Monoid.FG (WithOne S) := fg_withOne
  have hfinW : ∀ z : WithOne S, Finite (greenHClass z) := by
    intro z
    induction z using WithOne.cases_on with
    | one =>
      have hsub : (greenHClass (1 : WithOne S)).Subsingleton := fun _ hx _ hy ↦
        (withOne_eq_one_of_greenH_one hx).trans (withOne_eq_one_of_greenH_one hy).symm
      exact hsub.finite.to_subtype
    | coe a =>
      have : Finite (greenHClass a) := hfin a
      let unoneZ (z : greenHClass (a : WithOne S)) : S :=
        WithOne.unone (withOne_ne_one_of_mem_greenHClass_coe z.2)
      have hunoneZ_coe (z : greenHClass (a : WithOne S)) : (unoneZ z : WithOne S) = z.1 :=
        WithOne.coe_unone _
      let f : greenHClass (a : WithOne S) → greenHClass a := fun z ↦
        ⟨unoneZ z, by
          have hH : GreenH (unoneZ z : WithOne S) (a : WithOne S) := by
            rw [hunoneZ_coe z]
            exact z.2
          refine ⟨⟨greenLLE_iff.mpr ?_, greenLLE_iff.mpr ?_⟩,
            ⟨greenRLE_iff.mpr ?_, greenRLE_iff.mpr ?_⟩⟩
          · exact greenLLE_monoid_iff.mp hH.1.1
          · exact greenLLE_monoid_iff.mp hH.1.2
          · exact greenRLE_monoid_iff.mp hH.2.1
          · exact greenRLE_monoid_iff.mp hH.2.2⟩
      refine Finite.of_injective f fun z₁ z₂ hEq ↦ Subtype.ext ?_
      have hun : unoneZ z₁ = unoneZ z₂ := congrArg Subtype.val hEq
      rw [← hunoneZ_coe z₁, ← hunoneZ_coe z₂, hun]
  exact IsCompletelySeparable.of_injective WithOne.coeMulHom WithOne.coe_injective
    (CommMonoid.isCompletelySeparable_iff_forall_finite_greenHClass.mpr hfinW)

end CommSemigroup

/-! ### 3. Concrete `[Nontrivial]` Positive and Separation Examples -/

namespace CommMonoid

open Semigroup

/-- Every free finitely generated commutative monoid `Multiplicative (Fin n → ℕ)` is completely
separable. -/
theorem isCompletelySeparable_multiplicative_fin_nat (n : ℕ) :
    IsCompletelySeparable (Multiplicative (Fin n → ℕ)) := by
  classical
  have hfg : Monoid.FG (Multiplicative (Fin n → ℕ)) := by
    refine Monoid.isMulFG_iff.mpr
      ⟨Finset.univ.image (fun i : Fin n ↦ Multiplicative.ofAdd (Pi.single (M := fun _ ↦ ℕ) i 1)),
        eq_top_iff.mpr fun x _ ↦ ?_⟩
    have hx : x = ∏ i : Fin n, Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd x i)) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_prod]
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    refine Submonoid.prod_mem _ fun i _ ↦ ?_
    have hpow : Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd x i)) =
        (Multiplicative.ofAdd (Pi.single (M := fun _ ↦ ℕ) i 1)) ^ (Multiplicative.toAdd x i) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul]
      ext j
      by_cases hij : j = i
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
    rw [hpow]
    exact Submonoid.pow_mem _ (Submonoid.subset_closure
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) _
  have : Monoid.FG (Multiplicative (Fin n → ℕ)) := hfg
  refine isCompletelySeparable_iff_forall_finite_greenHClass.mpr fun a ↦ ?_
  have hsub : (greenHClass a).Subsingleton := by
    have eq_of_greenH : ∀ {x : Multiplicative (Fin n → ℕ)}, x ∈ greenHClass a → x = a := by
      intro x hx
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := greenR_monoid_iff.mp hx.2
      have hu' : Multiplicative.toAdd a + Multiplicative.toAdd u = Multiplicative.toAdd x := by
        simpa [toAdd_mul] using congrArg Multiplicative.toAdd hu
      have hv' : Multiplicative.toAdd x + Multiplicative.toAdd v = Multiplicative.toAdd a := by
        simpa [toAdd_mul] using congrArg Multiplicative.toAdd hv
      apply Multiplicative.toAdd.injective
      ext i
      have h1 := congrFun hu' i
      have h2 := congrFun hv' i
      dsimp at h1 h2
      omega
    exact fun x hx y hy ↦ (eq_of_greenH hx).trans (eq_of_greenH hy).symm
  exact hsub.finite.to_subtype

/-- The free monogenic monoid `Multiplicative ℕ` is completely separable. -/
theorem freeMonogenic_isCompletelySeparable :
    IsCompletelySeparable (Multiplicative ℕ) := by
  let e : Multiplicative (Fin 1 → ℕ) ≃* Multiplicative ℕ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd x 0)
      invFun := fun y ↦ Multiplicative.ofAdd (fun _ ↦ Multiplicative.toAdd y)
      left_inv := fun x ↦ Multiplicative.toAdd.injective (funext fun i ↦ by
        rw [Fin.eq_zero i]; rfl)
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact (isCompletelySeparable_congr e).mp (isCompletelySeparable_multiplicative_fin_nat 1)

/-- `Multiplicative (ℤ × ℕ)` is a finitely generated commutative monoid and hence residually
finite. -/
theorem isResiduallyFinite_multiplicative_int_prod_nat :
    IsResiduallyFinite (Multiplicative (ℤ × ℕ)) :=
  isResiduallyFinite_of_fg

/-- `Multiplicative (ℤ × ℕ)` fails complete separability because its Green $\mathcal{H}$-class
of the identity is isomorphic to `ℤ` and hence infinite. -/
theorem not_isCompletelySeparable_multiplicative_int_prod_nat :
    ¬ IsCompletelySeparable (Multiplicative (ℤ × ℕ)) := by
  intro hCS
  have hfin : Finite (greenHClass (1 : Multiplicative (ℤ × ℕ))) :=
    finite_greenHClass_of_isCompletelySeparable hCS 1
  let f : ℤ → greenHClass (1 : Multiplicative (ℤ × ℕ)) := fun k ↦
    ⟨Multiplicative.ofAdd (k, 0),
      ⟨⟨greenLLE_monoid_iff.mpr ⟨Multiplicative.ofAdd (k, 0), mul_one _⟩,
        greenLLE_monoid_iff.mpr ⟨Multiplicative.ofAdd (-k, 0), by
          rw [← ofAdd_add]
          simp⟩⟩,
      ⟨greenRLE_monoid_iff.mpr ⟨Multiplicative.ofAdd (k, 0), one_mul _⟩,
        greenRLE_monoid_iff.mpr ⟨Multiplicative.ofAdd (-k, 0), by
          rw [← ofAdd_add]
          simp⟩⟩⟩⟩
  have hinj : Function.Injective f := fun k₁ k₂ hEq ↦ by
    have hv := congrArg (fun z : greenHClass (1 : Multiplicative (ℤ × ℕ)) ↦
      (Multiplicative.toAdd z.1).1) hEq
    simpa [f] using hv
  exact (Infinite.of_injective f hinj).not_finite hfin

/-- Non-vacuity witness: `Multiplicative ℕ` is a nontrivial finitely generated commutative monoid
that is completely separable. -/
theorem exists_nontrivial_fg_isCompletelySeparable :
    ∃ (M : Type) (_ : CommMonoid M) (_ : Nontrivial M),
      Monoid.FG M ∧ IsCompletelySeparable M :=
  ⟨Multiplicative ℕ, inferInstance,
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩,
    inferInstance, freeMonogenic_isCompletelySeparable⟩

/-- Separation witness: `Multiplicative (ℤ × ℕ)` is a nontrivial finitely generated commutative
monoid that is residually finite yet fails complete separability. -/
theorem exists_nontrivial_fg_isResiduallyFinite_not_isCompletelySeparable :
    ∃ (M : Type) (_ : CommMonoid M) (_ : Nontrivial M),
      Monoid.FG M ∧ IsResiduallyFinite M ∧ ¬ IsCompletelySeparable M :=
  ⟨Multiplicative (ℤ × ℕ), inferInstance,
    ⟨⟨Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), by decide⟩⟩,
    inferInstance, isResiduallyFinite_multiplicative_int_prod_nat,
    not_isCompletelySeparable_multiplicative_int_prod_nat⟩

end CommMonoid

end PaperLib
