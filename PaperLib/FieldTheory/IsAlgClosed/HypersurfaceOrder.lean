module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Hypersurface Nullstellensatz Factorization and Rational Order

This module develops Nullstellensatz-driven UFD factorization for multivariate polynomials
nonvanishing off an irreducible hypersurface over an algebraically closed field `K`, the
resulting `Z(R)`-adic order representation for rational functions `P / Q`, homogeneous scaling
and degree relations, and separating witnesses for both irreducibility and algebraic closedness.

1. **Nonvanishing, identity principle, and radical divisibility**: over an algebraically closed
   field `K` and finite index type `σ`, every nonzero polynomial `p : MvPolynomial σ K` admits an
   evaluation point `a : σ → K` with `eval a p ≠ 0`, yielding the identity principle
   `eq_zero_of_forall_eval_eq_zero_of_isAlgClosed` and `funext_eval`, together with principal
   radical divisibility `dvd_pow_of_forall_eval_eq_zero` and its prime specialization
   `dvd_of_prime_of_forall_eval_eq_zero`.
2. **Irreducible hypersurface power theorem**: any polynomial `P : MvPolynomial σ K` that never
   vanishes off the zero locus of an irreducible polynomial `R` is uniquely of the form
   `C (u : K) * R ^ n` for `(u, n) : Kˣ × ℕ`
   (`eq_C_mul_pow_of_irreducible_of_forall_eval_ne_zero`), together with the equivalent
   `zeroLocus`-inclusion formulation
   (`eq_C_mul_pow_of_irreducible_of_zeroLocus_subset`).
3. **Rational function `Z(R)`-adic order theorem**: for polynomials `P, Q : MvPolynomial σ K`
   nonvanishing off `{a | eval a R = 0}` with `Irreducible R`, there exists a unique pair
   `(u, q) : Kˣ × ℤ` such that `eval a P / eval a Q = (u : K) * (eval a R) ^ q` whenever
   `eval a R ≠ 0` (`existsUnique_zpow_of_irreducible_of_forall_eval_ne_zero`). Nonnegative order
   corresponds to `P = C (u : K) * Q * R ^ q.toNat`, nonpositive order to
   `Q = C (u⁻¹ : K) * P * R ^ (-q).toNat`, and zero order to `P = C (u : K) * Q`.
4. **Homogeneous scaling and degree relation**: when `P`, `Q`, and `R` are homogeneous of degrees
   `dP`, `dQ`, `dR` with `Irreducible R`, any `Z(R)`-adic power identity forces
   `q * (R.totalDegree : ℤ) = (dP : ℤ) - (dQ : ℤ)` (`zpow_mul_totalDegree_eq_of_isHomogeneous`),
   together with the equivalent `dR`-degree form (`zpow_mul_deg_eq_of_isHomogeneous`) and a
   constant-quotient degree criterion (`zpow_eq_zero_iff_eq_of_isHomogeneous`).
5. **Non-vacuity and sharpness witnesses**: concrete irreducible hyperplane witness
   `R = X (0 : Fin 2) - X 1` over any `[Field K] [IsAlgClosed K]` with an active nonvanishing
   rational function witness, a reducibility counterexample `R = X (0 : Fin 2) * X 1` with
   `P = X 0`, and a non-algebraically-closed counterexample over `ℝ` (`R = X 0`,
   `P = X (0 : Fin 1) ^ 2 + 1`).

## Main declarations

- `MvPolynomial.exists_eval_ne_zero_of_ne_zero`,
  `MvPolynomial.eq_zero_of_forall_eval_eq_zero_of_isAlgClosed`,
  `MvPolynomial.funext_eval`, `MvPolynomial.dvd_pow_of_forall_eval_eq_zero`,
  `MvPolynomial.dvd_of_prime_of_forall_eval_eq_zero`.
- `MvPolynomial.eq_C_mul_pow_of_irreducible_of_forall_eval_ne_zero`,
  `MvPolynomial.eq_C_mul_pow_of_irreducible_of_zeroLocus_subset`,
  `MvPolynomial.existsUnique_C_mul_pow_iff_forall_eval_ne_zero`,
  `MvPolynomial.existsUnique_C_mul_pow_iff_zeroLocus_subset`.
- `MvPolynomial.existsUnique_zpow_of_irreducible_of_forall_eval_ne_zero`,
  `MvPolynomial.eq_C_mul_mul_pow_of_zpow_nonneg`,
  `MvPolynomial.eq_C_mul_mul_pow_of_zpow_nonpos`,
  `MvPolynomial.eq_C_mul_of_zpow_eq_zero`.
- `MvPolynomial.zpow_mul_totalDegree_eq_of_isHomogeneous`,
  `MvPolynomial.zpow_mul_deg_eq_of_isHomogeneous`,
  `MvPolynomial.zpow_eq_zero_iff_eq_of_isHomogeneous`.
- `MvPolynomial.irreducible_X_zero_sub_X_one`,
  `MvPolynomial.exists_hypersurface_order_witness`,
  `MvPolynomial.reducible_hypersurface_not_eq_C_mul_pow`,
  `MvPolynomial.real_hypersurface_not_eq_C_mul_pow`.
-/

@[expose] public section

namespace MvPolynomial

/-! ### Helper lemmas on total degrees and unit scalars -/

section DegreeHelpers

variable {σ K : Type*} [Field K]

private lemma totalDegree_pow_eq_mul {R : MvPolynomial σ K} (hR : R ≠ 0) (n : ℕ) :
    (R ^ n).totalDegree = n * R.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero n hR) hR, ih, Nat.succ_mul]

private lemma totalDegree_C_mul_pow {u : Kˣ} {R : MvPolynomial σ K} (hR : R ≠ 0) (n : ℕ) :
    (C (u : K) * R ^ n).totalDegree = n * R.totalDegree := by
  rw [totalDegree_mul_of_isDomain (by simp [u.ne_zero]) (pow_ne_zero n hR),
    totalDegree_C, zero_add, totalDegree_pow_eq_mul hR n]

private lemma totalDegree_pos_of_irreducible {R : MvPolynomial σ K} (hR : Irreducible R) :
    0 < R.totalDegree := by
  refine Nat.pos_of_ne_zero fun h0 ↦ hR.not_isUnit ?_
  exact (isUnit_iff_totalDegree_eq_zero hR.ne_zero).mpr h0

private lemma exists_unit_C_of_isUnit {p : MvPolynomial σ K} (hp : IsUnit p) :
    ∃ u : Kˣ, p = C (u : K) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hdeg : p.totalDegree = 0 := (isUnit_iff_totalDegree_eq_zero hp0).mp hp
  have hC : p = C (p.coeff 0) := (totalDegree_eq_zero_iff_eq_C (p := p)).mp hdeg
  have hc0 : p.coeff 0 ≠ 0 := fun hc ↦ hp0 (by rw [hC, hc, C_0])
  exact ⟨Units.mk0 (p.coeff 0) hc0, hC⟩

private lemma C_mul_pow_inj {R : MvPolynomial σ K} (hR : Irreducible R) {u₁ u₂ : Kˣ} {n₁ n₂ : ℕ}
    (heq : C (u₁ : K) * R ^ n₁ = C (u₂ : K) * R ^ n₂) : u₁ = u₂ ∧ n₁ = n₂ := by
  have hR0 : R ≠ 0 := hR.ne_zero
  have hRdeg : 0 < R.totalDegree := totalDegree_pos_of_irreducible hR
  have hdeg : n₁ * R.totalDegree = n₂ * R.totalDegree := by
    have h := congrArg totalDegree heq
    rwa [totalDegree_C_mul_pow hR0, totalDegree_C_mul_pow hR0] at h
  have hn : n₁ = n₂ := Nat.eq_of_mul_eq_mul_right hRdeg hdeg
  subst hn
  have hC : C (u₁ : K) = C (u₂ : K) := mul_right_cancel₀ (pow_ne_zero n₁ hR0) heq
  exact ⟨Units.ext (C_injective σ K hC), rfl⟩

end DegreeHelpers

/-! ### Nonvanishing, identity principle, and radical divisibility -/

section NonvanishingAndRadical

variable {σ K : Type*} [Field K] [IsAlgClosed K] [Finite σ]

/-- Every polynomial over an algebraically closed field `K` in finitely many variables that
vanishes at every point `a : σ → K` is the zero polynomial. -/
theorem eq_zero_of_forall_eval_eq_zero_of_isAlgClosed {p : MvPolynomial σ K}
    (h : ∀ a : σ → K, eval a p = 0) : p = 0 := by
  have hmem : p ∈ (⊥ : Ideal (MvPolynomial σ K)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro a _
    simpa only [aeval_eq_eval] using h a
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hmem
  exact eq_zero_of_pow_eq_zero (Ideal.mem_bot.mp hm)

/-- Every nonzero polynomial `p : MvPolynomial σ K` over an algebraically closed field `K` in
finitely many variables admits a point `a : σ → K` with `eval a p ≠ 0`. -/
theorem exists_eval_ne_zero_of_ne_zero {p : MvPolynomial σ K} (hp : p ≠ 0) :
    ∃ a : σ → K, eval a p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (eq_zero_of_forall_eval_eq_zero_of_isAlgClosed h)

/-- Two polynomials in `MvPolynomial σ K` over an algebraically closed field `K` in finitely many
variables that agree at every evaluation point `a : σ → K` are equal. -/
theorem funext_eval {p q : MvPolynomial σ K} (h : ∀ a : σ → K, eval a p = eval a q) : p = q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_eval_eq_zero_of_isAlgClosed fun a ↦ ?_
  rw [map_sub, h a, sub_self]

/-- **Principal Nullstellensatz divisibility**: if `p, q : MvPolynomial σ K` over an algebraically
closed field `K` in finitely many variables satisfy `eval a q = 0 → eval a p = 0` for all `a`, then
`q` divides some power `p ^ m`. -/
theorem dvd_pow_of_forall_eval_eq_zero {p q : MvPolynomial σ K}
    (h : ∀ a : σ → K, eval a q = 0 → eval a p = 0) : ∃ m : ℕ, q ∣ p ^ m := by
  have hmem : p ∈ (Ideal.span ({q} : Set (MvPolynomial σ K))).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro a ha
    rw [aeval_eq_eval]
    refine h a ?_
    simpa only [aeval_eq_eval] using ha q (Ideal.subset_span (Set.mem_singleton q))
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hmem
  exact ⟨m, Ideal.mem_span_singleton.mp hm⟩

/-- **Prime Nullstellensatz divisibility**: if `q : MvPolynomial σ K` is prime and every zero of
`q` is a zero of `R`, then `q ∣ R`. -/
theorem dvd_of_prime_of_forall_eval_eq_zero {q R : MvPolynomial σ K} (hq : Prime q)
    (h : ∀ a : σ → K, eval a q = 0 → eval a R = 0) : q ∣ R := by
  obtain ⟨m, hm⟩ := dvd_pow_of_forall_eval_eq_zero h
  exact hq.dvd_of_dvd_pow hm

end NonvanishingAndRadical

/-! ### Irreducible hypersurface power theorem -/

section IrreducibleHypersurfacePower

variable {σ K : Type*} [Field K] [IsAlgClosed K] [Finite σ]

/-- **Irreducible hypersurface power theorem**: over an algebraically closed field `K` in finitely
many variables `σ`, if `R : MvPolynomial σ K` is irreducible and `P : MvPolynomial σ K` vanishes
nowhere outside `{a | eval a R = 0}`, then there exists a unique `(u, n) : Kˣ × ℕ` such that
`P = C (u : K) * R ^ n`. -/
theorem eq_C_mul_pow_of_irreducible_of_forall_eval_ne_zero {R P : MvPolynomial σ K}
    (hR : Irreducible R) (hvan : ∀ a : σ → K, eval a R ≠ 0 → eval a P ≠ 0) :
    ∃! p : Kˣ × ℕ, P = C (p.1 : K) * R ^ p.2 := by
  have hP0 : P ≠ 0 := by
    obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hR.ne_zero
    intro h0
    exact hvan a ha (by rw [h0, map_zero])
  have hex : ∃ p : Kˣ × ℕ, P = C (p.1 : K) * R ^ p.2 := by
    induction P using WfDvdMonoid.induction_on_irreducible with
    | zero => exact (hP0 rfl).elim
    | unit Q hQ =>
      obtain ⟨u, rfl⟩ := exists_unit_C_of_isUnit hQ
      exact ⟨(u, 0), by simp⟩
    | mul Q q hQ0 hq ih =>
      have hvanQ : ∀ a : σ → K, eval a R ≠ 0 → eval a Q ≠ 0 := fun a ha hQa ↦
        hvan a ha (by rw [map_mul, hQa, mul_zero])
      have hvanq : ∀ a : σ → K, eval a R ≠ 0 → eval a q ≠ 0 := fun a ha hqa ↦
        hvan a ha (by rw [map_mul, hqa, zero_mul])
      obtain ⟨⟨uQ, nQ⟩, hQeq⟩ := ih hvanQ hQ0
      have hqPrime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
      have hqDvdR : q ∣ R := dvd_of_prime_of_forall_eval_eq_zero hqPrime fun a hqa ↦ by
        by_contra hRa
        exact hvanq a hRa hqa
      obtain ⟨s, hs⟩ := hqDvdR
      have hsUnit : IsUnit s := (hR.isUnit_or_isUnit hs).resolve_left hq.not_isUnit
      obtain ⟨us, rfl⟩ := exists_unit_C_of_isUnit hsUnit
      have hqeq : q = C ((us⁻¹ : Kˣ) : K) * R := by
        rw [hs, mul_left_comm, ← map_mul]
        simp
      refine ⟨(us⁻¹ * uQ, nQ + 1), ?_⟩
      rw [hqeq, hQeq, pow_succ, Units.val_mul, map_mul]
      ring
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, hp, ?_⟩
  rintro ⟨u, n⟩ heq
  have ⟨hu, hn⟩ := C_mul_pow_inj hR (heq.symm.trans hp)
  exact Prod.ext hu hn

/-- **Irreducible hypersurface power theorem (zero-locus inclusion form)**: if `R` is irreducible
and `zeroLocus K (Ideal.span {P}) ⊆ zeroLocus K (Ideal.span {R})`, then there exists a unique
`(u, n) : Kˣ × ℕ` such that `P = C (u : K) * R ^ n`. -/
theorem eq_C_mul_pow_of_irreducible_of_zeroLocus_subset {R P : MvPolynomial σ K}
    (hR : Irreducible R)
    (hsub : zeroLocus K (Ideal.span ({P} : Set (MvPolynomial σ K))) ⊆
      zeroLocus K (Ideal.span ({R} : Set (MvPolynomial σ K)))) :
    ∃! p : Kˣ × ℕ, P = C (p.1 : K) * R ^ p.2 := by
  have hvan : ∀ a : σ → K, eval a R ≠ 0 → eval a P ≠ 0 := by
    intro a hRa hPa
    have haP : a ∈ zeroLocus K (Ideal.span ({P} : Set (MvPolynomial σ K))) := by
      rw [zeroLocus_span]
      intro f hf
      rw [Set.mem_singleton_iff.mp hf, aeval_eq_eval]
      exact hPa
    have haR := hsub haP
    rw [zeroLocus_span] at haR
    exact hRa (by simpa only [aeval_eq_eval] using haR R (Set.mem_singleton R))
  exact eq_C_mul_pow_of_irreducible_of_forall_eval_ne_zero hR hvan

/-- **Irreducible hypersurface power theorem (biconditional evaluation form)**: over an
algebraically closed field `K` in finitely many variables `σ` with `R` irreducible, a polynomial
`P` vanishes nowhere outside `{a | eval a R = 0}` if and only if there exists a unique
`(u, n) : Kˣ × ℕ` such that `P = C (u : K) * R ^ n`. -/
theorem existsUnique_C_mul_pow_iff_forall_eval_ne_zero {R P : MvPolynomial σ K}
    (hR : Irreducible R) :
    (∀ a : σ → K, eval a R ≠ 0 → eval a P ≠ 0) ↔
      ∃! p : Kˣ × ℕ, P = C (p.1 : K) * R ^ p.2 := by
  refine ⟨eq_C_mul_pow_of_irreducible_of_forall_eval_ne_zero hR, ?_⟩
  rintro ⟨⟨u, n⟩, rfl, -⟩ a hRa
  rw [map_mul, eval_C, map_pow]
  exact mul_ne_zero u.ne_zero (pow_ne_zero n hRa)

/-- **Irreducible hypersurface power theorem (biconditional zero-locus form)**: over an
algebraically closed field `K` in finitely many variables `σ` with `R` irreducible,
`zeroLocus K (Ideal.span {P}) ⊆ zeroLocus K (Ideal.span {R})` if and only if there exists a
unique `(u, n) : Kˣ × ℕ` such that `P = C (u : K) * R ^ n`. -/
theorem existsUnique_C_mul_pow_iff_zeroLocus_subset {R P : MvPolynomial σ K}
    (hR : Irreducible R) :
    zeroLocus K (Ideal.span ({P} : Set (MvPolynomial σ K))) ⊆
        zeroLocus K (Ideal.span ({R} : Set (MvPolynomial σ K))) ↔
      ∃! p : Kˣ × ℕ, P = C (p.1 : K) * R ^ p.2 := by
  refine ⟨eq_C_mul_pow_of_irreducible_of_zeroLocus_subset hR, ?_⟩
  rintro ⟨⟨u, n⟩, rfl, -⟩ a haP
  rw [zeroLocus_span] at haP ⊢
  intro f hf
  rw [Set.mem_singleton_iff.mp hf, aeval_eq_eval]
  have hPa : eval a (C (u : K) * R ^ n) = 0 := by
    simpa only [aeval_eq_eval] using haP (C (u : K) * R ^ n) (Set.mem_singleton _)
  rw [map_mul, eval_C, map_pow] at hPa
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hPa).resolve_left u.ne_zero)

end IrreducibleHypersurfacePower

/-! ### Rational function `Z(R)`-adic order theorem -/

section RationalHypersurfaceOrder

variable {σ K : Type*} [Field K] [IsAlgClosed K] [Finite σ]

private lemma eq_zero_of_forall_eval_ne_zero_imp {R F : MvPolynomial σ K} (hR : R ≠ 0)
    (h : ∀ a : σ → K, eval a R ≠ 0 → eval a F = 0) : F = 0 := by
  have hRF : R * F = 0 := by
    refine eq_zero_of_forall_eval_eq_zero_of_isAlgClosed fun a ↦ ?_
    rw [map_mul]
    by_cases hRa : eval a R = 0
    · rw [hRa, zero_mul]
    · rw [h a hRa, mul_zero]
  exact (mul_eq_zero.mp hRF).resolve_left hR

private lemma eval_zpow_eq_iff_poly_nonneg {R P Q : MvPolynomial σ K} (hR : R ≠ 0) (u : Kˣ)
    {q : ℤ} (hq : 0 ≤ q) (hQ : ∀ a : σ → K, eval a R ≠ 0 → eval a Q ≠ 0) :
    (∀ a : σ → K, eval a R ≠ 0 → eval a P / eval a Q = (u : K) * (eval a R) ^ q) ↔
      P = C (u : K) * Q * R ^ q.toNat := by
  have hq' : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
  constructor
  · intro h
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_eval_ne_zero_imp hR fun a hRa ↦ ?_
    have hQa : eval a Q ≠ 0 := hQ a hRa
    have hdiv := h a hRa
    rw [div_eq_iff hQa, ← hq', zpow_natCast] at hdiv
    rw [map_sub, map_mul, map_mul, eval_C, map_pow, hdiv]
    ring
  · rintro rfl a hRa
    have hQa : eval a Q ≠ 0 := hQ a hRa
    rw [div_eq_iff hQa, map_mul, map_mul, eval_C, map_pow]
    conv_rhs => rw [← hq', zpow_natCast]
    ring

private lemma eval_zpow_eq_iff_poly_nonpos {R P Q : MvPolynomial σ K} (hR : R ≠ 0) (u : Kˣ)
    {q : ℤ} (hq : q ≤ 0) (hQ : ∀ a : σ → K, eval a R ≠ 0 → eval a Q ≠ 0) :
    (∀ a : σ → K, eval a R ≠ 0 → eval a P / eval a Q = (u : K) * (eval a R) ^ q) ↔
      Q = C ((u⁻¹ : Kˣ) : K) * P * R ^ (-q).toNat := by
  have hq' : ((-q).toNat : ℤ) = -q := Int.toNat_of_nonneg (neg_nonneg.mpr hq)
  constructor
  · intro h
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_eval_ne_zero_imp hR fun a hRa ↦ ?_
    have hQa : eval a Q ≠ 0 := hQ a hRa
    have hdiv := h a hRa
    rw [div_eq_iff hQa] at hdiv
    have hz : (eval a R) ^ q * (eval a R) ^ (-q).toNat = 1 := by
      rw [← zpow_natCast, hq', ← zpow_add₀ hRa, add_neg_cancel, zpow_zero]
    rw [map_sub, map_mul, map_mul, eval_C, map_pow, hdiv, Units.val_inv_eq_inv_val]
    calc
      eval a Q - (u : K)⁻¹ * ((u : K) * eval a R ^ q * eval a Q) * eval a R ^ (-q).toNat
          = eval a Q - ((u : K)⁻¹ * (u : K)) * ((eval a R) ^ q * (eval a R) ^ (-q).toNat) *
              eval a Q := by ring
      _ = eval a Q - 1 * 1 * eval a Q := by rw [inv_mul_cancel₀ u.ne_zero, hz]
      _ = 0 := by ring
  · rintro rfl a hRa
    have hQa : eval a (C ((u⁻¹ : Kˣ) : K) * P * R ^ (-q).toNat) ≠ 0 := hQ a hRa
    rw [div_eq_iff hQa, map_mul, map_mul, eval_C, map_pow, Units.val_inv_eq_inv_val]
    have hz : (eval a R) ^ q * (eval a R) ^ (-q).toNat = 1 := by
      rw [← zpow_natCast, hq', ← zpow_add₀ hRa, add_neg_cancel, zpow_zero]
    calc
      eval a P = ((u : K) * (u : K)⁻¹) * ((eval a R) ^ q * (eval a R) ^ (-q).toNat) * eval a P := by
        rw [mul_inv_cancel₀ u.ne_zero, hz, one_mul, one_mul]
      _ = (u : K) * eval a R ^ q * ((u : K)⁻¹ * eval a P * eval a R ^ (-q).toNat) := by ring

/-- **Rational function `Z(R)`-adic order theorem**: over an algebraically closed field `K` in
finitely many variables `σ`, if `R` is irreducible and `P, Q : MvPolynomial σ K` both vanish
nowhere outside `{a | eval a R = 0}`, then there exists a unique `(u, q) : Kˣ × ℤ` such that
`eval a P / eval a Q = (u : K) * (eval a R) ^ q` for all `a : σ → K` with `eval a R ≠ 0`. -/
theorem existsUnique_zpow_of_irreducible_of_forall_eval_ne_zero {R P Q : MvPolynomial σ K}
    (hR : Irreducible R)
    (hPQ : ∀ a : σ → K, eval a R ≠ 0 → eval a P ≠ 0 ∧ eval a Q ≠ 0) :
    ∃! pq : Kˣ × ℤ, ∀ a : σ → K, eval a R ≠ 0 →
      eval a P / eval a Q = (pq.1 : K) * (eval a R) ^ pq.2 := by
  obtain ⟨⟨uP, nP⟩, hPeq, _⟩ :=
    eq_C_mul_pow_of_irreducible_of_forall_eval_ne_zero hR fun a ha ↦ (hPQ a ha).1
  obtain ⟨⟨uQ, nQ⟩, hQeq, _⟩ :=
    eq_C_mul_pow_of_irreducible_of_forall_eval_ne_zero hR fun a ha ↦ (hPQ a ha).2
  refine ⟨(uP * uQ⁻¹, (nP : ℤ) - (nQ : ℤ)), ?_, ?_⟩
  · intro a hRa
    rw [hPeq, hQeq, map_mul, map_mul, eval_C, eval_C, map_pow, map_pow,
      Units.val_mul, Units.val_inv_eq_inv_val, zpow_sub₀ hRa, zpow_natCast, zpow_natCast]
    field_simp [uQ.ne_zero, pow_ne_zero nQ hRa]
  · rintro ⟨u, q⟩ h
    have hR0 : R ≠ 0 := hR.ne_zero
    have hQne : ∀ a : σ → K, eval a R ≠ 0 → eval a Q ≠ 0 := fun a ha ↦ (hPQ a ha).2
    rcases le_total 0 q with hq | hq
    · have hpoly : P = C (u : K) * Q * R ^ q.toNat :=
        (eval_zpow_eq_iff_poly_nonneg hR0 u hq hQne).mp h
      rw [hPeq, hQeq] at hpoly
      have hmul : C (uP : K) * R ^ nP = C ((u * uQ : Kˣ) : K) * R ^ (nQ + q.toNat) := by
        rw [hpoly, Units.val_mul, map_mul, pow_add]
        ring
      have ⟨hu, hn⟩ := C_mul_pow_inj hR hmul
      refine Prod.ext ?_ ?_
      · rw [hu, mul_inv_cancel_right]
      · have hq' : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
        omega
    · have hpoly : Q = C ((u⁻¹ : Kˣ) : K) * P * R ^ (-q).toNat :=
        (eval_zpow_eq_iff_poly_nonpos hR0 u hq hQne).mp h
      rw [hPeq, hQeq] at hpoly
      have hmul : C (uQ : K) * R ^ nQ = C ((u⁻¹ * uP : Kˣ) : K) * R ^ (nP + (-q).toNat) := by
        rw [hpoly, Units.val_mul, map_mul, pow_add]
        ring
      have ⟨hu, hn⟩ := C_mul_pow_inj hR hmul
      refine Prod.ext ?_ ?_
      · have : u * uQ = uP := by rw [hu, mul_inv_cancel_left]
        rw [← this, mul_inv_cancel_right]
      · have hq' : ((-q).toNat : ℤ) = -q := Int.toNat_of_nonneg (neg_nonneg.mpr hq)
        omega

/-- **Polynomial quotient criterion**: if `eval a P / eval a Q = (u : K) * (eval a R) ^ q` off the
zero locus of a nonzero polynomial `R`, and `0 ≤ q`, then `P = C (u : K) * Q * R ^ q.toNat`. -/
theorem eq_C_mul_mul_pow_of_zpow_nonneg {R P Q : MvPolynomial σ K} (hR : R ≠ 0) {u : Kˣ} {q : ℤ}
    (hq : 0 ≤ q) (hQ : ∀ a : σ → K, eval a R ≠ 0 → eval a Q ≠ 0)
    (h : ∀ a : σ → K, eval a R ≠ 0 → eval a P / eval a Q = (u : K) * (eval a R) ^ q) :
    P = C (u : K) * Q * R ^ q.toNat :=
  (eval_zpow_eq_iff_poly_nonneg hR u hq hQ).mp h

/-- **Reciprocal polynomial criterion**: if `eval a P / eval a Q = (u : K) * (eval a R) ^ q` off
the zero locus of a nonzero polynomial `R`, and `q ≤ 0`, then
`Q = C ((u⁻¹ : Kˣ) : K) * P * R ^ (-q).toNat`. -/
theorem eq_C_mul_mul_pow_of_zpow_nonpos {R P Q : MvPolynomial σ K} (hR : R ≠ 0) {u : Kˣ} {q : ℤ}
    (hq : q ≤ 0) (hQ : ∀ a : σ → K, eval a R ≠ 0 → eval a Q ≠ 0)
    (h : ∀ a : σ → K, eval a R ≠ 0 → eval a P / eval a Q = (u : K) * (eval a R) ^ q) :
    Q = C ((u⁻¹ : Kˣ) : K) * P * R ^ (-q).toNat :=
  (eval_zpow_eq_iff_poly_nonpos hR u hq hQ).mp h

/-- **Constant quotient criterion**: if `eval a P / eval a Q = (u : K)` off the zero locus of a
nonzero polynomial `R` (order `q = 0`), then `P = C (u : K) * Q`. -/
theorem eq_C_mul_of_zpow_eq_zero {R P Q : MvPolynomial σ K} (hR : R ≠ 0) {u : Kˣ} {q : ℤ}
    (hq : q = 0) (hQ : ∀ a : σ → K, eval a R ≠ 0 → eval a Q ≠ 0)
    (h : ∀ a : σ → K, eval a R ≠ 0 → eval a P / eval a Q = (u : K) * (eval a R) ^ q) :
    P = C (u : K) * Q := by
  have hpoly := eq_C_mul_mul_pow_of_zpow_nonneg hR (le_of_eq hq.symm) hQ h
  simpa [hq] using hpoly

end RationalHypersurfaceOrder

/-! ### Homogeneous scaling and degree relation -/

section HomogeneousScaling

variable {σ K : Type*} [Field K] [IsAlgClosed K] [Finite σ]

/-- **Homogeneous `Z(R)`-adic degree relation (total-degree form)**: if `R` is irreducible,
`P`, `Q`, `R` are homogeneous of degrees `dP`, `dQ`, `dR`, and
`eval a P / eval a Q = (u : K) * (eval a R) ^ q` whenever `eval a R ≠ 0` (with `eval a P ≠ 0` and
`eval a Q ≠ 0` there), then `q * (R.totalDegree : ℤ) = (dP : ℤ) - (dQ : ℤ)`. -/
theorem zpow_mul_totalDegree_eq_of_isHomogeneous {R P Q : MvPolynomial σ K} {dR dP dQ : ℕ}
    (hR : Irreducible R) (hRhom : R.IsHomogeneous dR) (hPhom : P.IsHomogeneous dP)
    (hQhom : Q.IsHomogeneous dQ)
    (hPQ : ∀ a : σ → K, eval a R ≠ 0 → eval a P ≠ 0 ∧ eval a Q ≠ 0)
    {u : Kˣ} {q : ℤ}
    (h : ∀ a : σ → K, eval a R ≠ 0 → eval a P / eval a Q = (u : K) * (eval a R) ^ q) :
    q * (R.totalDegree : ℤ) = (dP : ℤ) - (dQ : ℤ) := by
  have hR0 : R ≠ 0 := hR.ne_zero
  obtain ⟨a₀, ha₀⟩ := exists_eval_ne_zero_of_ne_zero hR0
  have hP0 : P ≠ 0 := fun h0 ↦ (hPQ a₀ ha₀).1 (by rw [h0, map_zero])
  have hQ0 : Q ≠ 0 := fun h0 ↦ (hPQ a₀ ha₀).2 (by rw [h0, map_zero])
  have hQne : ∀ a : σ → K, eval a R ≠ 0 → eval a Q ≠ 0 := fun a ha ↦ (hPQ a ha).2
  have hdegR : R.totalDegree = dR := hRhom.totalDegree hR0
  have hdegP : P.totalDegree = dP := hPhom.totalDegree hP0
  have hdegQ : Q.totalDegree = dQ := hQhom.totalDegree hQ0
  rcases le_total 0 q with hq | hq
  · have hpoly := eq_C_mul_mul_pow_of_zpow_nonneg hR0 hq hQne h
    have hdeg : P.totalDegree = Q.totalDegree + q.toNat * R.totalDegree := by
      have hc := congrArg totalDegree hpoly
      rw [totalDegree_mul_of_isDomain (mul_ne_zero (by simp [u.ne_zero]) hQ0)
            (pow_ne_zero _ hR0),
          totalDegree_mul_of_isDomain (by simp [u.ne_zero]) hQ0,
          totalDegree_C, zero_add, totalDegree_pow_eq_mul hR0] at hc
      exact hc
    have hq' : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
    rw [hdegP, hdegQ, hdegR] at hdeg
    have hdegZ : (dP : ℤ) = (dQ : ℤ) + (q.toNat : ℤ) * (dR : ℤ) := by exact_mod_cast hdeg
    rw [hdegR, ← hq']
    linarith
  · have hpoly := eq_C_mul_mul_pow_of_zpow_nonpos hR0 hq hQne h
    have hdeg : Q.totalDegree = P.totalDegree + (-q).toNat * R.totalDegree := by
      have hc := congrArg totalDegree hpoly
      rw [totalDegree_mul_of_isDomain (mul_ne_zero (by simp [Units.ne_zero]) hP0)
            (pow_ne_zero _ hR0),
          totalDegree_mul_of_isDomain (by simp [Units.ne_zero]) hP0,
          totalDegree_C, zero_add, totalDegree_pow_eq_mul hR0] at hc
      exact hc
    have hq' : ((-q).toNat : ℤ) = -q := Int.toNat_of_nonneg (neg_nonneg.mpr hq)
    rw [hdegP, hdegQ, hdegR] at hdeg
    have hdegZ : (dQ : ℤ) = (dP : ℤ) + ((-q).toNat : ℤ) * (dR : ℤ) := by exact_mod_cast hdeg
    rw [hdegR]
    rw [hq'] at hdegZ
    linarith

/-- **Homogeneous `Z(R)`-adic degree relation (homogeneous-degree form)**: under the hypotheses of
`zpow_mul_totalDegree_eq_of_isHomogeneous`, `q * (dR : ℤ) = (dP : ℤ) - (dQ : ℤ)`. -/
theorem zpow_mul_deg_eq_of_isHomogeneous {R P Q : MvPolynomial σ K} {dR dP dQ : ℕ}
    (hR : Irreducible R) (hRhom : R.IsHomogeneous dR) (hPhom : P.IsHomogeneous dP)
    (hQhom : Q.IsHomogeneous dQ)
    (hPQ : ∀ a : σ → K, eval a R ≠ 0 → eval a P ≠ 0 ∧ eval a Q ≠ 0)
    {u : Kˣ} {q : ℤ}
    (h : ∀ a : σ → K, eval a R ≠ 0 → eval a P / eval a Q = (u : K) * (eval a R) ^ q) :
    q * (dR : ℤ) = (dP : ℤ) - (dQ : ℤ) := by
  have hdegR : R.totalDegree = dR := hRhom.totalDegree hR.ne_zero
  simpa only [hdegR] using
    zpow_mul_totalDegree_eq_of_isHomogeneous hR hRhom hPhom hQhom hPQ h

/-- **Constant-quotient degree criterion**: for homogeneous `P`, `Q`, `R` of degrees `dP`, `dQ`,
`dR` with `Irreducible R`, the `Z(R)`-adic order `q` vanishes if and only if `dP = dQ`. -/
theorem zpow_eq_zero_iff_eq_of_isHomogeneous {R P Q : MvPolynomial σ K} {dR dP dQ : ℕ}
    (hR : Irreducible R) (hRhom : R.IsHomogeneous dR) (hPhom : P.IsHomogeneous dP)
    (hQhom : Q.IsHomogeneous dQ)
    (hPQ : ∀ a : σ → K, eval a R ≠ 0 → eval a P ≠ 0 ∧ eval a Q ≠ 0)
    {u : Kˣ} {q : ℤ}
    (h : ∀ a : σ → K, eval a R ≠ 0 → eval a P / eval a Q = (u : K) * (eval a R) ^ q) :
    q = 0 ↔ dP = dQ := by
  have hrel := zpow_mul_totalDegree_eq_of_isHomogeneous hR hRhom hPhom hQhom hPQ h
  have hRpos : (0 : ℤ) < (R.totalDegree : ℤ) :=
    Int.natCast_pos.mpr (totalDegree_pos_of_irreducible hR)
  constructor
  · intro hq0
    rw [hq0, zero_mul] at hrel
    omega
  · intro hdeg
    rw [hdeg, sub_self] at hrel
    exact (mul_eq_zero.mp hrel).resolve_right (ne_of_gt hRpos)

end HomogeneousScaling

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Over any field `K`, the linear diagonal polynomial `X (0 : Fin 2) - X 1` is irreducible in
`MvPolynomial (Fin 2) K`. -/
theorem irreducible_X_zero_sub_X_one (K : Type*) [Field K] :
    Irreducible (X (0 : Fin 2) - X (1 : Fin 2) : MvPolynomial (Fin 2) K) := by
  have hcoeff : (X (0 : Fin 2) - X (1 : Fin 2) : MvPolynomial (Fin 2) K).coeff
      (Finsupp.single (0 : Fin 2) 1) = 1 := by
    rw [coeff_sub, coeff_X, coeff_X]
    have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := by
      intro h
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      simp at h0
    simp [hne]
  have hdeg : (X (0 : Fin 2) - X (1 : Fin 2) : MvPolynomial (Fin 2) K).totalDegree = 1 := by
    apply le_antisymm
    · rw [sub_eq_add_neg]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp
      · rw [totalDegree_neg]; simp
    · have hmem : Finsupp.single (0 : Fin 2) 1 ∈
          (X (0 : Fin 2) - X (1 : Fin 2) : MvPolynomial (Fin 2) K).support :=
        mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
      simpa using le_totalDegree hmem
  refine irreducible_of_totalDegree_eq_one hdeg fun x hx ↦ ?_
  have h0 := hx (Finsupp.single (0 : Fin 2) 1)
  rw [hcoeff] at h0
  exact isUnit_of_dvd_one h0

/-- **Non-vacuity witness**: over any algebraically closed field `K`, the irreducible linear
hypersurface `R = X 0 - X 1` in `MvPolynomial (Fin 2) K`, together with `P = (X 0 - X 1) ^ 3` and
`Q = X 0 - X 1`, satisfies all hypotheses of the hypersurface rational-order and homogeneous
degree theorems, with unique `(u, q) : Kˣ × ℤ` equal to `(1, 2)`. -/
theorem exists_hypersurface_order_witness (K : Type*) [Field K] [IsAlgClosed K] :
    ∃ (R P Q : MvPolynomial (Fin 2) K),
      Irreducible R ∧ R.IsHomogeneous 1 ∧ P.IsHomogeneous 3 ∧ Q.IsHomogeneous 1 ∧
      (∀ a : Fin 2 → K, eval a R ≠ 0 → eval a P ≠ 0 ∧ eval a Q ≠ 0) ∧
      (∃! p : Kˣ × ℤ, ∀ a : Fin 2 → K, eval a R ≠ 0 →
        eval a P / eval a Q = (p.1 : K) * (eval a R) ^ p.2) ∧
      (∀ a : Fin 2 → K, eval a R ≠ 0 →
        eval a P / eval a Q = ((1 : Kˣ) : K) * (eval a R) ^ (2 : ℤ)) := by
  let R : MvPolynomial (Fin 2) K := X 0 - X 1
  have hR : Irreducible R := irreducible_X_zero_sub_X_one K
  have hPQne : ∀ a : Fin 2 → K, eval a R ≠ 0 → eval a (R ^ 3) ≠ 0 ∧ eval a R ≠ 0 :=
    fun a ha ↦ ⟨by rw [map_pow]; exact pow_ne_zero 3 ha, ha⟩
  refine ⟨R, R ^ 3, R, hR,
    (isHomogeneous_X K 0).sub (isHomogeneous_X K 1),
    ((isHomogeneous_X K 0).sub (isHomogeneous_X K 1)).pow 3,
    (isHomogeneous_X K 0).sub (isHomogeneous_X K 1),
    hPQne, existsUnique_zpow_of_irreducible_of_forall_eval_ne_zero hR hPQne, ?_⟩
  intro a ha
  rw [map_pow, Units.val_one, one_mul, zpow_two, pow_succ, mul_div_cancel_right₀ _ ha]
  ring

/-- **Reducibility sharpness counterexample**: over any field `K`, for the reducible polynomial
`R = X 0 * X 1` and `P = X 0` in `MvPolynomial (Fin 2) K`, `eval a R ≠ 0 → eval a P ≠ 0` holds
everywhere, yet `P` is not of the form `C c * R ^ n` for any `c : K` and `n : ℕ`. -/
theorem reducible_hypersurface_not_eq_C_mul_pow (K : Type*) [Field K] :
    let R : MvPolynomial (Fin 2) K := X 0 * X 1
    let P : MvPolynomial (Fin 2) K := X 0
    (∀ a : Fin 2 → K, eval a R ≠ 0 → eval a P ≠ 0) ∧
      ¬ ∃ (c : K) (n : ℕ), P = C c * R ^ n := by
  intro R P
  refine ⟨fun a ha hPa ↦ ha (by simp [R, P, hPa]), ?_⟩
  rintro ⟨c, n, hEq⟩
  have hP0 : P ≠ 0 := X_ne_zero 0
  have hc0 : c ≠ 0 := fun hc ↦ hP0 (by rw [hEq, hc, C_0, zero_mul])
  have hR0 : R ≠ 0 := mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)
  have hRdeg : R.totalDegree = 2 := by
    rw [totalDegree_mul_of_isDomain (X_ne_zero 0) (X_ne_zero 1), totalDegree_X, totalDegree_X]
  have hdeg := congrArg totalDegree hEq
  rw [totalDegree_X,
    totalDegree_mul_of_isDomain (by simp [hc0]) (pow_ne_zero n hR0),
    totalDegree_C, zero_add, totalDegree_pow_eq_mul hR0, hRdeg] at hdeg
  omega

/-- **Algebraic-closedness sharpness counterexample over `ℝ`**: for the irreducible polynomial
`R = X 0` and `P = X 0 ^ 2 + 1` in `MvPolynomial (Fin 1) ℝ`, `eval a P` never vanishes on
`Fin 1 → ℝ` (so in particular `eval a R ≠ 0 → eval a P ≠ 0`), yet `P` is not of the form
`C c * R ^ n` for any `c : ℝ` and `n : ℕ`. -/
theorem real_hypersurface_not_eq_C_mul_pow :
    let R : MvPolynomial (Fin 1) ℝ := X 0
    let P : MvPolynomial (Fin 1) ℝ := X 0 ^ 2 + 1
    Irreducible R ∧
      (∀ a : Fin 1 → ℝ, eval a R ≠ 0 → eval a P ≠ 0) ∧
      ¬ ∃ (c : ℝ) (n : ℕ), P = C c * R ^ n := by
  intro R P
  have hRirr : Irreducible R := by
    refine irreducible_of_totalDegree_eq_one (totalDegree_X (0 : Fin 1)) fun x hx ↦ ?_
    have h0 := hx (Finsupp.single (0 : Fin 1) 1)
    simp only [R, coeff_X, ↓reduceIte] at h0
    exact isUnit_of_dvd_one h0
  refine ⟨hRirr, fun a _ ↦ ?_, ?_⟩
  · simp only [P, map_add, map_pow, eval_X, map_one]
    have hsq : 0 ≤ (a 0) ^ 2 := sq_nonneg (a 0)
    exact ne_of_gt (by linarith)
  · rintro ⟨c, n, hEq⟩
    have h0 := congrArg (eval (fun _ : Fin 1 ↦ (0 : ℝ))) hEq
    simp only [P, R, map_add, map_pow, eval_X, map_one, map_mul, eval_C] at h0
    cases n with
    | zero =>
      simp only [pow_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add] at h0
      have h1 := congrArg (eval (fun _ : Fin 1 ↦ (1 : ℝ))) hEq
      simp only [P, R, map_add, map_pow, eval_X, map_one, eval_C, one_pow,
        pow_zero, mul_one] at h1
      linarith
    | succ k =>
      simp only [zero_pow (Nat.succ_ne_zero k), mul_zero,
        zero_pow (by decide : 2 ≠ 0), zero_add] at h0
      exact one_ne_zero h0

end Witnesses

end MvPolynomial
