/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.RamificationInertia.Inertia

import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# Galois Transitivity on Principal Primes and CRT Prime Isolation

This module establishes Galois transitivity of principality across prime ideals lying over a common
base prime in a finite Galois extension of Dedekind domains, deduces integral-norm criteria for
principality and non-principality of primes over rational primes in Galois extensions over
$\mathbb{Q}$, and proves Chinese Remainder Theorem prime-ideal isolation together with the
resulting coprime integral-norm multiplier construction over $\mathbb{Z}$.

All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.Ideal.isPrincipal_iff_of_mem_primesOver_of_isGalois`: in a finite Galois extension
  $F / K$ of a Dedekind domain $D$ with integral closure $R$, two prime ideals
  $P, Q \in \mathrm{primesOver}\,p\,R$ satisfy `P.IsPrincipal ↔ Q.IsPrincipal`.
- `PaperLib.Ideal.not_isPrincipal_of_mem_primesOver_of_isGalois`: if
  $P \in \mathrm{primesOver}\,p\,R$ is not principal in a finite Galois extension, then no
  $Q \in \mathrm{primesOver}\,p\,R$ is principal.
- `PaperLib.Algebra.natAbs_intNorm_ne_of_mem_primesOver_not_isPrincipal`: over $\mathbb{Z}$ and
  $\mathbb{Q}$, if $P \in \mathrm{primesOver}\,((p), R)$ is not principal for a prime $p$, then
  `(|N_ℤ^R(x)|) ≠ p` for all $x \in R$.
- `PaperLib.Ideal.exists_prime_and_mem_primesOver_of_isMaximal`: every maximal ideal $Q$ of a
  Dedekind domain $R$ finite and free over $\mathbb{Z}$ lies over $(q)$ for a prime
  $q \in \mathbb{N}$ and satisfies `Q.absNorm = q ^ Q.inertiaDeg ℤ`.
- `PaperLib.Ideal.exists_isPrincipal_mem_primesOver_of_natAbs_intNorm_eq_pow`: if an element
  $x \in R$ has `(|N_ℤ^R(x)|) = p ^ P.inertiaDeg ℤ`, then some prime ideal $Q$ over $(p)$ is
  principal.
- `PaperLib.Ideal.isPrincipal_of_mem_primesOver_of_natAbs_intNorm_eq_pow`: under the same
  integral-norm hypothesis, every prime ideal $Q \in \mathrm{primesOver}\,((p), R)$ is principal.
- `PaperLib.Algebra.natAbs_intNorm_ne_pow_of_mem_primesOver_not_isPrincipal`: if
  $P \in \mathrm{primesOver}\,((p), R)$ is not principal, then
  `(|N_ℤ^R(x)|) ≠ p ^ P.inertiaDeg ℤ` for all $x \in R$.
- `PaperLib.Ideal.exists_mem_notMem_sq_and_forall_primesOver_notMem`: for any nonzero maximal ideal
  $p$ of a domain $D$ and $P \in \mathrm{primesOver}\,p\,R$ in a torsion-free Dedekind $D$-algebra
  $R$, there exists $\gamma \in P \setminus P^2$ lying outside every
  $Q \in \mathrm{primesOver}\,p\,R$ with $Q \ne P$.
- `PaperLib.Ideal.exists_mul_eq_span_singleton_and_forall_primesOver_not_le`: there exist
  $\gamma \in R$ and a nonzero ideal $I \ne \bot$ such that $(\gamma) = P I$ and $I \not\le Q$ for
  all $Q \in \mathrm{primesOver}\,p\,R$.
- `PaperLib.Ideal.not_dvd_absNorm_of_forall_primesOver_not_le`: if $I \ne \bot$ is not contained in
  any prime ideal over $(p)$ in a Dedekind domain finite and free over $\mathbb{Z}$, then
  $p \nmid I.\mathrm{absNorm}$.
- `PaperLib.Algebra.exists_natAbs_intNorm_eq_pow_inertiaDeg_mul_not_dvd`: for any prime $P$ over
  $(p)$, there exist $b \in \mathbb{N}$ and $\gamma \in R$ with $p \nmid b$,
  `(|N_ℤ^R(γ)|) = p ^ P.inertiaDeg ℤ * b`, and $\gamma \mid p b$ in $R$.
- `PaperLib.Nat.eq_of_pow_mul_eq_pow_mul_of_not_dvd`: prime-power exponent uniqueness $k = f$ from
  $p^k c = p^f b$ when $p$ is prime and $p \nmid c$, $p \nmid b$.

## References

* [G. J. Janusz, *Algebraic Number Fields*][janusz1996] (1996), Graduate Studies in Mathematics 7,
  Ch. I, Sections 4--7, ISBN 0-8218-0429-4, Zbl 0854.11001.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Ch. I, Sections 8--9, doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.
-/

public section

namespace PaperLib

section GaloisPrincipalPrimes

private lemma isPrincipal_of_mem_primesOver_of_isGalois_aux
    (D K F R : Type*) [CommRing D] [IsDedekindDomain D] [Field K] [Algebra D K]
    [IsFractionRing D K] [Field F] [Algebra K F] [FiniteDimensional K F] [IsGalois K F]
    [CommRing R] [Algebra D R] [Algebra R F] [Algebra D F] [IsScalarTower D R F]
    [IsScalarTower D K F] [IsIntegralClosure R D F] {p : Ideal D} {P Q : Ideal R}
    (hP : P ∈ Ideal.primesOver p R) (hQ : Q ∈ Ideal.primesOver p R)
    (hQ_prin : Q.IsPrincipal) :
    P.IsPrincipal := by
  rcases hQ_prin with ⟨x, hx⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_comap_galRestrict_eq D K F R hP hQ
  have hmap : Q.map (galRestrict D K F R σ) = P := by
    rw [← hσ]
    exact Ideal.map_comap_of_surjective _ (galRestrict D K F R σ).surjective P
  refine ⟨galRestrict D K F R σ x, ?_⟩
  rw [← hmap, hx, Ideal.map_span, Set.image_singleton]

private lemma with_dedekind_free_finite_int
    (F R : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    [CommRing R] [IsDomain R] [Module.IsTorsionFree ℤ R] [Algebra R F] [IsIntegralClosure R ℤ F]
    {PropGoal : Prop}
    (h : [IsDedekindDomain R] → [Module.Finite ℤ R] → [Module.Free ℤ R] → [Infinite R] →
      PropGoal) :
    PropGoal := by
  have : IsDedekindDomain R := IsIntegralClosure.isDedekindDomain ℤ ℚ F R
  have : Module.Finite ℤ R := IsIntegralClosure.finite ℤ ℚ F R
  have : Module.Free ℤ R := Module.free_of_finite_type_torsion_free'
  have : Infinite R := Module.Free.infinite ℤ R
  exact h

/-- In a finite Galois extension $F / K$ of the fraction field $K$ of a Dedekind domain $D$ with
integral closure $R$ of $D$ in $F$, any two prime ideals $P, Q \in \mathrm{primesOver}\,p\,R$ lying
over the same ideal $p \subset D$ have the same principality: $P$ is principal if and only if $Q$
is principal. -/
theorem Ideal.isPrincipal_iff_of_mem_primesOver_of_isGalois
    (D K F R : Type*) [CommRing D] [IsDedekindDomain D] [Field K] [Algebra D K]
    [IsFractionRing D K] [Field F] [Algebra K F] [FiniteDimensional K F] [IsGalois K F]
    [CommRing R] [Algebra D R] [Algebra R F] [Algebra D F] [IsScalarTower D R F]
    [IsScalarTower D K F] [IsIntegralClosure R D F] {p : Ideal D} {P Q : Ideal R}
    (hP : P ∈ Ideal.primesOver p R) (hQ : Q ∈ Ideal.primesOver p R) :
    P.IsPrincipal ↔ Q.IsPrincipal :=
  ⟨isPrincipal_of_mem_primesOver_of_isGalois_aux D K F R hQ hP,
    isPrincipal_of_mem_primesOver_of_isGalois_aux D K F R hP hQ⟩

/-- In a finite Galois extension $F / K$ of the fraction field $K$ of a Dedekind domain $D$ with
integral closure $R$ of $D$ in $F$, if a prime ideal $P \in \mathrm{primesOver}\,p\,R$ is not
principal, then no prime ideal $Q \in \mathrm{primesOver}\,p\,R$ is principal. -/
theorem Ideal.not_isPrincipal_of_mem_primesOver_of_isGalois
    (D K F R : Type*) [CommRing D] [IsDedekindDomain D] [Field K] [Algebra D K]
    [IsFractionRing D K] [Field F] [Algebra K F] [FiniteDimensional K F] [IsGalois K F]
    [CommRing R] [Algebra D R] [Algebra R F] [Algebra D F] [IsScalarTower D R F]
    [IsScalarTower D K F] [IsIntegralClosure R D F] {p : Ideal D} {P Q : Ideal R}
    (hP : P ∈ Ideal.primesOver p R) (hQ : Q ∈ Ideal.primesOver p R)
    (hP_np : ¬P.IsPrincipal) :
    ¬Q.IsPrincipal :=
  mt (Ideal.isPrincipal_iff_of_mem_primesOver_of_isGalois D K F R hP hQ).mpr hP_np

/-- In a finite Galois extension $F / \mathbb{Q}$ whose integral closure $R$ of $\mathbb{Z}$ in $F$
is an integrally closed domain integral and torsion-free over $\mathbb{Z}$, if a prime ideal
$P \in \mathrm{primesOver}\,((p), R)$ over a rational prime $p$ is not principal, then no element
$x \in R$ satisfies $|N_{\mathbb{Z}}^R(x)| = p$. -/
theorem Algebra.natAbs_intNorm_ne_of_mem_primesOver_not_isPrincipal
    (F R : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] [IsGalois ℚ F]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra.IsIntegral ℤ R]
    [Module.IsTorsionFree ℤ R] [Algebra R F] [IsIntegralClosure R ℤ F]
    {p : ℕ} (hp : p.Prime) {P : Ideal R}
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) R) (hP_np : ¬P.IsPrincipal) (x : R) :
    (Algebra.intNorm ℤ R x).natAbs ≠ p := by
  refine with_dedekind_free_finite_int F R fun [IsDedekindDomain R] [Module.Finite ℤ R]
    [Module.Free ℤ R] [Infinite R] ↦ ?_
  intro hnorm
  have habs : (Ideal.span ({x} : Set R)).absNorm = p := by
    rw [Ideal.absNorm_span_singleton, ← Algebra.intNorm_eq_norm ℤ R, hnorm]
  have hirr : Irreducible (Ideal.span ({x} : Set R)).absNorm := by
    rw [habs, Nat.irreducible_iff_nat_prime]
    exact hp
  have hprime : (Ideal.span ({x} : Set R)).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm hirr
  have hcomap : (Ideal.span ({x} : Set R)).comap (algebraMap ℤ R) = Ideal.span {(p : ℤ)} := by
    have h1 := Ideal.span_singleton_absNorm (I := Ideal.span ({x} : Set R)) (habs ▸ hp)
    rw [habs] at h1
    exact h1.symm
  have hx_over : Ideal.span ({x} : Set R) ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) R :=
    ⟨hprime, ⟨hcomap.symm⟩⟩
  exact Ideal.not_isPrincipal_of_mem_primesOver_of_isGalois ℤ ℚ F R hP hx_over hP_np ⟨x, rfl⟩

/-- Every maximal ideal $Q$ of a Dedekind domain $R$ that is finite and free as a
$\mathbb{Z}$-module lies over $(q)$ for a rational prime $q \in \mathbb{N}$ and has absolute ideal
norm `Q.absNorm = q ^ Q.inertiaDeg ℤ`. -/
theorem Ideal.exists_prime_and_mem_primesOver_of_isMaximal
    {R : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R] [Module.Finite ℤ R]
    (Q : Ideal R) [Q.IsMaximal] :
    ∃ q : ℕ, q.Prime ∧ Q ∈ Ideal.primesOver (Ideal.span {(q : ℤ)}) R ∧
      Q.absNorm = q ^ Q.inertiaDeg ℤ := by
  have : Infinite R := Module.Free.infinite ℤ R
  obtain ⟨q, -, -, hqQ, hq, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow Q
  have hq_max : (Ideal.span {(q : ℤ)}).IsMaximal :=
    (Nat.prime_iff_prime_int.mp hq).isMaximal_span_singleton
  have hle : Ideal.span {(q : ℤ)} ≤ Q.under ℤ := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_under]
    simpa using hqQ
  have hunder : Q.under ℤ = Ideal.span {(q : ℤ)} :=
    (hq_max.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm
  have hQ_over : Q ∈ Ideal.primesOver (Ideal.span {(q : ℤ)}) R := ⟨inferInstance, ⟨hunder.symm⟩⟩
  have : Q.LiesOver (Ideal.span {(q : ℤ)}) := hQ_over.2
  exact ⟨q, hq, hQ_over, (Ideal.pow_inertiaDeg q Q).symm⟩

/-- In a finite Galois extension $F / \mathbb{Q}$ whose integral closure $R$ of $\mathbb{Z}$ in $F$
is an integrally closed domain integral and torsion-free over $\mathbb{Z}$, if $P$ is a prime ideal
of $R$ lying over $(p)$ for a rational prime $p$ and an element $x \in R$ satisfies
$|N_{\mathbb{Z}}^R(x)| = p^{\mathrm{inertiaDeg}\,\mathbb{Z}\,P}$, then there exists a principal
prime ideal $Q$ of $R$ lying over $(p)$. -/
theorem Ideal.exists_isPrincipal_mem_primesOver_of_natAbs_intNorm_eq_pow
    (F R : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] [IsGalois ℚ F]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra.IsIntegral ℤ R]
    [Module.IsTorsionFree ℤ R] [Algebra R F] [IsIntegralClosure R ℤ F]
    {p : ℕ} (hp : p.Prime)
    {P : Ideal R} (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) R)
    {x : R} (hx : (Algebra.intNorm ℤ R x).natAbs = p ^ P.inertiaDeg ℤ) :
    ∃ Q ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) R, Q.IsPrincipal := by
  refine with_dedekind_free_finite_int F R fun [IsDedekindDomain R] [Module.Finite ℤ R]
    [Module.Free ℤ R] [Infinite R] ↦ ?_
  have := hP.1
  have := hP.2
  -- Step 1: Factor `(x)` through a maximal ideal `Q` and identify the rational prime below `Q`.
  let I : Ideal R := Ideal.span {x}
  have habsI : I.absNorm = p ^ P.inertiaDeg ℤ := by
    rw [Ideal.absNorm_span_singleton, ← Algebra.intNorm_eq_norm ℤ R, hx]
  have hf_pos : 0 < P.inertiaDeg ℤ := Ideal.inertiaDeg_pos P ℤ
  have hI_gt1 : 1 < I.absNorm := by
    rw [habsI]
    exact one_lt_pow₀ hp.one_lt hf_pos.ne'
  have hI_ne_top : I ≠ ⊤ := fun h ↦ by
    rw [h, Ideal.absNorm_top] at hI_gt1
    exact lt_irrefl 1 hI_gt1
  obtain ⟨Q, hQ_max, hIQ⟩ := Ideal.exists_le_maximal I hI_ne_top
  obtain ⟨J, hIJ⟩ := Ideal.dvd_iff_le.mpr hIQ
  obtain ⟨q, hq, hQ_over_q, habsQ⟩ := Ideal.exists_prime_and_mem_primesOver_of_isMaximal Q
  have := hQ_over_q.1
  have := hQ_over_q.2
  have hmul : I.absNorm = Q.absNorm * J.absNorm := by rw [hIJ, map_mul]
  have hq_dvd : q ∣ p ^ P.inertiaDeg ℤ := by
    have hQ_pos : 0 < Q.inertiaDeg ℤ := Ideal.inertiaDeg_pos Q ℤ
    have h1 : q ∣ Q.absNorm := by rw [habsQ]; exact dvd_pow_self q hQ_pos.ne'
    rw [← habsI, hmul]
    exact dvd_mul_of_dvd_left h1 J.absNorm
  have hqp : q = p :=
    ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hq_dvd)).resolve_left hq.ne_one
  subst hqp
  -- Step 2: Uniformity of inertia degrees forces `Q.absNorm = I.absNorm`, hence `J = ⊤`.
  have hfQP : Q.inertiaDeg ℤ = P.inertiaDeg ℤ := by
    have : IsFractionRing R F := IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ F R
    let : MulSemiringAction (F ≃ₐ[ℚ] F) R := IsIntegralClosure.MulSemiringAction ℤ ℚ F R
    have : IsGaloisGroup (F ≃ₐ[ℚ] F) ℤ R := IsGaloisGroup.of_isFractionRing (F ≃ₐ[ℚ] F) ℤ R ℚ F
    exact Ideal.inertiaDeg_eq_of_isGaloisGroup (Ideal.span {(q : ℤ)}) Q P (F ≃ₐ[ℚ] F)
  have habsQ_eq : Q.absNorm = I.absNorm := by rw [habsQ, hfQP, habsI]
  have hJ1 : J.absNorm = 1 :=
    Nat.mul_left_cancel (habsQ_eq.symm ▸ Nat.zero_lt_of_lt hI_gt1)
      (by rw [← hmul, habsQ_eq, mul_one])
  have hQI : Q = I := by
    rw [hIJ, Ideal.absNorm_eq_one_iff.mp hJ1, Ideal.mul_top]
  exact ⟨Q, hQ_over_q, ⟨x, hQI⟩⟩

/-- In a finite Galois extension $F / \mathbb{Q}$ whose integral closure $R$ of $\mathbb{Z}$ in $F$
is an integrally closed domain integral and torsion-free over $\mathbb{Z}$, if $P$ is a prime ideal
of $R$ lying over $(p)$ for a rational prime $p$ and an element $x \in R$ satisfies
$|N_{\mathbb{Z}}^R(x)| = p^{\mathrm{inertiaDeg}\,\mathbb{Z}\,P}$, then every prime ideal $Q$ of $R$
lying over $(p)$ is principal. -/
theorem Ideal.isPrincipal_of_mem_primesOver_of_natAbs_intNorm_eq_pow
    (F R : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] [IsGalois ℚ F]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra.IsIntegral ℤ R]
    [Module.IsTorsionFree ℤ R] [Algebra R F] [IsIntegralClosure R ℤ F]
    {p : ℕ} (hp : p.Prime)
    {P : Ideal R} (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) R)
    {x : R} (hx : (Algebra.intNorm ℤ R x).natAbs = p ^ P.inertiaDeg ℤ)
    {Q : Ideal R} (hQ : Q ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) R) :
    Q.IsPrincipal := by
  obtain ⟨Q₀, hQ₀, hQ₀_prin⟩ :=
    Ideal.exists_isPrincipal_mem_primesOver_of_natAbs_intNorm_eq_pow F R hp hP hx
  exact (Ideal.isPrincipal_iff_of_mem_primesOver_of_isGalois ℤ ℚ F R hQ₀ hQ).mp hQ₀_prin

/-- In a finite Galois extension $F / \mathbb{Q}$ whose integral closure $R$ of $\mathbb{Z}$ in $F$
is an integrally closed domain integral and torsion-free over $\mathbb{Z}$, if a prime ideal
$P \in \mathrm{primesOver}\,((p), R)$ over a rational prime $p$ is not principal, then no element
$x \in R$ satisfies $|N_{\mathbb{Z}}^R(x)| = p^{\mathrm{inertiaDeg}\,\mathbb{Z}\,P}$. -/
theorem Algebra.natAbs_intNorm_ne_pow_of_mem_primesOver_not_isPrincipal
    (F R : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] [IsGalois ℚ F]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra.IsIntegral ℤ R]
    [Module.IsTorsionFree ℤ R] [Algebra R F] [IsIntegralClosure R ℤ F]
    {p : ℕ} (hp : p.Prime) {P : Ideal R}
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) R) (hP_np : ¬P.IsPrincipal) (x : R) :
    (Algebra.intNorm ℤ R x).natAbs ≠ p ^ P.inertiaDeg ℤ :=
  fun hx ↦ hP_np (Ideal.isPrincipal_of_mem_primesOver_of_natAbs_intNorm_eq_pow F R hp hP hx hP)

end GaloisPrincipalPrimes

section CRTPrimeIsolation

/-- By Chinese Remainder Theorem approximation in a Dedekind domain $R$ torsion-free over an
integral domain $D$, for any nonzero maximal ideal $p \subset D$ and any prime ideal
$P \in \mathrm{primesOver}\,p\,R$, there exists $\gamma \in R$ such that
$\gamma \in P \setminus P^2$ and $\gamma \notin Q$ for all $Q \in \mathrm{primesOver}\,p\,R$ with
$Q \neq P$. -/
theorem Ideal.exists_mem_notMem_sq_and_forall_primesOver_notMem
    {D R : Type*} [CommRing D] [IsDomain D] [CommRing R] [IsDedekindDomain R]
    [Algebra D R] [Module.IsTorsionFree D R]
    {p : Ideal D} (hp0 : p ≠ ⊥) [p.IsMaximal]
    {P : Ideal R} (hP : P ∈ Ideal.primesOver p R) :
    ∃ γ : R, γ ∈ P ∧ γ ∉ P ^ 2 ∧ ∀ Q ∈ Ideal.primesOver p R, Q ≠ P → γ ∉ Q := by
  classical
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hp0 hP
  have hP1 : P ≠ ⊤ := hP.1.ne_top
  obtain ⟨xP, hxP1, hxP2⟩ := Ideal.exists_mem_pow_notMem_pow_succ P hP0 hP1 1
  rw [pow_one] at hxP1
  let s : Finset (Ideal R) := IsDedekindDomain.primesOverFinset p R
  let e : Ideal R → ℕ := fun Q ↦ if Q = P then 2 else 1
  let x : s → R := fun Q ↦ if Q.1 = P then xP else 1
  have hprime : ∀ Q ∈ s, Prime Q := fun Q hQ ↦
    Ideal.prime_of_mem_primesOver hp0 ((IsDedekindDomain.mem_primesOverFinset_iff hp0 R).mp hQ)
  obtain ⟨γ, hγ⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal id e hprime
    (fun _ _ _ _ hne ↦ hne) x
  have hPs : P ∈ s := (IsDedekindDomain.mem_primesOverFinset_iff hp0 R).mpr hP
  have hγP_sub : γ - xP ∈ P ^ 2 := by
    simpa [e, x] using hγ P hPs
  have hγP_sub1 : γ - xP ∈ P := Ideal.pow_le_self (by decide : 2 ≠ 0) hγP_sub
  refine ⟨γ, ?_, ?_, fun Q hQ hQP ↦ ?_⟩
  · simpa using add_mem hγP_sub1 hxP1
  · intro hγ2
    exact hxP2 (by simpa using sub_mem hγ2 hγP_sub)
  · have hQs : Q ∈ s := (IsDedekindDomain.mem_primesOverFinset_iff hp0 R).mpr hQ
    have hγQ : γ - 1 ∈ Q := by
      simpa [e, x, hQP] using hγ Q hQs
    intro hγ_mem
    have h1 : (1 : R) ∈ Q := by simpa using sub_mem hγ_mem hγQ
    exact hQ.1.ne_top ((Ideal.eq_top_iff_one Q).mpr h1)

/-- For any nonzero maximal ideal $p$ of an integral domain $D$ and any prime ideal
$P \in \mathrm{primesOver}\,p\,R$ in a Dedekind domain $R$ torsion-free over $D$, there exist
$\gamma \in R$ and a nonzero ideal $I \ne \bot$ of $R$ such that $(\gamma) = P I$ and
$I \not\le Q$ for all $Q \in \mathrm{primesOver}\,p\,R$. -/
theorem Ideal.exists_mul_eq_span_singleton_and_forall_primesOver_not_le
    {D R : Type*} [CommRing D] [IsDomain D] [CommRing R] [IsDedekindDomain R]
    [Algebra D R] [Module.IsTorsionFree D R]
    {p : Ideal D} (hp0 : p ≠ ⊥) [p.IsMaximal]
    {P : Ideal R} (hP : P ∈ Ideal.primesOver p R) :
    ∃ (γ : R) (I : Ideal R), I ≠ ⊥ ∧ Ideal.span {γ} = P * I ∧
      ∀ Q ∈ Ideal.primesOver p R, ¬I ≤ Q := by
  obtain ⟨γ, hγP, hγP2, hγQ⟩ := Ideal.exists_mem_notMem_sq_and_forall_primesOver_notMem hp0 hP
  obtain ⟨I, hI⟩ := Ideal.dvd_span_singleton.mpr hγP
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hI
    exact hγP2 (hI ▸ zero_mem (P ^ 2))
  refine ⟨γ, I, hI0, hI, fun Q hQ hIQ ↦ ?_⟩
  rcases eq_or_ne Q P with rfl | hQP
  · have hle : Ideal.span {γ} ≤ Q ^ 2 := by
      rw [hI, sq]
      exact Ideal.mul_mono_right hIQ
    exact hγP2 (hle (Ideal.mem_span_singleton_self γ))
  · have hle : Ideal.span {γ} ≤ Q := by
      rw [hI]
      exact Ideal.mul_le_right.trans hIQ
    exact hγQ Q hQ hQP (hle (Ideal.mem_span_singleton_self γ))

/-- If a nonzero ideal $I \ne \bot$ of a Dedekind domain $R$ finite and free over $\mathbb{Z}$ is
not contained in any prime ideal $Q \in \mathrm{primesOver}\,((p), R)$ over a rational prime $p$,
then $p \nmid I.\mathrm{absNorm}$. -/
theorem Ideal.not_dvd_absNorm_of_forall_primesOver_not_le
    {R : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R] [Module.Finite ℤ R]
    {p : ℕ} (hp : p.Prime) {I : Ideal R} (hI0 : I ≠ ⊥)
    (hI : ∀ Q ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) R, ¬I ≤ Q) :
    ¬p ∣ I.absNorm := by
  have : Infinite R := Module.Free.infinite ℤ R
  intro hdvd
  have hprod :
      I.absNorm = ((UniqueFactorizationMonoid.normalizedFactors I).map Ideal.absNorm).prod := by
    conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self hI0]
    exact map_multiset_prod Ideal.absNorm (UniqueFactorizationMonoid.normalizedFactors I)
  rw [hprod] at hdvd
  obtain ⟨m, hm, hpm⟩ := hp.prime.exists_mem_multiset_dvd hdvd
  obtain ⟨Q, hQ_mem, rfl⟩ := Multiset.mem_map.mp hm
  have hQ_prime_le : Q.IsPrime ∧ I ≤ Q := (Ideal.mem_normalizedFactors_iff hI0).mp hQ_mem
  have hQ0 : Q ≠ ⊥ := ne_bot_of_le_ne_bot hI0 hQ_prime_le.2
  have : Q.IsMaximal := hQ_prime_le.1.isMaximal hQ0
  obtain ⟨q, hq, hQ_over, habsQ⟩ := Ideal.exists_prime_and_mem_primesOver_of_isMaximal Q
  rw [habsQ] at hpm
  have hqp : p = q :=
    ((Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow hpm)).resolve_left hp.ne_one
  subst hqp
  exact hI Q hQ_over hQ_prime_le.2

/-- For any rational prime $p$ and any prime ideal $P \in \mathrm{primesOver}\,((p), R)$ of a
Dedekind domain $R$ finite and free over $\mathbb{Z}$, there exist $b \in \mathbb{N}$ and
$\gamma \in R$ such that $p \nmid b$,
$|N_{\mathbb{Z}}^R(\gamma)| = p^{\mathrm{inertiaDeg}\,\mathbb{Z}\,P} \cdot b$, and
$\gamma \mid p \cdot b$ in $R$. -/
theorem Algebra.exists_natAbs_intNorm_eq_pow_inertiaDeg_mul_not_dvd
    {R : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R] [Module.Finite ℤ R]
    {p : ℕ} (hp : p.Prime)
    {P : Ideal R} (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) R) :
    ∃ (b : ℕ) (γ : R), ¬p ∣ b ∧
      (Algebra.intNorm ℤ R γ).natAbs = p ^ P.inertiaDeg ℤ * b ∧
      γ ∣ (p : R) * (b : R) := by
  have : Infinite R := Module.Free.infinite ℤ R
  have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by simp [hp.ne_zero]
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    (Nat.prime_iff_prime_int.mp hp).isMaximal_span_singleton
  obtain ⟨γ, I, hI0, hspan, hI_not_le⟩ :=
    Ideal.exists_mul_eq_span_singleton_and_forall_primesOver_not_le hp0 hP
  have := hP.1
  have := hP.2
  refine ⟨I.absNorm, γ, Ideal.not_dvd_absNorm_of_forall_primesOver_not_le hp hI0 hI_not_le,
    ?_, ?_⟩
  · rw [Algebra.intNorm_eq_norm ℤ R, ← Ideal.absNorm_span_singleton, hspan, map_mul,
      Ideal.pow_inertiaDeg p P]
  · have hpP : (p : R) ∈ P := by
      have h1 : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self (p : ℤ)
      rw [hP.2.over, Ideal.mem_under] at h1
      simpa using h1
    have hbI : (I.absNorm : R) ∈ I := Ideal.absNorm_mem I
    have hmem : (p : R) * (I.absNorm : R) ∈ Ideal.span {γ} := by
      rw [hspan]
      exact Ideal.mul_mem_mul hpP hbI
    exact Ideal.mem_span_singleton.mp hmem

end CRTPrimeIsolation

/-- If $p \in \mathbb{N}$ is prime, $p \nmid c$, $p \nmid b$, and $p^k c = p^f b$, then $k = f$. -/
theorem Nat.eq_of_pow_mul_eq_pow_mul_of_not_dvd {p k f c b : ℕ}
    (hp : p.Prime) (hc : ¬p ∣ c) (hb : ¬p ∣ b) (heq : p ^ k * c = p ^ f * b) :
    k = f := by
  have hc0 : c ≠ 0 := fun h ↦ hc (h ▸ dvd_zero p)
  have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ dvd_zero p)
  simpa [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hc0,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hb0,
    hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hc,
    Nat.factorization_eq_zero_of_not_dvd hb] using congr_arg (fun n ↦ n.factorization p) heq

end PaperLib

end
