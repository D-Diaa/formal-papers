/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenMainBase

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.SnakeLemma
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Layers, Specialization, Pseudo-Null Length & Snake-Lemma Formula

Formalizes the textbook Iwasawa-theoretic tower machinery connecting finite-level Kolyvagin–Euler-
system bounds to characteristic-ideal divisibility and specialization descent over
$\Lambda = \mathcal{O}\llbracket T \rrbracket$:

1. **Cyclotomic Layers $\omega_{n}(T) = (1 + T)^{p^{n}} - 1$ and Specialization $T \mapsto t_{0}$**:
   proves distinguishedness, divisibility $\omega_{n} \mid \omega_{n+1}$, $\mathfrak{m}_{\Lambda}$-
   adic decay $\omega_{n} \in \mathfrak{m}_{\Lambda}^{n+1}$, exact layer lengths
   $\mathrm{length}_{\mathcal{O}}(\Lambda / (C(\varpi)^{a}, Q)) = a \cdot \deg(Q)$, and algebraic
   specialization homomorphisms $\mathrm{ev}_{t_{0}} : \Lambda \to_{\mathcal{O}} \mathcal{O}$ at
   every $t_{0} \in \mathfrak{m}_{\mathcal{O}}$ (in particular $t_{k} = u^{k} - 1$).
2. **Pseudo-Null $\mathcal{O}$-Length, Maximal Pseudo-Null Submodule & Quotient–Torsion Formula**:
   proves pseudo-nullity equals finite $\mathcal{O}$-length, constructs the maximal pseudo-null
   submodule $M_{\mathrm{fin}}$, establishes the exact six-term Snake-Lemma length relation,
   Herbrand quotient $1$ for pseudo-null modules, and the fundamental formula
   $\mathrm{length}_{\mathcal{O}}(M / g M) = \mathrm{length}_{\mathcal{O}}(M[g]) +
   \mathrm{length}_{\mathcal{O}}(\Lambda / (f_{M}, g))$ with uniform defect bound
   $\mathrm{length}_{\mathcal{O}}(M_{\mathrm{fin}})$.
3. **Chebotarev Prime-Selection Peeling & Finite-Level Index Comparisons**:
   axiomatizes Chebotarev Kolyvagin peeling filtrations and step-by-step peeling oracles over a
   DVR $\mathcal{O}$, proving $\mathrm{length}_{\mathcal{O}}(X_{n}) \le
   \mathrm{length}_{\mathcal{O}}(E_{n} / C_{n}) + O(1)$ and transferring finite-level bounds to
   the Iwasawa tower across bounded control-theorem kernels and cokernels.
4. **Passage from Bounded Finite-Level Defects to $\mathrm{char}_{\Lambda}(X_{\infty}) \mid
   \mathrm{char}_{\Lambda}(Y_{\infty})$ & Specialization Descent via $T \mapsto u^{k} - 1$**:
   proves Iwasawa's exact cyclotomic linear-growth formula along $\omega_{n}$ and prime-perturbation
   asymptotics along $Q + C(\varpi)^{k}$, deduces $\mathrm{char}_{\Lambda}(X_{\infty}) \mid
   \mathrm{char}_{\Lambda}(Y_{\infty})$ from bounded finite-level length defects, and proves
   specialization descent at $T \mapsto u^{k} - 1$ together with a $\mathbb{Z}_{5}\llbracket T
   \rrbracket$ ground realization and a trivial-zero sharpness counterexample.
-/

open IsLocalRing IsDiscreteValuationRing
open scoped Polynomial PowerSeries BigOperators Pointwise

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

public section

/-! ### Section 1: Cyclotomic Layers $\omega_{n}(T)$, Specialization $T \mapsto t_{0}$, and
Torsion/Coinvariant Definitions -/

section CoreDefs

/-- Maximal pseudo-null submodule $M_{\mathrm{fin}}$ of a $\Lambda$-module $M$. -/
@[expose]
noncomputable def rubinTowerMaxPseudoNull (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R⟦X⟧ M] : Submodule R⟦X⟧ M :=
  sSup {N : Submodule R⟦X⟧ M | mainConjBaseIsPseudoNull R N}

/-- The $g$-torsion submodule $M[g] = \ker(g \cdot -)$ of a $\Lambda$-module $M$. -/
@[expose]
noncomputable def rubinTowerTorsion (R : Type*) [CommRing R] (g : R⟦X⟧) (M : Type*) [AddCommGroup M]
    [Module R⟦X⟧ M] : Submodule R⟦X⟧ M :=
  LinearMap.ker (LinearMap.lsmul R⟦X⟧ M g)

/-- The $g$-coinvariant quotient $M / g M$ of a $\Lambda$-module $M$. -/
noncomputable abbrev rubinTowerCoinv (R : Type*) [CommRing R] (g : R⟦X⟧) (M : Type*)
    [AddCommGroup M] [Module R⟦X⟧ M] : Type _ :=
  M ⧸ LinearMap.range (LinearMap.lsmul R⟦X⟧ M g)

/-- Cyclotomic layer polynomial $\omega_{n}(X) = (X + 1)^{p^{n}} - 1 \in R[X]$. -/
@[expose]
noncomputable def rubinTowerOmegaPoly (R : Type*) [CommRing R] (p n : ℕ) : R[X] :=
  (Polynomial.X + 1) ^ (p ^ n) - 1

/-- Cyclotomic layer power series $\omega_{n}(T) = (1 + T)^{p^{n}} - 1 \in R\llbracket X
\rrbracket$. -/
@[expose]
noncomputable def rubinTowerOmega (R : Type*) [CommRing R] (p n : ℕ) : R⟦X⟧ :=
  (rubinTowerOmegaPoly R p n : R⟦X⟧)

@[simp]
theorem rubinTower_mem_torsion_iff {R : Type*} [CommRing R] {g : R⟦X⟧} {M : Type*}
    [AddCommGroup M] [Module R⟦X⟧ M] {x : M} :
    x ∈ rubinTowerTorsion R g M ↔ g • x = 0 :=
  Iff.rfl

@[simp]
theorem rubinTower_omegaPoly_zero (R : Type*) [CommRing R] (p : ℕ) :
    rubinTowerOmegaPoly R p 0 = Polynomial.X := by
  simp [rubinTowerOmegaPoly]

@[simp]
theorem rubinTower_omega_zero (R : Type*) [CommRing R] (p : ℕ) :
    rubinTowerOmega R p 0 = PowerSeries.X := by
  simp [rubinTowerOmega]

/-- Coercion characterization of $\omega_{n} \in R\llbracket X \rrbracket$. -/
theorem rubinTower_omega_eq_coe (R : Type*) [CommRing R] (p n : ℕ) :
    rubinTowerOmega R p n = (rubinTowerOmegaPoly R p n : R⟦X⟧) :=
  rfl

end CoreDefs

section CyclotomicLayersAndSpec

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪]

private noncomputable def rubinTower_quotEquivOfKer {R S M Q : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    [AddCommGroup Q] [Module R Q] (N : Submodule S M) (φ : M →ₗ[R] Q)
    (hsurj : Function.Surjective φ) (hker : ∀ x : M, φ x = 0 ↔ x ∈ N) :
    (M ⧸ N) ≃ₗ[R] Q :=
  let f : (M ⧸ N) →ₗ[R] Q :=
    { toFun := Quotient.lift φ fun a b hab => sub_eq_zero.mp (by
        rw [← map_sub]; exact (hker _).mpr ((Submodule.quotientRel_def N).mp hab))
      map_add' := fun x y => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective N x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective N y
        exact map_add φ a b
      map_smul' := fun r x => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective N x
        exact map_smul φ r a }
  LinearEquiv.ofBijective f
    ⟨fun x y hxy => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective N x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective N y
        exact (Submodule.Quotient.eq N).mpr
          ((hker _).mp (by rw [map_sub]; exact sub_eq_zero.mpr hxy)),
     fun y => by obtain ⟨a, rfl⟩ := hsurj y; exact ⟨Submodule.Quotient.mk a, rfl⟩⟩

private noncomputable def rubinTower_coinv_quot_span_equiv (f g : 𝒪⟦X⟧) :
    rubinTowerCoinv 𝒪 g (𝒪⟦X⟧ ⧸ Ideal.span ({f} : Set 𝒪⟦X⟧)) ≃ₗ[𝒪]
      (𝒪⟦X⟧ ⧸ Ideal.span ({f, g} : Set 𝒪⟦X⟧)) := by
  let q : (𝒪⟦X⟧ ⧸ Ideal.span ({f} : Set 𝒪⟦X⟧)) →ₗ[𝒪] (𝒪⟦X⟧ ⧸ Ideal.span ({f, g} : Set 𝒪⟦X⟧)) :=
    (Ideal.Quotient.liftₐ (Ideal.span ({f} : Set 𝒪⟦X⟧))
      (Ideal.Quotient.mkₐ 𝒪 (Ideal.span ({f, g} : Set 𝒪⟦X⟧)))
      fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.span_mono (Set.singleton_subset_iff.mpr (Or.inl rfl)) ha)).toLinearMap
  have hq_surj : Function.Surjective q := fun y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  refine rubinTower_quotEquivOfKer (S := 𝒪⟦X⟧)
    (LinearMap.range (LinearMap.lsmul 𝒪⟦X⟧ (𝒪⟦X⟧ ⧸ Ideal.span ({f} : Set 𝒪⟦X⟧)) g)) q hq_surj
    fun z => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [LinearMap.mem_range]
  change Ideal.Quotient.mk (Ideal.span ({f, g} : Set 𝒪⟦X⟧)) a = 0 ↔
    ∃ y, g • y = Ideal.Quotient.mk (Ideal.span ({f} : Set 𝒪⟦X⟧)) a
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
  refine ⟨fun ⟨u, v, huv⟩ => ⟨Ideal.Quotient.mk _ v, ?_⟩, fun ⟨y, hy⟩ => ?_⟩
  · change Ideal.Quotient.mk _ (g * v) = Ideal.Quotient.mk _ a
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact ⟨-u, by rw [← huv]; ring⟩
  · obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hy)
    exact ⟨-u, v, by
      change g * v - a = f * u at hu; rw [show -u * f = -(f * u) by ring, ← hu]; ring⟩

omit [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- Monicity of $\omega_{n}(X) = (X + 1)^{p^{n}} - 1$ for every $p \ge 1$. -/
theorem rubinTower_omegaPoly_monic {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (rubinTowerOmegaPoly 𝒪 p n).Monic := by
  have hX1 : (Polynomial.X + 1 : 𝒪[X]) = Polynomial.X + Polynomial.C 1 := by simp
  have h1 : ((Polynomial.X + 1 : 𝒪[X]) ^ (p ^ n)).Monic :=
    hX1 ▸ (Polynomial.monic_X_add_C (1 : 𝒪)).pow (p ^ n)
  have hdeg1 : ((Polynomial.X + 1 : 𝒪[X]) ^ (p ^ n)).natDegree = p ^ n := by
    rw [hX1, (Polynomial.monic_X_add_C (1 : 𝒪)).natDegree_pow,
      Polynomial.natDegree_X_add_C, mul_one]
  exact h1.sub_of_left (by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree h1.ne_zero, hdeg1]
    exact Nat.cast_pos.mpr (pow_pos (by omega) n))

omit [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- Exact degree $\deg(\omega_{n}) = p^{n}$ for every $p \ge 1$. -/
theorem rubinTower_omegaPoly_natDegree {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (rubinTowerOmegaPoly 𝒪 p n).natDegree = p ^ n := by
  have hX1 : (Polynomial.X + 1 : 𝒪[X]) = Polynomial.X + Polynomial.C 1 := by simp
  have hdeg1 : ((Polynomial.X + 1 : 𝒪[X]) ^ (p ^ n)).natDegree = p ^ n := by
    rw [hX1, (Polynomial.monic_X_add_C (1 : 𝒪)).natDegree_pow,
      Polynomial.natDegree_X_add_C, mul_one]
  rw [rubinTowerOmegaPoly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt
    (by rw [Polynomial.natDegree_one, hdeg1]; exact pow_pos (by omega) n), hdeg1]

omit [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- $\omega_{n}(X)$ is distinguished at $\mathfrak{m}_{\mathcal{O}}$ whenever $p \in
\mathfrak{m}_{\mathcal{O}}$ is prime. -/
theorem rubinTower_omegaPoly_isDistinguished {p : ℕ} (hp : Nat.Prime p)
    (hpM : (p : 𝒪) ∈ maximalIdeal 𝒪) (n : ℕ) :
    (rubinTowerOmegaPoly 𝒪 p n).IsDistinguishedAt (maximalIdeal 𝒪) := by
  have _ : Field (𝒪 ⧸ maximalIdeal 𝒪) := Ideal.Quotient.field (maximalIdeal 𝒪)
  have hpk : ((p : ℕ) : 𝒪 ⧸ maximalIdeal 𝒪) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal 𝒪))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpM
  have _ : CharP (𝒪 ⧸ maximalIdeal 𝒪) p :=
    ⟨fun m => ⟨fun hm => by
        by_contra hndvd
        obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd.mpr hndvd).isCoprime.symm
        have h1 : (1 : 𝒪 ⧸ maximalIdeal 𝒪) = 0 := by
          simpa [hm, hpk] using (congrArg (Int.cast (R := 𝒪 ⧸ maximalIdeal 𝒪)) hab).symm
        exact one_ne_zero h1,
      fun ⟨k, hk⟩ => by rw [hk, Nat.cast_mul, hpk, zero_mul]⟩⟩
  have _ : Fact (Nat.Prime p) := ⟨hp⟩
  refine ⟨⟨fun {j} hj => ?_⟩, rubinTower_omegaPoly_monic hp.one_le n⟩
  rw [rubinTower_omegaPoly_natDegree hp.one_le n] at hj
  have hmap : (rubinTowerOmegaPoly 𝒪 p n).map (Ideal.Quotient.mk (maximalIdeal 𝒪)) =
      Polynomial.X ^ (p ^ n) := by
    rw [rubinTowerOmegaPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_one, add_pow_char_pow, one_pow, add_sub_cancel_right]
  have hc : ((rubinTowerOmegaPoly 𝒪 p n).map (Ideal.Quotient.mk (maximalIdeal 𝒪))).coeff j = 0 := by
    rw [hmap, Polynomial.coeff_X_pow, ite_eq_right_iff]; intro h; omega
  rwa [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at hc

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- Recursive factorization $\omega_{n+1} = \omega_{n} \cdot \sum_{j < p} (1 + \omega_{n})^{j}$. -/
theorem rubinTower_omega_succ_eq (p n : ℕ) :
    rubinTowerOmega 𝒪 p (n + 1) =
      rubinTowerOmega 𝒪 p n * ∑ j ∈ Finset.range p, (1 + rubinTowerOmega 𝒪 p n) ^ j := by
  have h1 : 1 + rubinTowerOmega 𝒪 p n = (PowerSeries.X + 1 : 𝒪⟦X⟧) ^ (p ^ n) := by
    simp [rubinTowerOmega, rubinTowerOmegaPoly]
  have h2 : rubinTowerOmega 𝒪 p (n + 1) = (1 + rubinTowerOmega 𝒪 p n) ^ p - 1 := by
    rw [h1, ← pow_mul, ← pow_succ]; simp [rubinTowerOmega, rubinTowerOmegaPoly]
  have hg := geom_sum_mul (1 + rubinTowerOmega 𝒪 p n) p
  rw [add_sub_cancel_left] at hg
  rw [h2, mul_comm, hg]

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- Layer divisibility $\omega_{n} \mid \omega_{n+1}$ in $\Lambda$. -/
theorem rubinTower_omega_dvd_succ (p n : ℕ) :
    rubinTowerOmega 𝒪 p n ∣ rubinTowerOmega 𝒪 p (n + 1) :=
  ⟨_, rubinTower_omega_succ_eq p n⟩

omit [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- $\mathfrak{m}_{\Lambda}$-adic decay: $\omega_{n} \in \mathfrak{m}_{\Lambda}^{n + 1}$ whenever
$p \in \mathfrak{m}_{\mathcal{O}}$. -/
theorem rubinTower_omega_mem_maxIdeal_pow {p : ℕ}
    (hpM : (p : 𝒪) ∈ maximalIdeal 𝒪) (n : ℕ) :
    rubinTowerOmega 𝒪 p n ∈ maximalIdeal 𝒪⟦X⟧ ^ (n + 1) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  have hXmem : (PowerSeries.X : 𝒪⟦X⟧) ∈ maximalIdeal 𝒪⟦X⟧ := by
    rw [mainConjBase_maximalIdeal_eq_span hϖ]; exact Ideal.subset_span (Or.inr rfl)
  have hpmem : PowerSeries.C (p : 𝒪) ∈ maximalIdeal 𝒪⟦X⟧ := by
    obtain ⟨c, hc⟩ := (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton).mp hpM
    rw [hc, map_mul, mainConjBase_maximalIdeal_eq_span hϖ]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl))
  induction n with
  | zero => simpa using hXmem
  | succ k ih =>
    have hωk : rubinTowerOmega 𝒪 p k ∈ maximalIdeal 𝒪⟦X⟧ :=
      Ideal.pow_le_self (Nat.succ_ne_zero k) ih
    have hsum_mem :
        (∑ j ∈ Finset.range p, (1 + rubinTowerOmega 𝒪 p k) ^ j) ∈ maximalIdeal 𝒪⟦X⟧ := by
      have hdiff : (∑ j ∈ Finset.range p, (1 + rubinTowerOmega 𝒪 p k) ^ j) - PowerSeries.C (p : 𝒪) =
          ∑ j ∈ Finset.range p, ((1 + rubinTowerOmega 𝒪 p k) ^ j - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          map_natCast]
      have hd : (∑ j ∈ Finset.range p, ((1 + rubinTowerOmega 𝒪 p k) ^ j - 1)) ∈
          maximalIdeal 𝒪⟦X⟧ := Submodule.sum_mem _ fun j _ => by
        have hg := geom_sum_mul (1 + rubinTowerOmega 𝒪 p k) j
        rw [add_sub_cancel_left] at hg; rw [← hg]
        exact Ideal.mul_mem_left _ _ hωk
      simpa [hdiff] using Ideal.add_mem _ hd hpmem
    rw [rubinTower_omega_succ_eq p k, pow_succ]; exact Ideal.mul_mem_mul ih hsum_mem

/-- Exact $\mathcal{O}$-length $\mathrm{length}_{\mathcal{O}}(\Lambda / (C(\varpi)^{a}, Q)) =
a \cdot \deg(Q)$ for any distinguished polynomial $Q \in \mathcal{O}[X]$. -/
theorem rubinTower_length_quot_pow_distinguished {ϖ : 𝒪} (hϖ : Irreducible ϖ) (a : ℕ)
    {Q : 𝒪[X]} (hQ : Q.IsDistinguishedAt (maximalIdeal 𝒪)) :
    Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span ({PowerSeries.C ϖ ^ a, (Q : 𝒪⟦X⟧)} : Set 𝒪⟦X⟧)) =
      (a * Q.natDegree : ℕ) := by
  let A := 𝒪⟦X⟧ ⧸ Ideal.span ({(Q : 𝒪⟦X⟧)} : Set 𝒪⟦X⟧)
  let e1 : A ≃ₗ[𝒪] (Fin Q.natDegree → 𝒪) :=
    hQ.algEquivQuotient.symm.toLinearEquiv.trans (AdjoinRoot.powerBasisAux' hQ.monic).equivFun
  have hswap : Ideal.span ({PowerSeries.C ϖ ^ a, (Q : 𝒪⟦X⟧)} : Set 𝒪⟦X⟧) =
      Ideal.span ({(Q : 𝒪⟦X⟧), PowerSeries.C ϖ ^ a} : Set 𝒪⟦X⟧) := by rw [Set.pair_comm]
  let e0 : (𝒪⟦X⟧ ⧸ Ideal.span ({PowerSeries.C ϖ ^ a, (Q : 𝒪⟦X⟧)} : Set 𝒪⟦X⟧)) ≃ₗ[𝒪]
      rubinTowerCoinv 𝒪 (PowerSeries.C ϖ ^ a) A :=
    ((Submodule.quotEquivOfEq _ _ hswap).restrictScalars 𝒪).trans
      (rubinTower_coinv_quot_span_equiv (Q : 𝒪⟦X⟧) (PowerSeries.C ϖ ^ a)).symm
  let Rq := 𝒪 ⧸ Ideal.span ({ϖ ^ a} : Set 𝒪)
  let π : (Fin Q.natDegree → 𝒪) →ₗ[𝒪] (Fin Q.natDegree → Rq) :=
    { toFun := fun v i => Ideal.Quotient.mk _ (v i)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun c v => funext fun i => map_smul (Ideal.Quotient.mkₐ 𝒪 _) c (v i) }
  have hπ_surj : Function.Surjective π := fun w =>
    ⟨fun i => Classical.choose (Ideal.Quotient.mk_surjective (w i)),
      funext fun i => Classical.choose_spec (Ideal.Quotient.mk_surjective (w i))⟩
  let e3 : rubinTowerCoinv 𝒪 (PowerSeries.C ϖ ^ a) A ≃ₗ[𝒪] (Fin Q.natDegree → Rq) :=
    rubinTower_quotEquivOfKer (S := 𝒪⟦X⟧)
      (LinearMap.range (LinearMap.lsmul 𝒪⟦X⟧ A (PowerSeries.C ϖ ^ a)))
      (π.comp e1.toLinearMap) (hπ_surj.comp e1.surjective) fun x => by
        rw [LinearMap.comp_apply, LinearMap.mem_range]
        refine ⟨fun hx => ?_, fun ⟨y, hy⟩ => by
          subst hy; ext i; change Ideal.Quotient.mk _ (e1 (PowerSeries.C ϖ ^ a • y) i) = 0
          rw [← map_pow, show PowerSeries.C (ϖ ^ a) • y = (ϖ ^ a) • y from algebraMap_smul 𝒪⟦X⟧ _ _,
            map_smul, Pi.smul_apply, smul_eq_mul]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))⟩
        have hdvd : ∀ i, ϖ ^ a ∣ e1 x i := fun i =>
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx i))
        refine ⟨e1.symm fun i => Classical.choose (hdvd i), e1.injective (funext fun i => ?_)⟩
        change e1 (PowerSeries.C ϖ ^ a • _) i = e1 x i
        rw [← map_pow, show PowerSeries.C (ϖ ^ a) • _ = (ϖ ^ a) • _ from algebraMap_smul 𝒪⟦X⟧ _ _,
          map_smul, e1.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
        exact (Classical.choose_spec (hdvd i)).symm
  rw [(e0.trans e3).length_eq, Module.length_pi_of_fintype]
  simp only [Rq, mainConjBase_dvr_length_quot_pow hϖ a, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul, mul_comm]

/-- Exact cyclotomic-layer length $\mathrm{length}_{\mathcal{O}}(\Lambda / (C(\varpi)^{a},
\omega_{n})) = a \cdot p^{n}$. -/
theorem rubinTower_length_quot_pow_omega {ϖ : 𝒪} (hϖ : Irreducible ϖ) {p : ℕ} (hp : Nat.Prime p)
    (hpM : (p : 𝒪) ∈ maximalIdeal 𝒪) (a n : ℕ) :
    Module.length 𝒪
      (𝒪⟦X⟧ ⧸ Ideal.span ({PowerSeries.C ϖ ^ a, rubinTowerOmega 𝒪 p n} : Set 𝒪⟦X⟧)) =
      (a * p ^ n : ℕ) := by
  rw [rubinTowerOmega,
    rubinTower_length_quot_pow_distinguished hϖ a (rubinTower_omegaPoly_isDistinguished hp hpM n),
    rubinTower_omegaPoly_natDegree hp.one_le n]

omit [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- $X - C(t_{0})$ is distinguished at $\mathfrak{m}_{\mathcal{O}}$ for every
$t_{0} \in \mathfrak{m}_{\mathcal{O}}$. -/
theorem rubinTower_X_sub_C_isDistinguished {t₀ : 𝒪} (ht₀ : t₀ ∈ maximalIdeal 𝒪) :
    (Polynomial.X - Polynomial.C t₀).IsDistinguishedAt (maximalIdeal 𝒪) := by
  refine ⟨⟨fun {n} hn => ?_⟩, Polynomial.monic_X_sub_C t₀⟩
  rw [Polynomial.natDegree_X_sub_C] at hn
  have hn0 : n = 0 := by omega
  subst hn0; simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
    zero_sub]
  exact Submodule.neg_mem _ ht₀

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- Polynomial evaluation equivalence $\mathcal{O}[X] / (X - C(t_{0})) \simeq_{\mathcal{O}}
\mathcal{O}$. -/
@[expose]
noncomputable def rubinTowerPolyEvalEquiv (t₀ : 𝒪) :
    (𝒪[X] ⧸ Ideal.span ({Polynomial.X - Polynomial.C t₀} : Set 𝒪[X])) ≃ₐ[𝒪] 𝒪 :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (Ideal.span ({Polynomial.X - Polynomial.C t₀} : Set 𝒪[X]))
      (Polynomial.aeval t₀) fun P hP => by
        obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton.mp hP
        simp [hQ])
    ((Ideal.Quotient.mkₐ 𝒪 (Ideal.span ({Polynomial.X - Polynomial.C t₀} : Set 𝒪[X]))).comp
      (Algebra.ofId 𝒪 𝒪[X]))
    (by ext)
    (by
      apply Ideal.Quotient.algHom_ext; ext
      change Ideal.Quotient.mk _ (Polynomial.C (Polynomial.aeval t₀ Polynomial.X)) =
        Ideal.Quotient.mk _ Polynomial.X
      rw [Polynomial.aeval_X, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-1, by ring⟩)

/-- **Algebraic Specialization Evaluation $\mathrm{ev}_{t_{0}} : \Lambda \to_{\mathcal{O}}
\mathcal{O}$** ($T \mapsto t_{0}$) for any $t_{0} \in \mathfrak{m}_{\mathcal{O}}$. -/
@[expose]
noncomputable def rubinTowerSpecEval (t₀ : 𝒪) (ht₀ : t₀ ∈ maximalIdeal 𝒪) : 𝒪⟦X⟧ →ₐ[𝒪] 𝒪 :=
  (rubinTowerPolyEvalEquiv t₀).toAlgHom.comp
    (((rubinTower_X_sub_C_isDistinguished ht₀).algEquivQuotient.symm.toAlgHom).comp
      (Ideal.Quotient.mkₐ 𝒪 (Ideal.span ({((Polynomial.X - Polynomial.C t₀ : 𝒪[X]) : 𝒪⟦X⟧)} :
        Set 𝒪⟦X⟧))))

@[simp]
theorem rubinTower_specEval_C {t₀ : 𝒪} (ht₀ : t₀ ∈ maximalIdeal 𝒪) (a : 𝒪) :
    rubinTowerSpecEval t₀ ht₀ (PowerSeries.C a) = a :=
  AlgHom.commutes (rubinTowerSpecEval t₀ ht₀) a

theorem rubinTower_specEval_coe_poly {t₀ : 𝒪} (ht₀ : t₀ ∈ maximalIdeal 𝒪) (P : 𝒪[X]) :
    rubinTowerSpecEval t₀ ht₀ (P : 𝒪⟦X⟧) = P.eval t₀ := by
  dsimp only [rubinTowerSpecEval, AlgHom.comp_apply]
  have h1 : (rubinTower_X_sub_C_isDistinguished ht₀).algEquivQuotient
      (Ideal.Quotient.mk _ P) = Ideal.Quotient.mk _ (P : 𝒪⟦X⟧) := rfl
  rw [show Ideal.Quotient.mkₐ 𝒪 _ (P : 𝒪⟦X⟧) = Ideal.Quotient.mk _ (P : 𝒪⟦X⟧) from rfl,
    ← h1]
  change rubinTowerPolyEvalEquiv t₀
    ((rubinTower_X_sub_C_isDistinguished ht₀).algEquivQuotient.symm
      ((rubinTower_X_sub_C_isDistinguished ht₀).algEquivQuotient (Ideal.Quotient.mk _ P))) = _
  rw [AlgEquiv.symm_apply_apply]
  simp [rubinTowerPolyEvalEquiv]

@[simp]
theorem rubinTower_specEval_X {t₀ : 𝒪} (ht₀ : t₀ ∈ maximalIdeal 𝒪) :
    rubinTowerSpecEval t₀ ht₀ PowerSeries.X = t₀ := by
  simpa using rubinTower_specEval_coe_poly ht₀ (Polynomial.X : 𝒪[X])

/-- The kernel of $\mathrm{ev}_{t_{0}}$ is the principal ideal $(X - C(t_{0}))$. -/
theorem rubinTower_specEval_ker {t₀ : 𝒪} (ht₀ : t₀ ∈ maximalIdeal 𝒪) :
    RingHom.ker (rubinTowerSpecEval t₀ ht₀).toRingHom =
      Ideal.span ({PowerSeries.X - PowerSeries.C t₀} : Set 𝒪⟦X⟧) := by
  have hcoe : ((Polynomial.X - Polynomial.C t₀ : 𝒪[X]) : 𝒪⟦X⟧) =
      PowerSeries.X - PowerSeries.C t₀ := by simp
  ext f; rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hcoe,
    ← Ideal.Quotient.eq_zero_iff_mem]
  unfold rubinTowerSpecEval
  change rubinTowerPolyEvalEquiv t₀
    ((rubinTower_X_sub_C_isDistinguished ht₀).algEquivQuotient.symm
      (Ideal.Quotient.mk _ f)) = 0 ↔ _
  rw [map_eq_zero_iff _ (rubinTowerPolyEvalEquiv t₀).injective,
    map_eq_zero_iff _ (rubinTower_X_sub_C_isDistinguished ht₀).algEquivQuotient.symm.injective]

/-- Surjectivity of $\mathrm{ev}_{t_{0}} : \Lambda \to_{\mathcal{O}} \mathcal{O}$. -/
theorem rubinTower_specEval_surjective {t₀ : 𝒪} (ht₀ : t₀ ∈ maximalIdeal 𝒪) :
    Function.Surjective (rubinTowerSpecEval t₀ ht₀) :=
  fun a => ⟨PowerSeries.C a, rubinTower_specEval_C ht₀ a⟩

/-- Specialization quotient length identity:
$\mathrm{length}_{\mathcal{O}}(\Lambda / (f, X - C(t_{0}))) =
\mathrm{length}_{\mathcal{O}}(\mathcal{O} / (\mathrm{ev}_{t_{0}}(f)))$. -/
theorem rubinTower_length_quot_spec {t₀ : 𝒪} (ht₀ : t₀ ∈ maximalIdeal 𝒪) (f : 𝒪⟦X⟧) :
    Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span ({f, PowerSeries.X - PowerSeries.C t₀} : Set 𝒪⟦X⟧)) =
      Module.length 𝒪 (𝒪 ⧸ Ideal.span ({rubinTowerSpecEval t₀ ht₀ f} : Set 𝒪)) := by
  let ψ : 𝒪⟦X⟧ →ₗ[𝒪] (𝒪 ⧸ Ideal.span ({rubinTowerSpecEval t₀ ht₀ f} : Set 𝒪)) :=
    (Ideal.Quotient.mkₐ 𝒪 _).toLinearMap.comp (rubinTowerSpecEval t₀ ht₀).toLinearMap
  have hsurj : Function.Surjective ψ :=
    Ideal.Quotient.mk_surjective.comp (rubinTower_specEval_surjective ht₀)
  refine (rubinTower_quotEquivOfKer (S := 𝒪⟦X⟧)
    (Ideal.span ({f, PowerSeries.X - PowerSeries.C t₀} : Set 𝒪⟦X⟧)) ψ hsurj fun g => ?_).length_eq
  change Ideal.Quotient.mk _ (rubinTowerSpecEval t₀ ht₀ g) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ => ?_, fun hg => ?_⟩
  · have hsub : g - f * PowerSeries.C c ∈
        Ideal.span ({PowerSeries.X - PowerSeries.C t₀} : Set 𝒪⟦X⟧) := by
      rw [← rubinTower_specEval_ker ht₀, RingHom.mem_ker]
      change rubinTowerSpecEval t₀ ht₀ (g - f * PowerSeries.C c) = 0
      rw [map_sub, map_mul, rubinTower_specEval_C, hc, sub_self]
    have h1 : g - f * PowerSeries.C c ∈
        Ideal.span ({f, PowerSeries.X - PowerSeries.C t₀} : Set 𝒪⟦X⟧) :=
      Ideal.span_mono (Set.singleton_subset_iff.mpr (Or.inr rfl)) hsub
    have h2 : f * PowerSeries.C c ∈
        Ideal.span ({f, PowerSeries.X - PowerSeries.C t₀} : Set 𝒪⟦X⟧) :=
      Ideal.mul_mem_right (PowerSeries.C c) _ (Ideal.subset_span (Or.inl rfl))
    simpa using Ideal.add_mem _ h1 h2
  · obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hg
    have hev := congrArg (rubinTowerSpecEval t₀ ht₀) huv
    rw [map_add, map_mul, map_mul, map_sub, rubinTower_specEval_X, rubinTower_specEval_C,
      sub_self, mul_zero, add_zero] at hev
    exact ⟨rubinTowerSpecEval t₀ ht₀ u, by rw [← hev, mul_comm]⟩

omit [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- If $u - 1 \in \mathfrak{m}_{\mathcal{O}}$, then $u^{k} - 1 \in \mathfrak{m}_{\mathcal{O}}$. -/
theorem rubinTower_pow_sub_one_mem_maxIdeal {u : 𝒪} (hu : u - 1 ∈ maximalIdeal 𝒪) (k : ℕ) :
    u ^ k - 1 ∈ maximalIdeal 𝒪 := by
  rw [show u ^ k - 1 = (∑ j ∈ Finset.range k, u ^ j) * (u - 1) by rw [geom_sum_mul]]
  exact Ideal.mul_mem_left _ _ hu

end CyclotomicLayersAndSpec

/-! ### Section 2: Pseudo-Null $\mathcal{O}$-Length, Maximal Pseudo-Null Submodule & Snake Lemma -/

section PseudoNullAndSnakeLength

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪]

private lemma rubinTower_length_quot_maxIdeal_pow_ne_top (k : ℕ) :
    Module.length 𝒪 (𝒪⟦X⟧ ⧸ maximalIdeal 𝒪⟦X⟧ ^ k) ≠ ⊤ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  have hXk : ((Polynomial.X : 𝒪[X]) ^ k).IsDistinguishedAt (maximalIdeal 𝒪) :=
    ⟨⟨fun {j} hj => by
        rw [Polynomial.natDegree_X_pow] at hj
        rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega)]; exact Ideal.zero_mem _⟩,
      Polynomial.monic_X_pow k⟩
  have hle : Ideal.span ({PowerSeries.C ϖ ^ k, ((Polynomial.X ^ k : 𝒪[X]) : 𝒪⟦X⟧)} : Set 𝒪⟦X⟧) ≤
      maximalIdeal 𝒪⟦X⟧ ^ k := Ideal.span_le.mpr (by
    rintro _ (rfl | rfl)
    · exact Ideal.pow_mem_pow (by
        rw [mainConjBase_maximalIdeal_eq_span hϖ]; exact Ideal.subset_span (Or.inl rfl)) k
    · rw [Polynomial.coe_pow, Polynomial.coe_X]
      exact Ideal.pow_mem_pow (by
        rw [mainConjBase_maximalIdeal_eq_span hϖ]; exact Ideal.subset_span (Or.inr rfl)) k)
  have hdom : Module.length 𝒪
      (𝒪⟦X⟧ ⧸ Ideal.span ({PowerSeries.C ϖ ^ k, ((Polynomial.X ^ k : 𝒪[X]) : 𝒪⟦X⟧)} : Set 𝒪⟦X⟧)) ≠
      ⊤ := by
    rw [rubinTower_length_quot_pow_distinguished hϖ k hXk]; exact ENat.natCast_ne_top _
  exact ne_top_of_le_ne_top hdom (Module.length_le_of_surjective
    ((Submodule.factor hle).restrictScalars 𝒪) (Submodule.factor_surjective hle))

/-- **Characterization of Pseudo-Nullity by Finite $\mathcal{O}$-Length**: a finitely generated
$\Lambda$-module $M$ is pseudo-null iff $\mathrm{length}_{\mathcal{O}}(M) \ne \top$. -/
theorem rubinTower_isPseudoNull_iff_length_ne_top {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M] :
    mainConjBaseIsPseudoNull 𝒪 M ↔ Module.length 𝒪 M ≠ ⊤ := by
  refine ⟨fun hpn => ?_, fun hfin => ?_⟩
  · obtain ⟨k, hk⟩ := (mainConjBase_height_ge_two_iff _).mp hpn
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := 𝒪⟦X⟧) (M := M)
    let Q := 𝒪⟦X⟧ ⧸ maximalIdeal 𝒪⟦X⟧ ^ k
    let qx : s → Q →ₗ[𝒪] M := fun x =>
      (Submodule.liftQ (maximalIdeal 𝒪⟦X⟧ ^ k) (LinearMap.toSpanSingleton 𝒪⟦X⟧ M x.1)
        (fun r hr => by rw [LinearMap.mem_ker]; exact Module.mem_annihilator.mp (hk hr) x.1)
        ).restrictScalars 𝒪
    let φ : (s → Q) →ₗ[𝒪] M :=
      { toFun := fun f => ∑ x ∈ s.attach, qx x (f x)
        map_add' := fun f g => by simp [Finset.sum_add_distrib]
        map_smul' := fun c f => by simp [Finset.smul_sum] }
    have hφ_surj : Function.Surjective φ := fun m => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_finset.mp (hs.symm ▸ Submodule.mem_top : m ∈ _)
      refine ⟨fun x => Ideal.Quotient.mk _ (c x.1), ?_⟩
      have hterm : ∀ x : s, qx x (Ideal.Quotient.mk _ (c x.1)) = c x.1 • x.1 := fun _ => rfl
      change ∑ x ∈ s.attach, qx x (Ideal.Quotient.mk _ (c x.1)) = m
      simp_rw [hterm]; rw [Finset.sum_attach s (fun x => c x • x), hc.2]
    obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.mp
      (rubinTower_length_quot_maxIdeal_pow_ne_top (𝒪 := 𝒪) k)
    have hdom : Module.length 𝒪 (s → Q) ≠ ⊤ := by
      rw [Module.length_pi_of_fintype]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, Q, ← hl,
        ← Nat.cast_mul]
      exact ENat.natCast_ne_top _
    exact ne_top_of_le_ne_top hdom (Module.length_le_of_surjective φ hφ_surj)
  · have _ : IsArtinian 𝒪 M :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hfin)).2
    let f : ℕ → Submodule 𝒪 M := fun k =>
      ((maximalIdeal 𝒪⟦X⟧ ^ k) • (⊤ : Submodule 𝒪⟦X⟧ M)).restrictScalars 𝒪
    have hmin_ex := WellFounded.has_min (wellFounded_lt (α := Submodule 𝒪 M))
      (Set.range f) ⟨f 0, 0, rfl⟩
    obtain ⟨_, ⟨k, rfl⟩, hkmin⟩ := hmin_ex
    have hle_succ : f (k + 1) ≤ f k := fun _ hx =>
      Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ k)) hx
    have heq_f : f (k + 1) = f k := eq_of_le_of_not_lt hle_succ (hkmin (f (k + 1)) ⟨k + 1, rfl⟩)
    have hstab : (maximalIdeal 𝒪⟦X⟧ ^ k) • (⊤ : Submodule 𝒪⟦X⟧ M) ≤
        maximalIdeal 𝒪⟦X⟧ • ((maximalIdeal 𝒪⟦X⟧ ^ k) • (⊤ : Submodule 𝒪⟦X⟧ M)) := by
      have h2 : (maximalIdeal 𝒪⟦X⟧ ^ (k + 1)) • (⊤ : Submodule 𝒪⟦X⟧ M) =
          (maximalIdeal 𝒪⟦X⟧ ^ k) • (⊤ : Submodule 𝒪⟦X⟧ M) := by
        ext x; exact SetLike.ext_iff.mp heq_f x
      exact (calc (maximalIdeal 𝒪⟦X⟧ ^ k) • (⊤ : Submodule 𝒪⟦X⟧ M)
          = (maximalIdeal 𝒪⟦X⟧ ^ (k + 1)) • (⊤ : Submodule 𝒪⟦X⟧ M) := h2.symm
        _ = maximalIdeal 𝒪⟦X⟧ • ((maximalIdeal 𝒪⟦X⟧ ^ k) • (⊤ : Submodule 𝒪⟦X⟧ M)) := by
              rw [pow_succ', mul_smul]).le
    have hjac : Ring.jacobson 𝒪⟦X⟧ = maximalIdeal 𝒪⟦X⟧ :=
      IsLocalRing.ringJacobson_eq_maximalIdeal 𝒪⟦X⟧
    have hbot : (maximalIdeal 𝒪⟦X⟧ ^ k) • (⊤ : Submodule 𝒪⟦X⟧ M) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal 𝒪⟦X⟧)
        ((maximalIdeal 𝒪⟦X⟧ ^ k) • (⊤ : Submodule 𝒪⟦X⟧ M)) (IsNoetherian.noetherian _) hstab hjac.ge
    exact (mainConjBase_height_ge_two_iff _).mpr ⟨k, fun r hr => Module.mem_annihilator.mpr fun m =>
      (Submodule.mem_bot 𝒪⟦X⟧).mp (hbot ▸ Submodule.smul_mem_smul hr Submodule.mem_top)⟩

/-- The maximal pseudo-null submodule $M_{\mathrm{fin}}$ is itself pseudo-null. -/
theorem rubinTower_isPseudoNull_maxPseudoNull {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] :
    mainConjBaseIsPseudoNull 𝒪 (rubinTowerMaxPseudoNull 𝒪 M) := by
  let S : Set (Submodule 𝒪⟦X⟧ M) := {N | mainConjBaseIsPseudoNull 𝒪 N}
  obtain ⟨N₀, hN₀S, hN₀max⟩ := set_has_maximal_iff_noetherian.mpr inferInstance S
    ⟨⊥, mainConjBase_isPseudoNull_of_subsingleton _⟩
  have heq : rubinTowerMaxPseudoNull 𝒪 M = N₀ := le_antisymm (sSup_le fun N hN => by
    obtain ⟨k₁, hk₁⟩ := (mainConjBase_height_ge_two_iff _).mp hN₀S
    obtain ⟨k₂, hk₂⟩ := (mainConjBase_height_ge_two_iff _).mp hN
    have hsup : mainConjBaseIsPseudoNull 𝒪 (N₀ ⊔ N : Submodule 𝒪⟦X⟧ M) :=
      (mainConjBase_height_ge_two_iff _).mpr ⟨k₁ + k₂, fun r hr => by
        rw [pow_add] at hr
        refine Submodule.mul_induction_on hr (fun a ha b hb => Module.mem_annihilator.mpr
          fun ⟨x, hx⟩ => Subtype.ext ?_) (fun _ _ hu hv => Ideal.add_mem _ hu hv)
        obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
        have h1 : a • x₁ = 0 := congrArg Subtype.val (Module.mem_annihilator.mp (hk₁ ha) ⟨x₁, hx₁⟩)
        have h2 : b • x₂ = 0 := congrArg Subtype.val (Module.mem_annihilator.mp (hk₂ hb) ⟨x₂, hx₂⟩)
        change (a * b) • (x₁ + x₂) = 0
        rw [smul_add, mul_comm a b, mul_smul, h1, smul_zero, mul_comm b a, mul_smul, h2, smul_zero,
          add_zero]⟩
    exact (eq_of_le_of_not_lt le_sup_left (hN₀max (N₀ ⊔ N) hsup)) ▸ le_sup_right) (le_sSup hN₀S)
  exact heq ▸ hN₀S

/-- A submodule $N \le M$ is contained in $M_{\mathrm{fin}}$ iff $N$ is pseudo-null. -/
theorem rubinTower_le_maxPseudoNull_iff {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (N : Submodule 𝒪⟦X⟧ M) :
    N ≤ rubinTowerMaxPseudoNull 𝒪 M ↔ mainConjBaseIsPseudoNull 𝒪 N := by
  refine ⟨fun hle => ?_, fun hpn => le_sSup hpn⟩
  obtain ⟨k, hk⟩ := (mainConjBase_height_ge_two_iff _).mp
    (rubinTower_isPseudoNull_maxPseudoNull (𝒪 := 𝒪) (M := M))
  exact (mainConjBase_height_ge_two_iff _).mpr ⟨k, fun r hr => Module.mem_annihilator.mpr
    fun ⟨x, hx⟩ => by
      have hx0 : r • (⟨x, hle hx⟩ : rubinTowerMaxPseudoNull 𝒪 M) = 0 :=
        Module.mem_annihilator.mp (hk hr) ⟨x, hle hx⟩
      exact Subtype.ext (by change r • x = 0; exact congrArg Subtype.val hx0)⟩

/-- Quotienting by $M_{\mathrm{fin}}$ kills all nontrivial pseudo-null submodules. -/
theorem rubinTower_maxPseudoNull_quot_eq_bot {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] :
    rubinTowerMaxPseudoNull 𝒪 (M ⧸ rubinTowerMaxPseudoNull 𝒪 M) = ⊥ := by
  rw [eq_bot_iff]; intro z hz
  let K := rubinTowerMaxPseudoNull 𝒪 (M ⧸ rubinTowerMaxPseudoNull 𝒪 M)
  let L : Submodule 𝒪⟦X⟧ M := K.comap (rubinTowerMaxPseudoNull 𝒪 M).mkQ
  obtain ⟨k₁, hk₁⟩ := (mainConjBase_height_ge_two_iff _).mp
    (rubinTower_isPseudoNull_maxPseudoNull (𝒪 := 𝒪) (M := M ⧸ rubinTowerMaxPseudoNull 𝒪 M))
  obtain ⟨k₂, hk₂⟩ := (mainConjBase_height_ge_two_iff _).mp
    (rubinTower_isPseudoNull_maxPseudoNull (𝒪 := 𝒪) (M := M))
  have hLpn : mainConjBaseIsPseudoNull 𝒪 L := (mainConjBase_height_ge_two_iff _).mpr
    ⟨k₂ + k₁, fun r hr => by
      rw [pow_add] at hr
      refine Submodule.mul_induction_on hr (fun a ha b hb => Module.mem_annihilator.mpr
        fun ⟨x, hx⟩ => Subtype.ext ?_) (fun _ _ hu hv => Ideal.add_mem _ hu hv)
      have hbx : b • x ∈ rubinTowerMaxPseudoNull 𝒪 M := by
        have h0 : b • (⟨Submodule.Quotient.mk x, hx⟩ : K) = 0 :=
          Module.mem_annihilator.mp (hk₁ hb) _
        exact (Submodule.Quotient.mk_eq_zero _).mp (by simpa using congrArg Subtype.val h0)
      change (a * b) • x = 0; rw [mul_smul]
      exact congrArg Subtype.val (Module.mem_annihilator.mp (hk₂ ha) ⟨b • x, hbx⟩)⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [Submodule.mem_bot]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (((rubinTower_le_maxPseudoNull_iff L).mpr hLpn) hz)

/-- Quotienting by $M_{\mathrm{fin}}$ preserves the characteristic ideal. -/
theorem rubinTower_charIdeal_quot_maxPseudoNull {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (hT : Module.IsTorsion 𝒪⟦X⟧ M) :
    mainConjBaseCharIdeal 𝒪 (M ⧸ rubinTowerMaxPseudoNull 𝒪 M) = mainConjBaseCharIdeal 𝒪 M := by
  have _ : Module.Finite 𝒪⟦X⟧ (rubinTowerMaxPseudoNull 𝒪 M) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have hTfin : Module.IsTorsion 𝒪⟦X⟧ (rubinTowerMaxPseudoNull 𝒪 M) := fun {x} => by
    obtain ⟨r, hr⟩ := @hT x.1; exact ⟨r, Subtype.ext hr⟩
  rw [mainConjBase_charIdeal_sub_quot hT (rubinTowerMaxPseudoNull 𝒪 M),
    (mainConjBase_charIdeal_eq_top_iff_pseudoNull hTfin).mpr rubinTower_isPseudoNull_maxPseudoNull,
    Ideal.top_mul]

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
private lemma rubinTower_length_eq_range_add_range {A B C : Type*} [AddCommGroup A] [Module 𝒪 A]
    [AddCommGroup B] [Module 𝒪 B] [AddCommGroup C] [Module 𝒪 C]
    (u : A →ₗ[𝒪] B) (v : B →ₗ[𝒪] C) (huv : Function.Exact u v) :
    Module.length 𝒪 B = Module.length 𝒪 (LinearMap.range u) +
      Module.length 𝒪 (LinearMap.range v) := by
  let eQ :=
    (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp huv).symm).trans v.quotKerEquivRange
  rw [Module.length_eq_add_of_exact (LinearMap.range u).subtype (LinearMap.range u).mkQ
    Subtype.val_injective (Submodule.mkQ_surjective _) (LinearMap.exact_iff.mpr (by ext x; simp)),
    eQ.length_eq]

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- **Six-Term Snake-Lemma Length Identity** for $0 \to M' \to M \to M'' \to 0$ and
$g \in \Lambda$. -/
theorem rubinTower_snake_length_add {M' M M'' : Type*} [AddCommGroup M'] [Module 𝒪⟦X⟧ M']
    [Module 𝒪 M'] [IsScalarTower 𝒪 𝒪⟦X⟧ M'] [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module 𝒪 M]
    [IsScalarTower 𝒪 𝒪⟦X⟧ M] [AddCommGroup M''] [Module 𝒪⟦X⟧ M''] [Module 𝒪 M'']
    [IsScalarTower 𝒪 𝒪⟦X⟧ M''] (g : 𝒪⟦X⟧)
    (i : M' →ₗ[𝒪⟦X⟧] M) (q : M →ₗ[𝒪⟦X⟧] M'')
    (hi : Function.Injective i) (hq : Function.Surjective q) (hex : Function.Exact i q) :
    Module.length 𝒪 (rubinTowerTorsion 𝒪 g M) + Module.length 𝒪 (rubinTowerCoinv 𝒪 g M') +
      Module.length 𝒪 (rubinTowerCoinv 𝒪 g M'') =
    Module.length 𝒪 (rubinTowerTorsion 𝒪 g M') + Module.length 𝒪 (rubinTowerTorsion 𝒪 g M'') +
      Module.length 𝒪 (rubinTowerCoinv 𝒪 g M) := by
  let m1 := LinearMap.lsmul 𝒪⟦X⟧ M' g; let m2 := LinearMap.lsmul 𝒪⟦X⟧ M g
  let m3 := LinearMap.lsmul 𝒪⟦X⟧ M'' g
  let K1 := rubinTowerTorsion 𝒪 g M'; let K2 := rubinTowerTorsion 𝒪 g M
  let K3 := rubinTowerTorsion 𝒪 g M''
  let C1 := rubinTowerCoinv 𝒪 g M'; let C2 := rubinTowerCoinv 𝒪 g M
  let C3 := rubinTowerCoinv 𝒪 g M''
  have hc1 : i.comp m1 = m2.comp i := by ext x; simp [m1, m2]
  have hc2 : q.comp m2 = m3.comp q := by ext x; simp [m2, m3]
  let fK1 : K1 →ₗ[𝒪⟦X⟧] K2 := LinearMap.codRestrict K2 (i.comp K1.subtype) fun x => by
    change g • i x.1 = 0; rw [← map_smul, show g • x.1 = 0 from x.2, map_zero]
  let fK2 : K2 →ₗ[𝒪⟦X⟧] K3 := LinearMap.codRestrict K3 (q.comp K2.subtype) fun x => by
    change g • q x.1 = 0; rw [← map_smul, show g • x.1 = 0 from x.2, map_zero]
  let fC1 : C1 →ₗ[𝒪⟦X⟧] C2 := Submodule.mapQ _ _ i (fun x ⟨y, hy⟩ => ⟨i y, by simp [← hy]⟩)
  let fC2 : C2 →ₗ[𝒪⟦X⟧] C3 := Submodule.mapQ _ _ q (fun x ⟨y, hy⟩ => ⟨q y, by simp [← hy]⟩)
  have hK2 : Function.Exact K2.subtype m2 :=
    LinearMap.exact_iff.mpr (by ext x; simp [K2, m2, rubinTowerTorsion])
  have hK3 : Function.Exact K3.subtype m3 :=
    LinearMap.exact_iff.mpr (by ext x; simp [K3, m3, rubinTowerTorsion])
  have hC1 : Function.Exact m1 (LinearMap.range m1).mkQ := LinearMap.exact_iff.mpr (by ext x; simp)
  have hC2 : Function.Exact m2 (LinearMap.range m2).mkQ := LinearMap.exact_iff.mpr (by ext x; simp)
  let δ : K3 →ₗ[𝒪⟦X⟧] C1 := SnakeLemma.δ' m1 m2 m3 i q hex i q hex hc1 hc2 K3.subtype hK3
    (LinearMap.range m1).mkQ hC1 hq hi
  have hexK : Function.Exact fK1 fK2 := LinearMap.exact_iff.mpr (by
    ext ⟨x, hx⟩; simp only [LinearMap.mem_ker, LinearMap.mem_range]
    refine ⟨fun h => ?_, fun ⟨⟨a, _⟩, hab⟩ => by
      have hval : i a = x := congrArg Subtype.val hab
      exact Subtype.ext (by change q x = 0; rw [← hval]; exact hex.apply_apply_eq_zero a)⟩
    obtain ⟨a, rfl⟩ := (hex x).mp (congrArg Subtype.val h)
    exact ⟨⟨a, hi (by change i (g • a) = i 0; rw [map_smul, map_zero]; exact hx)⟩, Subtype.ext rfl⟩)
  have hexR : Function.Exact fK2 δ := SnakeLemma.exact_δ'_right m1 m2 m3 i q hex i q hex hc1 hc2
    K2.subtype hK2 K3.subtype hK3 (LinearMap.range m1).mkQ hC1 hq hi fK2 (by ext x; rfl)
    Subtype.val_injective
  have hexL : Function.Exact δ fC1 := SnakeLemma.exact_δ'_left m1 m2 m3 i q hex i q hex hc1 hc2
    K3.subtype hK3 (LinearMap.range m1).mkQ hC1 (LinearMap.range m2).mkQ hC2 hq hi fC1
    (by ext x; rfl) (Submodule.mkQ_surjective _)
  have hexC : Function.Exact fC1 fC2 := LinearMap.exact_iff.mpr (by
    ext z; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    refine ⟨fun h => ?_, fun ⟨w, hw⟩ => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [← hw]; change Submodule.Quotient.mk (q (i x)) = 0
      rw [hex.apply_apply_eq_zero]; rfl⟩
    obtain ⟨z', hz'⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨y', hy'⟩ := hq z'
    obtain ⟨x, hx⟩ := (hex _).mp (by
      rw [map_sub, map_smul, hy']; exact sub_eq_zero.mpr hz'.symm : q (y - g • y') = 0)
    refine ⟨Submodule.Quotient.mk x, ?_⟩
    change Submodule.Quotient.mk (i x) = Submodule.Quotient.mk y
    rw [Submodule.Quotient.eq, hx]; exact ⟨-y', by simp⟩)
  have h1 :=
    rubinTower_length_eq_range_add_range (fK1.restrictScalars 𝒪) (fK2.restrictScalars 𝒪) hexK
  have h2 := rubinTower_length_eq_range_add_range (fK2.restrictScalars 𝒪) (δ.restrictScalars 𝒪) hexR
  have h3 := rubinTower_length_eq_range_add_range (δ.restrictScalars 𝒪) (fC1.restrictScalars 𝒪) hexL
  have h4 :=
    rubinTower_length_eq_range_add_range (fC1.restrictScalars 𝒪) (fC2.restrictScalars 𝒪) hexC
  have heK1 : Module.length 𝒪 (LinearMap.range (fK1.restrictScalars 𝒪)) = Module.length 𝒪 K1 :=
    (LinearEquiv.ofInjective (fK1.restrictScalars 𝒪)
      (fun _ _ hab => Subtype.ext (hi (congrArg Subtype.val hab)))).symm.length_eq
  have heC3 : Module.length 𝒪 (LinearMap.range (fC2.restrictScalars 𝒪)) = Module.length 𝒪 C3 := by
    have htop : LinearMap.range (fC2.restrictScalars 𝒪) = ⊤ :=
      LinearMap.range_eq_top.mpr fun z => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range m3) z
        obtain ⟨x, rfl⟩ := hq y; exact ⟨Submodule.Quotient.mk x, rfl⟩
    rw [htop]; exact Submodule.topEquiv.length_eq
  rw [heK1] at h1; rw [heC3] at h4
  calc Module.length 𝒪 K2 + Module.length 𝒪 C1 + Module.length 𝒪 C3
      = (Module.length 𝒪 K1 + Module.length 𝒪 (LinearMap.range (fK2.restrictScalars 𝒪))) +
        (Module.length 𝒪 (LinearMap.range (δ.restrictScalars 𝒪)) +
          Module.length 𝒪 (LinearMap.range (fC1.restrictScalars 𝒪))) + Module.length 𝒪 C3 := by
          rw [h1, h3]
    _ = Module.length 𝒪 K1 +
        (Module.length 𝒪 (LinearMap.range (fK2.restrictScalars 𝒪)) +
          Module.length 𝒪 (LinearMap.range (δ.restrictScalars 𝒪))) +
        (Module.length 𝒪 (LinearMap.range (fC1.restrictScalars 𝒪)) + Module.length 𝒪 C3) := by
          ac_rfl
    _ = Module.length 𝒪 K1 + Module.length 𝒪 K3 + Module.length 𝒪 C2 := by rw [← h2, ← h4]

/-- **Herbrand Quotient $1$ for Pseudo-Null Modules**:
$\mathrm{length}_{\mathcal{O}}(M[g]) = \mathrm{length}_{\mathcal{O}}(M / g M)$. -/
theorem rubinTower_herbrand_pseudoNull {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module 𝒪 M]
    [IsScalarTower 𝒪 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M] (hpn : mainConjBaseIsPseudoNull 𝒪 M)
    (g : 𝒪⟦X⟧) :
    Module.length 𝒪 (rubinTowerTorsion 𝒪 g M) = Module.length 𝒪 (rubinTowerCoinv 𝒪 g M) := by
  let m : M →ₗ[𝒪] M := (LinearMap.lsmul 𝒪⟦X⟧ M g).restrictScalars 𝒪
  have h1 : Module.length 𝒪 M =
      Module.length 𝒪 (rubinTowerTorsion 𝒪 g M) + Module.length 𝒪 (LinearMap.range m) := by
    rw [Module.length_eq_add_of_exact (LinearMap.ker m).subtype (LinearMap.ker m).mkQ
      Subtype.val_injective (Submodule.mkQ_surjective _) (LinearMap.exact_iff.mpr (by ext x; simp)),
      m.quotKerEquivRange.length_eq]; rfl
  have h2 : Module.length 𝒪 M =
      Module.length 𝒪 (LinearMap.range m) + Module.length 𝒪 (rubinTowerCoinv 𝒪 g M) := by
    let eQ : (M ⧸ LinearMap.range m) ≃ₗ[𝒪] rubinTowerCoinv 𝒪 g M :=
      rubinTower_quotEquivOfKer (S := 𝒪) (LinearMap.range m)
        ((LinearMap.range (LinearMap.lsmul 𝒪⟦X⟧ M g)).mkQ.restrictScalars 𝒪)
        (Submodule.mkQ_surjective _) (fun x => Submodule.Quotient.mk_eq_zero _)
    rw [Module.length_eq_add_of_exact (LinearMap.range m).subtype (LinearMap.range m).mkQ
      Subtype.val_injective (Submodule.mkQ_surjective _) (LinearMap.exact_iff.mpr (by ext x; simp)),
      eQ.length_eq]
  have hrf : Module.length 𝒪 (LinearMap.range m) ≠ ⊤ :=
    ne_top_of_le_ne_top (rubinTower_isPseudoNull_iff_length_ne_top.mp hpn)
      (Module.length_le_of_injective (LinearMap.range m).subtype Subtype.val_injective)
  have hsum : Module.length 𝒪 (rubinTowerTorsion 𝒪 g M) + Module.length 𝒪 (LinearMap.range m) =
      Module.length 𝒪 (rubinTowerCoinv 𝒪 g M) + Module.length 𝒪 (LinearMap.range m) := by
    rw [← h1, h2, add_comm]
  exact WithTop.add_right_cancel hrf hsum

private lemma rubinTower_equiv_tors_coinv_char {M N : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    [AddCommGroup N] [Module 𝒪⟦X⟧ N] [Module 𝒪 N] [IsScalarTower 𝒪 𝒪⟦X⟧ N]
    [Module.Finite 𝒪⟦X⟧ N] (e : M ≃ₗ[𝒪⟦X⟧] N) (g : 𝒪⟦X⟧) :
    Module.length 𝒪 (rubinTowerTorsion 𝒪 g M) = Module.length 𝒪 (rubinTowerTorsion 𝒪 g N) ∧
    Module.length 𝒪 (rubinTowerCoinv 𝒪 g M) = Module.length 𝒪 (rubinTowerCoinv 𝒪 g N) ∧
    mainConjBaseCharIdeal 𝒪 M = mainConjBaseCharIdeal 𝒪 N := by
  let eT : rubinTowerTorsion 𝒪 g M ≃ₗ[𝒪] rubinTowerTorsion 𝒪 g N :=
    { toFun := fun x => ⟨e x.1, by
        change g • e x.1 = 0; rw [← map_smul, show g • x.1 = 0 from x.2, map_zero]⟩
      invFun := fun x => ⟨e.symm x.1, by
        change g • e.symm x.1 = 0; rw [← map_smul, show g • x.1 = 0 from x.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add e _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul (e.restrictScalars 𝒪) c _)
      left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (e.apply_symm_apply _) }
  let eC : rubinTowerCoinv 𝒪 g M ≃ₗ[𝒪] rubinTowerCoinv 𝒪 g N :=
    rubinTower_quotEquivOfKer (S := 𝒪⟦X⟧) (LinearMap.range (LinearMap.lsmul 𝒪⟦X⟧ M g))
      (((LinearMap.range (LinearMap.lsmul 𝒪⟦X⟧ N g)).mkQ.comp e.toLinearMap).restrictScalars 𝒪)
      ((Submodule.mkQ_surjective _).comp e.surjective) fun x => by
        simp only [LinearMap.restrictScalars_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
        exact ⟨fun ⟨b, hb⟩ => ⟨e.symm b, e.injective (by
            change e (g • e.symm b) = e x; rw [map_smul, e.apply_symm_apply]; exact hb)⟩,
          fun ⟨a, ha⟩ => ⟨e a, by change g • e a = e x; rw [← map_smul]; exact congrArg e ha⟩⟩
  have _ : Subsingleton (LinearMap.ker e.toLinearMap) :=
    ⟨fun a b => Subtype.ext (e.injective (by
      have ha : e a.1 = 0 := a.2; have hb : e b.1 = 0 := b.2; rw [ha, hb]))⟩
  have hpi : mainConjBaseIsPseudoIso 𝒪 e.toLinearMap :=
    ⟨mainConjBase_isPseudoNull_of_subsingleton _, by
      have _ : Subsingleton (N ⧸ LinearMap.range e.toLinearMap) :=
        Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr e.surjective)
      exact mainConjBase_isPseudoNull_of_subsingleton _⟩
  exact ⟨eT.length_eq, eC.length_eq, mainConjBase_charIdeal_of_pseudoIso e.toLinearMap hpi⟩

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- Associate generators induce equal two-generator ideals $(a, g) = (b, g)$. -/
theorem rubinTower_span_pair_of_associated {a b g : 𝒪⟦X⟧} (hab : Associated a b) :
    Ideal.span ({a, g} : Set 𝒪⟦X⟧) = Ideal.span ({b, g} : Set 𝒪⟦X⟧) := by
  apply le_antisymm <;> rw [Ideal.span_le]
  · rintro _ (rfl | rfl)
    · obtain ⟨u, hu⟩ := hab.symm
      exact hu ▸ Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl))
    · exact Ideal.subset_span (Or.inr rfl)
  · rintro _ (rfl | rfl)
    · obtain ⟨u, hu⟩ := hab; exact hu ▸ Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl))
    · exact Ideal.subset_span (Or.inr rfl)

/-- Height-$1$ coprimality of $(f, g)$ equals finite $\mathcal{O}$-length of $\Lambda / (f, g)$. -/
theorem rubinTower_coprime_heightOne_iff {f g : 𝒪⟦X⟧} :
    (∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 → f ∈ p → g ∉ p) ↔
      Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span ({f, g} : Set 𝒪⟦X⟧)) ≠ ⊤ := by
  rw [← rubinTower_isPseudoNull_iff_length_ne_top (𝒪 := 𝒪),
    mainConjBase_isPseudoNull_iff_localized_subsingleton]
  have hann : Module.annihilator 𝒪⟦X⟧ (𝒪⟦X⟧ ⧸ Ideal.span ({f, g} : Set 𝒪⟦X⟧)) =
      Ideal.span ({f, g} : Set 𝒪⟦X⟧) := by
    ext r; rw [Module.mem_annihilator]
    refine ⟨fun h => Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [Algebra.smul_def] using h 1),
      fun hr x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right a _ hr)⟩
  refine ⟨fun hcop p _ hp1 => ?_, fun hsub p _ hp1 hfp hgp => ?_⟩
  · have hnot : ¬(Ideal.span ({f, g} : Set 𝒪⟦X⟧) ≤ p) := fun hle =>
      hcop p hp1 (hle (Ideal.subset_span (Or.inl rfl))) (hle (Ideal.subset_span (Or.inr rfl)))
    obtain ⟨r, hr, hrp⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    refine ⟨fun x y => ?_⟩
    induction x using LocalizedModule.induction_on with | h m₁ s₁ =>
    induction y using LocalizedModule.induction_on with | h m₂ s₂ =>
    rw [LocalizedModule.mk_eq]; refine ⟨⟨r, hrp⟩, ?_⟩
    change r • (s₂.1 • m₁) = r • (s₁.1 • m₂)
    rw [Module.mem_annihilator.mp (hann.symm ▸ hr), Module.mem_annihilator.mp (hann.symm ▸ hr)]
  · have _ := hsub p hp1
    obtain ⟨c, hc⟩ := LocalizedModule.mk_eq.mp (Subsingleton.elim
      (LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span ({f, g} : Set 𝒪⟦X⟧)) 1) (1 : p.primeCompl))
      (LocalizedModule.mk 0 1))
    have hcm : c.1 ∈ Ideal.span ({f, g} : Set 𝒪⟦X⟧) :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [Submonoid.smul_def, Algebra.smul_def] using hc)
    exact c.2 ((Ideal.span_le.mpr (by rintro _ (rfl | rfl); exacts [hfp, hgp])) hcm)

/-- Multiplicative length additivity $\ell_{\mathcal{O}}(\Lambda / (f_{1} f_{2}, g)) =
\ell_{\mathcal{O}}(\Lambda / (f_{1}, g)) + \ell_{\mathcal{O}}(\Lambda / (f_{2}, g))$ for $g$
coprime to $f_{1} f_{2}$. -/
theorem rubinTower_length_quot_mul_coprime {f₁ f₂ g : 𝒪⟦X⟧} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hcop : ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 → f₁ * f₂ ∈ p → g ∉ p) :
    Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span ({f₁ * f₂, g} : Set 𝒪⟦X⟧)) =
      Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span ({f₁, g} : Set 𝒪⟦X⟧)) +
      Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span ({f₂, g} : Set 𝒪⟦X⟧)) := by
  have hle : Ideal.span ({f₁ * f₂} : Set 𝒪⟦X⟧) ≤ Ideal.span ({f₂} : Set 𝒪⟦X⟧) :=
    Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left f₂ f₁)
  let f : 𝒪⟦X⟧ →ₗ[𝒪⟦X⟧] (𝒪⟦X⟧ ⧸ Ideal.span ({f₁ * f₂} : Set 𝒪⟦X⟧)) :=
    (Ideal.Quotient.mkₐ 𝒪⟦X⟧ _).toLinearMap.comp (LinearMap.mulLeft 𝒪⟦X⟧ f₂)
  have hf_ker : LinearMap.ker f = Ideal.span ({f₁} : Set 𝒪⟦X⟧) := by
    ext r; rw [LinearMap.mem_ker, Ideal.mem_span_singleton]
    change Ideal.Quotient.mk (Ideal.span ({f₁ * f₂} : Set 𝒪⟦X⟧)) (f₂ * r) = 0 ↔ f₁ ∣ r
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, mul_comm f₁ f₂,
      mul_dvd_mul_iff_left hf₂]
  let imap := Submodule.liftQ (Ideal.span ({f₁} : Set 𝒪⟦X⟧)) f hf_ker.symm.le
  have hi : Function.Injective imap := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hf_ker]; exact Submodule.mkQ_map_self _
  have hex : Function.Exact imap (Submodule.factor hle) := LinearMap.exact_iff.mpr (by
    ext x; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    change Ideal.Quotient.mk (Ideal.span ({f₂} : Set 𝒪⟦X⟧)) r = 0 ↔
      ∃ y, imap y = Ideal.Quotient.mk _ r
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ => ⟨Ideal.Quotient.mk _ c, by rw [hc]; rfl⟩, fun ⟨y, hy⟩ => ?_⟩
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    simpa using dvd_sub (dvd_mul_right f₂ c)
      (dvd_trans (dvd_mul_left f₂ f₁) (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hy))))
  have hsub_tors : ∀ {h : 𝒪⟦X⟧}, h ≠ 0 →
      (∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 → h ∈ p → g ∉ p) →
      Subsingleton (rubinTowerTorsion 𝒪 g (𝒪⟦X⟧ ⧸ Ideal.span ({h} : Set 𝒪⟦X⟧))) := by
    intro h hh hch
    have hzero : ∀ z : 𝒪⟦X⟧ ⧸ Ideal.span ({h} : Set 𝒪⟦X⟧), g • z = 0 → z = 0 := fun z hz => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hdiv : h ∣ g * r := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
      have _ : UniqueFactorizationMonoid 𝒪⟦X⟧ := mainConjBase_uniqueFactorizationMonoid
      obtain ⟨s, hs_p, hass⟩ :=
        UniqueFactorizationMonoid.iff_exists_prime_factors.mp inferInstance h hh
      have hsdvd : s.prod ∣ r := by
        have hsd : s.prod ∣ g * r := hass.dvd.trans hdiv
        have hcop_s : ∀ q ∈ s, ¬(q ∣ g) := fun q hq hqg => by
          have hqp : Prime q := hs_p q hq
          have _ : (Ideal.span ({q} : Set 𝒪⟦X⟧) : Ideal 𝒪⟦X⟧).IsPrime :=
            (Ideal.span_singleton_prime hqp.ne_zero).mpr hqp
          exact hch (Ideal.span {q}) (mainConjBase_height_span_prime hqp)
            (Ideal.mem_span_singleton.mpr ((Multiset.dvd_prod hq).trans hass.dvd))
            (Ideal.mem_span_singleton.mpr hqg)
        clear hdiv hass hh hch hz h
        induction s using Multiset.induction_on generalizing r with
        | empty => simp
        | cons q t ih =>
          have hqp : Prime q := hs_p q (Multiset.mem_cons_self q t)
          rw [Multiset.prod_cons] at hsd ⊢
          obtain ⟨r', rfl⟩ := (hqp.dvd_or_dvd (dvd_trans (dvd_mul_right q t.prod) hsd)).resolve_left
            (hcop_s q (Multiset.mem_cons_self q t))
          have htd : t.prod ∣ g * r' :=
            (mul_dvd_mul_iff_left hqp.ne_zero).mp (by rw [mul_left_comm] at hsd; exact hsd)
          exact mul_dvd_mul_left q (ih r'
            (fun (x : 𝒪⟦X⟧) hx => hs_p x (Multiset.mem_cons_of_mem hx))
            htd (fun (x : 𝒪⟦X⟧) hx => hcop_s x (Multiset.mem_cons_of_mem hx)))
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr (hass.symm.dvd.trans hsdvd))
    exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext (by change a = b; rw [hzero a ha, hzero b hb])⟩
  have _ := hsub_tors hf₁ (fun p _ hp1 h1 => hcop p hp1 (Ideal.mul_mem_right f₂ p h1))
  have _ := hsub_tors hf₂ (fun p _ hp1 h2 => hcop p hp1 (Ideal.mul_mem_left p f₁ h2))
  have _ := hsub_tors (mul_ne_zero hf₁ hf₂) hcop
  have hsn := rubinTower_snake_length_add g imap (Submodule.factor hle) hi
    (Submodule.factor_surjective hle) hex
  simp only [Module.length_eq_zero, zero_add] at hsn
  rw [(rubinTower_coinv_quot_span_equiv f₁ g).length_eq,
    (rubinTower_coinv_quot_span_equiv f₂ g).length_eq,
    (rubinTower_coinv_quot_span_equiv (f₁ * f₂) g).length_eq] at hsn
  exact hsn.symm

/-- Whenever $g$ is coprime to $f_{M}$, $M[g]$ lies inside $M_{\mathrm{fin}}$. -/
theorem rubinTower_torsion_le_maxPseudoNull {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] {f g : 𝒪⟦X⟧} (hchar : mainConjBaseCharIdeal 𝒪 M = Ideal.span {f})
    (hT : Module.IsTorsion 𝒪⟦X⟧ M)
    (hcop : ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 → f ∈ p → g ∉ p) :
    rubinTowerTorsion 𝒪 g M ≤ rubinTowerMaxPseudoNull 𝒪 M := by
  have _ : Module.Finite 𝒪⟦X⟧ (rubinTowerTorsion 𝒪 g M) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  rw [rubinTower_le_maxPseudoNull_iff, mainConjBase_isPseudoNull_iff_localized_subsingleton]
  intro p _ hp1
  by_cases hfp : f ∈ p
  · refine ⟨fun x y => ?_⟩
    induction x using LocalizedModule.induction_on with | h m₁ s₁ =>
    induction y using LocalizedModule.induction_on with | h m₂ s₂ =>
    rw [LocalizedModule.mk_eq]; refine ⟨⟨g, hcop p hp1 hfp⟩, ?_⟩
    change g • (s₂.1 • m₁) = g • (s₁.1 • m₂)
    rw [smul_comm g s₂.1, smul_comm g s₁.1,
      show g • m₁ = 0 from Subtype.ext m₁.2, show g • m₂ = 0 from Subtype.ext m₂.2,
      smul_zero, smul_zero]
  · have _ : Subsingleton (LocalizedModule p.primeCompl M) := by
      by_contra hns
      exact hfp (((mainConjBase_charIdeal_le_prime_iff_nontrivial hT p hp1).mpr hns)
        (hchar.symm ▸ Ideal.subset_span rfl))
    exact Function.Injective.subsingleton
      (LocalizedModule.map_injective p.primeCompl (rubinTowerTorsion 𝒪 g M).subtype
        Subtype.val_injective)

/-- **Fundamental Quotient–Torsion Characteristic Formula**:
$\mathrm{length}_{\mathcal{O}}(M / g M) = \mathrm{length}_{\mathcal{O}}(M[g]) +
\mathrm{length}_{\mathcal{O}}(\Lambda / (f_{M}, g))$. -/
theorem rubinTower_quotient_length_char_formula {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    (hT : Module.IsTorsion 𝒪⟦X⟧ M) {f g : 𝒪⟦X⟧}
    (hchar : mainConjBaseCharIdeal 𝒪 M = Ideal.span {f})
    (hcop : ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 → f ∈ p → g ∉ p) :
    Module.length 𝒪 (rubinTowerCoinv 𝒪 g M) =
      Module.length 𝒪 (rubinTowerTorsion 𝒪 g M) +
      Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span ({f, g} : Set 𝒪⟦X⟧)) := by
  suffices hgen : ∀ (N : Submodule 𝒪⟦X⟧ M) (fN : 𝒪⟦X⟧),
      mainConjBaseCharIdeal 𝒪 (M ⧸ N) = Ideal.span {fN} →
      (∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 → fN ∈ p → g ∉ p) →
      Module.length 𝒪 (rubinTowerCoinv 𝒪 g (M ⧸ N)) =
        Module.length 𝒪 (rubinTowerTorsion 𝒪 g (M ⧸ N)) +
        Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span ({fN, g} : Set 𝒪⟦X⟧)) by
    obtain ⟨heT, heC, heCh⟩ :=
      rubinTower_equiv_tors_coinv_char (Submodule.quotEquivOfEqBot (⊥ : Submodule 𝒪⟦X⟧ M) rfl) g
    rw [← heC, ← heT]; exact hgen ⊥ f (heCh.trans hchar) hcop
  intro N; induction N using WellFoundedGT.induction with | ind N ih =>
  intro fN hchN hcopN
  have hTN : Module.IsTorsion 𝒪⟦X⟧ (M ⧸ N) := fun {y} => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N y
    obtain ⟨r, hr⟩ := @hT x; exact ⟨r, by rw [← Submodule.Quotient.mk_smul, hr]; rfl⟩
  by_cases htop : N = ⊤
  · subst htop
    have _ : Subsingleton (M ⧸ (⊤ : Submodule 𝒪⟦X⟧ M)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    have htop2 : Ideal.span ({fN, g} : Set 𝒪⟦X⟧) = ⊤ := eq_top_iff.mpr ((hchN.symm.trans
      ((mainConjBase_charIdeal_eq_top_iff_pseudoNull hTN).mpr
        (mainConjBase_isPseudoNull_of_subsingleton _))) ▸
      Ideal.span_mono (Set.singleton_subset_iff.mpr (Or.inl rfl)))
    have _ : Subsingleton (𝒪⟦X⟧ ⧸ Ideal.span ({fN, g} : Set 𝒪⟦X⟧)) :=
      Submodule.Quotient.subsingleton_iff.mpr htop2
    have _ : Subsingleton (rubinTowerCoinv 𝒪 g (M ⧸ (⊤ : Submodule 𝒪⟦X⟧ M))) :=
      Submodule.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)
    have _ : Subsingleton (rubinTowerTorsion 𝒪 g (M ⧸ (⊤ : Submodule 𝒪⟦X⟧ M))) := inferInstance
    simp [Module.length_eq_zero]
  · obtain ⟨x₁, hx₁⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr htop)
    let S : Set (Ideal 𝒪⟦X⟧) := {I | ∃ y : M ⧸ N, y ≠ 0 ∧ I = Submodule.annihilator (𝒪⟦X⟧ ∙ y)}
    obtain ⟨P, ⟨y₀, hy₀0, rfl⟩, hPmax⟩ := set_has_maximal_iff_noetherian.mpr inferInstance S
      ⟨_, Submodule.Quotient.mk x₁, fun h0 => hx₁.2 ((Submodule.Quotient.mk_eq_zero N).mp h0), rfl⟩
    let P := Submodule.annihilator (𝒪⟦X⟧ ∙ y₀)
    have hPprime : P.IsPrime := ⟨fun h1 => hy₀0 (by
      simpa using congrArg Subtype.val
        (Module.mem_annihilator.mp (h1 ▸ Submodule.mem_top : (1 : 𝒪⟦X⟧) ∈ P)
          ⟨y₀, Submodule.subset_span rfl⟩)), fun {a b} hab => by
      by_contra hnot; push Not at hnot
      have hby0 : b • y₀ ≠ 0 := fun h0 => hnot.2 (Module.mem_annihilator.mpr fun ⟨z, hz⟩ =>
        Subtype.ext (by
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
          change b • (r • y₀) = 0; rw [smul_comm, h0, smul_zero]))
      have hleP : P ≤ Submodule.annihilator (𝒪⟦X⟧ ∙ (b • y₀)) := fun r hr =>
        Module.mem_annihilator.mpr fun ⟨z, hz⟩ => Subtype.ext (by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
          change r • (c • (b • y₀)) = 0; rw [← mul_smul c b]
          exact congrArg Subtype.val (Module.mem_annihilator.mp hr
            ⟨(c * b) • y₀, Submodule.mem_span_singleton.mpr ⟨c * b, rfl⟩⟩))
      have heq : P = Submodule.annihilator (𝒪⟦X⟧ ∙ (b • y₀)) :=
        eq_of_le_of_not_lt hleP (hPmax _ ⟨b • y₀, hby0, rfl⟩)
      exact hnot.1 (heq ▸ Module.mem_annihilator.mpr fun ⟨z, hz⟩ => Subtype.ext (by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        change a • (c • (b • y₀)) = 0; rw [smul_comm a c, ← mul_smul a b, smul_comm c (a * b)]
        exact congrArg Subtype.val (Module.mem_annihilator.mp hab
          ⟨c • y₀, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩)))⟩
    have hPnbot : P ≠ ⊥ := fun hbot => by
      obtain ⟨⟨r, hr0⟩, hry⟩ := @hTN y₀
      exact nonZeroDivisors.ne_zero hr0 (Ideal.mem_bot.mp (hbot ▸ Module.mem_annihilator.mpr
        fun ⟨z, hz⟩ => Subtype.ext (by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
          have hry' : r • y₀ = 0 := hry; change r • (c • y₀) = 0; rw [smul_comm, hry', smul_zero])))
    let Cyc : Submodule 𝒪⟦X⟧ (M ⧸ N) := 𝒪⟦X⟧ ∙ y₀
    let N' : Submodule 𝒪⟦X⟧ M := Cyc.comap N.mkQ
    have hNlt : N < N' := lt_of_le_of_ne (fun x hx => by
      change Submodule.Quotient.mk x ∈ Cyc
      rw [(Submodule.Quotient.mk_eq_zero N).mpr hx]; exact Submodule.zero_mem _) fun heq => by
      obtain ⟨x₀, hx₀⟩ := Submodule.Quotient.mk_surjective N y₀
      exact hy₀0 (hx₀ ▸ (Submodule.Quotient.mk_eq_zero N).mpr (heq ▸ (by
        change Submodule.Quotient.mk x₀ ∈ Cyc; rw [hx₀]; exact Submodule.subset_span rfl)))
    let φ : 𝒪⟦X⟧ →ₗ[𝒪⟦X⟧] Cyc := LinearMap.codRestrict Cyc
      (LinearMap.toSpanSingleton 𝒪⟦X⟧ (M ⧸ N) y₀)
      (fun r => Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
    have hφ_ker : LinearMap.ker φ = P := by
      ext r; rw [LinearMap.mem_ker]
      exact ⟨fun hr => Module.mem_annihilator.mpr fun ⟨z, hz⟩ => Subtype.ext (by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
          have hr' : r • y₀ = 0 := congrArg Subtype.val hr
          change r • (c • y₀) = 0; rw [smul_comm, hr', smul_zero]),
        fun hr => Subtype.ext (congrArg Subtype.val
          (Module.mem_annihilator.mp hr ⟨y₀, Submodule.subset_span rfl⟩))⟩
    let eCyc : (𝒪⟦X⟧ ⧸ P) ≃ₗ[𝒪⟦X⟧] Cyc := (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective φ fun ⟨z, hz⟩ => by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz; exact ⟨r, Subtype.ext rfl⟩)
    let qN' : (M ⧸ N) →ₗ[𝒪⟦X⟧] (M ⧸ N') := Submodule.factor hNlt.le
    have hexN : Function.Exact Cyc.subtype qN' := LinearMap.exact_iff.mpr (by
      ext z; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N z
      simp only [LinearMap.mem_ker, LinearMap.mem_range, Submodule.coe_subtype]
      exact ⟨fun h => ⟨⟨Submodule.Quotient.mk x, (Submodule.Quotient.mk_eq_zero N').mp h⟩, rfl⟩,
        fun ⟨⟨_, hw⟩, hwx⟩ => (Submodule.Quotient.mk_eq_zero N').mpr (by
          change Submodule.Quotient.mk x ∈ Cyc; rwa [← hwx])⟩)
    have _ : Module.Finite 𝒪⟦X⟧ Cyc := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    have hTCyc : Module.IsTorsion 𝒪⟦X⟧ Cyc := fun {x} => by
      obtain ⟨r, hr⟩ := @hTN x.1; exact ⟨r, Subtype.ext hr⟩
    have hTN' : Module.IsTorsion 𝒪⟦X⟧ (M ⧸ N') := fun {y} => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N' y
      obtain ⟨r, hr⟩ := @hT x; exact ⟨r, by rw [← Submodule.Quotient.mk_smul, hr]; rfl⟩
    obtain ⟨f', hf'0, hchN'⟩ := mainConjBase_charIdeal_isPrincipal hTN'
    obtain ⟨fC, hfC0, hchC⟩ := mainConjBase_charIdeal_isPrincipal hTCyc
    obtain ⟨heCT, heCC, heCCh⟩ := rubinTower_equiv_tors_coinv_char eCyc g
    have hass : Associated fN (fC * f') := Ideal.span_singleton_eq_span_singleton.mp (by
      rw [← hchN, mainConjBase_charIdeal_mul_of_exact hTCyc hTN' Cyc.subtype qN'
        Subtype.val_injective (Submodule.factor_surjective hNlt.le) hexN, hchC, hchN',
        Ideal.span_singleton_mul_span_singleton])
    have hcopMul : ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 → fC * f' ∈ p → g ∉ p :=
      fun p _ hp1 hmem => hcopN p hp1 (by
        obtain ⟨u, hu⟩ := hass.symm; rw [← hu]; exact p.mul_mem_right _ hmem)
    have hcopC : ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 → fC ∈ p → g ∉ p :=
      fun p _ hp1 h => hcopMul p hp1 (Ideal.mul_mem_right f' p h)
    have hcop' : ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 → f' ∈ p → g ∉ p :=
      fun p _ hp1 h => hcopMul p hp1 (Ideal.mul_mem_left p fC h)
    have hCycForm : Module.length 𝒪 (rubinTowerCoinv 𝒪 g Cyc) =
        Module.length 𝒪 (rubinTowerTorsion 𝒪 g Cyc) +
        Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span ({fC, g} : Set 𝒪⟦X⟧)) := by
      rcases mainConjBase_spec_trichotomy P with hPbot | ⟨π, hπ, hPeq⟩ | hPmax
      · exact (hPnbot hPbot).elim
      · have hassπ : Associated fC π := Ideal.span_singleton_eq_span_singleton.mp (by
          rw [← hchC, ← heCCh, hPeq, mainConjBase_charIdeal_quot_span_singleton hπ.ne_zero])
        have hπnotg : ¬(π ∣ g) := fun hdiv => hcopC P (hPeq ▸ mainConjBase_height_span_prime hπ)
          (hPeq ▸ Ideal.mem_span_singleton.mpr hassπ.symm.dvd)
          (hPeq ▸ Ideal.mem_span_singleton.mpr hdiv)
        have _ : Subsingleton (rubinTowerTorsion 𝒪 g (𝒪⟦X⟧ ⧸ P)) := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by
          have hz : ∀ z : 𝒪⟦X⟧ ⧸ P, g • z = 0 → z = 0 := fun z hz => by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (hPeq ▸ Ideal.mem_span_singleton.mpr
              ((hπ.dvd_or_dvd (Ideal.mem_span_singleton.mp
                (hPeq ▸ Ideal.Quotient.eq_zero_iff_mem.mp hz))).resolve_left hπnotg))
          exact Subtype.ext (by change a = b; rw [hz a ha, hz b hb])⟩
        rw [← heCC, ← heCT, Module.length_eq_zero (M := rubinTowerTorsion 𝒪 g (𝒪⟦X⟧ ⧸ P)),
          zero_add, rubinTower_span_pair_of_associated hassπ]
        rw [hPeq]; exact (rubinTower_coinv_quot_span_equiv π g).length_eq
      · have hPpn : mainConjBaseIsPseudoNull 𝒪 (𝒪⟦X⟧ ⧸ P) := (mainConjBase_height_ge_two_iff _).mpr
          ⟨1, by
            rw [pow_one, ← hPmax]; intro r hr; refine Module.mem_annihilator.mpr fun z => ?_
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right a P hr)⟩
        have hCycpn : mainConjBaseIsPseudoNull 𝒪 Cyc :=
          (mainConjBase_charIdeal_eq_top_iff_pseudoNull hTCyc).mp (by
            rw [← heCCh]; exact (mainConjBase_charIdeal_eq_top_iff_pseudoNull (fun {z} => by
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
              obtain ⟨r, hrP, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPnbot
              exact ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr0⟩,
                Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right a P hrP)⟩)).mpr hPpn)
        have htop2 : Ideal.span ({fC, g} : Set 𝒪⟦X⟧) = ⊤ := eq_top_iff.mpr ((hchC.symm.trans
          ((mainConjBase_charIdeal_eq_top_iff_pseudoNull hTCyc).mpr hCycpn)) ▸
          Ideal.span_mono (Set.singleton_subset_iff.mpr (Or.inl rfl)))
        have _ : Subsingleton (𝒪⟦X⟧ ⧸ Ideal.span ({fC, g} : Set 𝒪⟦X⟧)) :=
          Submodule.Quotient.subsingleton_iff.mpr htop2
        rw [Module.length_eq_zero (M := 𝒪⟦X⟧ ⧸ Ideal.span ({fC, g} : Set 𝒪⟦X⟧)), add_zero]
        exact (rubinTower_herbrand_pseudoNull hCycpn g).symm
    have hsn := rubinTower_snake_length_add g Cyc.subtype qN' Subtype.val_injective
      (Submodule.factor_surjective hNlt.le) hexN
    have hKfin1 : Module.length 𝒪 (rubinTowerTorsion 𝒪 g Cyc) ≠ ⊤ := by
      have _ : Module.Finite 𝒪⟦X⟧ (rubinTowerTorsion 𝒪 g Cyc) :=
        Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
      exact rubinTower_isPseudoNull_iff_length_ne_top.mp
        ((rubinTower_le_maxPseudoNull_iff _).mp
          (rubinTower_torsion_le_maxPseudoNull hchC hTCyc hcopC))
    have hKfin2 : Module.length 𝒪 (rubinTowerTorsion 𝒪 g (M ⧸ N')) ≠ ⊤ := by
      have _ : Module.Finite 𝒪⟦X⟧ (rubinTowerTorsion 𝒪 g (M ⧸ N')) :=
        Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
      exact rubinTower_isPseudoNull_iff_length_ne_top.mp
        ((rubinTower_le_maxPseudoNull_iff _).mp
          (rubinTower_torsion_le_maxPseudoNull hchN' hTN' hcop'))
    rw [hCycForm, ih N' hNlt f' hchN' hcop'] at hsn
    have hcancel : Module.length 𝒪 (rubinTowerCoinv 𝒪 g (M ⧸ N)) +
        (Module.length 𝒪 (rubinTowerTorsion 𝒪 g Cyc) +
          Module.length 𝒪 (rubinTowerTorsion 𝒪 g (M ⧸ N'))) =
        (Module.length 𝒪 (rubinTowerTorsion 𝒪 g (M ⧸ N)) +
          Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span ({fN, g} : Set 𝒪⟦X⟧))) +
        (Module.length 𝒪 (rubinTowerTorsion 𝒪 g Cyc) +
          Module.length 𝒪 (rubinTowerTorsion 𝒪 g (M ⧸ N'))) := by
      rw [rubinTower_span_pair_of_associated hass,
        rubinTower_length_quot_mul_coprime hfC0 hf'0 hcopMul]
      calc Module.length 𝒪 (rubinTowerCoinv 𝒪 g (M ⧸ N)) +
            (Module.length 𝒪 (rubinTowerTorsion 𝒪 g Cyc) +
              Module.length 𝒪 (rubinTowerTorsion 𝒪 g (M ⧸ N')))
          = Module.length 𝒪 (rubinTowerTorsion 𝒪 g Cyc) +
            Module.length 𝒪 (rubinTowerTorsion 𝒪 g (M ⧸ N')) +
            Module.length 𝒪 (rubinTowerCoinv 𝒪 g (M ⧸ N)) := by ac_rfl
        _ = Module.length 𝒪 (rubinTowerTorsion 𝒪 g (M ⧸ N)) +
            (Module.length 𝒪 (rubinTowerTorsion 𝒪 g Cyc) +
              Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span ({fC, g} : Set 𝒪⟦X⟧))) +
            (Module.length 𝒪 (rubinTowerTorsion 𝒪 g (M ⧸ N')) +
              Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span ({f', g} : Set 𝒪⟦X⟧))) := hsn.symm
        _ = _ := by ac_rfl
    exact WithTop.add_right_cancel (WithTop.add_ne_top.mpr ⟨hKfin1, hKfin2⟩) hcancel

/-- Exact quotient length equality when $M$ has no nontrivial pseudo-null submodule. -/
theorem rubinTower_quotient_length_eq_of_no_pseudoNull {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    (hT : Module.IsTorsion 𝒪⟦X⟧ M) (hno : rubinTowerMaxPseudoNull 𝒪 M = ⊥)
    {f g : 𝒪⟦X⟧} (hchar : mainConjBaseCharIdeal 𝒪 M = Ideal.span {f})
    (hcop : ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 → f ∈ p → g ∉ p) :
    Module.length 𝒪 (rubinTowerCoinv 𝒪 g M) =
      Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span ({f, g} : Set 𝒪⟦X⟧)) := by
  have hbot : rubinTowerTorsion 𝒪 g M = ⊥ :=
    eq_bot_iff.mpr ((rubinTower_torsion_le_maxPseudoNull hchar hT hcop).trans hno.le)
  have _ : Subsingleton (rubinTowerTorsion 𝒪 g M) := ⟨fun a b => Subtype.ext (by
    have ha : a.1 = 0 := (Submodule.mem_bot 𝒪⟦X⟧).mp (hbot ▸ a.2)
    have hb : b.1 = 0 := (Submodule.mem_bot 𝒪⟦X⟧).mp (hbot ▸ b.2)
    rw [ha, hb])⟩
  rw [rubinTower_quotient_length_char_formula hT hchar hcop, Module.length_eq_zero, zero_add]

/-- **Uniform $M_{\mathrm{fin}}$-Defect Sandwich**:
$\mathrm{length}_{\mathcal{O}}(\Lambda / (f_{M}, g)) \le \mathrm{length}_{\mathcal{O}}(M / g M)
\le \mathrm{length}_{\mathcal{O}}(\Lambda / (f_{M}, g)) +
\mathrm{length}_{\mathcal{O}}(M_{\mathrm{fin}})$. -/
theorem rubinTower_quotient_length_bounds {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    (hT : Module.IsTorsion 𝒪⟦X⟧ M) {f g : 𝒪⟦X⟧}
    (hchar : mainConjBaseCharIdeal 𝒪 M = Ideal.span {f})
    (hcop : ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 → f ∈ p → g ∉ p) :
    Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span ({f, g} : Set 𝒪⟦X⟧)) ≤
      Module.length 𝒪 (rubinTowerCoinv 𝒪 g M) ∧
    Module.length 𝒪 (rubinTowerCoinv 𝒪 g M) ≤
      Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span ({f, g} : Set 𝒪⟦X⟧)) +
      Module.length 𝒪 (rubinTowerMaxPseudoNull 𝒪 M) := by
  rw [rubinTower_quotient_length_char_formula hT hchar hcop]
  have hinc := rubinTower_torsion_le_maxPseudoNull hchar hT hcop
  have hle := Module.length_le_of_injective
    ((Submodule.inclusion hinc).restrictScalars 𝒪) (Submodule.inclusion_injective hinc)
  exact ⟨le_add_self, by rw [add_comm]; exact add_le_add_right hle _⟩

end PseudoNullAndSnakeLength

end

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
