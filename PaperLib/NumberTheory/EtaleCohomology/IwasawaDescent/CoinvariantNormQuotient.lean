module

public import PaperLib.NumberTheory.Iwasawa.GrowthFormula
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Norm

import PaperLib.NumberTheory.Iwasawa.Nakayama
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.NumberTheory.Multiplicity
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.QuotSMulTop

/-!
# Twisted Augmentation Divisors, Norm Transitions, and Free-Module Coinvariant Ranks

In cyclotomic Iwasawa descent for étale and Galois cohomology (following Soulé and
Neukirch–Schmidt–Wingberg, Chapters V and XI), twisting a module $M$ over
$\Lambda = \mathcal{O}\llbracket X \rrbracket$ by a continuous character sending the topological
generator $1 + X$ of $\Gamma \cong \mathbb{Z}_p$ to $\alpha \in \mathcal{O}^\times$ replaces the
level-$n$ augmentation divisor $\omega_{p, n}(X) = (1 + X)^{p^n} - 1$ by the twisted cyclotomic
divisor $\theta_{p, n, c}(X) = c (1 + X)^{p^n} - 1$ with $c = \alpha^{p^n}$.

This module establishes the foundational polynomial and power-series algebra of twisted cyclotomic
divisors and relative norm transitions, together with the Soulé–Jannsen dichotomy between free
Iwasawa modules and rank-one Tate lines:

1. **Twisted cyclotomic divisors and transitions**: `twistedOmegaPoly`, `twistedOmegaSeries`,
   `twistedNuPoly`, `twistedNuSeries`, substitution laws via $Y_\alpha(X) = \alpha(1 + X) - 1$,
   geometric-sum expansions, the exact factorization
   $\tilde{\nu}_{p, m, n, \alpha} \theta_{p, m, \alpha^{p^m}} = \theta_{p, n, \alpha^{p^n}}$, and
   canonical surjective coinvariant transitions `twistedCoinvariantTransition` with explicit kernel.
2. **Weierstrass rank of free twisted coinvariants**: for $u \in \mathcal{O}^\times$ with
   $u - 1 \in I$ and $p \in I$, $\theta_{p, n, u}(X) = ((1 + X)^{p^n} - u^{-1}) \cdot u$ is an
   explicit Weierstrass factorization at $I$ of degree $p^n$, so $(\Lambda^r) / \theta_{p, n, u}
   (\Lambda^r)$ is finite and free over $\mathcal{O}$ of exact rank $r p^n$, and infinite whenever
   $\mathcal{O}$ is infinite and $r \ge 1$.
3. **Rank-one Tate line coinvariants**: on $L_0 = \mathcal{O}\llbracket X \rrbracket / (X) \cong
   \mathcal{O}$, the level-$n$ coinvariant quotient $L_0 / \theta_{p, n, c} L_0 \cong
   \mathcal{O} / (c - 1)\mathcal{O}$ is finite if and only if $c \neq 1$, of exact cardinality
   $q^{v_{\mathcal{O}}(c - 1)}$, with realizations over $\mathbb{Z}_3\llbracket X \rrbracket$
   at $u_n = 4^{3^n}$.

## Main declarations

* `EtaleCohomology.TowerDescent.twistedOmegaPoly`,
  `EtaleCohomology.TowerDescent.twistedOmegaSeries`,
  `EtaleCohomology.TowerDescent.twistedNuPoly`,
  `EtaleCohomology.TowerDescent.twistedNuSeries`.
* `EtaleCohomology.TowerDescent.twistedNuPoly_mul_twistedOmegaPoly`,
  `EtaleCohomology.TowerDescent.twistedNuSeries_mul_twistedOmegaSeries`,
  `EtaleCohomology.TowerDescent.twistedCoinvariantTransition`,
  `EtaleCohomology.TowerDescent.ker_twistedCoinvariantTransition`.
* `EtaleCohomology.TowerDescent.twistedOmegaDistinguishedPoly`,
  `EtaleCohomology.TowerDescent.isWeierstrassFactorizationAt_twistedOmegaSeries`,
  `EtaleCohomology.TowerDescent.finrank_quotSMulTop_twistedOmegaSeries_powerSeries`,
  `EtaleCohomology.TowerDescent.finrank_quotSMulTop_twistedOmegaSeries_pi`,
  `EtaleCohomology.TowerDescent.infinite_quotSMulTop_twistedOmegaSeries_pi`.
* `EtaleCohomology.TowerDescent.augmentationQuotientEquiv`,
  `EtaleCohomology.TowerDescent.quotSMulTopTwistedOmegaAugmentationEquiv`,
  `EtaleCohomology.TowerDescent.torsionBy_twistedOmegaSeries_augmentation_eq_bot_iff`,
  `EtaleCohomology.TowerDescent.finite_quotSMulTop_sub_one_iff`,
  `EtaleCohomology.TowerDescent.exists_natCard_quotSMulTop_sub_one`.
* `EtaleCohomology.TowerDescent.padicInt_three_free_twisted_coinvariant_rank`,
  `EtaleCohomology.TowerDescent.padicInt_three_tate_line_dichotomy`.

## References

* C. Soulé (1999), *Perfect forms and the Vandiver conjecture*, J. Reine Angew. Math. **517**,
  209–221, Lemma 1.4 and Theorem 2.1.
* J. Neukirch, A. Schmidt, and K. Wingberg (2008), *Cohomology of Number Fields*, 2nd ed.,
  Springer, Chapter V (§5.3, Theorem 5.3.10) and Chapter XI (Proposition 11.1.4, Theorem 11.1.8).
-/

@[expose] public section

open IsLocalRing Polynomial PowerSeries
open scoped Pointwise Polynomial PowerSeries

namespace EtaleCohomology.TowerDescent

/-! ### 1. Twisted Cyclotomic Divisors and Relative Norm Polynomials -/

section TwistedDivisors

variable {R : Type*} [CommRing R]

private lemma C_mul_eq_smul (c : R) (f : R⟦X⟧) : PowerSeries.C c * f = c • f := by
  ext k
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul]

/-- The level-`n` twisted cyclotomic polynomial `c • (1 + X) ^ (p ^ n) - 1` in `R[X]`. -/
noncomputable def twistedOmegaPoly (p : ℕ) (n : ℕ) (c : R) : R[X] :=
  c • (1 + Polynomial.X) ^ (p ^ n) - 1

/-- The level-`n` twisted cyclotomic formal power series in `R⟦X⟧`. -/
noncomputable def twistedOmegaSeries (p : ℕ) (n : ℕ) (c : R) : R⟦X⟧ :=
  ((twistedOmegaPoly p n c : R[X]) : R⟦X⟧)

/-- The twisted relative norm transition polynomial `∏ k ∈ Ico m n, Φ_{p ^ (k + 1)}(α (1 + X))`. -/
noncomputable def twistedNuPoly (p : ℕ) (m n : ℕ) (α : R) : R[X] :=
  ∏ k ∈ Finset.Ico m n,
    (Polynomial.cyclotomic (p ^ (k + 1)) R).comp (Polynomial.C α * (1 + Polynomial.X))

/-- The twisted relative norm transition formal power series from level `m` to level `n`. -/
noncomputable def twistedNuSeries (p : ℕ) (m n : ℕ) (α : R) : R⟦X⟧ :=
  ((twistedNuPoly p m n α : R[X]) : R⟦X⟧)

/-- Definitional expansion of `twistedOmegaPoly`. -/
theorem twistedOmegaPoly_def (p : ℕ) (n : ℕ) (c : R) :
    twistedOmegaPoly p n c = c • (1 + Polynomial.X) ^ (p ^ n) - 1 := (rfl)

/-- Definitional expansion of `twistedOmegaSeries`. -/
theorem twistedOmegaSeries_def (p : ℕ) (n : ℕ) (c : R) :
    twistedOmegaSeries p n c = ((twistedOmegaPoly p n c : R[X]) : R⟦X⟧) := (rfl)

/-- Explicit power-series expansion `c • (1 + X) ^ (p ^ n) - 1` in `R⟦X⟧`. -/
theorem twistedOmegaSeries_eq (p : ℕ) (n : ℕ) (c : R) :
    twistedOmegaSeries p n c = c • (1 + PowerSeries.X) ^ (p ^ n) - 1 := by
  rw [twistedOmegaSeries_def, twistedOmegaPoly_def, Polynomial.coe_sub, Polynomial.smul_eq_C_mul,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_X, C_mul_eq_smul]

/-- Definitional expansion of `twistedNuPoly`. -/
theorem twistedNuPoly_def (p : ℕ) (m n : ℕ) (α : R) :
    twistedNuPoly p m n α =
      ∏ k ∈ Finset.Ico m n,
        (Polynomial.cyclotomic (p ^ (k + 1)) R).comp (Polynomial.C α * (1 + Polynomial.X)) := (rfl)

/-- Definitional expansion of `twistedNuSeries`. -/
theorem twistedNuSeries_def (p : ℕ) (m n : ℕ) (α : R) :
    twistedNuSeries p m n α = ((twistedNuPoly p m n α : R[X]) : R⟦X⟧) := (rfl)

/-- Explicit power-series product representation of `twistedNuSeries` in `R⟦X⟧`. -/
theorem twistedNuSeries_eq_prod_cyclotomic (p : ℕ) (m n : ℕ) (α : R) :
    twistedNuSeries p m n α =
      ∏ k ∈ Finset.Ico m n,
        (((Polynomial.cyclotomic (p ^ (k + 1)) R).comp
          (Polynomial.C α * (1 + Polynomial.X)) : R[X]) : R⟦X⟧) := by
  rw [twistedNuSeries_def, twistedNuPoly_def, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  rfl

/-- At `c = 1`, `twistedOmegaPoly` recovers `Iwasawa.omegaPoly`. -/
@[scoped simp]
theorem twistedOmegaPoly_one (p : ℕ) (n : ℕ) :
    twistedOmegaPoly p n (1 : R) = Iwasawa.omegaPoly p R n := by
  rw [twistedOmegaPoly_def, one_smul, Iwasawa.omegaPoly_def]

/-- At `c = 1`, `twistedOmegaSeries` recovers `Iwasawa.omegaSeries`. -/
@[scoped simp]
theorem twistedOmegaSeries_one (p : ℕ) (n : ℕ) :
    twistedOmegaSeries p n (1 : R) = Iwasawa.omegaSeries p R n := by
  rw [twistedOmegaSeries_def, twistedOmegaPoly_one, Iwasawa.coe_omegaPoly]

/-- At `α = 1`, `twistedNuPoly` recovers `Iwasawa.nuPoly`. -/
@[scoped simp]
theorem twistedNuPoly_one (p : ℕ) (m n : ℕ) :
    twistedNuPoly p m n (1 : R) = Iwasawa.nuPoly p R m n := by
  rw [twistedNuPoly_def, Iwasawa.nuPoly_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [map_one, one_mul, add_comm (1 : R[X]) Polynomial.X]

/-- At `α = 1`, `twistedNuSeries` recovers `Iwasawa.nuSeries`. -/
@[scoped simp]
theorem twistedNuSeries_one (p : ℕ) (m n : ℕ) :
    twistedNuSeries p m n (1 : R) = Iwasawa.nuSeries p R m n := by
  rw [twistedNuSeries_def, twistedNuPoly_one, Iwasawa.coe_nuPoly]

/-- At level `0`, `twistedOmegaPoly p 0 c` equals `c • (1 + X) - 1`. -/
theorem twistedOmegaPoly_zero_level (p : ℕ) (c : R) :
    twistedOmegaPoly p 0 c = c • (1 + Polynomial.X) - 1 := by
  rw [twistedOmegaPoly_def, pow_zero, pow_one]

/-- At level `0`, `twistedOmegaSeries p 0 c` equals `c • (1 + X) - 1` in `R⟦X⟧`. -/
theorem twistedOmegaSeries_zero_level (p : ℕ) (c : R) :
    twistedOmegaSeries p 0 c = c • (1 + PowerSeries.X) - 1 := by
  rw [twistedOmegaSeries_eq, pow_zero, pow_one]

/-- Evaluating `twistedOmegaPoly p n c` at `X = 0` yields `c - 1`. -/
theorem eval_zero_twistedOmegaPoly (p : ℕ) (n : ℕ) (c : R) :
    (twistedOmegaPoly p n c).eval 0 = c - 1 := by
  rw [twistedOmegaPoly_def]
  simp

/-- The constant coefficient of `twistedOmegaPoly p n c` in `R[X]` is `c - 1`. -/
theorem coeff_zero_twistedOmegaPoly (p : ℕ) (n : ℕ) (c : R) :
    (twistedOmegaPoly p n c).coeff 0 = c - 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_twistedOmegaPoly]

/-- The constant coefficient of `twistedOmegaSeries p n c` in `R⟦X⟧` is `c - 1`. -/
theorem constantCoeff_twistedOmegaSeries (p : ℕ) (n : ℕ) (c : R) :
    PowerSeries.constantCoeff (twistedOmegaSeries p n c) = c - 1 := by
  rw [twistedOmegaSeries_def, Polynomial.constantCoeff_coe, coeff_zero_twistedOmegaPoly]

/-- Evaluating `twistedNuPoly p m n α` at `X = 0` yields `∏ k ∈ Ico m n, Φ_{p ^ (k + 1)}(α)`. -/
theorem eval_zero_twistedNuPoly (p : ℕ) (m n : ℕ) (α : R) :
    (twistedNuPoly p m n α).eval 0 =
      ∏ k ∈ Finset.Ico m n, (Polynomial.cyclotomic (p ^ (k + 1)) R).eval α := by
  rw [twistedNuPoly_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, add_zero, mul_one]

/-- Constant coefficient of `twistedNuSeries p m n α` in `R⟦X⟧`. -/
theorem constantCoeff_twistedNuSeries (p : ℕ) (m n : ℕ) (α : R) :
    PowerSeries.constantCoeff (twistedNuSeries p m n α) =
      ∏ k ∈ Finset.Ico m n, (Polynomial.cyclotomic (p ^ (k + 1)) R).eval α := by
  rw [twistedNuSeries_def, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero,
    eval_zero_twistedNuPoly]

/-- Ring homomorphisms map `twistedOmegaPoly p n c` to `twistedOmegaPoly p n (f c)`. -/
theorem map_twistedOmegaPoly {S : Type*} [CommRing S] (f : R →+* S) (p : ℕ) (n : ℕ) (c : R) :
    (twistedOmegaPoly p n c).map f = twistedOmegaPoly p n (f c) := by
  rw [twistedOmegaPoly_def, twistedOmegaPoly_def, Polynomial.smul_eq_C_mul,
    Polynomial.smul_eq_C_mul]
  simp

/-- Ring homomorphisms map `twistedOmegaSeries p n c` to `twistedOmegaSeries p n (f c)`. -/
theorem map_twistedOmegaSeries {S : Type*} [CommRing S] (f : R →+* S) (p : ℕ) (n : ℕ) (c : R) :
    PowerSeries.map f (twistedOmegaSeries p n c) = twistedOmegaSeries p n (f c) := by
  rw [twistedOmegaSeries_def, ← Polynomial.polynomial_map_coe, map_twistedOmegaPoly,
    twistedOmegaSeries_def]

/-- Ring homomorphisms map `twistedNuPoly p m n α` to `twistedNuPoly p m n (f α)`. -/
theorem map_twistedNuPoly {S : Type*} [CommRing S] (f : R →+* S) (p : ℕ) (m n : ℕ) (α : R) :
    (twistedNuPoly p m n α).map f = twistedNuPoly p m n (f α) := by
  rw [twistedNuPoly_def, twistedNuPoly_def, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_comp, Polynomial.map_cyclotomic, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_add, Polynomial.map_one, Polynomial.map_X]

/-- Ring homomorphisms map `twistedNuSeries p m n α` to `twistedNuSeries p m n (f α)`. -/
theorem map_twistedNuSeries {S : Type*} [CommRing S] (f : R →+* S) (p : ℕ) (m n : ℕ) (α : R) :
    PowerSeries.map f (twistedNuSeries p m n α) = twistedNuSeries p m n (f α) := by
  rw [twistedNuSeries_def, ← Polynomial.polynomial_map_coe, map_twistedNuPoly, twistedNuSeries_def]

/-- Under `X ↦ C α * (1 + X) - 1`, `Iwasawa.omegaPoly p R n` gives
`twistedOmegaPoly p n (α ^ (p ^ n))`. -/
theorem twistedOmegaPoly_pow_eq_comp_omegaPoly (p : ℕ) (n : ℕ) (α : R) :
    twistedOmegaPoly p n (α ^ (p ^ n)) =
      (Iwasawa.omegaPoly p R n).comp (Polynomial.C α * (1 + Polynomial.X) - 1) := by
  rw [twistedOmegaPoly_def, Iwasawa.omegaPoly_def, Polynomial.sub_comp, Polynomial.pow_comp,
    Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp, add_sub_cancel, mul_pow,
    ← Polynomial.C_pow, Polynomial.smul_eq_C_mul]

/-- Under `X ↦ C α * (1 + X) - 1`, `Iwasawa.nuPoly p R m n` gives `twistedNuPoly p m n α`. -/
theorem twistedNuPoly_eq_comp_nuPoly (p : ℕ) (m n : ℕ) (α : R) :
    twistedNuPoly p m n α =
      (Iwasawa.nuPoly p R m n).comp (Polynomial.C α * (1 + Polynomial.X) - 1) := by
  rw [twistedNuPoly_def, Iwasawa.nuPoly_def, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
    sub_add_cancel]

/-- For `n ≤ m`, `twistedNuPoly p m n α` over the empty interval is `1`. -/
theorem twistedNuPoly_of_le (p : ℕ) {m n : ℕ} (h : n ≤ m) (α : R) :
    twistedNuPoly p m n α = 1 := by
  rw [twistedNuPoly_def, Finset.Ico_eq_empty_of_le h, Finset.prod_empty]

/-- For `n ≤ m`, `twistedNuSeries p m n α` over the empty interval is `1`. -/
theorem twistedNuSeries_of_le (p : ℕ) {m n : ℕ} (h : n ≤ m) (α : R) :
    twistedNuSeries p m n α = 1 := by
  rw [twistedNuSeries_def, twistedNuPoly_of_le p h α, Polynomial.coe_one]

/-- The twisted transition polynomial from level `n` to itself is `1`. -/
@[scoped simp]
theorem twistedNuPoly_self (p : ℕ) (n : ℕ) (α : R) :
    twistedNuPoly p n n α = 1 :=
  twistedNuPoly_of_le p le_rfl α

/-- The twisted transition power series from level `n` to itself is `1`. -/
@[scoped simp]
theorem twistedNuSeries_self (p : ℕ) (n : ℕ) (α : R) :
    twistedNuSeries p n n α = 1 :=
  twistedNuSeries_of_le p le_rfl α

/-- Right-step recursion for `twistedNuPoly` when `m ≤ n`. -/
theorem twistedNuPoly_succ_right (p : ℕ) {m n : ℕ} (h : m ≤ n) (α : R) :
    twistedNuPoly p m (n + 1) α =
      twistedNuPoly p m n α *
        (Polynomial.cyclotomic (p ^ (n + 1)) R).comp (Polynomial.C α * (1 + Polynomial.X)) := by
  rw [twistedNuPoly_def, twistedNuPoly_def, Finset.prod_Ico_succ_top h]

/-- Right-step recursion for `twistedNuSeries` when `m ≤ n`. -/
theorem twistedNuSeries_succ_right (p : ℕ) {m n : ℕ} (h : m ≤ n) (α : R) :
    twistedNuSeries p m (n + 1) α =
      twistedNuSeries p m n α *
        (((Polynomial.cyclotomic (p ^ (n + 1)) R).comp
          (Polynomial.C α * (1 + Polynomial.X)) : R[X]) : R⟦X⟧) := by
  rw [twistedNuSeries_def, twistedNuPoly_succ_right p h α, Polynomial.coe_mul,
    ← twistedNuSeries_def]

/-- Multiplicative cocycle identity for `twistedNuPoly` when `k ≤ m ≤ n`. -/
theorem twistedNuPoly_mul_twistedNuPoly (p : ℕ) {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (α : R) :
    twistedNuPoly p k m α * twistedNuPoly p m n α = twistedNuPoly p k n α := by
  rw [twistedNuPoly_def, twistedNuPoly_def, twistedNuPoly_def,
    Finset.prod_Ico_consecutive _ hkm hmn]

/-- Multiplicative cocycle identity for `twistedNuSeries` when `k ≤ m ≤ n`. -/
theorem twistedNuSeries_mul_twistedNuSeries (p : ℕ) {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (α : R) :
    twistedNuSeries p k m α * twistedNuSeries p m n α = twistedNuSeries p k n α := by
  rw [twistedNuSeries_def, twistedNuSeries_def, ← Polynomial.coe_mul,
    twistedNuPoly_mul_twistedNuPoly p hkm hmn α, twistedNuSeries_def]

/-- For `k ≤ m ≤ n`, `twistedNuSeries p k m α` divides `twistedNuSeries p k n α` in `R⟦X⟧`. -/
theorem twistedNuSeries_dvd_twistedNuSeries_left (p : ℕ) {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (α : R) :
    twistedNuSeries p k m α ∣ twistedNuSeries p k n α :=
  ⟨twistedNuSeries p m n α, (twistedNuSeries_mul_twistedNuSeries p hkm hmn α).symm⟩

/-- Over a local ring `O`, if `c - 1 ∈ maximalIdeal O`, then `twistedOmegaSeries p n c` lies in
`maximalIdeal O⟦X⟧`. -/
theorem twistedOmegaSeries_mem_maximalIdeal {O : Type*} [CommRing O] [IsLocalRing O]
    (p : ℕ) (n : ℕ) {c : O} (hc : c - 1 ∈ maximalIdeal O) :
    twistedOmegaSeries p n c ∈ maximalIdeal O⟦X⟧ := by
  refine Iwasawa.mem_maximalIdeal_of_constantCoeff_mem ?_
  rwa [constantCoeff_twistedOmegaSeries]

/-- **Nakayama vanishing for twisted coinvariants.** Over a local ring `O`, if `c - 1 ∈ 𝔪` and a
finitely generated `O⟦X⟧`-module `M` has trivial `θ_{p, n, c}`-coinvariants, then `M` is trivial. -/
theorem subsingleton_of_subsingleton_quotSMulTop_twistedOmegaSeries {O M : Type*} [CommRing O]
    [IsLocalRing O] [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (p : ℕ) (n : ℕ) {c : O} (hc : c - 1 ∈ maximalIdeal O)
    [Subsingleton (QuotSMulTop (twistedOmegaSeries p n c) M)] :
    Subsingleton M := by
  refine Iwasawa.subsingleton_of_subsingleton_quotSMulTop (g := twistedOmegaSeries p n c) ?_
  rwa [constantCoeff_twistedOmegaSeries]

end TwistedDivisors

/-! ### 2. Twisted Relative Norm Factorization and Coinvariant Transition Surjections -/

section TransitionAndSurjection

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]

/-- Geometric-sum expansion `∑ j < p ^ (n - m), (C α * (1 + X)) ^ (j * p ^ m)` for `m ≤ n`. -/
theorem twistedNuPoly_eq_sum_mul_pow {m n : ℕ} (h : m ≤ n) (α : R) :
    twistedNuPoly p m n α =
      ∑ j ∈ Finset.range (p ^ (n - m)), (Polynomial.C α * (1 + Polynomial.X)) ^ (j * p ^ m) := by
  rw [twistedNuPoly_eq_comp_nuPoly, Iwasawa.nuPoly_eq_sum_one_add_X_pow p R h, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
    add_sub_cancel]

/-- Geometric-sum expansion in powers of `α ^ (p ^ m) • (1 + X) ^ (p ^ m)` for `m ≤ n`. -/
theorem twistedNuPoly_eq_sum_smul_pow {m n : ℕ} (h : m ≤ n) (α : R) :
    twistedNuPoly p m n α =
      ∑ j ∈ Finset.range (p ^ (n - m)), ((α ^ (p ^ m)) • (1 + Polynomial.X) ^ (p ^ m)) ^ j := by
  rw [twistedNuPoly_eq_sum_mul_pow p h α]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul, Polynomial.C_pow, ← mul_pow, ← pow_mul, mul_comm (p ^ m) j]

/-- At base level `m = 0`, `twistedNuPoly p 0 n α` equals `∑ j < p ^ n, (C α * (1 + X)) ^ j`. -/
theorem twistedNuPoly_zero_left_eq_sum (n : ℕ) (α : R) :
    twistedNuPoly p 0 n α =
      ∑ j ∈ Finset.range (p ^ n), (Polynomial.C α * (1 + Polynomial.X)) ^ j := by
  rw [twistedNuPoly_eq_sum_mul_pow p (Nat.zero_le n) α, Nat.sub_zero, pow_zero]
  simp_rw [mul_one]

/-- Geometric-sum expansion of `twistedNuSeries p m n α` in `R⟦X⟧` for `m ≤ n`. -/
theorem twistedNuSeries_eq_sum_smul_pow {m n : ℕ} (h : m ≤ n) (α : R) :
    twistedNuSeries p m n α =
      ∑ j ∈ Finset.range (p ^ (n - m)),
        ((α ^ (p ^ m)) • (1 + PowerSeries.X) ^ (p ^ m) : R⟦X⟧) ^ j := by
  rw [twistedNuSeries_def, twistedNuPoly_eq_sum_smul_pow p h α,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.smul_eq_C_mul,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_X, C_mul_eq_smul]

/-- **Exact twisted transition factorization in `R[X]`** for `m ≤ n`. -/
theorem twistedNuPoly_mul_twistedOmegaPoly {m n : ℕ} (h : m ≤ n) (α : R) :
    twistedNuPoly p m n α * twistedOmegaPoly p m (α ^ (p ^ m)) =
      twistedOmegaPoly p n (α ^ (p ^ n)) := by
  rw [twistedNuPoly_eq_comp_nuPoly, twistedOmegaPoly_pow_eq_comp_omegaPoly,
    twistedOmegaPoly_pow_eq_comp_omegaPoly, ← Polynomial.mul_comp,
    Iwasawa.nuPoly_mul_omegaPoly p R h]

/-- **Exact twisted transition factorization in `R⟦X⟧`** for `m ≤ n`. -/
theorem twistedNuSeries_mul_twistedOmegaSeries {m n : ℕ} (h : m ≤ n) (α : R) :
    twistedNuSeries p m n α * twistedOmegaSeries p m (α ^ (p ^ m)) =
      twistedOmegaSeries p n (α ^ (p ^ n)) := by
  rw [twistedNuSeries_def, twistedOmegaSeries_def, ← Polynomial.coe_mul,
    twistedNuPoly_mul_twistedOmegaPoly p h α, twistedOmegaSeries_def]

/-- For `m ≤ n`, `twistedOmegaPoly p m (α ^ (p ^ m))` divides
`twistedOmegaPoly p n (α ^ (p ^ n))`. -/
theorem twistedOmegaPoly_dvd_twistedOmegaPoly {m n : ℕ} (h : m ≤ n) (α : R) :
    twistedOmegaPoly p m (α ^ (p ^ m)) ∣ twistedOmegaPoly p n (α ^ (p ^ n)) :=
  ⟨twistedNuPoly p m n α, by rw [mul_comm, twistedNuPoly_mul_twistedOmegaPoly p h α]⟩

/-- For `m ≤ n`, `twistedOmegaSeries p m (α ^ (p ^ m))` divides
`twistedOmegaSeries p n (α ^ (p ^ n))` in `R⟦X⟧`. -/
theorem twistedOmegaSeries_dvd_twistedOmegaSeries {m n : ℕ} (h : m ≤ n) (α : R) :
    twistedOmegaSeries p m (α ^ (p ^ m)) ∣ twistedOmegaSeries p n (α ^ (p ^ n)) :=
  ⟨twistedNuSeries p m n α, by rw [mul_comm, twistedNuSeries_mul_twistedOmegaSeries p h α]⟩

/-- Submodule inclusion `θ_{p, n, α ^ (p ^ n)} • ⊤ ≤ θ_{p, m, α ^ (p ^ m)} • ⊤` for `m ≤ n`. -/
theorem smul_top_twistedOmegaSeries_le {m n : ℕ} (h : m ≤ n) (α : R)
    (M : Type*) [AddCommGroup M] [Module R⟦X⟧ M] :
    twistedOmegaSeries p n (α ^ (p ^ n)) • (⊤ : Submodule R⟦X⟧ M) ≤
      twistedOmegaSeries p m (α ^ (p ^ m)) • (⊤ : Submodule R⟦X⟧ M) := by
  rintro _ ⟨x, _, rfl⟩
  change twistedOmegaSeries p n (α ^ (p ^ n)) • x ∈ _
  rw [← twistedNuSeries_mul_twistedOmegaSeries p h α, mul_comm, mul_smul]
  exact Submodule.smul_mem_pointwise_smul (twistedNuSeries p m n α • x) _ _ trivial

/-- Canonical `R⟦X⟧`-linear transition map from level-`n` to level-`m` twisted coinvariants. -/
noncomputable def twistedCoinvariantTransition {m n : ℕ} (h : m ≤ n) (α : R)
    (M : Type*) [AddCommGroup M] [Module R⟦X⟧ M] :
    QuotSMulTop (twistedOmegaSeries p n (α ^ (p ^ n))) M →ₗ[R⟦X⟧]
      QuotSMulTop (twistedOmegaSeries p m (α ^ (p ^ m))) M :=
  Submodule.factor (smul_top_twistedOmegaSeries_le p h α M)

/-- `twistedCoinvariantTransition` maps the class of `x : M` to the class of `x`. -/
@[scoped simp]
theorem twistedCoinvariantTransition_mk {m n : ℕ} (h : m ≤ n) (α : R)
    {M : Type*} [AddCommGroup M] [Module R⟦X⟧ M] (x : M) :
    twistedCoinvariantTransition p h α M (Submodule.Quotient.mk x) = Submodule.Quotient.mk x :=
  (rfl)

/-- **Canonical surjectivity of twisted coinvariant transitions** for `m ≤ n`. -/
theorem twistedCoinvariantTransition_surjective {m n : ℕ} (h : m ≤ n) (α : R)
    (M : Type*) [AddCommGroup M] [Module R⟦X⟧ M] :
    Function.Surjective (twistedCoinvariantTransition p h α M) :=
  Submodule.factor_surjective (smul_top_twistedOmegaSeries_le p h α M)

/-- At `m = n`, `twistedCoinvariantTransition` is the identity linear map. -/
@[scoped simp]
theorem twistedCoinvariantTransition_self (n : ℕ) (α : R)
    (M : Type*) [AddCommGroup M] [Module R⟦X⟧ M] :
    twistedCoinvariantTransition p (le_rfl : n ≤ n) α M = LinearMap.id :=
  LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl

/-- Projective-system composition law for `twistedCoinvariantTransition` across `k ≤ m ≤ n`. -/
theorem twistedCoinvariantTransition_comp {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (α : R)
    (M : Type*) [AddCommGroup M] [Module R⟦X⟧ M] :
    twistedCoinvariantTransition p hkm α M ∘ₗ twistedCoinvariantTransition p hmn α M =
      twistedCoinvariantTransition p (hkm.trans hmn) α M :=
  LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl

/-- Naturality of `twistedCoinvariantTransition` with respect to `R⟦X⟧`-linear maps `f : M → N`. -/
theorem twistedCoinvariantTransition_comp_map {m n : ℕ} (h : m ≤ n) (α : R)
    {M N : Type*} [AddCommGroup M] [Module R⟦X⟧ M] [AddCommGroup N] [Module R⟦X⟧ N]
    (f : M →ₗ[R⟦X⟧] N) :
    twistedCoinvariantTransition p h α N ∘ₗ
        QuotSMulTop.map (twistedOmegaSeries p n (α ^ (p ^ n))) f =
      QuotSMulTop.map (twistedOmegaSeries p m (α ^ (p ^ m))) f ∘ₗ
        twistedCoinvariantTransition p h α M :=
  LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl

/-- The kernel of `twistedCoinvariantTransition p h α M` is the `θ_{p, m, α ^ (p ^ m)}`-multiple
submodule of the level-`n` coinvariant quotient. -/
theorem ker_twistedCoinvariantTransition {m n : ℕ} (h : m ≤ n) (α : R)
    (M : Type*) [AddCommGroup M] [Module R⟦X⟧ M] :
    LinearMap.ker (twistedCoinvariantTransition p h α M) =
      twistedOmegaSeries p m (α ^ (p ^ m)) •
        (⊤ : Submodule R⟦X⟧ (QuotSMulTop (twistedOmegaSeries p n (α ^ (p ^ n))) M)) := by
  ext q
  refine Submodule.Quotient.induction_on _ q fun x ↦ ?_
  rw [LinearMap.mem_ker, twistedCoinvariantTransition_mk, Submodule.Quotient.mk_eq_zero]
  simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Submodule.Quotient.mk y, ?_⟩
    rw [← Submodule.Quotient.mk_smul, hy]
  · rintro ⟨q', hq'⟩
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q'
    change Submodule.Quotient.mk (twistedOmegaSeries p m (α ^ (p ^ m)) • y) =
      Submodule.Quotient.mk x at hq'
    rw [Submodule.Quotient.eq] at hq'
    obtain ⟨z, _, hz⟩ := hq'
    change twistedOmegaSeries p n (α ^ (p ^ n)) • z =
      twistedOmegaSeries p m (α ^ (p ^ m)) • y - x at hz
    have hz' : x = twistedOmegaSeries p m (α ^ (p ^ m)) •
        (y - twistedNuSeries p m n α • z) := by
      rw [smul_sub, ← mul_smul, mul_comm, twistedNuSeries_mul_twistedOmegaSeries p h α, hz,
        sub_sub_cancel]
    exact ⟨y - twistedNuSeries p m n α • z, hz'.symm⟩

end TransitionAndSurjection

/-! ### 3. Soulé–Jannsen Dichotomy: Free Iwasawa Modules vs. Rank-One Tate Lines -/

section FreeAndTateLineDichotomy

private lemma natCard_quotient_span_dvr_of_ne_zero {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {δ : O} (hδ : δ ≠ 0) :
    ∃ v : ℕ, IsDiscreteValuationRing.addVal O δ = v ∧
      Nat.card (O ⧸ Ideal.span {δ}) = Nat.card (ResidueField O) ^ v := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨v, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hδ hϖ
  refine ⟨v, IsDiscreteValuationRing.addVal_def' u hϖ v, ?_⟩
  rw [Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
    ← hϖ.maximalIdeal_eq, TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]

private noncomputable def quotSMulTopRingEquivIdealQuotient {A : Type*} [CommRing A] (r : A) :
    QuotSMulTop r A ≃ₗ[A] A ⧸ Ideal.span {r} :=
  Submodule.quotEquivOfEq (r • (⊤ : Submodule A A)) (Ideal.span {r}) (by
    ext x
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      Ideal.mem_span_singleton, smul_eq_mul]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩, fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩⟩)

private noncomputable def quotSMulTopPiFinEquiv {R : Type*} [CommRing R] (k : ℕ)
    {M : Type*} [AddCommGroup M] [Module R M] (r : R) :
    QuotSMulTop r (Fin k → M) ≃ₗ[R] (Fin k → QuotSMulTop r M) :=
  QuotSMulTop.equivQuotTensor r (Fin k → M) ≪≫ₗ
    TensorProduct.piRight R R (R ⧸ Ideal.span {r}) (fun _ : Fin k ↦ M) ≪≫ₗ
    LinearEquiv.piCongrRight fun _ ↦ (QuotSMulTop.equivQuotTensor r M).symm

section FreeIwasawaModules

/-- If `(α : O) - 1 ∈ I`, then `((α ^ k : Oˣ) : O) - 1 ∈ I` for all `k : ℕ`. -/
theorem unit_pow_sub_one_mem {O : Type*} [CommRing O] {I : Ideal O} {α : Oˣ}
    (hα : (α : O) - 1 ∈ I) (k : ℕ) :
    ((α ^ k : Oˣ) : O) - 1 ∈ I := by
  rw [Units.val_pow_eq_pow_val]
  induction k with
  | zero =>
    rw [pow_zero, sub_self]
    exact I.zero_mem
  | succ k ih =>
    have hsplit : (α : O) ^ (k + 1) - 1 = (α : O) * ((α : O) ^ k - 1) + ((α : O) - 1) := by ring
    rw [hsplit]
    exact I.add_mem (I.mul_mem_left _ ih) hα

/-- If `(α : O) - 1 ∈ I`, then `((α ^ i : Oˣ) : O) - 1 ∈ I` for every integer `i : ℤ`. -/
theorem unit_zpow_sub_one_mem {O : Type*} [CommRing O] {I : Ideal O} {α : Oˣ}
    (hα : (α : O) - 1 ∈ I) (i : ℤ) :
    ((α ^ i : Oˣ) : O) - 1 ∈ I := by
  rcases i with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact unit_pow_sub_one_mem hα k
  · rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_add_one, zpow_natCast]
    have hpos : ((α ^ (k + 1) : Oˣ) : O) - 1 ∈ I := unit_pow_sub_one_mem hα (k + 1)
    have hinv : (((α ^ (k + 1))⁻¹ : Oˣ) : O) - 1 =
        -((((α ^ (k + 1))⁻¹ : Oˣ) : O) * (((α ^ (k + 1) : Oˣ) : O) - 1)) := by
      rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
    rw [hinv]
    exact I.neg_mem (I.mul_mem_left _ hpos)

/-- Monic polynomial factor `(1 + X) ^ (p ^ n) - C (u⁻¹)` of `twistedOmegaPoly p n u`. -/
noncomputable def twistedOmegaDistinguishedPoly {O : Type*} [CommRing O]
    (p : ℕ) (n : ℕ) (u : Oˣ) : O[X] :=
  (1 + Polynomial.X) ^ (p ^ n) - Polynomial.C ((u⁻¹ : Oˣ) : O)

/-- Definitional expansion of `twistedOmegaDistinguishedPoly`. -/
theorem twistedOmegaDistinguishedPoly_def {O : Type*} [CommRing O] (p : ℕ) (n : ℕ) (u : Oˣ) :
    twistedOmegaDistinguishedPoly p n u =
      (1 + Polynomial.X) ^ (p ^ n) - Polynomial.C ((u⁻¹ : Oˣ) : O) := (rfl)

/-- At `u = 1`, `twistedOmegaDistinguishedPoly` recovers `Iwasawa.omegaPoly`. -/
@[scoped simp]
theorem twistedOmegaDistinguishedPoly_one {O : Type*} [CommRing O] (p : ℕ) (n : ℕ) :
    twistedOmegaDistinguishedPoly p n (1 : Oˣ) = Iwasawa.omegaPoly p O n := by
  rw [twistedOmegaDistinguishedPoly_def, inv_one, Units.val_one, map_one, Iwasawa.omegaPoly_def]

/-- Factorization `twistedOmegaPoly p n u = twistedOmegaDistinguishedPoly p n u * C u` in `O[X]`. -/
theorem twistedOmegaPoly_unit_eq_mul_C {O : Type*} [CommRing O] (p : ℕ) (n : ℕ) (u : Oˣ) :
    twistedOmegaPoly p n (u : O) =
      twistedOmegaDistinguishedPoly p n u * Polynomial.C (u : O) := by
  rw [twistedOmegaPoly_def, twistedOmegaDistinguishedPoly_def, sub_mul,
    mul_comm _ (Polynomial.C (u : O)), ← Polynomial.smul_eq_C_mul, ← Polynomial.C_mul,
    Units.inv_mul, map_one]

/-- Over a nontrivial commutative ring `O` with `p` prime, `twistedOmegaDistinguishedPoly p n u`
has `natDegree` equal to `p ^ n`. -/
theorem natDegree_twistedOmegaDistinguishedPoly {O : Type*} [CommRing O] [Nontrivial O]
    (p : ℕ) [Fact p.Prime] (n : ℕ) (u : Oˣ) :
    (twistedOmegaDistinguishedPoly p n u).natDegree = p ^ n := by
  have hsplit : twistedOmegaDistinguishedPoly p n u =
      ((1 + Polynomial.X) ^ (p ^ n) - 1) + Polynomial.C (1 - ((u⁻¹ : Oˣ) : O)) := by
    rw [twistedOmegaDistinguishedPoly_def, map_sub, map_one]
    ring
  have hlt : (Polynomial.C (1 - ((u⁻¹ : Oˣ) : O))).natDegree <
      ((1 + Polynomial.X : O[X]) ^ (p ^ n) - 1).natDegree := by
    rw [TauCeti.Polynomial.natDegree_one_add_X_pow_sub_one, Polynomial.natDegree_C]
    exact pow_pos (Fact.out : p.Prime).pos n
  rw [hsplit, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
    TauCeti.Polynomial.natDegree_one_add_X_pow_sub_one]

/-- When `p` is prime, `twistedOmegaDistinguishedPoly p n u` is monic. -/
theorem monic_twistedOmegaDistinguishedPoly {O : Type*} [CommRing O] (p : ℕ) [Fact p.Prime]
    (n : ℕ) (u : Oˣ) :
    (twistedOmegaDistinguishedPoly p n u).Monic := by
  rcases subsingleton_or_nontrivial O with _ | _
  · exact Polynomial.monic_of_subsingleton _
  · have hsplit : twistedOmegaDistinguishedPoly p n u =
        Iwasawa.omegaPoly p O n + Polynomial.C (1 - ((u⁻¹ : Oˣ) : O)) := by
      rw [twistedOmegaDistinguishedPoly_def, Iwasawa.omegaPoly_def, map_sub, map_one]
      ring
    rw [hsplit]
    refine (Iwasawa.monic_omegaPoly p O n).add_of_left ?_
    have hdeg : (Iwasawa.omegaPoly p O n).degree = ((p ^ n : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree (Iwasawa.monic_omegaPoly p O n).ne_zero,
        Iwasawa.natDegree_omegaPoly]
    rw [hdeg]
    exact Polynomial.degree_C_le.trans_lt
      (WithBot.coe_lt_coe.mpr (pow_pos (Fact.out : p.Prime).pos n))

/-- If `(p : O) ∈ I` and `(u : O) - 1 ∈ I`, `twistedOmegaDistinguishedPoly p n u` is distinguished
at `I`. -/
theorem isDistinguishedAt_twistedOmegaDistinguishedPoly {O : Type*} [CommRing O]
    {p : ℕ} [Fact p.Prime] {I : Ideal O} (hpI : (p : O) ∈ I) (n : ℕ) {u : Oˣ}
    (huI : (u : O) - 1 ∈ I) :
    (twistedOmegaDistinguishedPoly p n u).IsDistinguishedAt I := by
  rcases subsingleton_or_nontrivial O with _ | _
  · refine ⟨⟨fun hk ↦ ?_⟩, Polynomial.monic_of_subsingleton _⟩
    rw [Polynomial.natDegree_of_subsingleton] at hk
    exact absurd hk (Nat.not_lt_zero _)
  refine ⟨⟨fun {k} hk ↦ ?_⟩, monic_twistedOmegaDistinguishedPoly p n u⟩
  rw [natDegree_twistedOmegaDistinguishedPoly p n u] at hk
  have hsplit : twistedOmegaDistinguishedPoly p n u =
      ((1 + Polynomial.X) ^ (p ^ n) - 1) + Polynomial.C (1 - ((u⁻¹ : Oˣ) : O)) := by
    rw [twistedOmegaDistinguishedPoly_def, map_sub, map_one]
    ring
  rcases k with _ | k
  · rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_C_zero, ← Iwasawa.omegaPoly_def,
      Iwasawa.coeff_zero_omegaPoly, zero_add]
    have h1 : (1 : O) - ((u⁻¹ : Oˣ) : O) = ((u⁻¹ : Oˣ) : O) * ((u : O) - 1) := by
      rw [mul_sub, Units.inv_mul, mul_one]
    rw [h1]
    exact I.mul_mem_left _ huI
  · rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero]
    have hd := TauCeti.Polynomial.isDistinguishedAt_one_add_X_pow_sub_one
      (Fact.out : p.Prime) hpI n
    have hk' : k + 1 < ((1 + Polynomial.X : O[X]) ^ (p ^ n) - 1).natDegree := by
      rwa [TauCeti.Polynomial.natDegree_one_add_X_pow_sub_one]
    exact hd.1.mem hk'

/-- **Explicit Weierstrass factorization of `twistedOmegaSeries`** when `(p : O) ∈ I` and
`(u : O) - 1 ∈ I`. -/
theorem isWeierstrassFactorizationAt_twistedOmegaSeries {O : Type*} [CommRing O]
    {p : ℕ} [Fact p.Prime] {I : Ideal O} (hpI : (p : O) ∈ I) (n : ℕ) {u : Oˣ}
    (huI : (u : O) - 1 ∈ I) :
    (twistedOmegaSeries p n (u : O)).IsWeierstrassFactorizationAt
      (twistedOmegaDistinguishedPoly p n u) (PowerSeries.C (u : O)) I := by
  refine ⟨isDistinguishedAt_twistedOmegaDistinguishedPoly hpI n huI,
    u.isUnit.map PowerSeries.C, ?_⟩
  rw [twistedOmegaSeries_def, twistedOmegaPoly_unit_eq_mul_C, Polynomial.coe_mul, Polynomial.coe_C]

section CompleteFreeRank

/-- Over an `I`-adically complete ring `O` with `(p : O) ∈ I` and `(u : O) - 1 ∈ I`,
`O⟦X⟧ / θ_{p, n, u} O⟦X⟧` is a free `O`-module. -/
theorem free_quotSMulTop_twistedOmegaSeries_powerSeries {O : Type*} [CommRing O] {I : Ideal O}
    [IsAdicComplete I O] {p : ℕ} [Fact p.Prime] (hpI : (p : O) ∈ I) (n : ℕ) {u : Oˣ}
    (huI : (u : O) - 1 ∈ I) :
    Module.Free O (QuotSMulTop (twistedOmegaSeries p n (u : O)) O⟦X⟧) := by
  have H := isWeierstrassFactorizationAt_twistedOmegaSeries hpI n huI
  have hfree := H.free_quotient
  exact Module.Free.of_equiv
    ((quotSMulTopRingEquivIdealQuotient (twistedOmegaSeries p n (u : O))).restrictScalars O).symm

/-- Over an `I`-adically complete ring `O` with `(p : O) ∈ I` and `(u : O) - 1 ∈ I`,
`O⟦X⟧ / θ_{p, n, u} O⟦X⟧` is a finitely generated `O`-module. -/
theorem finite_quotSMulTop_twistedOmegaSeries_powerSeries {O : Type*} [CommRing O] {I : Ideal O}
    [IsAdicComplete I O] {p : ℕ} [Fact p.Prime] (hpI : (p : O) ∈ I) (n : ℕ) {u : Oˣ}
    (huI : (u : O) - 1 ∈ I) :
    Module.Finite O (QuotSMulTop (twistedOmegaSeries p n (u : O)) O⟦X⟧) := by
  have H := isWeierstrassFactorizationAt_twistedOmegaSeries hpI n huI
  have hfin := H.finite_quotient
  exact Module.Finite.equiv
    ((quotSMulTopRingEquivIdealQuotient (twistedOmegaSeries p n (u : O))).restrictScalars O).symm

/-- **Soulé–Jannsen rank formula on `O⟦X⟧`:** `O⟦X⟧ / θ_{p, n, u} O⟦X⟧` has `O`-rank `p ^ n`. -/
theorem finrank_quotSMulTop_twistedOmegaSeries_powerSeries {O : Type*} [CommRing O] [Nontrivial O]
    {I : Ideal O} [IsAdicComplete I O] {p : ℕ} [Fact p.Prime] (hpI : (p : O) ∈ I) (n : ℕ)
    {u : Oˣ} (huI : (u : O) - 1 ∈ I) :
    Module.finrank O (QuotSMulTop (twistedOmegaSeries p n (u : O)) O⟦X⟧) = p ^ n := by
  have H := isWeierstrassFactorizationAt_twistedOmegaSeries hpI n huI
  let e := (quotSMulTopRingEquivIdealQuotient
    (twistedOmegaSeries p n (u : O))).restrictScalars O
  rw [e.finrank_eq, H.finrank_quotient, natDegree_twistedOmegaDistinguishedPoly p n u]

/-- Over an `I`-adically complete ring `O` with `(p : O) ∈ I` and `(u : O) - 1 ∈ I`, the twisted
coinvariant quotient of `Fin r → O⟦X⟧` is a free `O`-module. -/
theorem free_quotSMulTop_twistedOmegaSeries_pi {O : Type*} [CommRing O] {I : Ideal O}
    [IsAdicComplete I O] {p : ℕ} [Fact p.Prime] (hpI : (p : O) ∈ I) (r n : ℕ) {u : Oˣ}
    (huI : (u : O) - 1 ∈ I) :
    Module.Free O (QuotSMulTop (twistedOmegaSeries p n (u : O)) (Fin r → O⟦X⟧)) := by
  have h1 := free_quotSMulTop_twistedOmegaSeries_powerSeries hpI n huI
  exact Module.Free.of_equiv
    ((quotSMulTopPiFinEquiv r (twistedOmegaSeries p n (u : O))).restrictScalars O).symm

/-- Over an `I`-adically complete ring `O` with `(p : O) ∈ I` and `(u : O) - 1 ∈ I`, the twisted
coinvariant quotient of `Fin r → O⟦X⟧` is a finitely generated `O`-module. -/
theorem finite_quotSMulTop_twistedOmegaSeries_pi {O : Type*} [CommRing O] {I : Ideal O}
    [IsAdicComplete I O] {p : ℕ} [Fact p.Prime] (hpI : (p : O) ∈ I) (r n : ℕ) {u : Oˣ}
    (huI : (u : O) - 1 ∈ I) :
    Module.Finite O (QuotSMulTop (twistedOmegaSeries p n (u : O)) (Fin r → O⟦X⟧)) := by
  have h1 := finite_quotSMulTop_twistedOmegaSeries_powerSeries hpI n huI
  exact Module.Finite.equiv
    ((quotSMulTopPiFinEquiv r (twistedOmegaSeries p n (u : O))).restrictScalars O).symm

/-- **Soulé–Jannsen rank formula on `Fin r → O⟦X⟧`:** exact `O`-rank `r * p ^ n`. -/
theorem finrank_quotSMulTop_twistedOmegaSeries_pi {O : Type*} [CommRing O] [Nontrivial O]
    {I : Ideal O} [IsAdicComplete I O] {p : ℕ} [Fact p.Prime] (hpI : (p : O) ∈ I) (r n : ℕ)
    {u : Oˣ} (huI : (u : O) - 1 ∈ I) :
    Module.finrank O (QuotSMulTop (twistedOmegaSeries p n (u : O)) (Fin r → O⟦X⟧)) =
      r * p ^ n := by
  have hfree := free_quotSMulTop_twistedOmegaSeries_powerSeries hpI n huI
  have hfin := finite_quotSMulTop_twistedOmegaSeries_powerSeries hpI n huI
  let e := (quotSMulTopPiFinEquiv (M := O⟦X⟧) r
    (twistedOmegaSeries p n (u : O))).restrictScalars O
  rw [e.finrank_eq, Module.finrank_pi_fintype O, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, finrank_quotSMulTop_twistedOmegaSeries_powerSeries hpI n huI]

/-- Over an infinite `I`-adically complete ring `O`, `QuotSMulTop (twistedOmegaSeries p n u)
(Fin r → O⟦X⟧)` is infinite for every `r ≥ 1`, `n : ℕ`, and `u - 1 ∈ I`. -/
theorem infinite_quotSMulTop_twistedOmegaSeries_pi {O : Type*} [CommRing O] [Infinite O]
    {I : Ideal O} [IsAdicComplete I O] {p : ℕ} [Fact p.Prime] (hpI : (p : O) ∈ I) {r : ℕ}
    (hr : 0 < r) (n : ℕ) {u : Oˣ} (huI : (u : O) - 1 ∈ I) :
    Infinite (QuotSMulTop (twistedOmegaSeries p n (u : O)) (Fin r → O⟦X⟧)) := by
  have hfree := free_quotSMulTop_twistedOmegaSeries_pi hpI r n huI
  have hfin := finite_quotSMulTop_twistedOmegaSeries_pi hpI r n huI
  have hrank : 0 < Module.finrank O
      (QuotSMulTop (twistedOmegaSeries p n (u : O)) (Fin r → O⟦X⟧)) := by
    rw [finrank_quotSMulTop_twistedOmegaSeries_pi hpI r n huI]
    exact Nat.mul_pos hr (pow_pos (Fact.out : p.Prime).pos n)
  let b := Module.finBasis O (QuotSMulTop (twistedOmegaSeries p n (u : O)) (Fin r → O⟦X⟧))
  let idx₀ : Fin (Module.finrank O
      (QuotSMulTop (twistedOmegaSeries p n (u : O)) (Fin r → O⟦X⟧))) := ⟨0, hrank⟩
  refine Infinite.of_injective (fun a : O ↦ a • b idx₀) fun a₁ a₂ ha ↦ ?_
  have hrepr := congrArg (fun v ↦ b.repr v idx₀) ha
  simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] using hrepr

/-- Over an infinite `I`-adically complete ring `O`, `QuotSMulTop (twistedOmegaSeries p n u) O⟦X⟧`
is infinite for every `n : ℕ` and `u - 1 ∈ I`. -/
theorem infinite_quotSMulTop_twistedOmegaSeries_powerSeries {O : Type*} [CommRing O] [Infinite O]
    {I : Ideal O} [IsAdicComplete I O] {p : ℕ} [Fact p.Prime] (hpI : (p : O) ∈ I) (n : ℕ)
    {u : Oˣ} (huI : (u : O) - 1 ∈ I) :
    Infinite (QuotSMulTop (twistedOmegaSeries p n (u : O)) O⟦X⟧) := by
  rw [← not_finite_iff_infinite]
  intro hfin
  have hpi : Finite (QuotSMulTop (twistedOmegaSeries p n (u : O)) (Fin 1 → O⟦X⟧)) :=
    Finite.of_equiv _
      (quotSMulTopPiFinEquiv (M := O⟦X⟧) 1 (twistedOmegaSeries p n (u : O))).symm.toEquiv
  exact (not_finite_iff_infinite.mpr
    (infinite_quotSMulTop_twistedOmegaSeries_pi hpI Nat.one_pos n huI)) hpi

end CompleteFreeRank

end FreeIwasawaModules

section RankOneTateLine

private lemma algebraMap_powerSeries_eq_C {O : Type*} [CommRing O] (r : O) :
    algebraMap O O⟦X⟧ r = PowerSeries.C r := by
  rw [Algebra.algebraMap_eq_smul_one, ← C_mul_eq_smul, mul_one]

/-- `PowerSeries.constantCoeff` commutes with `algebraMap O O⟦X⟧`. -/
theorem constantCoeff_algebraMap_eq {O : Type*} [CommRing O] (r : O) :
    PowerSeries.constantCoeff (algebraMap O O⟦X⟧ r) = algebraMap O O r := by
  rw [algebraMap_powerSeries_eq_C, PowerSeries.constantCoeff_C]
  rfl

/-- Every formal power series in the principal ideal `(X)` has constant coefficient `0`. -/
theorem constantCoeff_eq_zero_of_mem_span_X {O : Type*} [CommRing O] {f : O⟦X⟧}
    (hf : f ∈ Ideal.span {(PowerSeries.X : O⟦X⟧)}) :
    PowerSeries.constantCoeff f = 0 := by
  rw [Ideal.mem_span_singleton] at hf
  obtain ⟨g, rfl⟩ := hf
  rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]

/-- Every residue class modulo `(X)` is represented by its constant coefficient via `algebraMap`. -/
theorem algebraMap_lift_constantCoeff_eq {O : Type*} [CommRing O]
    (q : O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)}) :
    algebraMap O (O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)})
      (Ideal.Quotient.lift (Ideal.span {(PowerSeries.X : O⟦X⟧)}) PowerSeries.constantCoeff
        (fun _ hf ↦ constantCoeff_eq_zero_of_mem_span_X hf) q) = q := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Ideal.Quotient.lift_mk, ← (Ideal.Quotient.mkₐ O _).commutes, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨-(PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) f), ?_⟩
  ext k
  rcases k with _ | k
  · rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff, algebraMap_powerSeries_eq_C,
      PowerSeries.constantCoeff_C, sub_self, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  · rw [map_sub, PowerSeries.coeff_succ_X_mul, map_neg, PowerSeries.coeff_mk,
      algebraMap_powerSeries_eq_C, PowerSeries.coeff_C,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), zero_sub]

/-- `O`-linear equivalence `(O⟦X⟧ ⧸ (X)) ≃ₗ[O] O` induced by `PowerSeries.constantCoeff`. -/
noncomputable def augmentationQuotientEquiv (O : Type*) [CommRing O] :
    (O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)}) ≃ₗ[O] O :=
  let J : Ideal O⟦X⟧ := Ideal.span {(PowerSeries.X : O⟦X⟧)}
  let φ : O⟦X⟧ →ₐ[O] O :=
    { PowerSeries.constantCoeff with commutes' := constantCoeff_algebraMap_eq }
  let ψ : (O⟦X⟧ ⧸ J) →ₐ[O] O :=
    Ideal.Quotient.liftₐ J φ (fun _ hf ↦ constantCoeff_eq_zero_of_mem_span_X hf)
  (AlgEquiv.ofAlgHom ψ (Algebra.ofId O (O⟦X⟧ ⧸ J))
    (AlgHom.ext fun a ↦ ψ.commutes a)
    (AlgHom.ext algebraMap_lift_constantCoeff_eq)).toLinearEquiv

/-- `augmentationQuotientEquiv` maps the class of `f ∈ O⟦X⟧` to `f.constantCoeff`. -/
@[scoped simp]
theorem augmentationQuotientEquiv_mk {O : Type*} [CommRing O] (f : O⟦X⟧) :
    augmentationQuotientEquiv O (Ideal.Quotient.mk _ f) = f.constantCoeff := (rfl)

private lemma mk_smul_eq_mk_mul {A : Type*} [CommRing A] (I : Ideal A) (r g : A) :
    r • Ideal.Quotient.mk I g = Ideal.Quotient.mk I (r * g) := (rfl)

/-- Congruence of `augmentationQuotientEquiv` modulo `θ_{p, n, c}`-multiples vs `(c - 1)`. -/
theorem augmentation_quotSMulTop_rel {O : Type*} [CommRing O] (p : ℕ) (n : ℕ) (c : O)
    (y₁ y₂ : O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)})
    (h : (twistedOmegaSeries p n c •
      (⊤ : Submodule O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)}))).quotientRel y₁ y₂) :
    (Submodule.Quotient.mk (augmentationQuotientEquiv O y₁) : QuotSMulTop (c - 1) O) =
      Submodule.Quotient.mk (augmentationQuotientEquiv O y₂) := by
  rw [Submodule.quotientRel_def, Submodule.mem_smul_pointwise_iff_exists] at h
  obtain ⟨y, _, hy⟩ := h
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Submodule.Quotient.eq, ← map_sub, ← hy, mk_smul_eq_mk_mul, augmentationQuotientEquiv_mk,
    map_mul, constantCoeff_twistedOmegaSeries]
  exact Submodule.smul_mem_pointwise_smul g.constantCoeff (c - 1) ⊤ trivial

/-- Forward `O`-linear map `(O⟦X⟧ ⧸ (X)) / θ_{p, n, c} →ₗ[O] O / (c - 1)` induced by
`augmentationQuotientEquiv`. -/
noncomputable def quotSMulTopTwistedOmegaAugmentationFwd {O : Type*} [CommRing O]
    (p : ℕ) (n : ℕ) (c : O) :
    QuotSMulTop (twistedOmegaSeries p n c) (O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)}) →ₗ[O]
      QuotSMulTop (c - 1) O where
  toFun q := Quotient.liftOn' q
    (fun y ↦ (Submodule.Quotient.mk (augmentationQuotientEquiv O y) : QuotSMulTop (c - 1) O))
    (augmentation_quotSMulTop_rel p n c)
  map_add' q₁ q₂ := by
    refine Submodule.Quotient.induction_on _ q₁ fun y₁ ↦
      Submodule.Quotient.induction_on _ q₂ fun y₂ ↦ ?_
    rw [← Submodule.Quotient.mk_add]
    change Submodule.Quotient.mk (augmentationQuotientEquiv O (y₁ + y₂)) =
      Submodule.Quotient.mk (augmentationQuotientEquiv O y₁) +
        Submodule.Quotient.mk (augmentationQuotientEquiv O y₂)
    rw [map_add, Submodule.Quotient.mk_add]
  map_smul' r q := by
    refine Submodule.Quotient.induction_on _ q fun y ↦ ?_
    rw [← Submodule.Quotient.mk_smul]
    change Submodule.Quotient.mk (augmentationQuotientEquiv O (r • y)) =
      r • Submodule.Quotient.mk (augmentationQuotientEquiv O y)
    rw [map_smul, Submodule.Quotient.mk_smul]

/-- Inverse `O`-linear map `O / (c - 1) →ₗ[O] (O⟦X⟧ ⧸ (X)) / θ_{p, n, c}` induced by
`(augmentationQuotientEquiv O).symm`. -/
noncomputable def quotSMulTopTwistedOmegaAugmentationInv {O : Type*} [CommRing O]
    (p : ℕ) (n : ℕ) (c : O) :
    QuotSMulTop (c - 1) O →ₗ[O]
      QuotSMulTop (twistedOmegaSeries p n c) (O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)}) :=
  Submodule.liftQ ((c - 1) • (⊤ : Submodule O O))
    { toFun := fun a ↦ Submodule.Quotient.mk ((augmentationQuotientEquiv O).symm a)
      map_add' := fun a₁ a₂ ↦ by rw [map_add, Submodule.Quotient.mk_add]
      map_smul' := fun r a ↦ by
        rw [map_smul, Submodule.Quotient.mk_smul]
        rfl }
    (fun a ha ↦ by
      rw [Submodule.mem_smul_pointwise_iff_exists] at ha
      obtain ⟨b, _, rfl⟩ := ha
      rw [LinearMap.mem_ker]
      change (Submodule.Quotient.mk ((augmentationQuotientEquiv O).symm ((c - 1) • b)) :
        QuotSMulTop (twistedOmegaSeries p n c) _) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have hsymm : (augmentationQuotientEquiv O).symm ((c - 1) • b) =
          twistedOmegaSeries p n c •
            Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : O⟦X⟧)}) (PowerSeries.C b) := by
        apply (augmentationQuotientEquiv O).injective
        rw [LinearEquiv.apply_symm_apply, mk_smul_eq_mk_mul, augmentationQuotientEquiv_mk,
          map_mul, constantCoeff_twistedOmegaSeries, PowerSeries.constantCoeff_C, smul_eq_mul]
      rw [hsymm]
      exact Submodule.smul_mem_pointwise_smul _ _ ⊤ trivial)

/-- **Rank-one Tate line coinvariant identification**
`(O⟦X⟧ ⧸ (X)) / θ_{p, n, c} ≃ₗ[O] O / (c - 1)`. -/
noncomputable def quotSMulTopTwistedOmegaAugmentationEquiv {O : Type*} [CommRing O]
    (p : ℕ) (n : ℕ) (c : O) :
    QuotSMulTop (twistedOmegaSeries p n c) (O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)}) ≃ₗ[O]
      QuotSMulTop (c - 1) O :=
  LinearEquiv.ofLinearMap
    (quotSMulTopTwistedOmegaAugmentationFwd p n c)
    (quotSMulTopTwistedOmegaAugmentationInv p n c)
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun a ↦ by
      change quotSMulTopTwistedOmegaAugmentationFwd p n c
        (Submodule.Quotient.mk ((augmentationQuotientEquiv O).symm a)) = Submodule.Quotient.mk a
      change Submodule.Quotient.mk
        (augmentationQuotientEquiv O ((augmentationQuotientEquiv O).symm a)) =
        Submodule.Quotient.mk a
      rw [LinearEquiv.apply_symm_apply])
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun y ↦ by
      change quotSMulTopTwistedOmegaAugmentationInv p n c
        (Submodule.Quotient.mk (augmentationQuotientEquiv O y)) = Submodule.Quotient.mk y
      change Submodule.Quotient.mk
        ((augmentationQuotientEquiv O).symm (augmentationQuotientEquiv O y)) =
        Submodule.Quotient.mk y
      rw [LinearEquiv.symm_apply_apply])

/-- Over a domain `O`, `(c - 1)`-torsion on `O` vanishes if and only if `c ≠ 1`. -/
theorem torsionBy_sub_one_eq_bot_iff {O : Type*} [CommRing O] [IsDomain O] (c : O) :
    Submodule.torsionBy O O (c - 1) = ⊥ ↔ c ≠ 1 := by
  rw [eq_bot_iff]
  constructor
  · intro h hc
    subst hc
    have h1 : (1 : O) ∈ Submodule.torsionBy O O ((1 : O) - 1) := by
      rw [Submodule.mem_torsionBy_iff, sub_self, zero_smul]
    exact one_ne_zero ((Submodule.mem_bot O).mp (h h1))
  · intro hc x hx
    rw [Submodule.mem_torsionBy_iff, smul_eq_mul, mul_eq_zero] at hx
    exact (Submodule.mem_bot O).mpr (hx.resolve_left (sub_ne_zero.mpr hc))

/-- Over a domain `O`, `θ_{p, n, c}`-torsion on `O⟦X⟧ ⧸ (X)` vanishes if and only if `c ≠ 1`. -/
theorem torsionBy_twistedOmegaSeries_augmentation_eq_bot_iff {O : Type*} [CommRing O] [IsDomain O]
    (p : ℕ) (n : ℕ) (c : O) :
    Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)})
      (twistedOmegaSeries p n c) = ⊥ ↔ c ≠ 1 := by
  rw [eq_bot_iff]
  constructor
  · intro hbot hc
    subst hc
    have hmem : Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : O⟦X⟧)}) 1 ∈
        Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)})
          (twistedOmegaSeries p n (1 : O)) := by
      rw [Submodule.mem_torsionBy_iff, mk_smul_eq_mk_mul]
      apply (augmentationQuotientEquiv O).injective
      rw [augmentationQuotientEquiv_mk, map_zero, mul_one, constantCoeff_twistedOmegaSeries,
        sub_self]
    have h0 : Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : O⟦X⟧)}) 1 = 0 :=
      (Submodule.mem_bot O⟦X⟧).mp (hbot hmem)
    have h10 := congrArg (augmentationQuotientEquiv O) h0
    rw [augmentationQuotientEquiv_mk, map_one, map_zero] at h10
    exact one_ne_zero h10
  · intro hc y hy
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Submodule.mem_torsionBy_iff, mk_smul_eq_mk_mul] at hy
    have hmul := congrArg (augmentationQuotientEquiv O) hy
    rw [augmentationQuotientEquiv_mk, map_zero, map_mul, constantCoeff_twistedOmegaSeries,
      mul_eq_zero] at hmul
    have hy0 : Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : O⟦X⟧)}) g = 0 := by
      apply (augmentationQuotientEquiv O).injective
      rw [augmentationQuotientEquiv_mk, map_zero, hmul.resolve_left (sub_ne_zero.mpr hc)]
    exact (Submodule.mem_bot O⟦X⟧).mpr hy0

/-- Over a DVR `O` with finite residue field, `O / (c - 1) O` is finite if and only if `c ≠ 1`. -/
theorem finite_quotSMulTop_sub_one_iff {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (ResidueField O)] (c : O) :
    Finite (QuotSMulTop (c - 1) O) ↔ c ≠ 1 := by
  rw [(quotSMulTopRingEquivIdealQuotient (c - 1)).toEquiv.finite_iff]
  constructor
  · intro hfin hc
    subst hc
    rw [sub_self, Ideal.span_singleton_zero] at hfin
    have hfinO : Finite O := Finite.of_equiv _ (RingEquiv.quotientBot O).toEquiv
    exact not_finite O
  · intro hc
    exact Ring.HasFiniteQuotients.finiteQuotient
      (Ideal.span_singleton_eq_bot.not.mpr (sub_ne_zero.mpr hc))

/-- At `c = 1`, the untwisted rank-one coinvariant quotient `O / ((1 - 1) • O)` over a DVR is
infinite. -/
theorem infinite_quotSMulTop_sub_one_self (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] :
    Infinite (QuotSMulTop ((1 : O) - 1) O) := by
  let e := quotSMulTopRingEquivIdealQuotient ((1 : O) - 1)
  refine Infinite.of_injective (fun a : O ↦ e.symm (Ideal.Quotient.mk _ a)) fun a₁ a₂ h ↦ ?_
  have hmk := e.symm.injective h
  rwa [Ideal.Quotient.eq, sub_self, Ideal.span_singleton_zero, Ideal.mem_bot, sub_eq_zero] at hmk

/-- **Rank-one Tate line exact valuation cardinality** `Nat.card (O / (c - 1) O) = q ^ v_O(c - 1)`
for `c ≠ 1`. -/
theorem exists_natCard_quotSMulTop_sub_one {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {c : O} (hc : c ≠ 1) :
    ∃ v : ℕ, IsDiscreteValuationRing.addVal O (c - 1) = v ∧
      Nat.card (QuotSMulTop (c - 1) O) = Nat.card (ResidueField O) ^ v := by
  obtain ⟨v, hv_val, hv_card⟩ := natCard_quotient_span_dvr_of_ne_zero (sub_ne_zero.mpr hc)
  refine ⟨v, hv_val, ?_⟩
  rw [Nat.card_congr (quotSMulTopRingEquivIdealQuotient (c - 1)).toEquiv, hv_card]

/-- Over `ℤ_[p]`, for `c ≠ 1`, `ℤ_[p] / (c - 1) ℤ_[p]` has exact cardinality
`p ^ (c - 1).valuation`. -/
theorem natCard_quotSMulTop_sub_one_padicInt {p : ℕ} [Fact p.Prime] {c : ℤ_[p]} (hc : c ≠ 1) :
    Finite (QuotSMulTop (c - 1) ℤ_[p]) ∧
      Nat.card (QuotSMulTop (c - 1) ℤ_[p]) = p ^ (c - 1).valuation := by
  refine ⟨(finite_quotSMulTop_sub_one_iff c).mpr hc, ?_⟩
  rw [Nat.card_congr (quotSMulTopRingEquivIdealQuotient (c - 1)).toEquiv,
    PadicInt.natCard_quotient_span (sub_ne_zero.mpr hc)]

/-- **Finiteness criterion on `O⟦X⟧ ⧸ (X)`:** `(O⟦X⟧ ⧸ (X)) / θ_{p, n, c}` is finite iff `c ≠ 1`. -/
theorem finite_quotSMulTop_twistedOmegaSeries_augmentation_iff {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
    (p : ℕ) (n : ℕ) (c : O) :
    Finite (QuotSMulTop (twistedOmegaSeries p n c)
      (O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)})) ↔ c ≠ 1 := by
  rw [(quotSMulTopTwistedOmegaAugmentationEquiv p n c).toEquiv.finite_iff,
    finite_quotSMulTop_sub_one_iff]

/-- Exact valuation cardinality of `(O⟦X⟧ ⧸ (X)) / θ_{p, n, c}` over a DVR when `c ≠ 1`. -/
theorem exists_natCard_quotSMulTop_twistedOmegaSeries_augmentation {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) (n : ℕ) {c : O} (hc : c ≠ 1) :
    ∃ v : ℕ, IsDiscreteValuationRing.addVal O (c - 1) = v ∧
      Nat.card (QuotSMulTop (twistedOmegaSeries p n c)
        (O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)})) = Nat.card (ResidueField O) ^ v := by
  obtain ⟨v, hv, hcard⟩ := exists_natCard_quotSMulTop_sub_one hc
  refine ⟨v, hv, ?_⟩
  rw [Nat.card_congr (quotSMulTopTwistedOmegaAugmentationEquiv p n c).toEquiv, hcard]

end RankOneTateLine

end FreeAndTateLineDichotomy

/-! ### 4. Explicit Free vs. Tate-Line Realizations over `ℤ_[3]⟦X⟧` -/

section PadicThreeFreeAndTateLine

/-- Lifting-the-exponent valuation `v_3(4 ^ (3 ^ n) - 1) = n + 1` for every `n : ℕ`. -/
theorem padicValNat_three_four_pow_sub_one (n : ℕ) :
    padicValNat 3 (4 ^ (3 ^ n) - 1) = n + 1 := by
  have hprime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hodd3 : Odd 3 := by decide
  have h := Nat.multiplicity_pow_sub_pow hodd3 (x := 4) (y := 1) (by decide) (by decide)
    (by decide) (pow_ne_zero n (by decide : (3 : ℕ) ≠ 0))
  have h41 : 4 - 1 = 3 := rfl
  rw [one_pow, h41, Nat.Prime.multiplicity_self, Nat.multiplicity_prime_pow] at h
  rw [Nat.padicValNat_def, h, add_comm]

/-- In `ℤ_[3]`, `4` is a unit satisfying `4 - 1 ∈ maximalIdeal ℤ_[3]`. -/
theorem isUnit_four_and_sub_one_mem_maximalIdeal_padicInt_three :
    IsUnit (4 : ℤ_[3]) ∧ (4 : ℤ_[3]) - 1 ∈ maximalIdeal ℤ_[3] := by
  have hprime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmem3 : (3 : ℤ_[3]) ∈ maximalIdeal ℤ_[3] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  have h41 : (4 : ℤ_[3]) - 1 = 3 := by norm_num
  have hsub : (4 : ℤ_[3]) - 1 ∈ maximalIdeal ℤ_[3] := h41 ▸ hmem3
  have hnot : (4 : ℤ_[3]) ∉ maximalIdeal ℤ_[3] := fun h4 ↦ by
    have h1 : (1 : ℤ_[3]) ∈ maximalIdeal ℤ_[3] := by
      have hd := (maximalIdeal ℤ_[3]).sub_mem h4 hmem3
      have h43 : (4 : ℤ_[3]) - 3 = 1 := by norm_num
      rwa [h43] at hd
    exact (Ideal.ne_top_iff_one _).mp (IsLocalRing.maximalIdeal.isMaximal ℤ_[3]).ne_top h1
  exact ⟨IsLocalRing.notMem_maximalIdeal.mp hnot, hsub⟩

/-- **Explicit free twisted coinvariant realization over `ℤ_[3]⟦X⟧`:** for `r ≥ 1` and `n : ℕ`,
`(Fin r → ℤ_[3]⟦X⟧) / θ_{3, n, 4 ^ (3 ^ n)}` is free over `ℤ_[3]` of rank `r * 3 ^ n` and
infinite. -/
theorem padicInt_three_free_twisted_coinvariant_rank {r : ℕ} (hr : 0 < r) (n : ℕ) :
    let c := (4 : ℤ_[3]) ^ (3 ^ n)
    Module.Free ℤ_[3] (QuotSMulTop (twistedOmegaSeries 3 n c) (Fin r → ℤ_[3]⟦X⟧)) ∧
      Module.finrank ℤ_[3] (QuotSMulTop (twistedOmegaSeries 3 n c) (Fin r → ℤ_[3]⟦X⟧)) =
        r * 3 ^ n ∧
      Infinite (QuotSMulTop (twistedOmegaSeries 3 n c) (Fin r → ℤ_[3]⟦X⟧)) := by
  have hprime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro c
  obtain ⟨hu4, hsub4⟩ := isUnit_four_and_sub_one_mem_maximalIdeal_padicInt_three
  set u : ℤ_[3]ˣ := hu4.unit ^ (3 ^ n)
  have hu_val : (u : ℤ_[3]) = c := by
    simp only [u, c, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  have hu_mem : (u : ℤ_[3]) - 1 ∈ maximalIdeal ℤ_[3] := by
    refine unit_pow_sub_one_mem ?_ (3 ^ n)
    rwa [IsUnit.unit_spec]
  have hp3 : (3 : ℤ_[3]) ∈ maximalIdeal ℤ_[3] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  rw [← hu_val]
  exact ⟨free_quotSMulTop_twistedOmegaSeries_pi hp3 r n hu_mem,
    finrank_quotSMulTop_twistedOmegaSeries_pi hp3 r n hu_mem,
    infinite_quotSMulTop_twistedOmegaSeries_pi hp3 hr n hu_mem⟩

/-- **Explicit rank-one Tate-line realization over `ℤ_[3]⟦X⟧`:** on `L₀ = ℤ_[3]⟦X⟧ ⧸ (X)`,
`L₀ / θ_{3, n, 1} L₀` is infinite with `L₀[θ_{3, n, 1}] = ⊤ ≠ ⊥`, whereas at `c = 4 ^ (3 ^ n)`
one has `L₀[θ_{3, n, c}] = ⊥` and `Nat.card (L₀ / θ_{3, n, c} L₀) = 3 ^ (n + 1)`. -/
theorem padicInt_three_tate_line_dichotomy (n : ℕ) :
    let L₀ := ℤ_[3]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[3]⟦X⟧)}
    let c := (4 : ℤ_[3]) ^ (3 ^ n)
    Submodule.torsionBy ℤ_[3]⟦X⟧ L₀ (twistedOmegaSeries 3 n (1 : ℤ_[3])) = ⊤ ∧
      Submodule.torsionBy ℤ_[3]⟦X⟧ L₀ (twistedOmegaSeries 3 n (1 : ℤ_[3])) ≠ ⊥ ∧
      Infinite (QuotSMulTop (twistedOmegaSeries 3 n (1 : ℤ_[3])) L₀) ∧
      Submodule.torsionBy ℤ_[3]⟦X⟧ L₀ (twistedOmegaSeries 3 n c) = ⊥ ∧
      Finite (QuotSMulTop (twistedOmegaSeries 3 n c) L₀) ∧
      Nat.card (QuotSMulTop (twistedOmegaSeries 3 n c) L₀) = 3 ^ (n + 1) := by
  have hprime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro L₀ c
  have hmk_zero : Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℤ_[3]⟦X⟧)})
      (twistedOmegaSeries 3 n (1 : ℤ_[3])) = 0 := by
    apply (augmentationQuotientEquiv ℤ_[3]).injective
    rw [augmentationQuotientEquiv_mk, map_zero, constantCoeff_twistedOmegaSeries, sub_self]
  have htors_top : Submodule.torsionBy ℤ_[3]⟦X⟧ L₀ (twistedOmegaSeries 3 n (1 : ℤ_[3])) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Submodule.mem_torsionBy_iff]
    change Ideal.Quotient.mk _ (twistedOmegaSeries 3 n (1 : ℤ_[3]) * g) = 0
    rw [map_mul, hmk_zero, zero_mul]
  have htors_ne_bot :
      Submodule.torsionBy ℤ_[3]⟦X⟧ L₀ (twistedOmegaSeries 3 n (1 : ℤ_[3])) ≠ ⊥ :=
    (torsionBy_twistedOmegaSeries_augmentation_eq_bot_iff 3 n (1 : ℤ_[3])).not.mpr (not_not.mpr rfl)
  have hinf : Infinite (QuotSMulTop (twistedOmegaSeries 3 n (1 : ℤ_[3])) L₀) := by
    let e := quotSMulTopTwistedOmegaAugmentationEquiv 3 n (1 : ℤ_[3])
    have hinfZ := infinite_quotSMulTop_sub_one_self ℤ_[3]
    exact Infinite.of_injective e.symm e.symm.injective
  have hpos : 0 < 4 ^ (3 ^ n) - 1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow (pow_ne_zero n (by decide : (3 : ℕ) ≠ 0)) (by decide))
  have hc_sub : c - 1 = ((4 ^ (3 ^ n) - 1 : ℕ) : ℤ_[3]) := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
    simp [c]
  have hc_ne : c ≠ 1 := sub_ne_zero.mp (hc_sub ▸ Nat.cast_ne_zero.mpr hpos.ne')
  refine ⟨htors_top, htors_ne_bot, hinf,
    (torsionBy_twistedOmegaSeries_augmentation_eq_bot_iff 3 n c).mpr hc_ne,
    (finite_quotSMulTop_twistedOmegaSeries_augmentation_iff 3 n c).mpr hc_ne, ?_⟩
  rw [Nat.card_congr (quotSMulTopTwistedOmegaAugmentationEquiv 3 n c).toEquiv,
    (natCard_quotSMulTop_sub_one_padicInt hc_ne).2, hc_sub,
    PadicInt.valuation_natCast, padicValNat_three_four_pow_sub_one n]

end PadicThreeFreeAndTateLine

end EtaleCohomology.TowerDescent
