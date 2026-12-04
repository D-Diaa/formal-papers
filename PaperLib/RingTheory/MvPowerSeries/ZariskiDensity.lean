module

public import Mathlib.RingTheory.PowerSeries.Evaluation
public import TauCeti.RingTheory.Huber.Padic.Basic
public import TauCeti.RingTheory.MvPowerSeries.Evaluation

import Mathlib.RingTheory.MvPowerSeries.Equiv
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing

/-!
# Zariski Density for Multivariate Power Series and Reduced Integral Extensions

This module develops Zariski density theorems for one- and two-variable formal power series rings
over the `p`-adic integers `ℤ_[p]`, together with general commutative-algebra lifting, reducedness,
and diagonal-embedding criteria for integral algebras over arbitrary domains:

* **One-variable `p`-adic evaluation and Weierstrass identity principle**: For a prime `p` and
  `a ∈ IsLocalRing.maximalIdeal ℤ_[p]`, we construct the continuous `ℤ_[p]`-algebra evaluation
  homomorphism `PowerSeries.evalAtPadic` sending `X ↦ a` (built directly on Mathlib's
  `PowerSeries.aeval` and `TauCeti.Huber.PadicInt.isAdic_maximalIdeal`). Via Weierstrass
  preparation with a uniformiser power (`TauCeti.RingTheory.PowerSeries.Weierstrass`), every
  nonzero `f : PowerSeries ℤ_[p]` has only finitely many zeros in `IsLocalRing.maximalIdeal ℤ_[p]`
  (`PowerSeries.finite_zeros_in_maximalIdeal_padicInt`), and consequently does not vanish
  identically on any infinite subset of the maximal ideal
  (`PowerSeries.exists_evalAtPadic_ne_zero_of_infinite`).
* **Two-variable `p`-adic evaluation and triangular Zariski density**: For
  `a₁, a₂ ∈ IsLocalRing.maximalIdeal ℤ_[p]`, we define the continuous `ℤ_[p]`-algebra evaluation
  homomorphism `MvPowerSeries.evalAtPadicPair : MvPowerSeries (Fin 2) ℤ_[p] →ₐ[ℤ_[p]] ℤ_[p]`
  sending `X 0 ↦ a₁` and `X 1 ↦ a₂`, together with its prime kernel
  `MvPowerSeries.evalPairPrime`. For any weight set `W : Set (ℕ × ℕ)` whose second-coordinate
  fibers are infinite for infinitely many `k₂` (verified in particular for tempered arithmetic
  progressions `{(k₁, k₂) | k₁ > k₂ > 3 ∧ k₁ ≡ a [MOD m] ∧ k₂ ≡ b [MOD m]}` with `m ≥ 1`) and
  any `u : ℤ_[p]` with `u - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p]` and injective powers `k ↦ u ^ k`
  (verified for `u = 1 + (p : ℤ_[p])`), every nonzero `f : MvPowerSeries (Fin 2) ℤ_[p]` avoids
  `evalPairPrime (u ^ k₁ - 1) (u ^ k₂ - 1)` for some `(k₁, k₂) ∈ W`
  (`MvPowerSeries.exists_evalAtPadicPair_ne_zero_of_infinite_fibers`), yielding
  `⨅ w ∈ W, evalPairPrime ... = ⊥` (`MvPowerSeries.iInf_evalPairPrime_eq_bot`). We also record
  the sharpness counterexample at `θ = 0` showing that the nonzeroness hypothesis cannot be omitted.
* **Lifting Zariski density, reducedness, and diagonal embeddings**: Over an arbitrary commutative
  integral domain `Λ` and a reduced integral `Λ`-algebra `R` whose minimal primes contract to `⊥`
  in `Λ`, any Zariski-dense set `S : Set (Ideal Λ)` of prime ideals (meaning `⨅ P ∈ S, P = ⊥`)
  lifts to a Zariski-dense set `{𝔭 : Ideal R | 𝔭.IsPrime ∧ 𝔭.comap (algebraMap Λ R) ∈ S}` in `R`
  (`Ideal.exists_prime_notMem_of_iInf_eq_bot`, `Ideal.iInf_primes_over_eq_bot`), with an immediate
  injectivity criterion for the diagonal map `R →+* ∀ 𝔭 : S_R, R ⧸ 𝔭.1`
  (`Ideal.piQuotientMk_injective_of_iInf_eq_bot`). Finally, if a ring `R` embeds into
  `Matrix ι ι Λ` (or `Module.End Λ F` for a finite free `Λ`-module `F`) and its reduction modulo
  each `P ∈ S` has trivial nilradical, then `R` is reduced
  (`Matrix.isReduced_of_forall_isNilpotent_map_eq_zero`,
  `Module.End.isReduced_of_forall_isNilpotent_map_eq_zero`).

## Main declarations

* `PowerSeries.evalAtPadic`, `PowerSeries.evalAtPadic_def`, `PowerSeries.evalAtPadic_X`,
  `PowerSeries.evalAtPadic_C`, `PowerSeries.evalAtPadic_coe`,
  `PowerSeries.continuous_evalAtPadic`, `PowerSeries.finite_zeros_in_maximalIdeal_padicInt`,
  `PowerSeries.exists_evalAtPadic_ne_zero_of_infinite`
* `MvPowerSeries.evalAtPadicPair`, `MvPowerSeries.evalAtPadicPair_def`,
  `MvPowerSeries.evalAtPadicPair_X_zero`, `MvPowerSeries.evalAtPadicPair_X_one`,
  `MvPowerSeries.evalAtPadicPair_C`, `MvPowerSeries.continuous_evalAtPadicPair`,
  `MvPowerSeries.evalPairPrime`, `MvPowerSeries.evalPairPrime_def`,
  `MvPowerSeries.mem_evalPairPrime_iff`, `MvPowerSeries.isPrime_evalPairPrime`,
  `MvPowerSeries.pow_injective_one_add_prime_padicInt`,
  `MvPowerSeries.pow_sub_one_mem_maximalIdeal_padicInt`,
  `MvPowerSeries.temperedWeightSet`, `MvPowerSeries.infinite_fibers_temperedWeightSet`,
  `MvPowerSeries.exists_evalAtPadicPair_ne_zero_of_infinite_fibers`,
  `MvPowerSeries.iInf_evalPairPrime_eq_bot`, `MvPowerSeries.iInf_evalPairPrime_tempered_eq_bot`,
  `MvPowerSeries.zero_mem_every_prime`
* `Ideal.iInf_eq_bot_iff_forall_ne_zero_exists_notMem`,
  `Ideal.exists_prime_notMem_of_iInf_eq_bot`, `Ideal.iInf_primes_over_eq_bot`,
  `Ideal.piQuotientMk_injective_of_iInf_eq_bot`,
  `Matrix.isReduced_of_forall_isNilpotent_map_eq_zero`,
  `Matrix.isReduced_of_forall_isReduced_range_map`,
  `Module.End.isReduced_of_forall_isNilpotent_map_eq_zero`
-/

public section

/-! ### One-variable `p`-adic evaluation and Weierstrass identity principle -/

namespace PowerSeries

open scoped WithPiTopology

section PadicEval

variable {p : ℕ} [Fact p.Prime]

/-- The continuous `ℤ_[p]`-algebra evaluation homomorphism `PowerSeries ℤ_[p] →ₐ[ℤ_[p]] ℤ_[p]`
sending `X` to `a`, defined for every `a ∈ IsLocalRing.maximalIdeal ℤ_[p]`. -/
noncomputable def evalAtPadic (a : ℤ_[p]) (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    PowerSeries ℤ_[p] →ₐ[ℤ_[p]] ℤ_[p] :=
  PowerSeries.aeval (TauCeti.Huber.PadicInt.isAdic_maximalIdeal.isTopologicallyNilpotent_of_mem ha)

/-- Explicit unfolding of `PowerSeries.evalAtPadic` as `PowerSeries.aeval`. -/
theorem evalAtPadic_def (a : ℤ_[p]) (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    evalAtPadic a ha = PowerSeries.aeval
      (TauCeti.Huber.PadicInt.isAdic_maximalIdeal.isTopologicallyNilpotent_of_mem ha) := by rfl

/-- Evaluating `X` via `PowerSeries.evalAtPadic a ha` yields `a`. -/
@[simp, grind =]
theorem evalAtPadic_X (a : ℤ_[p]) (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    evalAtPadic a ha PowerSeries.X = a :=
  PowerSeries.aeval_X
    (TauCeti.Huber.PadicInt.isAdic_maximalIdeal.isTopologicallyNilpotent_of_mem ha)

/-- Evaluating a constant series `C r` via `PowerSeries.evalAtPadic a ha` yields `r`. -/
@[simp, grind =]
theorem evalAtPadic_C (a : ℤ_[p]) (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) (r : ℤ_[p]) :
    evalAtPadic a ha (PowerSeries.C r) = r := by
  rw [evalAtPadic_def, PowerSeries.aeval_C]
  rfl

/-- On a polynomial `P : Polynomial ℤ_[p]`, `PowerSeries.evalAtPadic a ha` agrees with
polynomial evaluation `Polynomial.eval a P`. -/
@[simp, grind =]
theorem evalAtPadic_coe (a : ℤ_[p]) (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p])
    (P : Polynomial ℤ_[p]) :
    evalAtPadic a ha (P : PowerSeries ℤ_[p]) = P.eval a := by
  rw [evalAtPadic_def, PowerSeries.aeval_coe, Polynomial.aeval_def]
  exact Polynomial.eval₂_id

/-- `PowerSeries.evalAtPadic a ha` is continuous for the product topology on `PowerSeries ℤ_[p]`
and the `p`-adic topology on `ℤ_[p]`. -/
theorem continuous_evalAtPadic (a : ℤ_[p]) (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    Continuous (evalAtPadic a ha) :=
  PowerSeries.continuous_aeval
    (TauCeti.Huber.PadicInt.isAdic_maximalIdeal.isTopologicallyNilpotent_of_mem ha)

/-- **Weierstrass finiteness of zeros in the maximal ideal of `ℤ_[p]`**: every nonzero formal
power series `f : PowerSeries ℤ_[p]` has only finitely many zeros in
`IsLocalRing.maximalIdeal ℤ_[p]`. -/
theorem finite_zeros_in_maximalIdeal_padicInt {f : PowerSeries ℤ_[p]} (hf : f ≠ 0) :
    {a : ℤ_[p] | ∃ ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p], evalAtPadic a ha f = 0}.Finite := by
  classical
  have hpi : Irreducible (p : ℤ_[p]) := PadicInt.prime_p.irreducible
  obtain ⟨m, P, u, -, -, hPdist, hfac⟩ := exists_pow_mul_distinguished_mul_unit hpi hf
  have hP0 : P ≠ 0 := hPdist.monic.ne_zero
  have hsub :
      {a : ℤ_[p] | ∃ ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p], evalAtPadic a ha f = 0} ⊆
        (P.roots.toFinset : Set ℤ_[p]) := by
    rintro a ⟨ha, hfa⟩
    rw [hfac, map_mul, map_mul, evalAtPadic_C, evalAtPadic_coe] at hfa
    have hpm : (p : ℤ_[p]) ^ m ≠ 0 := pow_ne_zero m hpi.ne_zero
    have hu : IsUnit (evalAtPadic a ha (u : PowerSeries ℤ_[p])) :=
      u.isUnit.map (evalAtPadic a ha).toRingHom
    have hPa : P.eval a = 0 := by
      rcases mul_eq_zero.mp hfa with hleft | hPa
      · rcases mul_eq_zero.mp hleft with hp0 | hu0
        · exact absurd hp0 hpm
        · exact absurd hu0 hu.ne_zero
      · exact hPa
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr hPa))
  exact P.roots.toFinset.finite_toSet.subset hsub

/-- **One-variable `p`-adic identity principle**: for any infinite subset
`A ⊆ IsLocalRing.maximalIdeal ℤ_[p]` and any nonzero `f : PowerSeries ℤ_[p]`, there exists
`a ∈ A` at which `evalAtPadic a _ f ≠ 0`. -/
theorem exists_evalAtPadic_ne_zero_of_infinite {A : Set ℤ_[p]}
    (hA : A.Infinite) (hA_mem : ∀ a ∈ A, a ∈ IsLocalRing.maximalIdeal ℤ_[p])
    {f : PowerSeries ℤ_[p]} (hf : f ≠ 0) :
    ∃ a, ∃ ha : a ∈ A, evalAtPadic a (hA_mem a ha) f ≠ 0 := by
  by_contra hall
  push Not at hall
  have hsub :
      A ⊆ {a : ℤ_[p] | ∃ ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p], evalAtPadic a ha f = 0} :=
    fun a ha ↦ ⟨hA_mem a ha, hall a ha⟩
  exact hA ((finite_zeros_in_maximalIdeal_padicInt hf).subset hsub)

end PadicEval

end PowerSeries

/-! ### Two-variable `p`-adic evaluation and triangular Zariski density -/

namespace MvPowerSeries

open scoped WithPiTopology

section PadicPairEval

variable {p : ℕ} [Fact p.Prime]

/-- The continuous `ℤ_[p]`-algebra evaluation homomorphism
`MvPowerSeries (Fin 2) ℤ_[p] →ₐ[ℤ_[p]] ℤ_[p]` sending `X 0 ↦ a₁` and `X 1 ↦ a₂`, for any
`a₁, a₂ ∈ IsLocalRing.maximalIdeal ℤ_[p]`. -/
noncomputable def evalAtPadicPair (a₁ a₂ : ℤ_[p])
    (h₁ : a₁ ∈ IsLocalRing.maximalIdeal ℤ_[p]) (h₂ : a₂ ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    MvPowerSeries (Fin 2) ℤ_[p] →ₐ[ℤ_[p]] ℤ_[p] :=
  MvPowerSeries.aeval (hasEval_finTwo
    (TauCeti.Huber.PadicInt.isAdic_maximalIdeal.isTopologicallyNilpotent_of_mem h₁)
    (TauCeti.Huber.PadicInt.isAdic_maximalIdeal.isTopologicallyNilpotent_of_mem h₂))

/-- Explicit unfolding of `MvPowerSeries.evalAtPadicPair` as `MvPowerSeries.aeval`. -/
theorem evalAtPadicPair_def (a₁ a₂ : ℤ_[p])
    (h₁ : a₁ ∈ IsLocalRing.maximalIdeal ℤ_[p]) (h₂ : a₂ ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    evalAtPadicPair a₁ a₂ h₁ h₂ =
      MvPowerSeries.aeval (hasEval_finTwo
        (TauCeti.Huber.PadicInt.isAdic_maximalIdeal.isTopologicallyNilpotent_of_mem h₁)
        (TauCeti.Huber.PadicInt.isAdic_maximalIdeal.isTopologicallyNilpotent_of_mem h₂)) := by rfl

/-- Evaluating `X 0` via `MvPowerSeries.evalAtPadicPair a₁ a₂ h₁ h₂` yields `a₁`. -/
@[simp, grind =]
theorem evalAtPadicPair_X_zero (a₁ a₂ : ℤ_[p])
    (h₁ : a₁ ∈ IsLocalRing.maximalIdeal ℤ_[p]) (h₂ : a₂ ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    evalAtPadicPair a₁ a₂ h₁ h₂ (MvPowerSeries.X 0) = a₁ := by
  rw [evalAtPadicPair_def, MvPowerSeries.coe_aeval, MvPowerSeries.eval₂_X]
  rfl

/-- Evaluating `X 1` via `MvPowerSeries.evalAtPadicPair a₁ a₂ h₁ h₂` yields `a₂`. -/
@[simp, grind =]
theorem evalAtPadicPair_X_one (a₁ a₂ : ℤ_[p])
    (h₁ : a₁ ∈ IsLocalRing.maximalIdeal ℤ_[p]) (h₂ : a₂ ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    evalAtPadicPair a₁ a₂ h₁ h₂ (MvPowerSeries.X 1) = a₂ := by
  rw [evalAtPadicPair_def, MvPowerSeries.coe_aeval, MvPowerSeries.eval₂_X]
  rfl

/-- Evaluating a constant series `C r` via `MvPowerSeries.evalAtPadicPair a₁ a₂ h₁ h₂` yields
`r`. -/
@[simp, grind =]
theorem evalAtPadicPair_C (a₁ a₂ : ℤ_[p])
    (h₁ : a₁ ∈ IsLocalRing.maximalIdeal ℤ_[p]) (h₂ : a₂ ∈ IsLocalRing.maximalIdeal ℤ_[p])
    (r : ℤ_[p]) :
    evalAtPadicPair a₁ a₂ h₁ h₂ (MvPowerSeries.C r) = r := by
  rw [evalAtPadicPair_def, MvPowerSeries.coe_aeval, MvPowerSeries.eval₂_C]
  rfl

/-- `MvPowerSeries.evalAtPadicPair a₁ a₂ h₁ h₂` is continuous for the product topology on
`MvPowerSeries (Fin 2) ℤ_[p]` and the `p`-adic topology on `ℤ_[p]`. -/
theorem continuous_evalAtPadicPair (a₁ a₂ : ℤ_[p])
    (h₁ : a₁ ∈ IsLocalRing.maximalIdeal ℤ_[p]) (h₂ : a₂ ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    Continuous (evalAtPadicPair a₁ a₂ h₁ h₂) :=
  MvPowerSeries.continuous_aeval (hasEval_finTwo
    (TauCeti.Huber.PadicInt.isAdic_maximalIdeal.isTopologicallyNilpotent_of_mem h₁)
    (TauCeti.Huber.PadicInt.isAdic_maximalIdeal.isTopologicallyNilpotent_of_mem h₂))

/-- The kernel ideal of `MvPowerSeries.evalAtPadicPair a₁ a₂ h₁ h₂` in
`MvPowerSeries (Fin 2) ℤ_[p]`. -/
noncomputable def evalPairPrime (a₁ a₂ : ℤ_[p])
    (h₁ : a₁ ∈ IsLocalRing.maximalIdeal ℤ_[p]) (h₂ : a₂ ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    Ideal (MvPowerSeries (Fin 2) ℤ_[p]) :=
  RingHom.ker (evalAtPadicPair a₁ a₂ h₁ h₂).toRingHom

/-- Explicit kernel formula for `MvPowerSeries.evalPairPrime`. -/
theorem evalPairPrime_def (a₁ a₂ : ℤ_[p])
    (h₁ : a₁ ∈ IsLocalRing.maximalIdeal ℤ_[p]) (h₂ : a₂ ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    evalPairPrime a₁ a₂ h₁ h₂ = RingHom.ker (evalAtPadicPair a₁ a₂ h₁ h₂).toRingHom := by rfl

/-- A two-variable power series lies in `MvPowerSeries.evalPairPrime a₁ a₂ h₁ h₂` if and only if
its evaluation at `(a₁, a₂)` vanishes. -/
@[simp, grind =]
theorem mem_evalPairPrime_iff {a₁ a₂ : ℤ_[p]}
    (h₁ : a₁ ∈ IsLocalRing.maximalIdeal ℤ_[p]) (h₂ : a₂ ∈ IsLocalRing.maximalIdeal ℤ_[p])
    {f : MvPowerSeries (Fin 2) ℤ_[p]} :
    f ∈ evalPairPrime a₁ a₂ h₁ h₂ ↔ evalAtPadicPair a₁ a₂ h₁ h₂ f = 0 := Iff.rfl

/-- `MvPowerSeries.evalPairPrime a₁ a₂ h₁ h₂` is a prime ideal of
`MvPowerSeries (Fin 2) ℤ_[p]`, being the kernel of a homomorphism into the integral domain
`ℤ_[p]`. -/
theorem isPrime_evalPairPrime (a₁ a₂ : ℤ_[p])
    (h₁ : a₁ ∈ IsLocalRing.maximalIdeal ℤ_[p]) (h₂ : a₂ ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    (evalPairPrime a₁ a₂ h₁ h₂).IsPrime :=
  RingHom.ker_isPrime (evalAtPadicPair a₁ a₂ h₁ h₂).toRingHom

private def finOneEquivUnit : Fin 1 ≃ Unit where
  toFun _ := ()
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := rfl

/-- The iterated one-variable evaluation of `f : MvPowerSeries (Fin 2) ℤ_[p]` agrees with
two-variable evaluation `evalAtPadicPair a₁ a₂ h₁ h₂ f`: viewing `f` in
`PowerSeries (PowerSeries ℤ_[p])` via `finSuccEquiv` and `renameEquiv`, evaluating the inner
variable `X 1` at `a₂` and then the outer variable `X 0` at `a₁` gives
`evalAtPadicPair a₁ a₂ h₁ h₂ f`. -/
private lemma evalAtPadic_iterated_eq_evalAtPadicPair (a₁ a₂ : ℤ_[p])
    (h₁ : a₁ ∈ IsLocalRing.maximalIdeal ℤ_[p]) (h₂ : a₂ ∈ IsLocalRing.maximalIdeal ℤ_[p])
    (f : MvPowerSeries (Fin 2) ℤ_[p]) :
    let eInner : MvPowerSeries (Fin 1) ℤ_[p] ≃ₐ[ℤ_[p]] PowerSeries ℤ_[p] :=
      MvPowerSeries.renameEquiv ℤ_[p] finOneEquivUnit
    let φ₂ : MvPowerSeries (Fin 1) ℤ_[p] →ₐ[ℤ_[p]] ℤ_[p] :=
      (PowerSeries.evalAtPadic a₂ h₂).comp eInner.toAlgHom
    let ψ : MvPowerSeries (Fin 2) ℤ_[p] →ₐ[ℤ_[p]] ℤ_[p] :=
      (PowerSeries.evalAtPadic a₁ h₁).comp
        ((PowerSeries.mapAlgHom φ₂).comp (MvPowerSeries.finSuccEquiv ℤ_[p] 1).toAlgHom)
    ψ f = evalAtPadicPair a₁ a₂ h₁ h₂ f := by
  intro eInner φ₂ ψ
  suffices hcont : Continuous (ψ : MvPowerSeries (Fin 2) ℤ_[p] → ℤ_[p]) by
    have heq : ψ = evalAtPadicPair a₁ a₂ h₁ h₂ := by
      have huniq := MvPowerSeries.aeval_unique (ε := ψ) hcont
      rw [← huniq, evalAtPadicPair_def]
      congr 1
      funext s
      fin_cases s
      · change PowerSeries.evalAtPadic a₁ h₁
          (PowerSeries.map φ₂.toRingHom (MvPowerSeries.finSuccEquiv ℤ_[p] 1 (X 0))) = a₁
        simp
      · change PowerSeries.evalAtPadic a₁ h₁
          (PowerSeries.map φ₂.toRingHom (MvPowerSeries.finSuccEquiv ℤ_[p] 1 (X (Fin.succ 0)))) = a₂
        rw [MvPowerSeries.finSuccEquiv_X_succ, PowerSeries.map_C, PowerSeries.evalAtPadic_C]
        change PowerSeries.evalAtPadic a₂ h₂ (MvPowerSeries.rename finOneEquivUnit (X 0)) = a₂
        rw [MvPowerSeries.rename_X]
        exact PowerSeries.evalAtPadic_X a₂ h₂
    exact DFunLike.congr_fun heq f
  have h1 : Continuous (PowerSeries.evalAtPadic a₁ h₁) := PowerSeries.continuous_evalAtPadic a₁ h₁
  have hφ₂ : Continuous (φ₂ : MvPowerSeries (Fin 1) ℤ_[p] → ℤ_[p]) := by
    refine (PowerSeries.continuous_evalAtPadic a₂ h₂).comp ?_
    refine continuous_pi fun d ↦ ?_
    have hcoeff : ∀ g : MvPowerSeries (Fin 1) ℤ_[p],
        eInner g d = MvPowerSeries.coeff (Finsupp.embDomain finOneEquivUnit.symm.toEmbedding d) g :=
      fun g ↦ by
        have h := MvPowerSeries.coeff_embDomain_rename finOneEquivUnit.toEmbedding g
          (Finsupp.embDomain finOneEquivUnit.symm.toEmbedding d)
        have hd : Finsupp.embDomain finOneEquivUnit.toEmbedding
            (Finsupp.embDomain finOneEquivUnit.symm.toEmbedding d) = d := by
          rw [Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain,
            ← Finsupp.mapDomain_comp]
          have hid : (finOneEquivUnit.toEmbedding ∘ finOneEquivUnit.symm.toEmbedding) = id := by
            funext u
            exact finOneEquivUnit.apply_symm_apply u
          rw [hid, Finsupp.mapDomain_id]
        rw [hd] at h
        exact h
    exact (MvPowerSeries.WithPiTopology.continuous_coeff ℤ_[p] _).congr fun g ↦ (hcoeff g).symm
  have hcomp : Continuous ((PowerSeries.mapAlgHom φ₂).comp
      (MvPowerSeries.finSuccEquiv ℤ_[p] 1).toAlgHom :
      MvPowerSeries (Fin 2) ℤ_[p] → PowerSeries ℤ_[p]) := by
    refine continuous_pi fun d ↦ ?_
    have hcoeff : ∀ g : MvPowerSeries (Fin 2) ℤ_[p],
        ((PowerSeries.mapAlgHom φ₂).comp (MvPowerSeries.finSuccEquiv ℤ_[p] 1).toAlgHom) g d =
          φ₂ (PowerSeries.coeff (d ()) (MvPowerSeries.finSuccEquiv ℤ_[p] 1 g)) := fun g ↦ by
      change MvPowerSeries.coeff d
        (PowerSeries.map φ₂.toRingHom (MvPowerSeries.finSuccEquiv ℤ_[p] 1 g)) = _
      have hd : d = Finsupp.single () (d ()) := Finsupp.unique_single d
      conv_lhs => rw [hd]
      exact PowerSeries.coeff_map φ₂.toRingHom (d ()) (MvPowerSeries.finSuccEquiv ℤ_[p] 1 g)
    have hinner : Continuous (fun g : MvPowerSeries (Fin 2) ℤ_[p] ↦
        PowerSeries.coeff (d ()) (MvPowerSeries.finSuccEquiv ℤ_[p] 1 g)) := by
      refine continuous_pi fun x ↦ ?_
      exact (MvPowerSeries.WithPiTopology.continuous_coeff ℤ_[p] (x.cons (d ()))).congr fun g ↦
        (MvPowerSeries.coeff_coeff_finSuccEquiv g).symm
    exact (hφ₂.comp hinner).congr fun g ↦ (hcoeff g).symm
  exact h1.comp hcomp

/-- For any prime `p`, the powers `k ↦ (1 + (p : ℤ_[p])) ^ k` are injective on `ℕ`. -/
theorem pow_injective_one_add_prime_padicInt :
    Function.Injective (fun k : ℕ ↦ (1 + (p : ℤ_[p])) ^ k) := by
  intro k₁ k₂ h
  have hcast : (((1 + p : ℕ) ^ k₁ : ℕ) : ℤ_[p]) = (((1 + p : ℕ) ^ k₂ : ℕ) : ℤ_[p]) := by
    simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using h
  have hnat : (1 + p) ^ k₁ = (1 + p) ^ k₂ := Nat.cast_injective hcast
  have hgt : 1 < 1 + p := by
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    omega
  exact Nat.pow_right_injective hgt hnat

/-- If `u - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p]`, then `u ^ k - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p]`
for every `k : ℕ`. -/
theorem pow_sub_one_mem_maximalIdeal_padicInt {u : ℤ_[p]}
    (hu : u - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p]) (k : ℕ) :
    u ^ k - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
  have hdvd : u - 1 ∣ u ^ k - 1 := by
    simpa using sub_dvd_pow_sub_pow u 1 k
  rcases hdvd with ⟨q, hq⟩
  rw [hq]
  exact Ideal.mul_mem_right q _ hu

/-- The tempered arithmetic-progression weight set
`{(k₁, k₂) ∈ ℕ × ℕ | k₁ > k₂ ∧ k₂ > 3 ∧ k₁ ≡ a [MOD m] ∧ k₂ ≡ b [MOD m]}`. -/
def temperedWeightSet (a b m : ℕ) : Set (ℕ × ℕ) :=
  {w : ℕ × ℕ | w.2 < w.1 ∧ 3 < w.2 ∧ w.1 ≡ a [MOD m] ∧ w.2 ≡ b [MOD m]}

/-- Explicit set-comprehension characterization of `MvPowerSeries.temperedWeightSet`. -/
theorem temperedWeightSet_def (a b m : ℕ) :
    temperedWeightSet a b m =
      {w : ℕ × ℕ | w.2 < w.1 ∧ 3 < w.2 ∧ w.1 ≡ a [MOD m] ∧ w.2 ≡ b [MOD m]} := by rfl

/-- Membership criterion for `MvPowerSeries.temperedWeightSet`. -/
@[simp, grind =]
theorem mem_temperedWeightSet_iff {a b m : ℕ} {w : ℕ × ℕ} :
    w ∈ temperedWeightSet a b m ↔ w.2 < w.1 ∧ 3 < w.2 ∧ w.1 ≡ a [MOD m] ∧ w.2 ≡ b [MOD m] :=
  Iff.rfl

/-- For any `a, b : ℕ` and modulus `m ≥ 1`, the tempered arithmetic-progression set
`temperedWeightSet a b m` has infinitely many `k₂` whose fiber `{k₁ | (k₁, k₂) ∈ W}` is
infinite. -/
theorem infinite_fibers_temperedWeightSet (a b : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    {k₂ : ℕ | {k₁ : ℕ | (k₁, k₂) ∈ temperedWeightSet a b m}.Infinite}.Infinite := by
  have hm0 : 0 < m := hm
  let g : ℕ → ℕ := fun t ↦ b + (t + 4) * m
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ h
    dsimp only [g] at h
    have hmul : (t₁ + 4) * m = (t₂ + 4) * m := add_left_cancel h
    have hadd : t₁ + 4 = t₂ + 4 := Nat.eq_of_mul_eq_mul_right hm0 hmul
    omega
  refine (Set.infinite_range_of_injective hg_inj).mono ?_
  rintro _ ⟨t, rfl⟩
  change {k₁ : ℕ | (k₁, g t) ∈ temperedWeightSet a b m}.Infinite
  let f : ℕ → ℕ := fun s ↦ a + (g t + s + 1) * m
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ h
    dsimp only [f] at h
    have hmul : (g t + s₁ + 1) * m = (g t + s₂ + 1) * m := add_left_cancel h
    have hadd : g t + s₁ + 1 = g t + s₂ + 1 := Nat.eq_of_mul_eq_mul_right hm0 hmul
    omega
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨s, rfl⟩
  rw [Set.mem_ofPred_eq, mem_temperedWeightSet_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [f]
    have hge : g t + s + 1 ≤ (g t + s + 1) * m := Nat.le_mul_of_pos_right _ hm0
    omega
  · dsimp only [g]
    have hge : t + 4 ≤ (t + 4) * m := Nat.le_mul_of_pos_right _ hm0
    omega
  · dsimp only [f]
    rw [Nat.ModEq, Nat.add_mul_mod_self_right]
  · dsimp only [g]
    rw [Nat.ModEq, Nat.add_mul_mod_self_right]

/-- **Two-variable `p`-adic Zariski density for weight sets with infinitely many infinite fibers**:
given `W : Set (ℕ × ℕ)` such that `{k₂ | {k₁ | (k₁, k₂) ∈ W}.Infinite}` is infinite, and `u : ℤ_[p]`
with `u - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p]` and injective powers `k ↦ u ^ k`, every nonzero
`f : MvPowerSeries (Fin 2) ℤ_[p]` has `evalAtPadicPair (u ^ w.1 - 1) (u ^ w.2 - 1) ... f ≠ 0`
for some `w ∈ W`. -/
theorem exists_evalAtPadicPair_ne_zero_of_infinite_fibers
    {W : Set (ℕ × ℕ)} (hW : {k₂ : ℕ | {k₁ : ℕ | (k₁, k₂) ∈ W}.Infinite}.Infinite)
    {u : ℤ_[p]} (hu : u - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p])
    (hu_inj : Function.Injective (fun k : ℕ ↦ u ^ k))
    {f : MvPowerSeries (Fin 2) ℤ_[p]} (hf : f ≠ 0) :
    ∃ w ∈ W,
      evalAtPadicPair (u ^ w.1 - 1) (u ^ w.2 - 1)
        (pow_sub_one_mem_maximalIdeal_padicInt hu w.1)
        (pow_sub_one_mem_maximalIdeal_padicInt hu w.2) f ≠ 0 := by
  let eInner : MvPowerSeries (Fin 1) ℤ_[p] ≃ₐ[ℤ_[p]] PowerSeries ℤ_[p] :=
    MvPowerSeries.renameEquiv ℤ_[p] finOneEquivUnit
  let F : PowerSeries (MvPowerSeries (Fin 1) ℤ_[p]) := MvPowerSeries.finSuccEquiv ℤ_[p] 1 f
  have hF0 : F ≠ 0 := by
    intro h0
    exact hf ((MvPowerSeries.finSuccEquiv ℤ_[p] 1).injective (h0.trans (map_zero _).symm))
  have hex_n : ∃ n : ℕ, PowerSeries.coeff n F ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hF0 (PowerSeries.ext fun n ↦ by simpa using hall n)
  obtain ⟨n₀, hn₀⟩ := hex_n
  let g₀ : PowerSeries ℤ_[p] := eInner (PowerSeries.coeff n₀ F)
  have hg₀ : g₀ ≠ 0 := by
    intro h0
    exact hn₀ (eInner.injective (h0.trans (map_zero _).symm))
  have hpow_sub_inj : Function.Injective (fun k : ℕ ↦ u ^ k - 1) := fun k₁ k₂ h ↦
    hu_inj (sub_left_inj.mp h)
  let K₂ := {k₂ : ℕ | {k₁ : ℕ | (k₁, k₂) ∈ W}.Infinite}
  let A₂ : Set ℤ_[p] := (fun k₂ ↦ u ^ k₂ - 1) '' K₂
  have hA₂_inf : A₂.Infinite := hW.image hpow_sub_inj.injOn
  have hA₂_mem : ∀ a ∈ A₂, a ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rintro _ ⟨k₂, _, rfl⟩
    exact pow_sub_one_mem_maximalIdeal_padicInt hu k₂
  obtain ⟨a₂, ha₂_mem, hga₂⟩ :=
    PowerSeries.exists_evalAtPadic_ne_zero_of_infinite hA₂_inf hA₂_mem hg₀
  obtain ⟨k₂, hk₂_K₂, rfl⟩ := ha₂_mem
  have hk₂_mem : u ^ k₂ - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    pow_sub_one_mem_maximalIdeal_padicInt hu k₂
  let φ₂ : MvPowerSeries (Fin 1) ℤ_[p] →ₐ[ℤ_[p]] ℤ_[p] :=
    (PowerSeries.evalAtPadic (u ^ k₂ - 1) hk₂_mem).comp eInner.toAlgHom
  let f₁ : PowerSeries ℤ_[p] := PowerSeries.map φ₂.toRingHom F
  have hf₁ : f₁ ≠ 0 := by
    intro h0
    have hc : PowerSeries.coeff n₀ f₁ = 0 := by rw [h0, map_zero]
    rw [PowerSeries.coeff_map] at hc
    exact hga₂ hc
  let A₁ : Set ℤ_[p] := (fun k₁ ↦ u ^ k₁ - 1) '' {k₁ : ℕ | (k₁, k₂) ∈ W}
  have hA₁_inf : A₁.Infinite := hk₂_K₂.image hpow_sub_inj.injOn
  have hA₁_mem : ∀ a ∈ A₁, a ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rintro _ ⟨k₁, _, rfl⟩
    exact pow_sub_one_mem_maximalIdeal_padicInt hu k₁
  obtain ⟨a₁, ha₁_mem, hf₁a₁⟩ :=
    PowerSeries.exists_evalAtPadic_ne_zero_of_infinite hA₁_inf hA₁_mem hf₁
  obtain ⟨k₁, hk₁_W, rfl⟩ := ha₁_mem
  refine ⟨(k₁, k₂), hk₁_W, ?_⟩
  have heq := evalAtPadic_iterated_eq_evalAtPadicPair (u ^ k₁ - 1) (u ^ k₂ - 1)
    (pow_sub_one_mem_maximalIdeal_padicInt hu k₁) hk₂_mem f
  dsimp only at heq
  rw [← heq]
  exact hf₁a₁

/-- **Ideal-intersection form of two-variable `p`-adic Zariski density**: under the same
hypotheses on `W` and `u`, the intersection of `evalPairPrime (u ^ w.1 - 1) (u ^ w.2 - 1)` over
`w ∈ W` is `⊥`. -/
theorem iInf_evalPairPrime_eq_bot
    {W : Set (ℕ × ℕ)} (hW : {k₂ : ℕ | {k₁ : ℕ | (k₁, k₂) ∈ W}.Infinite}.Infinite)
    {u : ℤ_[p]} (hu : u - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p])
    (hu_inj : Function.Injective (fun k : ℕ ↦ u ^ k)) :
    (⨅ w ∈ W, evalPairPrime (u ^ w.1 - 1) (u ^ w.2 - 1)
      (pow_sub_one_mem_maximalIdeal_padicInt hu w.1)
      (pow_sub_one_mem_maximalIdeal_padicInt hu w.2)) = ⊥ := by
  refine eq_bot_iff.mpr fun f hf ↦ Ideal.mem_bot.mpr ?_
  by_contra hf0
  obtain ⟨w, hw, hne⟩ := exists_evalAtPadicPair_ne_zero_of_infinite_fibers hW hu hu_inj hf0
  simp only [Ideal.mem_iInf] at hf
  exact hne ((mem_evalPairPrime_iff _ _).mp (hf w hw))

/-- Concrete specialization of two-variable `p`-adic Zariski density to the tempered
arithmetic-progression weight set `temperedWeightSet a b m` (`m ≥ 1`) and `u = 1 + (p : ℤ_[p])`. -/
theorem iInf_evalPairPrime_tempered_eq_bot (a b : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    let hu : (1 + (p : ℤ_[p])) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [add_sub_cancel_left, PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.subset_span (Set.mem_singleton _)
    (⨅ w ∈ temperedWeightSet a b m,
      evalPairPrime ((1 + (p : ℤ_[p])) ^ w.1 - 1) ((1 + (p : ℤ_[p])) ^ w.2 - 1)
        (pow_sub_one_mem_maximalIdeal_padicInt hu w.1)
        (pow_sub_one_mem_maximalIdeal_padicInt hu w.2)) = ⊥ := by
  intro hu
  exact iInf_evalPairPrime_eq_bot (infinite_fibers_temperedWeightSet a b hm) hu
    pow_injective_one_add_prime_padicInt

/-- **Zero-element sharpness counterexample**: over any nontrivial commutative ring `R`, prime
ideals exist and `0` belongs to every prime ideal, so the nonzeroness hypothesis `θ ≠ 0` in
Zariski density cannot be omitted. -/
theorem zero_mem_every_prime (R : Type*) [CommRing R] [Nontrivial R] :
    (∃ 𝔭 : Ideal R, 𝔭.IsPrime) ∧ ∀ 𝔭 : Ideal R, 𝔭.IsPrime → (0 : R) ∈ 𝔭 :=
  ⟨let ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R; ⟨𝔪, h𝔪.isPrime⟩, fun 𝔭 _ ↦ 𝔭.zero_mem⟩

end PadicPairEval

end MvPowerSeries

/-! ### Lifting Zariski density to reduced integral extensions and reducedness criteria -/

namespace Ideal

section ZariskiDensityLifting

variable {Λ R : Type*} [CommRing Λ] [CommRing R]

/-- A set `S : Set (Ideal Λ)` has trivial intersection `⨅ P ∈ S, P = ⊥` if and only if every
nonzero element of `Λ` avoids at least one ideal in `S`. -/
theorem iInf_eq_bot_iff_forall_ne_zero_exists_notMem {S : Set (Ideal Λ)} :
    (⨅ P ∈ S, P) = ⊥ ↔ ∀ x : Λ, x ≠ 0 → ∃ P ∈ S, x ∉ P := by
  constructor
  · intro hS x hx
    by_contra hall
    push Not at hall
    exact hx (Ideal.mem_bot.mp (hS ▸ (by simpa only [Ideal.mem_iInf] using hall)))
  · intro h
    refine eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr ?_
    by_contra hx0
    obtain ⟨P, hPS, hxP⟩ := h x hx0
    simp only [Ideal.mem_iInf] at hx
    exact hxP (hx P hPS)

/-- Over a commutative ring `Λ`, every nonzero element `y` of an integral domain `D` that is
integral over `Λ` satisfies an integral relation `y ^ d + a_{d-1} y^{d-1} + ⋯ + a₀ = 0` with
nonzero constant term `a₀ ∈ Λ`. -/
private lemma exists_monic_aeval_eq_zero_and_coeff_zero_ne_zero
    {D : Type*} [CommRing D] [IsDomain D] [Algebra Λ D] [Algebra.IsIntegral Λ D]
    {y : D} (hy : y ≠ 0) :
    ∃ f : Polynomial Λ, f.Monic ∧ Polynomial.aeval y f = 0 ∧ f.coeff 0 ≠ 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ f : Polynomial Λ, f.Monic ∧ Polynomial.aeval y f = 0 ∧ f.natDegree = n := by
    obtain ⟨f, hf_monic, hfy⟩ := Algebra.IsIntegral.isIntegral (R := Λ) y
    exact ⟨f.natDegree, f, hf_monic, hfy, rfl⟩
  obtain ⟨f, hf_monic, hfy, hf_deg⟩ := Nat.find_spec hex
  refine ⟨f, hf_monic, hfy, fun hc0 ↦ ?_⟩
  have hX_mul : Polynomial.X * f.divX = f := by
    simpa [hc0] using Polynomial.X_mul_divX_add f
  have hdeg_pos : 0 < f.natDegree := by
    by_contra h0
    have hd0 : f.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hlead : f.coeff 0 = 1 := by
      simpa [Polynomial.leadingCoeff, hd0] using hf_monic.leadingCoeff
    have hfeq : f = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hlead, map_one]
    simp [hfeq] at hfy
  have hdivX_monic : f.divX.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_divX_eq_natDegree_tsub_one,
      Polynomial.coeff_divX, Nat.sub_add_cancel hdeg_pos]
    exact hf_monic.leadingCoeff
  have hdivX_eval : Polynomial.aeval y f.divX = 0 := by
    have hmul : y * Polynomial.aeval y f.divX = 0 := by
      simpa [map_mul, Polynomial.aeval_X, hfy] using congrArg (Polynomial.aeval y) hX_mul
    exact (mul_eq_zero.mp hmul).resolve_left hy
  have hdeg_lt : f.divX.natDegree < Nat.find hex := by
    rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, ← hf_deg]
    exact Nat.sub_lt hdeg_pos Nat.one_pos
  exact Nat.find_min hex hdeg_lt ⟨f.divX, hdivX_monic, hdivX_eval, rfl⟩

/-- **Lifting Zariski density to reduced integral extensions**: let `Λ` be a commutative ring and
`R` a reduced integral `Λ`-algebra whose minimal primes all contract to `⊥` in `Λ`. If
`S : Set (Ideal Λ)` is a set of prime ideals of `Λ` with `⨅ P ∈ S, P = ⊥`, then for every nonzero
`θ : R` there exists a prime ideal `𝔭` of `R` with `𝔭.comap (algebraMap Λ R) ∈ S` such that
`θ ∉ 𝔭`. -/
theorem exists_prime_notMem_of_iInf_eq_bot [IsReduced R] [Algebra Λ R]
    [Algebra.IsIntegral Λ R]
    (hmin : ∀ η ∈ minimalPrimes R, η.comap (algebraMap Λ R) = ⊥)
    {S : Set (Ideal Λ)} (hS_prime : ∀ P ∈ S, P.IsPrime) (hS_dense : (⨅ P ∈ S, P) = ⊥)
    {θ : R} (hθ : θ ≠ 0) :
    ∃ 𝔭 : Ideal R, 𝔭.IsPrime ∧ 𝔭.comap (algebraMap Λ R) ∈ S ∧ θ ∉ 𝔭 := by
  have hrad : (⊥ : Ideal R).radical = ⊥ := by
    ext x
    rw [Ideal.mem_radical_iff, Ideal.mem_bot]
    exact ⟨fun ⟨n, hn⟩ ↦ isNilpotent_iff_eq_zero.mp ⟨n, Ideal.mem_bot.mp hn⟩,
      fun hx ↦ ⟨1, by rw [pow_one, hx]; exact Ideal.zero_mem _⟩⟩
  have hex_min : ∃ η ∈ minimalPrimes R, θ ∉ η := by
    by_contra hall
    push Not at hall
    have hθ_mem : θ ∈ sInf (minimalPrimes R) := Ideal.mem_sInf.mpr hall
    rw [minimalPrimes, Ideal.sInf_minimalPrimes, hrad, Ideal.mem_bot] at hθ_mem
    exact hθ hθ_mem
  obtain ⟨η, hη_min, hθη⟩ := hex_min
  have : η.IsPrime := Ideal.IsMinimalPrime.isPrime hη_min
  have hη_comap : η.comap (algebraMap Λ R) = ⊥ := hmin η hη_min
  let y : R ⧸ η := Ideal.Quotient.mk η θ
  have hy : y ≠ 0 := fun h0 ↦ hθη (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨f, _, hfy, hc0⟩ := exists_monic_aeval_eq_zero_and_coeff_zero_ne_zero (Λ := Λ) hy
  obtain ⟨P, hPS, hc0P⟩ :=
    (iInf_eq_bot_iff_forall_ne_zero_exists_notMem.mp hS_dense) (f.coeff 0) hc0
  have : P.IsPrime := hS_prime P hPS
  have hle : η.under Λ ≤ P := by
    change η.comap (algebraMap Λ R) ≤ P
    rw [hη_comap]
    exact bot_le
  obtain ⟨𝔭, hη𝔭, h𝔭_prime, h𝔭_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime P η hle
  refine ⟨𝔭, h𝔭_prime, ?_, fun hθ𝔭 ↦ ?_⟩
  · change 𝔭.under Λ ∈ S
    rwa [h𝔭_under]
  · have hf_eval_mem : Polynomial.aeval θ f ∈ η := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mkₐ Λ η (Polynomial.aeval θ f) = 0
      rw [← Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ Λ η) θ f]
      exact hfy
    have hsplit : Polynomial.aeval θ f =
        θ * Polynomial.aeval θ f.divX + algebraMap Λ R (f.coeff 0) := by
      have h := congrArg (Polynomial.aeval θ) (Polynomial.X_mul_divX_add f)
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h
      exact h.symm
    have hc0_mem : algebraMap Λ R (f.coeff 0) ∈ 𝔭 := by
      have := 𝔭.sub_mem (hη𝔭 hf_eval_mem) (𝔭.mul_mem_right (Polynomial.aeval θ f.divX) hθ𝔭)
      rwa [hsplit, add_sub_cancel_left] at this
    exact hc0P (h𝔭_under ▸ hc0_mem)

/-- **Ideal-intersection lifting for reduced integral extensions**: under the hypotheses of
`Ideal.exists_prime_notMem_of_iInf_eq_bot`, the prime ideals of `R` lying over `S` have trivial
intersection `⊥`. -/
theorem iInf_primes_over_eq_bot [IsReduced R] [Algebra Λ R]
    [Algebra.IsIntegral Λ R]
    (hmin : ∀ η ∈ minimalPrimes R, η.comap (algebraMap Λ R) = ⊥)
    {S : Set (Ideal Λ)} (hS_prime : ∀ P ∈ S, P.IsPrime) (hS_dense : (⨅ P ∈ S, P) = ⊥) :
    (⨅ 𝔭 ∈ {𝔭 : Ideal R | 𝔭.IsPrime ∧ 𝔭.comap (algebraMap Λ R) ∈ S}, 𝔭) = ⊥ := by
  rw [iInf_eq_bot_iff_forall_ne_zero_exists_notMem]
  intro θ hθ
  obtain ⟨𝔭, h𝔭_prime, h𝔭_S, hθ𝔭⟩ :=
    exists_prime_notMem_of_iInf_eq_bot hmin hS_prime hS_dense hθ
  exact ⟨𝔭, ⟨h𝔭_prime, h𝔭_S⟩, hθ𝔭⟩

/-- **Diagonal embedding density criterion**: if a set of ideals `S : Set (Ideal R)` satisfies
`⨅ 𝔭 ∈ S, 𝔭 = ⊥`, then the diagonal ring homomorphism `R →+* ∀ 𝔭 : S, R ⧸ 𝔭.1` is injective. -/
theorem piQuotientMk_injective_of_iInf_eq_bot {S : Set (Ideal R)} (hS : (⨅ 𝔭 ∈ S, 𝔭) = ⊥) :
    Function.Injective (RingHom.pi fun 𝔭 : S ↦ Ideal.Quotient.mk 𝔭.1) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hx_mem : x ∈ ⨅ 𝔭 ∈ S, 𝔭 := by
    simp only [Ideal.mem_iInf]
    intro 𝔭 h𝔭
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx ⟨𝔭, h𝔭⟩)
  exact Ideal.mem_bot.mp (hS ▸ hx_mem)

end ZariskiDensityLifting

end Ideal

/-! ### Reducedness criteria via dense specializations in matrix and endomorphism algebras -/

namespace Matrix

section ReducednessCriterion

variable {ι Λ R : Type*} [Fintype ι] [DecidableEq ι] [CommRing Λ] [Ring R]

/-- **Matrix-embedding reducedness criterion**: if `φ : R →+* Matrix ι ι Λ` is an injective
ring homomorphism, `S : Set (Ideal Λ)` satisfies `⨅ P ∈ S, P = ⊥`, and for every `P ∈ S` the
reduction `R →+* Matrix ι ι (Λ ⧸ P)` kills every nilpotent element of `R`, then `R` is reduced. -/
theorem isReduced_of_forall_isNilpotent_map_eq_zero
    (φ : R →+* Matrix ι ι Λ) (hφ : Function.Injective φ)
    {S : Set (Ideal Λ)} (hS : (⨅ P ∈ S, P) = ⊥)
    (hred : ∀ P ∈ S, ∀ r : R, IsNilpotent r →
      ((Ideal.Quotient.mk P).mapMatrix.comp φ) r = 0) :
    IsReduced R := by
  refine ⟨fun r hr ↦ hφ ?_⟩
  rw [map_zero]
  ext i j
  have hij : φ r i j ∈ ⨅ P ∈ S, P := by
    simp only [Ideal.mem_iInf]
    intro P hP
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (by simpa using congrFun (congrFun (hred P hP r hr) i) j)
  exact Ideal.mem_bot.mp (hS ▸ hij)

/-- **Matrix-embedding reducedness criterion via reduced reductions**: if `φ : R →+* Matrix ι ι Λ`
is injective, `⨅ P ∈ S, P = ⊥`, and for every `P ∈ S` the range of the reduced homomorphism
`((Ideal.Quotient.mk P).mapMatrix.comp φ)` is reduced (i.e., has trivial nilradical), then `R` is
reduced. -/
theorem isReduced_of_forall_isReduced_range_map
    (φ : R →+* Matrix ι ι Λ) (hφ : Function.Injective φ)
    {S : Set (Ideal Λ)} (hS : (⨅ P ∈ S, P) = ⊥)
    (hred : ∀ P ∈ S, IsReduced ((Ideal.Quotient.mk P).mapMatrix.comp φ).range) :
    IsReduced R := by
  refine isReduced_of_forall_isNilpotent_map_eq_zero φ hφ hS fun P hP r hr ↦ ?_
  let ψ := (Ideal.Quotient.mk P).mapMatrix.comp φ
  have : IsReduced ψ.range := hred P hP
  have hnil : IsNilpotent (⟨ψ r, ⟨r, rfl⟩⟩ : ψ.range) := by
    rcases hr with ⟨n, hn⟩
    refine ⟨n, Subtype.ext ?_⟩
    change (ψ r) ^ n = 0
    rw [← map_pow, hn, map_zero]
  exact congrArg Subtype.val (isNilpotent_iff_eq_zero.mp hnil)

end ReducednessCriterion

end Matrix

namespace Module.End

section ReducednessCriterion

variable {Λ R F : Type*} [CommRing Λ] [Ring R] [AddCommGroup F] [Module Λ F]
variable [Module.Free Λ F] [Module.Finite Λ F]

/-- **Endomorphism-algebra reducedness criterion**: let `F` be a finite free `Λ`-module with an
injective ring homomorphism `φ : R →+* Module.End Λ F`, and let `S : Set (Ideal Λ)` satisfy
`⨅ P ∈ S, P = ⊥`. If for every `P ∈ S` and every nilpotent `r : R`, `φ r` maps `F` into
`P • ⊤` (equivalently its matrix vanishes modulo `P`), then `R` is reduced. -/
theorem isReduced_of_forall_isNilpotent_map_eq_zero
    (φ : R →+* Module.End Λ F) (hφ : Function.Injective φ)
    {S : Set (Ideal Λ)} (hS : (⨅ P ∈ S, P) = ⊥)
    (hred : ∀ P ∈ S, ∀ r : R, IsNilpotent r → ∀ v : F, φ r v ∈ P • (⊤ : Submodule Λ F)) :
    IsReduced R := by
  classical
  let ι := Module.Free.ChooseBasisIndex Λ F
  let b : Module.Basis ι Λ F := Module.Free.chooseBasis Λ F
  let ψ : R →+* Matrix ι ι Λ := (LinearMap.toMatrixAlgEquiv b).toRingHom.comp φ
  refine Matrix.isReduced_of_forall_isNilpotent_map_eq_zero ψ
    ((LinearMap.toMatrixAlgEquiv b).injective.comp hφ) hS fun P hP r hr ↦ ?_
  ext i j
  change Ideal.Quotient.mk P (LinearMap.toMatrix b b (φ r) i j) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, LinearMap.toMatrix_apply]
  have hcoord : ∀ w ∈ P • (⊤ : Submodule Λ F), b.repr w i ∈ P := fun w hw ↦
    Submodule.smul_induction_on hw
      (fun a ha x _ ↦ by simpa [Finsupp.smul_apply] using P.mul_mem_right _ ha)
      (fun x y hx hy ↦ by simpa [Finsupp.add_apply] using P.add_mem hx hy)
  exact hcoord (φ r (b j)) (hred P hP r hr (b j))

end ReducednessCriterion

end Module.End

/-! ### Non-vacuity witnesses over `ℤ_[3]` and `ℤ_[p]` -/

namespace MvPowerSeries

section Witnesses

/-- Concrete non-vacuity witness: over `ℤ_[3]`, the nonzero series `X 0` avoids `evalPairPrime`
at the tempered weight `(5, 4)` with base `u = 1 + 3 = 4`. -/
theorem witness_evalAtPadicPair_X_zero_ne_zero_three :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let hu : (1 + (3 : ℤ_[3])) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[3] := by
      rw [add_sub_cancel_left, PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.subset_span (Set.mem_singleton _)
    evalAtPadicPair ((1 + (3 : ℤ_[3])) ^ 5 - 1) ((1 + (3 : ℤ_[3])) ^ 4 - 1)
      (pow_sub_one_mem_maximalIdeal_padicInt hu 5)
      (pow_sub_one_mem_maximalIdeal_padicInt hu 4)
      (MvPowerSeries.X 0) ≠ 0 := by
  intro _ hu
  rw [evalAtPadicPair_X_zero]
  intro h0
  have hpow : (1 + (3 : ℤ_[3])) ^ 5 = (1 + (3 : ℤ_[3])) ^ 0 := by
    rw [pow_zero]; exact sub_eq_zero.mp h0
  exact absurd (pow_injective_one_add_prime_padicInt hpow) (by decide)

/-- Concrete non-vacuity witness: for every prime `p`, `p` lies in `IsLocalRing.maximalIdeal ℤ_[p]`
while `1` does not, and `temperedWeightSet 1 0 2` contains `(5, 4)` but excludes `(4, 4)`. -/
theorem witness_padicInt_maximalIdeal_and_temperedWeightSet {p : ℕ} [Fact p.Prime] :
    ((p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] ∧
      (1 : ℤ_[p]) ∉ IsLocalRing.maximalIdeal ℤ_[p]) ∧
    ((5, 4) ∈ temperedWeightSet 1 0 2 ∧ (4, 4) ∉ temperedWeightSet 1 0 2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span (Set.mem_singleton _)
  · exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top ∘
      (Ideal.eq_top_of_isUnit_mem _ · isUnit_one)
  · simp [temperedWeightSet, Nat.ModEq]
  · simp [temperedWeightSet]

end Witnesses

end MvPowerSeries
