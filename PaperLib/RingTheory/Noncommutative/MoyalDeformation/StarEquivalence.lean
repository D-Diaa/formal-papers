/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Noncommutative.MoyalDeformation.ExpBidiffStar

/-!
# Moyal Sine-Bracket Series, Formal Star-Product Gauge Equivalence, and Skew-Symmetric Normalization

Building on `PaperLib.RingTheory.Noncommutative.MoyalDeformation.ExpBidiffStar` and
`PaperLib.Algebra.QuantizationMomentumMap.FormalStar`, this module develops two foundational
components of formal deformation quantization, proved unconditionally under standard Lean axioms:

1. **Antisymmetric exponential bidifferential parity and the Moyal sine-bracket**: swap and parity
   identities `LinearMap.expBidiffCoeffs_flip`, `LinearMap.expBidiffCoeffs_neg_parity`,
   `LinearMap.expBidiffCoeffs_antisymm_swap`, and `LinearMap.expBidiffCoeffs_scale`; construction
   of the odd-order Moyal sine-bracket series `FormalStarSeries.moyalSineSeries` satisfying the
   exact commutator factorization
   `(2 * α) • (formalParam _ * moyalSineSeries Dx Dy α a b) =
     constLinear _ a * constLinear _ b - constLinear _ b * constLinear _ a`
   and recovering the classical derivation bracket `Dx a * Dy b - Dy a * Dx b` under `evalZero`.
2. **Formal star-product gauge equivalence and skew-symmetric first-order normalization**:
   intertwining relation `FormalStarSeries.IsStarEquivalence`, Hochschild coboundary shift formula
   `FormalStarSeries.c1_eq_add_coboundary_of_isStarEquivalence`, gauge invariance of the
   semiclassical Poisson bracket `FormalStarSeries.starPoissonBracket_eq_of_isStarEquivalence`,
   closed-form first-order gauge transformation `FormalStarSeries.firstOrderGaugeCoeffs` via
   `D = id + ħ D₁` and `D⁻¹ = ∑ (-1)^k ħ^k D₁^k`, skew-symmetric first-order normalization
   `FormalStarSeries.skewSymm_firstOrderGaugeCoeffs` when the symmetric part of `c 1` is a
   Hochschild coboundary, and concrete realization on arbitrary two-parameter exponential
   bidifferential star products via `D₁ = ((α + β) / 2) • (Dx ∘ Dy)`.

## Main definitions

* `FormalStarSeries.moyalSineSeries`: the odd-order Moyal sine-bracket formal power series.
* `FormalStarSeries.IsStarEquivalence`: formal gauge equivalence intertwining two star-product
  cochain sequences.
* `FormalStarSeries.firstOrderGaugeSeries`: two-term first-order gauge series `id + ħ D₁`.
* `FormalStarSeries.firstOrderGaugeCoeffs`: closed-form star-product cochains obtained from `c` by
  the gauge transformation `id + ħ D₁`.

## Main results

* `LinearMap.expBidiffCoeffs_flip`, `LinearMap.expBidiffCoeffs_scale`,
  `LinearMap.expBidiffCoeffs_neg_parity`, `LinearMap.expBidiffCoeffs_antisymm_swap`: swap,
  homogeneity, and parity identities for exponential bidifferential cochains.
* `FormalStarSeries.moyalSineSeries_skew`, `FormalStarSeries.evalZero_moyalSineSeries`,
  `FormalStarSeries.two_mul_smul_formalParam_mul_moyalSineSeries`,
  `FormalStarSeries.two_smul_formalParam_mul_moyalSineSeries`: skew-symmetry, classical limit,
  and commutator factorization of the Moyal sine-bracket series.
* `FormalStarSeries.isStarEquivalence_refl`,
  `FormalStarSeries.c1_eq_add_coboundary_of_isStarEquivalence`,
  `FormalStarSeries.starPoissonBracket_eq_of_isStarEquivalence`: reflexivity, first-order
  coboundary shift, and Poisson-bracket gauge invariance.
* `FormalStarSeries.isStarProductCoeffs_firstOrderGaugeCoeffs`,
  `FormalStarSeries.isStarEquivalence_firstOrderGaugeCoeffs`,
  `FormalStarSeries.skewSymm_firstOrderGaugeCoeffs`,
  `FormalStarSeries.skewSymm_firstOrderGaugeCoeffs_expBidiffCoeffs`: preservation of normalized
  star-product structure and skew-symmetric first-order normalization.

## References

* J. E. Moyal, *Quantum mechanics as a statistical theory*, Math. Proc. Cambridge Philos. Soc.
  **45** (1949), 99–124, `doi:10.1017/s0305004100000487`.
* F. Bayen, M. Flato, C. Fronsdal, A. Lichnerowicz, and D. Sternheimer, *Deformation theory and
  quantization. I. Deformations of symplectic structures*, Ann. Physics **111** (1978), 61–110,
  `doi:10.1016/0003-4916(78)90224-5`.
* F. Bayen, M. Flato, C. Fronsdal, A. Lichnerowicz, and D. Sternheimer, *Deformation theory and
  quantization. II. Physical applications*, Ann. Physics **111** (1978), 111–151,
  `doi:10.1016/0003-4916(78)90225-7`.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics **155**, Springer-Verlag, New York,
  1995, ISBN 0-387-94370-6, `doi:10.1007/978-1-4612-0783-2`.
* J.-L. Loday, *Cyclic Homology*, Grundlehren der mathematischen Wissenschaften, Springer, 1998,
  `doi:10.1007/978-3-662-11389-9`.
-/

public section

open Finset
open scoped Nat

namespace LinearMap

section ExpBidiffParity

variable {R P : Type*} [CommRing R] [Algebra ℚ R] [CommRing P] [Algebra R P]

omit [Algebra ℚ R] in
private lemma iterate_comm_of_comm {Dx Dy : Derivation R P P}
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (i j : ℕ) (a : P) :
    Dx^[i] (Dy^[j] a) = Dy^[j] (Dx^[i] a) := by
  have h1 : ∀ k x, Dx (Dy^[k] x) = Dy^[k] (Dx x) := fun k x ↦ by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', hcomm, ih, Function.iterate_succ_apply']
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, h1, Function.iterate_succ_apply']

/-- Swapping arguments in `expBidiffCoeffs Dx Dy α β m` exchanges the scalar weights `(α, β)` for
commuting derivations `Dx` and `Dy`. -/
theorem expBidiffCoeffs_flip {Dx Dy : Derivation R P P}
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β : R) (m : ℕ) :
    (expBidiffCoeffs Dx Dy α β m).flip = expBidiffCoeffs Dx Dy β α m := by
  ext a b
  simp only [LinearMap.flip_apply, expBidiffCoeffs_apply_apply]
  refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ)
    (fun ij ↦ by simp [Finset.mem_antidiagonal, add_comm]) fun ij _ ↦ ?_
  dsimp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  have hfac : ((ij.1 ! * ij.2 ! : ℕ) : ℚ) = ((ij.2 ! * ij.1 ! : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_comm (ij.1 !) (ij.2 !)
  have hsc :
      algebraMap ℚ R (((ij.1 ! * ij.2 ! : ℕ) : ℚ)⁻¹) * α ^ ij.1 * β ^ ij.2 =
        algebraMap ℚ R (((ij.2 ! * ij.1 ! : ℕ) : ℚ)⁻¹) * β ^ ij.2 * α ^ ij.1 := by
    rw [hfac]
    ring
  have hprod :
      Dx^[ij.1] (Dy^[ij.2] b) * Dy^[ij.1] (Dx^[ij.2] a) =
        Dx^[ij.2] (Dy^[ij.1] a) * Dy^[ij.2] (Dx^[ij.1] b) := by
    rw [iterate_comm_of_comm hcomm ij.1 ij.2 b,
      ← iterate_comm_of_comm hcomm ij.2 ij.1 a, mul_comm]
  rw [hsc, hprod]

/-- Homogeneous rescaling of weights `(γ * α, γ * β)` scales the order-`m` exponential
bidifferential cochain by `γ ^ m`. -/
theorem expBidiffCoeffs_scale (Dx Dy : Derivation R P P) (γ α β : R) (m : ℕ) :
    expBidiffCoeffs Dx Dy (γ * α) (γ * β) m = γ ^ m • expBidiffCoeffs Dx Dy α β m := by
  ext a b
  simp only [LinearMap.smul_apply, expBidiffCoeffs_apply_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [smul_smul]
  congr 1
  rw [← hij]
  ring

/-- Negating the antisymmetric weight `(α, -α) ↦ (-α, α)` multiplies `expBidiffCoeffs` at order `m`
by `(-1) ^ m`. -/
theorem expBidiffCoeffs_neg_parity (Dx Dy : Derivation R P P) (α : R) (m : ℕ) :
    expBidiffCoeffs Dx Dy (-α) α m = (-1 : R) ^ m • expBidiffCoeffs Dx Dy α (-α) m := by
  have h := expBidiffCoeffs_scale Dx Dy (-1 : R) α (-α) m
  simpa using h

/-- Graded symmetry/skew-symmetry of Moyal–Weyl cochains: swapping `(a, b)` in
`expBidiffCoeffs Dx Dy α (-α) m` multiplies by `(-1) ^ m`. -/
theorem expBidiffCoeffs_antisymm_swap {Dx Dy : Derivation R P P}
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α : R) (m : ℕ) (a b : P) :
    expBidiffCoeffs Dx Dy α (-α) m b a =
      (-1 : R) ^ m • expBidiffCoeffs Dx Dy α (-α) m a b := by
  have hf := LinearMap.congr_fun (LinearMap.congr_fun (expBidiffCoeffs_flip hcomm α (-α) m) a) b
  rw [LinearMap.flip_apply] at hf
  rw [hf, expBidiffCoeffs_neg_parity, LinearMap.smul_apply, LinearMap.smul_apply]

end ExpBidiffParity

end LinearMap

namespace FormalStarSeries

section MoyalSineBracket

variable {R P : Type*} [CommRing R] [Algebra ℚ R] [CommRing P] [Algebra R P]

/-- The **Moyal sine-bracket series** associated with derivations `Dx, Dy : Derivation R P P` and
parameter scale `α : R`, defined in `FormalStarSeries (LinearMap.expBidiffCoeffs Dx Dy α (-α))` with
even coefficients `(moyalSineSeries Dx Dy α a b)_{2k} = α^{2k} • c_{1,-1}(2k+1)(a, b)` and vanishing
odd coefficients. -/
noncomputable def moyalSineSeries (Dx Dy : Derivation R P P) (α : R) (a b : P) :
    FormalStarSeries (LinearMap.expBidiffCoeffs Dx Dy α (-α)) :=
  ⟨PowerSeries.mk fun n ↦
    if n % 2 = 0 then α ^ n • LinearMap.expBidiffCoeffs Dx Dy (1 : R) (-1) (n + 1) a b else 0⟩

/-- Coefficient formula for `FormalStarSeries.moyalSineSeries`. -/
theorem coeff_moyalSineSeries (Dx Dy : Derivation R P P) (α : R) (a b : P) (n : ℕ) :
    (moyalSineSeries Dx Dy α a b).coeff n =
      if n % 2 = 0 then
        α ^ n • LinearMap.expBidiffCoeffs Dx Dy (1 : R) (-1) (n + 1) a b
      else 0 := by
  simp [moyalSineSeries]

/-- Even-order coefficient `(2k)` of `moyalSineSeries Dx Dy α a b`. -/
@[simp, grind =]
theorem coeff_moyalSineSeries_even (Dx Dy : Derivation R P P) (α : R) (a b : P) (k : ℕ) :
    (moyalSineSeries Dx Dy α a b).coeff (2 * k) =
      α ^ (2 * k) • LinearMap.expBidiffCoeffs Dx Dy (1 : R) (-1) (2 * k + 1) a b := by
  rw [coeff_moyalSineSeries]
  have hev : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
  simp [hev]

/-- Vanishing of odd-order coefficients `(2k + 1)` of `moyalSineSeries Dx Dy α a b`. -/
@[simp, grind =]
theorem coeff_moyalSineSeries_odd (Dx Dy : Derivation R P P) (α : R) (a b : P) (k : ℕ) :
    (moyalSineSeries Dx Dy α a b).coeff (2 * k + 1) = 0 := by
  rw [coeff_moyalSineSeries]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- Skew-symmetry `moyalSineSeries Dx Dy α b a = -moyalSineSeries Dx Dy α a b` for commuting
derivations `Dx` and `Dy`. -/
theorem moyalSineSeries_skew {Dx Dy : Derivation R P P}
    (hcomm : ∀ x : P, Dx (Dy x) = Dy (Dx x)) (α : R) (a b : P) :
    moyalSineSeries Dx Dy α b a = -moyalSineSeries Dx Dy α a b := by
  refine ext_coeff fun n ↦ ?_
  rw [coeff_neg, coeff_moyalSineSeries, coeff_moyalSineSeries]
  by_cases hn : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    simp only [hn, ↓reduceIte]
    rw [LinearMap.expBidiffCoeffs_antisymm_swap hcomm (1 : R) (2 * k + 1) a b]
    have hpow : (-1 : R) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [hpow, neg_one_smul, smul_neg]
  · simp [hn]

/-- Classical `ħ → 0` (`evalZero`) limit of `moyalSineSeries Dx Dy α a b`: equals the canonical
derivation Poisson bracket `Dx a * Dy b - Dy a * Dx b` for every scale `α : R`. -/
theorem evalZero_moyalSineSeries (Dx Dy : Derivation R P P) (α : R)
    [Fact (LinearMap.IsStarProductCoeffs (LinearMap.expBidiffCoeffs Dx Dy α (-α)))]
    (a b : P) :
    evalZero (LinearMap.expBidiffCoeffs Dx Dy α (-α)) (moyalSineSeries Dx Dy α a b) =
      Dx a * Dy b - Dy a * Dx b := by
  rw [evalZero_apply]
  have h0 := coeff_moyalSineSeries_even Dx Dy α a b 0
  rw [mul_zero, zero_add, pow_zero, one_smul, LinearMap.expBidiffCoeffs_one_apply_apply,
    one_smul, neg_one_smul, ← sub_eq_add_neg] at h0
  exact h0

omit [Algebra ℚ R] in
private lemma coeff_constLinear_mul_constLinear (c : ℕ → P →ₗ[R] P →ₗ[R] P)
    (a b : P) (m : ℕ) :
    (constLinear c a * constLinear c b).coeff m = c m a b := by
  rw [coeff_mul]
  have h1 : ∀ ij ∈ Finset.antidiagonal m,
      (∑ kl ∈ Finset.antidiagonal ij.2,
          c ij.1 ((constLinear c a).coeff kl.1) ((constLinear c b).coeff kl.2)) =
        if ij = (m, 0) then c m a b else 0 := by
    intro ij hij
    rw [Finset.mem_antidiagonal] at hij
    rcases ij with ⟨i, r⟩
    rcases r with _ | r
    · simp only [Nat.add_zero] at hij
      subst hij
      simp
    · have hzero : ∀ kl ∈ Finset.antidiagonal (r + 1),
          c i ((constLinear c a).coeff kl.1) ((constLinear c b).coeff kl.2) = 0 := by
        intro kl hkl
        rw [Finset.mem_antidiagonal] at hkl
        rcases kl with ⟨k, l⟩
        rcases k with _ | k <;> rcases l with _ | l
        · omega
        · simp
        · simp
        · simp
      rw [Finset.sum_eq_zero hzero]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by simp)).symm
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  simp [Finset.mem_antidiagonal]

/-- **Moyal star-commutator factorization**: for commuting derivations `Dx, Dy` and arbitrary scale
`α : R`, the star-product commutator `a ⋆ b - b ⋆ a` in
`FormalStarSeries (LinearMap.expBidiffCoeffs Dx Dy α (-α))` equals
`(2 * α) • (formalParam _ * moyalSineSeries Dx Dy α a b)`. -/
theorem two_mul_smul_formalParam_mul_moyalSineSeries {Dx Dy : Derivation R P P}
    (hcomm : ∀ x : P, Dx (Dy x) = Dy (Dx x)) (α : R)
    [Fact (LinearMap.IsStarProductCoeffs (LinearMap.expBidiffCoeffs Dx Dy α (-α)))]
    (a b : P) :
    (2 * α) •
        (formalParam (LinearMap.expBidiffCoeffs Dx Dy α (-α)) *
          moyalSineSeries Dx Dy α a b) =
      constLinear (LinearMap.expBidiffCoeffs Dx Dy α (-α)) a *
          constLinear (LinearMap.expBidiffCoeffs Dx Dy α (-α)) b -
        constLinear (LinearMap.expBidiffCoeffs Dx Dy α (-α)) b *
          constLinear (LinearMap.expBidiffCoeffs Dx Dy α (-α)) a := by
  refine ext_coeff fun m ↦ ?_
  rw [coeff_smul, coeff_sub, coeff_constLinear_mul_constLinear, coeff_constLinear_mul_constLinear]
  rcases m with _ | n
  · rw [coeff_zero_formalParam_mul, smul_zero]
    simp [mul_comm]
  · rw [coeff_succ_formalParam_mul, coeff_moyalSineSeries,
      LinearMap.expBidiffCoeffs_antisymm_swap hcomm α (n + 1) a b]
    by_cases hn : n % 2 = 0
    · simp only [hn, ↓reduceIte]
      obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      have hpow : (-1 : R) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      have hscale :
          LinearMap.expBidiffCoeffs Dx Dy α (-α) (2 * k + 1) a b =
            α ^ (2 * k + 1) • LinearMap.expBidiffCoeffs Dx Dy (1 : R) (-1) (2 * k + 1) a b := by
        have hs := LinearMap.expBidiffCoeffs_scale Dx Dy α (1 : R) (-1) (2 * k + 1)
        simpa using LinearMap.congr_fun (LinearMap.congr_fun hs a) b
      rw [hpow, neg_one_smul, sub_neg_eq_add, hscale, smul_smul, ← two_smul R, smul_smul]
      congr 1
      ring
    · simp only [hn, ↓reduceIte, smul_zero]
      obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      have hpow : (-1 : R) ^ (2 * k + 1 + 1) = 1 := by
        have hev : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
        rw [hev, pow_mul, neg_one_sq, one_pow]
      rw [hpow, one_smul, sub_self]

/-- **Normalized Moyal sine-bracket identity** (`α = 1`, where `formalParam` represents
`ε = i ħ / 2`): `2 • (ε * ℳ(a, b)) = a ⋆ b - b ⋆ a`. -/
theorem two_smul_formalParam_mul_moyalSineSeries {Dx Dy : Derivation R P P}
    (hcomm : ∀ x : P, Dx (Dy x) = Dy (Dx x))
    [Fact (LinearMap.IsStarProductCoeffs (LinearMap.expBidiffCoeffs Dx Dy (1 : R) (-1)))]
    (a b : P) :
    (2 : R) •
        (formalParam (LinearMap.expBidiffCoeffs Dx Dy (1 : R) (-1)) *
          moyalSineSeries Dx Dy (1 : R) a b) =
      constLinear (LinearMap.expBidiffCoeffs Dx Dy (1 : R) (-1)) a *
          constLinear (LinearMap.expBidiffCoeffs Dx Dy (1 : R) (-1)) b -
        constLinear (LinearMap.expBidiffCoeffs Dx Dy (1 : R) (-1)) b *
          constLinear (LinearMap.expBidiffCoeffs Dx Dy (1 : R) (-1)) a := by
  simpa using two_mul_smul_formalParam_mul_moyalSineSeries hcomm (1 : R) a b

end MoyalSineBracket

section StarProductEquivalence

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- Formal gauge equivalence `D = id + ∑_{m ≥ 1} D_m ħ^m` intertwining star-product cochains `c'`
and `c` via `D (a ⋆' b) = (D a) ⋆ (D b)` with unit normalization `D_{m+1}(1) = 0`. -/
def IsStarEquivalence (c c' : ℕ → P →ₗ[R] P →ₗ[R] P) (D : ℕ → P →ₗ[R] P) : Prop :=
  D 0 = LinearMap.id ∧
    (∀ m : ℕ, D (m + 1) 1 = 0) ∧
    ∀ (n : ℕ) (a b : P),
      ∑ ij ∈ Finset.antidiagonal n, D ij.1 (c' ij.2 a b) =
        ∑ i ∈ Finset.antidiagonal n, ∑ j ∈ Finset.antidiagonal i.2,
          c i.1 (D j.1 a) (D j.2 b)

/-- Definitional unfolding of `FormalStarSeries.IsStarEquivalence`. -/
theorem isStarEquivalence_def (c c' : ℕ → P →ₗ[R] P →ₗ[R] P) (D : ℕ → P →ₗ[R] P) :
    IsStarEquivalence c c' D =
      (D 0 = LinearMap.id ∧
        (∀ m : ℕ, D (m + 1) 1 = 0) ∧
        ∀ (n : ℕ) (a b : P),
          ∑ ij ∈ Finset.antidiagonal n, D ij.1 (c' ij.2 a b) =
            ∑ i ∈ Finset.antidiagonal n, ∑ j ∈ Finset.antidiagonal i.2,
              c i.1 (D j.1 a) (D j.2 b)) := by
  rfl

/-- Characterization of `FormalStarSeries.IsStarEquivalence`. -/
@[simp, grind =]
theorem isStarEquivalence_iff {c c' : ℕ → P →ₗ[R] P →ₗ[R] P} {D : ℕ → P →ₗ[R] P} :
    IsStarEquivalence c c' D ↔
      D 0 = LinearMap.id ∧
        (∀ m : ℕ, D (m + 1) 1 = 0) ∧
        ∀ (n : ℕ) (a b : P),
          ∑ ij ∈ Finset.antidiagonal n, D ij.1 (c' ij.2 a b) =
            ∑ i ∈ Finset.antidiagonal n, ∑ j ∈ Finset.antidiagonal i.2,
              c i.1 (D j.1 a) (D j.2 b) := by
  rfl

/-- Reflexivity of `IsStarEquivalence` via `m ↦ if m = 0 then id else 0`. -/
theorem isStarEquivalence_refl (c : ℕ → P →ₗ[R] P →ₗ[R] P) :
    IsStarEquivalence c c (fun m ↦ if m = 0 then LinearMap.id else 0) := by
  refine ⟨by simp, fun m ↦ by simp, fun n a b ↦ ?_⟩
  have hL :
      (∑ ij ∈ Finset.antidiagonal n,
          (if ij.1 = 0 then (LinearMap.id : P →ₗ[R] P) else 0) (c ij.2 a b)) =
        c n a b := by
    have hcongr : ∀ ij ∈ Finset.antidiagonal n,
        (if ij.1 = 0 then (LinearMap.id : P →ₗ[R] P) else 0) (c ij.2 a b) =
          if ij = (0, n) then c n a b else 0 := by
      intro ij hij
      rw [Finset.mem_antidiagonal] at hij
      rcases ij with ⟨i, j⟩
      rcases i with _ | i
      · simp only [Nat.zero_add] at hij
        subst hij
        simp
      · simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    simp [Finset.mem_antidiagonal]
  have hR :
      (∑ i ∈ Finset.antidiagonal n, ∑ j ∈ Finset.antidiagonal i.2,
          c i.1 ((if j.1 = 0 then (LinearMap.id : P →ₗ[R] P) else 0) a)
            ((if j.2 = 0 then (LinearMap.id : P →ₗ[R] P) else 0) b)) =
        c n a b := by
    have hcongr : ∀ i ∈ Finset.antidiagonal n,
        (∑ j ∈ Finset.antidiagonal i.2,
            c i.1 ((if j.1 = 0 then (LinearMap.id : P →ₗ[R] P) else 0) a)
              ((if j.2 = 0 then (LinearMap.id : P →ₗ[R] P) else 0) b)) =
          if i = (n, 0) then c n a b else 0 := by
      intro i hi
      rw [Finset.mem_antidiagonal] at hi
      rcases i with ⟨p, q⟩
      rcases q with _ | q
      · simp only [Nat.add_zero] at hi
        subst hi
        simp
      · have hq : ∀ j ∈ Finset.antidiagonal (q + 1),
            c p ((if j.1 = 0 then (LinearMap.id : P →ₗ[R] P) else 0) a)
              ((if j.2 = 0 then (LinearMap.id : P →ₗ[R] P) else 0) b) = 0 := by
          intro j hj
          rw [Finset.mem_antidiagonal] at hj
          rcases j with ⟨u, v⟩
          rcases u with _ | u <;> rcases v with _ | v
          · omega
          · simp
          · simp
          · simp
        rw [Finset.sum_eq_zero hq]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by simp)).symm
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    simp [Finset.mem_antidiagonal]
  rw [hL, hR]

/-- **Hochschild coboundary shift at first order**: if `D` intertwines `c'` and `c` between
normalized star products, then `c' 1 a b = c 1 a b + a * D 1 b - D 1 (a * b) + D 1 a * b`. -/
theorem c1_eq_add_coboundary_of_isStarEquivalence {c c' : ℕ → P →ₗ[R] P →ₗ[R] P}
    {D : ℕ → P →ₗ[R] P} (hc : LinearMap.IsStarProductCoeffs c)
    (hc' : LinearMap.IsStarProductCoeffs c') (hD : IsStarEquivalence c c' D) (a b : P) :
    c' 1 a b = c 1 a b + a * D 1 b - D 1 (a * b) + D 1 a * b := by
  rcases hD with ⟨hD0, _, heq⟩
  have h1 := heq 1 a b
  have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have ha0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  have hp : ((0, 1) : ℕ × ℕ) ≠ (1, 0) := by decide
  rw [ha1, Finset.sum_pair hp, Finset.sum_pair hp] at h1
  simp only [ha0, ha1, Finset.sum_singleton, Finset.sum_pair hp, hD0, LinearMap.id_apply,
    hc.coeff_zero_apply, hc'.coeff_zero_apply] at h1
  linear_combination h1

/-- **Gauge invariance of the semiclassical Poisson bracket**: equivalent star products induce the
exact same first-order skew-symmetric bracket `starPoissonBracket c' = starPoissonBracket c`. -/
theorem starPoissonBracket_eq_of_isStarEquivalence {c c' : ℕ → P →ₗ[R] P →ₗ[R] P}
    {D : ℕ → P →ₗ[R] P} (hc : LinearMap.IsStarProductCoeffs c)
    (hc' : LinearMap.IsStarProductCoeffs c') (hD : IsStarEquivalence c c' D) :
    starPoissonBracket c' = starPoissonBracket c := by
  ext a b
  rw [starPoissonBracket_apply, starPoissonBracket_apply,
    c1_eq_add_coboundary_of_isStarEquivalence hc hc' hD a b,
    c1_eq_add_coboundary_of_isStarEquivalence hc hc' hD b a, mul_comm b a]
  ring

/-- Two-term first-order gauge series `D = id + ħ D₁` (`D 0 = id`, `D 1 = D₁`, `D_{m+2} = 0`). -/
def firstOrderGaugeSeries (D₁ : P →ₗ[R] P) : ℕ → P →ₗ[R] P
  | 0 => LinearMap.id
  | 1 => D₁
  | _ + 2 => 0

@[simp, grind =]
theorem firstOrderGaugeSeries_zero (D₁ : P →ₗ[R] P) :
    firstOrderGaugeSeries D₁ 0 = LinearMap.id := by rfl

@[simp, grind =]
theorem firstOrderGaugeSeries_one (D₁ : P →ₗ[R] P) :
    firstOrderGaugeSeries D₁ 1 = D₁ := by rfl

@[simp, grind =]
theorem firstOrderGaugeSeries_add_two (D₁ : P →ₗ[R] P) (m : ℕ) :
    firstOrderGaugeSeries D₁ (m + 2) = 0 := by rfl

/-- Closed-form star-product cochains `c'` obtained from `c` by the gauge transformation
`D = id + ħ D₁`, with `D⁻¹ = ∑_{k ≥ 0} (-1)^k ħ^k D₁^k`. -/
def firstOrderGaugeCoeffs (c : ℕ → P →ₗ[R] P →ₗ[R] P) (D₁ : P →ₗ[R] P) (n : ℕ) :
    P →ₗ[R] P →ₗ[R] P :=
  ∑ kr ∈ Finset.antidiagonal n,
    (-1 : R) ^ kr.1 •
      LinearMap.compr₂
        (∑ ip ∈ Finset.antidiagonal kr.2, ∑ uv ∈ Finset.antidiagonal ip.2,
          ((c ip.1).comp (firstOrderGaugeSeries D₁ uv.1)).compl₂
            (firstOrderGaugeSeries D₁ uv.2))
        (D₁ ^ kr.1)

/-- Pointwise evaluation of `FormalStarSeries.firstOrderGaugeCoeffs`. -/
theorem firstOrderGaugeCoeffs_apply (c : ℕ → P →ₗ[R] P →ₗ[R] P) (D₁ : P →ₗ[R] P)
    (n : ℕ) (a b : P) :
    firstOrderGaugeCoeffs c D₁ n a b =
      ∑ kr ∈ Finset.antidiagonal n,
        (-1 : R) ^ kr.1 •
          (D₁ ^ kr.1)
            (∑ ip ∈ Finset.antidiagonal kr.2, ∑ uv ∈ Finset.antidiagonal ip.2,
              c ip.1 (firstOrderGaugeSeries D₁ uv.1 a) (firstOrderGaugeSeries D₁ uv.2 b)) := by
  simp only [firstOrderGaugeCoeffs, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply]

private lemma sum_firstOrderGaugeSeries_apply (D₁ : P →ₗ[R] P) (G : ℕ → P) (m : ℕ) :
    (∑ ij ∈ Finset.antidiagonal m, firstOrderGaugeSeries D₁ ij.1 (G ij.2)) =
      match m with
      | 0 => G 0
      | r + 1 => G (r + 1) + D₁ (G r) := by
  rcases m with _ | r
  · simp
  · rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [firstOrderGaugeSeries_zero, LinearMap.id_apply]
    rcases r with _ | s
    · simp
    · rw [Finset.Nat.sum_antidiagonal_succ]
      dsimp only
      rw [firstOrderGaugeSeries_one]
      have htail :
          (∑ x ∈ Finset.antidiagonal s,
              firstOrderGaugeSeries D₁ (x.1 + 1 + 1) (G x.2)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp
      rw [htail, add_zero]

private lemma sum_firstOrderGaugeSeries_inv_apply (D₁ : P →ₗ[R] P) (F : ℕ → P) (n : ℕ) :
    (∑ ij ∈ Finset.antidiagonal n,
        firstOrderGaugeSeries D₁ ij.1
          (∑ kr ∈ Finset.antidiagonal ij.2, (-1 : R) ^ kr.1 • (D₁ ^ kr.1) (F kr.2))) =
      F n := by
  rw [sum_firstOrderGaugeSeries_apply D₁
    (fun m ↦ ∑ kr ∈ Finset.antidiagonal m, (-1 : R) ^ kr.1 • (D₁ ^ kr.1) (F kr.2)) n]
  rcases n with _ | n
  · simp
  · dsimp only
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [pow_zero, one_smul, one_apply_eq_self, map_sum]
    have hcancel :
        (∑ x ∈ Finset.antidiagonal n, (-1 : R) ^ (x.1 + 1) • (D₁ ^ (x.1 + 1)) (F x.2)) +
          (∑ x ∈ Finset.antidiagonal n, D₁ ((-1 : R) ^ x.1 • (D₁ ^ x.1) (F x.2))) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hd : D₁ ((D₁ ^ x.1) (F x.2)) = (D₁ ^ (x.1 + 1)) (F x.2) := by
        rw [pow_succ']
        rfl
      rw [map_smul, hd, pow_succ (-1 : R) x.1, mul_neg_one, neg_smul, neg_add_cancel]
    rw [add_assoc, hcancel, add_zero]

private lemma sum_inv_firstOrderGaugeSeries_apply (D₁ : P →ₗ[R] P) (G : ℕ → P) (n : ℕ) :
    (∑ kr ∈ Finset.antidiagonal n,
        (-1 : R) ^ kr.1 • (D₁ ^ kr.1)
          (∑ ij ∈ Finset.antidiagonal kr.2, firstOrderGaugeSeries D₁ ij.1 (G ij.2))) =
      G n := by
  rcases n with _ | n
  · simp
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k r ↦ (-1 : R) ^ k • (D₁ ^ k)
        (∑ ij ∈ Finset.antidiagonal r, firstOrderGaugeSeries D₁ ij.1 (G ij.2))) (n + 1)]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, sum_firstOrderGaugeSeries_apply D₁ G 0]
    have hrange :
        (∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ k • (D₁ ^ k)
              (∑ ij ∈ Finset.antidiagonal (n + 1 - k),
                firstOrderGaugeSeries D₁ ij.1 (G ij.2))) =
          (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k • (D₁ ^ k) (G (n + 1 - k))) +
            ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k • (D₁ ^ (k + 1)) (G (n - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, sum_firstOrderGaugeSeries_apply D₁ G ((n - k) + 1)]
      dsimp only
      have hd : (D₁ ^ k) (D₁ (G (n - k))) = (D₁ ^ (k + 1)) (G (n - k)) := by
        rw [pow_succ]
        rfl
      rw [map_add, smul_add, hd]
    rw [hrange, Finset.sum_range_succ' (fun k ↦ (-1 : R) ^ k • (D₁ ^ k) (G (n + 1 - k))) n]
    simp only [Nat.sub_zero, pow_zero, one_smul, one_apply_eq_self]
    have hshift :
        (∑ k ∈ Finset.range n, (-1 : R) ^ (k + 1) • (D₁ ^ (k + 1)) (G (n + 1 - (k + 1)))) =
          -∑ k ∈ Finset.range n, (-1 : R) ^ k • (D₁ ^ (k + 1)) (G (n - k)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hsub, pow_succ (-1 : R) k, mul_neg_one, neg_smul]
    rw [hshift, Finset.sum_range_succ (fun k ↦ (-1 : R) ^ k • (D₁ ^ (k + 1)) (G (n - k))) n]
    simp only [Nat.sub_self]
    have hlast :
        (-1 : R) ^ n • (D₁ ^ (n + 1)) (G 0) + (-1 : R) ^ (n + 1) • (D₁ ^ (n + 1)) (G 0) = 0 := by
      rw [pow_succ (-1 : R) n, mul_neg_one, neg_smul, add_neg_cancel]
    abel_nf at hlast ⊢
    linear_combination hlast

/-- `firstOrderGaugeSeries D₁` intertwines `firstOrderGaugeCoeffs c D₁` with `c` whenever
`D₁ 1 = 0`. -/
theorem isStarEquivalence_firstOrderGaugeCoeffs (c : ℕ → P →ₗ[R] P →ₗ[R] P)
    {D₁ : P →ₗ[R] P} (hD₁ : D₁ 1 = 0) :
    IsStarEquivalence c (firstOrderGaugeCoeffs c D₁) (firstOrderGaugeSeries D₁) := by
  refine ⟨rfl, fun m ↦ ?_, fun n a b ↦ ?_⟩
  · rcases m with _ | m
    · exact hD₁
    · rfl
  · simp only [firstOrderGaugeCoeffs_apply]
    exact sum_firstOrderGaugeSeries_inv_apply D₁
      (fun r ↦ ∑ ip ∈ Finset.antidiagonal r, ∑ uv ∈ Finset.antidiagonal ip.2,
        c ip.1 (firstOrderGaugeSeries D₁ uv.1 a) (firstOrderGaugeSeries D₁ uv.2 b)) n

private lemma sum_antidiagonal_delta_right {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (r : ℕ) :
    (∑ ij ∈ Finset.antidiagonal r, if ij.2 = 0 then f ij.1 else 0) = f r := by
  have h : ∀ ij ∈ Finset.antidiagonal r,
      (if ij.2 = 0 then f ij.1 else 0) = if ij = (r, 0) then f r else 0 := by
    intro ij hij
    rw [Finset.mem_antidiagonal] at hij
    rcases ij with ⟨u, v⟩
    rcases v with _ | v
    · simp only [Nat.add_zero] at hij
      subst hij
      simp
    · simp
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  simp [Finset.mem_antidiagonal]

private lemma sum_antidiagonal_delta_left {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (r : ℕ) :
    (∑ ij ∈ Finset.antidiagonal r, if ij.1 = 0 then f ij.2 else 0) = f r := by
  have h : ∀ ij ∈ Finset.antidiagonal r,
      (if ij.1 = 0 then f ij.2 else 0) = if ij = (0, r) then f r else 0 := by
    intro ij hij
    rw [Finset.mem_antidiagonal] at hij
    rcases ij with ⟨u, v⟩
    rcases u with _ | u
    · simp only [Nat.zero_add] at hij
      subst hij
      simp
    · simp
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  simp [Finset.mem_antidiagonal]

private lemma sum_c_firstOrderGaugeSeries_one_left {c : ℕ → P →ₗ[R] P →ₗ[R] P}
    (hc : LinearMap.IsStarProductCoeffs c) {D₁ : P →ₗ[R] P} (hD₁ : D₁ 1 = 0)
    (a : P) (r : ℕ) :
    (∑ ip ∈ Finset.antidiagonal r, ∑ uv ∈ Finset.antidiagonal ip.2,
        c ip.1 (firstOrderGaugeSeries D₁ uv.1 1) (firstOrderGaugeSeries D₁ uv.2 a)) =
      firstOrderGaugeSeries D₁ r a := by
  have hD_one : ∀ m : ℕ, m ≠ 0 → firstOrderGaugeSeries D₁ m 1 = 0 := by
    rintro (_ | _ | m) hm <;> [exact False.elim (hm rfl); exact hD₁; rfl]
  have h1 : ∀ ip ∈ Finset.antidiagonal r,
      (∑ uv ∈ Finset.antidiagonal ip.2,
          c ip.1 (firstOrderGaugeSeries D₁ uv.1 1) (firstOrderGaugeSeries D₁ uv.2 a)) =
        if ip.1 = 0 then firstOrderGaugeSeries D₁ ip.2 a else 0 := by
    intro ip hip
    rw [Finset.mem_antidiagonal] at hip
    rcases ip with ⟨i, p⟩
    rcases i with _ | i
    · simp only [↓reduceIte]
      have huv : ∀ uv ∈ Finset.antidiagonal p,
          c 0 (firstOrderGaugeSeries D₁ uv.1 1) (firstOrderGaugeSeries D₁ uv.2 a) =
            if uv.1 = 0 then firstOrderGaugeSeries D₁ uv.2 a else 0 := by
        intro uv _
        rcases uv with ⟨u, v⟩
        rcases u with _ | u
        · simp [hc.coeff_zero_apply]
        · simp [hD_one (u + 1) (by omega)]
      rw [Finset.sum_congr rfl huv]
      exact sum_antidiagonal_delta_left (fun v ↦ firstOrderGaugeSeries D₁ v a) p
    · simp only [Nat.add_one_ne_zero, ↓reduceIte]
      refine Finset.sum_eq_zero fun uv _ ↦ ?_
      rcases uv with ⟨u, v⟩
      rcases u with _ | u
      · simp [hc.one_left_succ]
      · simp [hD_one (u + 1) (by omega)]
  rw [Finset.sum_congr rfl h1]
  exact sum_antidiagonal_delta_left (fun p ↦ firstOrderGaugeSeries D₁ p a) r

private lemma sum_c_firstOrderGaugeSeries_one_right {c : ℕ → P →ₗ[R] P →ₗ[R] P}
    (hc : LinearMap.IsStarProductCoeffs c) {D₁ : P →ₗ[R] P} (hD₁ : D₁ 1 = 0)
    (a : P) (r : ℕ) :
    (∑ ip ∈ Finset.antidiagonal r, ∑ uv ∈ Finset.antidiagonal ip.2,
        c ip.1 (firstOrderGaugeSeries D₁ uv.1 a) (firstOrderGaugeSeries D₁ uv.2 1)) =
      firstOrderGaugeSeries D₁ r a := by
  have hD_one : ∀ m : ℕ, m ≠ 0 → firstOrderGaugeSeries D₁ m 1 = 0 := by
    rintro (_ | _ | m) hm <;> [exact False.elim (hm rfl); exact hD₁; rfl]
  have h1 : ∀ ip ∈ Finset.antidiagonal r,
      (∑ uv ∈ Finset.antidiagonal ip.2,
          c ip.1 (firstOrderGaugeSeries D₁ uv.1 a) (firstOrderGaugeSeries D₁ uv.2 1)) =
        if ip.1 = 0 then firstOrderGaugeSeries D₁ ip.2 a else 0 := by
    intro ip hip
    rw [Finset.mem_antidiagonal] at hip
    rcases ip with ⟨i, p⟩
    rcases i with _ | i
    · simp only [↓reduceIte]
      have huv : ∀ uv ∈ Finset.antidiagonal p,
          c 0 (firstOrderGaugeSeries D₁ uv.1 a) (firstOrderGaugeSeries D₁ uv.2 1) =
            if uv.2 = 0 then firstOrderGaugeSeries D₁ uv.1 a else 0 := by
        intro uv _
        rcases uv with ⟨u, v⟩
        rcases v with _ | v
        · simp [hc.coeff_zero_apply]
        · simp [hD_one (v + 1) (by omega)]
      rw [Finset.sum_congr rfl huv]
      exact sum_antidiagonal_delta_right (fun u ↦ firstOrderGaugeSeries D₁ u a) p
    · simp only [Nat.add_one_ne_zero, ↓reduceIte]
      refine Finset.sum_eq_zero fun uv _ ↦ ?_
      rcases uv with ⟨u, v⟩
      rcases v with _ | v
      · simp [hc.one_right_succ]
      · simp [hD_one (v + 1) (by omega)]
  rw [Finset.sum_congr rfl h1]
  exact sum_antidiagonal_delta_left (fun p ↦ firstOrderGaugeSeries D₁ p a) r

private lemma sum_antidiagonal_assoc_swap (F : ℕ → ℕ → ℕ → P) (m : ℕ) :
    (∑ ij ∈ Finset.antidiagonal m, ∑ kl ∈ Finset.antidiagonal ij.2, F ij.1 kl.1 kl.2) =
      ∑ rw ∈ Finset.antidiagonal m, ∑ kj ∈ Finset.antidiagonal rw.1, F kj.1 kj.2 rw.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun x _ ↦ ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
    (fun x hx ↦ by
      rcases x with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
      exact ⟨by omega, trivial⟩)
    (fun x₁ hx₁ x₂ hx₂ h ↦ by
      rcases x₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
      rcases x₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
      dsimp only at h
      injection h with h1 h2
      injection h1 with h1a h1b
      injection h2 with h2a h2b
      subst h2a h2b h1b
      have hb : b₁ = b₂ := by omega
      subst hb
      rfl)
    (fun y hy ↦ by
      rcases y with ⟨⟨r, w⟩, ⟨k, j⟩⟩
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
      refine ⟨⟨(k, j + w), (j, w)⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
        exact ⟨by omega, trivial⟩
      · exact Sigma.ext (Prod.ext (by dsimp only; omega) rfl) (heq_of_eq rfl))
    (fun _ _ ↦ rfl)

private lemma sum_antidiagonal_prod_swap (G : ℕ → ℕ → ℕ → ℕ → P) (p : ℕ) :
    (∑ zw ∈ Finset.antidiagonal p, ∑ uv ∈ Finset.antidiagonal zw.1,
        ∑ ab ∈ Finset.antidiagonal zw.2, G uv.1 uv.2 ab.1 ab.2) =
      ∑ qs ∈ Finset.antidiagonal p, ∑ ua ∈ Finset.antidiagonal qs.1,
        ∑ vb ∈ Finset.antidiagonal qs.2, G ua.1 vb.1 ua.2 vb.2 := by
  have hprod : ∀ (H : (ℕ × ℕ) → (ℕ × ℕ) → P) (s t : ℕ),
      (∑ x ∈ Finset.antidiagonal s, ∑ y ∈ Finset.antidiagonal t, H x y) =
        ∑ xy ∈ Finset.antidiagonal s ×ˢ Finset.antidiagonal t, H xy.1 xy.2 :=
    fun H s t ↦
      (Finset.sum_product (Finset.antidiagonal s) (Finset.antidiagonal t)
        (fun xy ↦ H xy.1 xy.2)).symm
  simp only [hprod]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun x _ ↦ ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2),
      ((x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2))⟩)
    (fun x hx ↦ by
      rcases x with ⟨⟨z₁, w₁⟩, ⟨⟨u₁, v₁⟩, ⟨a₁, b₁⟩⟩⟩
      simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal] at hx ⊢
      exact ⟨by omega, trivial, trivial⟩)
    (fun x₁ hx₁ x₂ hx₂ h ↦ by
      rcases x₁ with ⟨⟨z₁, w₁⟩, ⟨⟨u₁, v₁⟩, ⟨a₁, b₁⟩⟩⟩
      rcases x₂ with ⟨⟨z₂, w₂⟩, ⟨⟨u₂, v₂⟩, ⟨a₂, b₂⟩⟩⟩
      simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal] at hx₁ hx₂
      dsimp only at h
      injection h with h1 h2
      injection h2 with h2a h2b
      injection h2a with hu ha
      injection h2b with hv hb
      subst hu ha hv hb
      have hz : z₁ = z₂ := by omega
      have hw : w₁ = w₂ := by omega
      subst hz hw
      rfl)
    (fun y hy ↦ by
      rcases y with ⟨⟨q, s⟩, ⟨⟨u, a⟩, ⟨v, b⟩⟩⟩
      simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal] at hy
      refine ⟨⟨(u + v, a + b), ((u, v), (a, b))⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal]
        exact ⟨by omega, trivial, trivial⟩
      · dsimp only
        congr 1
        ext <;> dsimp <;> omega)
    (fun _ _ ↦ rfl)

private noncomputable def rawStarMul (c' : ℕ → P →ₗ[R] P →ₗ[R] P)
    (s₁ s₂ : PowerSeries P) : PowerSeries P :=
  PowerSeries.mk fun m ↦
    ∑ ip ∈ Finset.antidiagonal m, ∑ uv ∈ Finset.antidiagonal ip.2,
      c' ip.1 (PowerSeries.coeff uv.1 s₁) (PowerSeries.coeff uv.2 s₂)

private lemma coeff_rawStarMul_C_right (c' : ℕ → P →ₗ[R] P →ₗ[R] P)
    (s₁ : PowerSeries P) (x : P) (n : ℕ) :
    PowerSeries.coeff n (rawStarMul c' s₁ (PowerSeries.C x)) =
      ∑ ij ∈ Finset.antidiagonal n, c' ij.1 (PowerSeries.coeff ij.2 s₁) x := by
  simp only [rawStarMul, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  have huv : ∀ uv ∈ Finset.antidiagonal ij.2,
      c' ij.1 (PowerSeries.coeff uv.1 s₁) (PowerSeries.coeff uv.2 (PowerSeries.C x)) =
        if uv.2 = 0 then c' ij.1 (PowerSeries.coeff uv.1 s₁) x else 0 := by
    intro uv _
    rcases uv with ⟨u, v⟩
    rcases v with _ | v <;> simp
  rw [Finset.sum_congr rfl huv]
  exact sum_antidiagonal_delta_right (fun u ↦ c' ij.1 (PowerSeries.coeff u s₁) x) ij.2

private lemma coeff_rawStarMul_C_left (c' : ℕ → P →ₗ[R] P →ₗ[R] P)
    (x : P) (s₂ : PowerSeries P) (n : ℕ) :
    PowerSeries.coeff n (rawStarMul c' (PowerSeries.C x) s₂) =
      ∑ ij ∈ Finset.antidiagonal n, c' ij.1 x (PowerSeries.coeff ij.2 s₂) := by
  simp only [rawStarMul, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  have huv : ∀ uv ∈ Finset.antidiagonal ij.2,
      c' ij.1 (PowerSeries.coeff uv.1 (PowerSeries.C x)) (PowerSeries.coeff uv.2 s₂) =
        if uv.1 = 0 then c' ij.1 x (PowerSeries.coeff uv.2 s₂) else 0 := by
    intro uv _
    rcases uv with ⟨u, v⟩
    rcases u with _ | u <;> simp
  rw [Finset.sum_congr rfl huv]
  exact sum_antidiagonal_delta_left (fun v ↦ c' ij.1 x (PowerSeries.coeff v s₂)) ij.2

private lemma coeff_rawStarMul_C_C (c' : ℕ → P →ₗ[R] P →ₗ[R] P) (x y : P) (r : ℕ) :
    PowerSeries.coeff r (rawStarMul c' (PowerSeries.C x) (PowerSeries.C y)) = c' r x y := by
  rw [coeff_rawStarMul_C_right]
  have hip : ∀ ij ∈ Finset.antidiagonal r,
      c' ij.1 (PowerSeries.coeff ij.2 (PowerSeries.C x)) y =
        if ij.2 = 0 then c' ij.1 x y else 0 := by
    intro ij _
    rcases ij with ⟨i, p⟩
    rcases p with _ | p <;> simp
  rw [Finset.sum_congr rfl hip]
  exact sum_antidiagonal_delta_right (fun i ↦ c' i x y) r

private noncomputable def gaugeTransformSeries (c : ℕ → P →ₗ[R] P →ₗ[R] P) (D₁ : P →ₗ[R] P) :
    PowerSeries P →ₗ[R] FormalStarSeries c where
  toFun s₁ := ⟨PowerSeries.mk fun m ↦
    ∑ ij ∈ Finset.antidiagonal m, firstOrderGaugeSeries D₁ ij.1 (PowerSeries.coeff ij.2 s₁)⟩
  map_add' s₁ s₂ := ext_coeff fun m ↦ by
    simp [coeff_mk, map_add, Finset.sum_add_distrib]
  map_smul' r s₁ := ext_coeff fun m ↦ by
    simp [coeff_mk, map_smul, Finset.smul_sum]

private lemma gaugeTransformSeries_injective (c : ℕ → P →ₗ[R] P →ₗ[R] P) (D₁ : P →ₗ[R] P) :
    Function.Injective (gaugeTransformSeries c D₁) := by
  intro s₁ s₂ h
  ext m
  have hm : ∀ r, (gaugeTransformSeries c D₁ s₁).coeff r =
      (gaugeTransformSeries c D₁ s₂).coeff r := fun r ↦ congrArg (coeff r) h
  rw [← sum_inv_firstOrderGaugeSeries_apply D₁ (fun k ↦ PowerSeries.coeff k s₁) m,
    ← sum_inv_firstOrderGaugeSeries_apply D₁ (fun k ↦ PowerSeries.coeff k s₂) m]
  refine Finset.sum_congr rfl fun kr _ ↦ ?_
  have hmr := hm kr.2
  simp only [gaugeTransformSeries, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk,
    PowerSeries.coeff_mk] at hmr
  rw [hmr]

private lemma gaugeTransformSeries_rawStarMul {c : ℕ → P →ₗ[R] P →ₗ[R] P}
    {D₁ : P →ₗ[R] P} (hD₁ : D₁ 1 = 0) (s₁ s₂ : PowerSeries P) :
    gaugeTransformSeries c D₁ (rawStarMul (firstOrderGaugeCoeffs c D₁) s₁ s₂) =
      gaugeTransformSeries c D₁ s₁ * gaugeTransformSeries c D₁ s₂ := by
  let c' := firstOrderGaugeCoeffs c D₁
  let D := firstOrderGaugeSeries D₁
  have hinter := isStarEquivalence_firstOrderGaugeCoeffs c hD₁
  refine ext_coeff fun m ↦ ?_
  simp only [gaugeTransformSeries, rawStarMul, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk,
    PowerSeries.coeff_mk, coeff_mul, map_sum]
  rw [sum_antidiagonal_assoc_swap
    (fun k j w ↦ ∑ uv ∈ Finset.antidiagonal w,
      D k (c' j (PowerSeries.coeff uv.1 s₁) (PowerSeries.coeff uv.2 s₂))) m]
  have hstep1 :
      (∑ rw ∈ Finset.antidiagonal m, ∑ kj ∈ Finset.antidiagonal rw.1,
          ∑ uv ∈ Finset.antidiagonal rw.2,
            D kj.1 (c' kj.2 (PowerSeries.coeff uv.1 s₁) (PowerSeries.coeff uv.2 s₂))) =
        ∑ rw ∈ Finset.antidiagonal m, ∑ ab ∈ Finset.antidiagonal rw.2,
          ∑ iz ∈ Finset.antidiagonal rw.1, ∑ uv ∈ Finset.antidiagonal iz.2,
            c iz.1 (D uv.1 (PowerSeries.coeff ab.1 s₁))
              (D uv.2 (PowerSeries.coeff ab.2 s₂)) := by
    refine Finset.sum_congr rfl fun rw _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    exact hinter.2.2 rw.1 (PowerSeries.coeff ab.1 s₁) (PowerSeries.coeff ab.2 s₂)
  have hstep2 :
      (∑ rw ∈ Finset.antidiagonal m, ∑ ab ∈ Finset.antidiagonal rw.2,
          ∑ iz ∈ Finset.antidiagonal rw.1, ∑ uv ∈ Finset.antidiagonal iz.2,
            c iz.1 (D uv.1 (PowerSeries.coeff ab.1 s₁))
              (D uv.2 (PowerSeries.coeff ab.2 s₂))) =
        ∑ rw ∈ Finset.antidiagonal m, ∑ iz ∈ Finset.antidiagonal rw.1,
          ∑ uv ∈ Finset.antidiagonal iz.2, ∑ ab ∈ Finset.antidiagonal rw.2,
            c iz.1 (D uv.1 (PowerSeries.coeff ab.1 s₁))
              (D uv.2 (PowerSeries.coeff ab.2 s₂)) := by
    refine Finset.sum_congr rfl fun rw _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun iz _ ↦ Finset.sum_comm
  rw [hstep1, hstep2, ← sum_antidiagonal_assoc_swap
    (fun i z w ↦ ∑ uv ∈ Finset.antidiagonal z, ∑ ab ∈ Finset.antidiagonal w,
      c i (D uv.1 (PowerSeries.coeff ab.1 s₁)) (D uv.2 (PowerSeries.coeff ab.2 s₂))) m]
  refine Finset.sum_congr rfl fun ip _ ↦ ?_
  rw [sum_antidiagonal_prod_swap
    (fun u v a b ↦ c ip.1 (D u (PowerSeries.coeff a s₁)) (D v (PowerSeries.coeff b s₂))) ip.2]
  refine Finset.sum_congr rfl fun qs _ ↦ ?_
  simp only [LinearMap.sum_apply]
  exact Finset.sum_comm

private lemma sum_firstOrderGaugeSeries_const_antidiag (D₁ : P →ₗ[R] P) (a : P) (r : ℕ) :
    (∑ ij ∈ Finset.antidiagonal r,
        firstOrderGaugeSeries D₁ ij.1 (if ij.2 = 0 then a else 0)) =
      firstOrderGaugeSeries D₁ r a := by
  have h : ∀ ij ∈ Finset.antidiagonal r,
      firstOrderGaugeSeries D₁ ij.1 (if ij.2 = 0 then a else 0) =
        if ij.2 = 0 then firstOrderGaugeSeries D₁ ij.1 a else 0 := by
    intro ij _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h]
  exact sum_antidiagonal_delta_right (fun u ↦ firstOrderGaugeSeries D₁ u a) r

/-- If `c` forms normalized star-product cochains and `D₁ 1 = 0`, then `firstOrderGaugeCoeffs c D₁`
also forms normalized star-product cochains. -/
theorem isStarProductCoeffs_firstOrderGaugeCoeffs {c : ℕ → P →ₗ[R] P →ₗ[R] P}
    (hc : LinearMap.IsStarProductCoeffs c) {D₁ : P →ₗ[R] P} (hD₁ : D₁ 1 = 0) :
    LinearMap.IsStarProductCoeffs (firstOrderGaugeCoeffs c D₁) := by
  rw [LinearMap.isStarProductCoeffs_iff]
  refine ⟨?_, fun m a ↦ ?_, fun m a ↦ ?_, fun n a b d ↦ ?_⟩
  -- Step 1: Zeroth cochain normalization `c' 0 = LinearMap.mul R P`
  · ext a b
    simp [firstOrderGaugeCoeffs_apply, hc.coeff_zero_apply]
  -- Step 2: Left unit normalization `c' (m + 1) 1 a = 0`
  · rw [firstOrderGaugeCoeffs_apply]
    simp only [sum_c_firstOrderGaugeSeries_one_left hc hD₁ a]
    have hinv := sum_inv_firstOrderGaugeSeries_apply D₁ (fun k ↦ if k = 0 then a else 0) (m + 1)
    simp only [sum_firstOrderGaugeSeries_const_antidiag, Nat.add_one_ne_zero, ↓reduceIte] at hinv
    exact hinv
  -- Step 3: Right unit normalization `c' (m + 1) a 1 = 0`
  · rw [firstOrderGaugeCoeffs_apply]
    simp only [sum_c_firstOrderGaugeSeries_one_right hc hD₁ a]
    have hinv := sum_inv_firstOrderGaugeSeries_apply D₁ (fun k ↦ if k = 0 then a else 0) (m + 1)
    simp only [sum_firstOrderGaugeSeries_const_antidiag, Nat.add_one_ne_zero, ↓reduceIte] at hinv
    exact hinv
  -- Step 4: Gerstenhaber associativity via transport along the gauge automorphism
  · have : Fact (LinearMap.IsStarProductCoeffs c) := ⟨hc⟩
    let c' := firstOrderGaugeCoeffs c D₁
    have hassoc :
        rawStarMul c' (rawStarMul c' (PowerSeries.C a) (PowerSeries.C b)) (PowerSeries.C d) =
          rawStarMul c' (PowerSeries.C a)
            (rawStarMul c' (PowerSeries.C b) (PowerSeries.C d)) := by
      apply gaugeTransformSeries_injective c D₁
      dsimp only [c']
      rw [gaugeTransformSeries_rawStarMul hD₁, gaugeTransformSeries_rawStarMul hD₁,
        gaugeTransformSeries_rawStarMul hD₁, gaugeTransformSeries_rawStarMul hD₁, mul_assoc]
    have hcoeff := congrArg (PowerSeries.coeff n) hassoc
    rw [coeff_rawStarMul_C_right, coeff_rawStarMul_C_left] at hcoeff
    simpa only [coeff_rawStarMul_C_C] using hcoeff

/-- **Skew-symmetric first-order representative**: if `c` forms normalized star-product cochains,
`D₁ 1 = 0`, and the symmetric part `c 1 a b + c 1 b a` equals
`(2 : R) • (D₁ (a * b) - a * D₁ b - D₁ a * b)`, then the equivalent star product
`firstOrderGaugeCoeffs c D₁` satisfies `c' 1 a b + c' 1 b a = 0`. -/
theorem skewSymm_firstOrderGaugeCoeffs {c : ℕ → P →ₗ[R] P →ₗ[R] P}
    (hc : LinearMap.IsStarProductCoeffs c) {D₁ : P →ₗ[R] P} (hD₁ : D₁ 1 = 0)
    (hsym : ∀ a b : P,
      c 1 a b + c 1 b a = (2 : R) • (D₁ (a * b) - a * D₁ b - D₁ a * b))
    (a b : P) :
    firstOrderGaugeCoeffs c D₁ 1 a b + firstOrderGaugeCoeffs c D₁ 1 b a = 0 := by
  have hc' := isStarProductCoeffs_firstOrderGaugeCoeffs hc hD₁
  have hD := isStarEquivalence_firstOrderGaugeCoeffs c hD₁
  have h1 := c1_eq_add_coboundary_of_isStarEquivalence hc hc' hD a b
  have h2 := c1_eq_add_coboundary_of_isStarEquivalence hc hc' hD b a
  simp only [firstOrderGaugeSeries_one] at h1 h2
  have hs := hsym a b
  rw [two_smul] at hs
  rw [h1, h2, mul_comm b a]
  linear_combination hs

/-- Concrete realization on arbitrary two-parameter exponential bidifferential star products
`expBidiffCoeffs Dx Dy α β` over a `ℚ`-algebra `R`: gauge-transforming by
`D₁ = (algebraMap ℚ R 2⁻¹ * (α + β)) • (Dx ∘ Dy)` produces an equivalent normalized star
product whose first-order cochain is strictly skew-symmetric. -/
theorem skewSymm_firstOrderGaugeCoeffs_expBidiffCoeffs [Algebra ℚ R]
    {Dx Dy : Derivation R P P} (hcomm : ∀ x : P, Dx (Dy x) = Dy (Dx x))
    (α β : R) :
    let D₁ : P →ₗ[R] P :=
      (algebraMap ℚ R (2 : ℚ)⁻¹ * (α + β)) • (Dx.toLinearMap.comp Dy.toLinearMap)
    let c := LinearMap.expBidiffCoeffs Dx Dy α β
    let c' := firstOrderGaugeCoeffs c D₁
    LinearMap.IsStarProductCoeffs c' ∧
      IsStarEquivalence c c' (firstOrderGaugeSeries D₁) ∧
      ∀ a b : P, c' 1 a b = -c' 1 b a := by
  intro D₁ c c'
  have hc : LinearMap.IsStarProductCoeffs c :=
    LinearMap.isStarProductCoeffs_expBidiffCoeffs Dx Dy hcomm α β
  have hD₁ : D₁ 1 = 0 := by
    simp [D₁]
  have hsym : ∀ a b : P,
      c 1 a b + c 1 b a = (2 : R) • (D₁ (a * b) - a * D₁ b - D₁ a * b) := by
    intro a b
    dsimp only [c, D₁]
    rw [LinearMap.expBidiffCoeffs_one_apply_apply, LinearMap.expBidiffCoeffs_one_apply_apply]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
      Derivation.leibniz, map_add, smul_eq_mul]
    have h2 : (2 : R) * algebraMap ℚ R (2 : ℚ)⁻¹ = 1 := by
      have hq : ((2 : ℚ) * (2 : ℚ)⁻¹) = 1 := by norm_num
      have hqr := congrArg (algebraMap ℚ R) hq
      rw [map_mul, map_ofNat, map_one] at hqr
      exact hqr
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    simp only [map_mul, map_add]
    have hcalc :
        Dx a * Dy b + Dy a * Dx b =
          (a * Dx (Dy b) + Dx a * Dy b + (Dy a * Dx b + Dx (Dy a) * b)) -
            a * Dx (Dy b) - Dx (Dy a) * b := by ring
    calc
      algebraMap R P α * (Dx a * Dy b) + algebraMap R P β * (Dy a * Dx b) +
            (algebraMap R P α * (Dx b * Dy a) + algebraMap R P β * (Dy b * Dx a))
          = algebraMap R P (α + β) * (Dx a * Dy b + Dy a * Dx b) := by
        rw [map_add]; ring
      _ = algebraMap R P ((2 : R) * (algebraMap ℚ R (2 : ℚ)⁻¹ * (α + β))) *
            ((a * Dx (Dy b) + Dx a * Dy b + (Dy a * Dx b + Dx (Dy a) * b)) -
              a * Dx (Dy b) - Dx (Dy a) * b) := by
        have h2' : (2 : R) * (algebraMap ℚ R (2 : ℚ)⁻¹ * (α + β)) = α + β := by
          rw [← mul_assoc, h2, one_mul]
        rw [h2', ← hcalc]
      _ = _ := by
        simp only [map_mul, map_add]
        ring
  refine ⟨isStarProductCoeffs_firstOrderGaugeCoeffs hc hD₁,
    isStarEquivalence_firstOrderGaugeCoeffs c hD₁, fun a b ↦ ?_⟩
  exact eq_neg_of_add_eq_zero_left (skewSymm_firstOrderGaugeCoeffs hc hD₁ hsym a b)

end StarProductEquivalence

end FormalStarSeries
