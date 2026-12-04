module

public import PaperLib.KnotTheory.TorusSkein.LensSpaceReduction
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Hoste–Przytycki Basis Theorem for Lens-Space Skein Modules

This module proves the Hoste–Przytycki basis theorem (Theorem 4 of Hoste–Przytycki, 1993) for the
Kauffman bracket skein module `LensSkeinModule R q p s hcop` of a three-dimensional lens space
$L(p, s)$ over an arbitrary commutative ring $R$ at a unit $q \in R^\times$: for every integer
$p \ge 1$ and $s \in \mathbb{Z}$ with $\gcd(p, s) = 1$, $K_q(L(p, s))$ is a free $R$-module of
rank $\lfloor p / 2 \rfloor + 1$ with Chebyshev basis $\{S_0, \dots, S_{\lfloor p/2 \rfloor}\}$
and monomial basis $\{1, y, \dots, y^{\lfloor p/2 \rfloor}\}$.

Linear independence is proved constructively under standard Lean axioms by constructing the exact
`(p / 2 + 1)`-dimensional space of dihedral-covariant dual functionals over a field `K` with
`q^4 ≠ 1`, lifting to the universal ring `LaurentPolynomial ℤ`, and specializing to an arbitrary
commutative ring `R`.

## Main declarations

- `KnotTheory.LensSkeinModule.chebyshevBasis`,
  `KnotTheory.LensSkeinModule.chebyshevBasis_apply`
- `KnotTheory.LensSkeinModule.monomialBasis`,
  `KnotTheory.LensSkeinModule.monomialBasis_apply`
- `KnotTheory.LensSkeinModule.instModuleFree`,
  `KnotTheory.LensSkeinModule.finrank_eq`
-/

public section

open Polynomial
open scoped BigOperators

namespace KnotTheory

namespace LensSkeinModule

/-! ### 1. Hoste–Przytycki (1993) Theorem 4: Linear Independence and Bases -/

section HostePrzytycki

private theorem negOne_zpow_mul_self (R : Type*) [CommRing R] (a : ℤ) :
    ((-1 : Rˣ) ^ a : Rˣ) * (-1 : Rˣ) ^ a = 1 := by
  rw [← zpow_add, show a + a = 2 * a by ring, zpow_mul]
  ext; simp

private theorem chebyshev_S_neg_sub (R : Type*) [CommRing R] (k : ℤ) :
    Polynomial.Chebyshev.S R (-k - 1) = -Polynomial.Chebyshev.S R (k - 1) :=
  Polynomial.Chebyshev.S_neg_sub_one R k

/-- `R`-linear map `Polynomial R →ₗ[R] M` sending `S_{k - 1}` to `ψ k` for every `k : ℤ`,
for any odd function `ψ : ℤ → M`. -/
private noncomputable def chebyshevLinearMap {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (ψ : ℤ → M) : Polynomial R →ₗ[R] M :=
  (Finsupp.linearCombination R fun k : ℤ ↦ if 0 < k then ψ k else 0) ∘ₗ laurentEmbed R 1

private theorem chebyshevLinearMap_chebyshev_S {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {ψ : ℤ → M} (h0 : ψ 0 = 0) (hodd : ∀ k : ℤ, ψ (-k) = -ψ k) (n : ℤ) :
    chebyshevLinearMap ψ (Polynomial.Chebyshev.S R (n - 1)) = ψ n := by
  rw [chebyshevLinearMap, LinearMap.comp_apply, laurentEmbed_chebyshev_S, sub_add_cancel,
    map_sub, basisY_def, basisY_def, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, one_smul, one_smul]
  rcases lt_trichotomy 0 n with hn | rfl | hn
  · split_ifs with h1 h2 <;> first | exact sub_zero _ | omega
  · simp [h0]
  · split_ifs with h1 h2
    · omega
    · omega
    · rw [zero_sub, hodd, neg_neg]
    · omega

/-! #### 1a. Dual Functional Construction over a Field `K` with `q^4 ≠ 1` -/

section FieldDual
variable {K : Type*} [Field K]

/-- Sign factor `-(-1)^s : Kˣ` appearing in the periodicity of `G`. -/
private def periodSign (s : ℤ) : Kˣ := -((-1 : Kˣ) ^ s)

private theorem periodSign_sq (s : ℤ) : (periodSign (K := K) s) ^ 2 = 1 := by
  rw [periodSign, neg_sq, sq, negOne_zpow_mul_self]

/-- Dihedral-covariant function `G : ℤ → K` parameterized freely by
`g : Fin (p / 2 + 1) → K` at `a, a + 1, ..., a + p / 2`. -/
private noncomputable def dualG (q : Kˣ) (p : ℕ) (s : ℤ) (g : Fin (p / 2 + 1) → K) (m : ℤ) :
    K :=
  let a := TorusSkein.lensGluingA p s
  let b := TorusSkein.lensGluingB p s
  let k : ℤ := (m - a) / (p : ℤ)
  let r : ℕ := ((m - a) % (p : ℤ)).toNat
  let m0 : ℤ := a + (r : ℤ)
  let base : K :=
    if hr : r ≤ p / 2 then
      g ⟨r, by omega⟩
    else
      (((periodSign (K := K) s *
          q ^ (2 + s * (2 * (a - ((p - r : ℕ) : ℤ)) + (p : ℤ)) -
            4 * b * ((p - r : ℕ) : ℤ)) : Kˣ) : K)) *
        g ⟨p - r, by omega⟩
  (((periodSign (K := K) s ^ k *
      q ^ (2 * k + 2 * s * k * m0 + s * (p : ℤ) * k ^ 2) : Kˣ) : K)) * base

private theorem dualG_at_base (q : Kˣ) (p : ℕ) (s : ℤ) (hp : 1 ≤ p)
    (g : Fin (p / 2 + 1) → K) (j : Fin (p / 2 + 1)) :
    dualG q p s g (TorusSkein.lensGluingA p s + (j : ℕ)) = g j := by
  have hj := j.2
  have hj_lt : (j : ℤ) < (p : ℤ) := by omega
  have hdiv : ((j : ℕ) : ℤ) / (p : ℤ) = 0 := Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) hj_lt
  have hmod : ((j : ℕ) : ℤ) % (p : ℤ) = (j : ℕ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) hj_lt
  have hjle : (j : ℕ) ≤ p / 2 := by omega
  simp only [dualG, add_sub_cancel_left, hdiv, hmod, Int.toNat_natCast, hjle, ↓reduceDIte,
    zpow_zero, mul_zero, zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0), one_mul,
    Units.val_one]

private theorem dualG_shift (q : Kˣ) (p : ℕ) (s : ℤ) (hp : 1 ≤ p)
    (g : Fin (p / 2 + 1) → K) (m : ℤ) :
    dualG q p s g (m + (p : ℤ)) =
      (((periodSign (K := K) s * q ^ (2 + s * (2 * m + (p : ℤ))) : Kˣ) : K)) *
        dualG q p s g m := by
  set a := TorusSkein.lensGluingA p s
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
  have hsub : m + (p : ℤ) - a = (m - a) + (p : ℤ) := by ring
  have hdiv : ((m - a) + (p : ℤ)) / (p : ℤ) = (m - a) / (p : ℤ) + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hp0]
  have hmod : ((m - a) + (p : ℤ)) % (p : ℤ) = (m - a) % (p : ℤ) := Int.add_emod_right _ _
  have hm_eq : m = a + ((m - a) % (p : ℤ)).toNat + ((m - a) / (p : ℤ)) * (p : ℤ) := by
    have hnn := Int.emod_nonneg (m - a) hp0
    have hcast : (((m - a) % (p : ℤ)).toNat : ℤ) = (m - a) % (p : ℤ) := Int.toNat_of_nonneg hnn
    have hd := Int.mul_ediv_add_emod (m - a) (p : ℤ)
    linarith
  dsimp only [dualG]
  simp only [show TorusSkein.lensGluingA p s = a from rfl, hsub, hdiv, hmod]
  rw [← mul_assoc]
  congr 1
  rw [← Units.val_mul]
  congr 1
  set k := (m - a) / (p : ℤ)
  set m0 := a + (((m - a) % (p : ℤ)).toNat : ℤ)
  rw [zpow_add (periodSign (K := K) s), zpow_one, mul_mul_mul_comm, ← zpow_add,
    mul_comm (periodSign s ^ k)]
  congr 2
  have hm' : m = m0 + k * (p : ℤ) := by simpa [m0, k] using hm_eq
  rw [hm']
  ring

private theorem dualG_refl (q : Kˣ) (p : ℕ) (s : ℤ) (hp : 1 ≤ p)
    (hcop : Int.gcd (p : ℤ) s = 1) (g : Fin (p / 2 + 1) → K) (n : ℤ) :
    dualG q p s g (TorusSkein.lensGluingA p s + n) =
      ((q ^ (4 * TorusSkein.lensGluingB p s * n) : Kˣ) : K) *
        dualG q p s g (TorusSkein.lensGluingA p s - n) := by
  set a := TorusSkein.lensGluingA p s
  set b := TorusSkein.lensGluingB p s
  have hbez : s * a - (p : ℤ) * b = -1 := TorusSkein.lensGluing_bezout p s hcop
  -- First prove the reflection identity is invariant under `n ↦ n + p` and `n ↦ n - p`
  have hstep (x : ℤ) :
      (dualG q p s g (a + (x + (p : ℤ))) =
          ((q ^ (4 * b * (x + (p : ℤ))) : Kˣ) : K) * dualG q p s g (a - (x + (p : ℤ)))) ↔
      (dualG q p s g (a + x) =
          ((q ^ (4 * b * x) : Kˣ) : K) * dualG q p s g (a - x)) := by
    have h1 : a + (x + (p : ℤ)) = (a + x) + (p : ℤ) := by ring
    have h2 : a - x = (a - (x + (p : ℤ))) + (p : ℤ) := by ring
    have hsh1 := dualG_shift q p s hp g (a + x)
    have hsh2 := dualG_shift q p s hp g (a - (x + (p : ℤ)))
    rw [← h1] at hsh1
    rw [← h2] at hsh2
    have hcoc :
        (periodSign (K := K) s * q ^ (2 + s * (2 * (a + x) + (p : ℤ)))) *
          (periodSign (K := K) s * q ^ (2 + s * (2 * (a - (x + (p : ℤ))) + (p : ℤ)))) *
          q ^ (4 * b * x) = q ^ (4 * b * (x + (p : ℤ))) := by
      rw [mul_mul_mul_comm, ← pow_two, periodSign_sq, one_mul, ← zpow_add, ← zpow_add]
      congr 1
      linear_combination 4 * hbez
    constructor
    · intro H
      rw [hsh1] at H
      rw [hsh2, ← mul_assoc, ← Units.val_mul]
      have hu : ((periodSign (K := K) s *
          q ^ (2 + s * (2 * (a + x) + (p : ℤ))) : Kˣ) : K) ≠ 0 := Units.ne_zero _
      have hmul : dualG q p s g (a + x) =
          (((periodSign (K := K) s *
              q ^ (2 + s * (2 * (a + x) + (p : ℤ))) : Kˣ)⁻¹ : Kˣ) : K) *
            (((q ^ (4 * b * (x + (p : ℤ))) : Kˣ) : K) *
              dualG q p s g (a - (x + (p : ℤ)))) := by
        rw [← H, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ hu]
      rw [hmul, ← mul_assoc]
      congr 1
      rw [← Units.val_mul]
      congr 1
      rw [inv_mul_eq_iff_eq_mul]
      calc
        q ^ (4 * b * (x + (p : ℤ))) =
            (periodSign (K := K) s * q ^ (2 + s * (2 * (a + x) + (p : ℤ)))) *
              (periodSign (K := K) s * q ^ (2 + s * (2 * (a - (x + (p : ℤ))) + (p : ℤ)))) *
              q ^ (4 * b * x) := hcoc.symm
        _ = (periodSign (K := K) s * q ^ (2 + s * (2 * (a + x) + (p : ℤ)))) *
              (q ^ (4 * b * x) *
                (periodSign (K := K) s * q ^ (2 + s * (2 * (a - (x + (p : ℤ))) + (p : ℤ))))) := by
            simp only [mul_left_comm, mul_comm]
    · intro H
      rw [hsh1, H, hsh2, ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul]
      congr 1
      congr 1
      calc
        (periodSign (K := K) s * q ^ (2 + s * (2 * (a + x) + (p : ℤ)))) * q ^ (4 * b * x) *
            (periodSign (K := K) s * q ^ (2 + s * (2 * (a - (x + (p : ℤ))) + (p : ℤ)))) =
          (periodSign (K := K) s * q ^ (2 + s * (2 * (a + x) + (p : ℤ)))) *
            (periodSign (K := K) s * q ^ (2 + s * (2 * (a - (x + (p : ℤ))) + (p : ℤ)))) *
            q ^ (4 * b * x) := by simp only [mul_left_comm, mul_comm]
        _ = q ^ (4 * b * (x + (p : ℤ))) := hcoc
  -- Reduce `n` to `r = (n % p).toNat ∈ [0, p)`
  have hshift_k (x k : ℤ) :
      (dualG q p s g (a + (x + k * (p : ℤ))) =
          ((q ^ (4 * b * (x + k * (p : ℤ))) : Kˣ) : K) *
            dualG q p s g (a - (x + k * (p : ℤ)))) ↔
      (dualG q p s g (a + x) =
          ((q ^ (4 * b * x) : Kˣ) : K) * dualG q p s g (a - x)) := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show x + ((k : ℤ) + 1) * (p : ℤ) = (x + (k : ℤ) * (p : ℤ)) + (p : ℤ) by ring,
        hstep, ih]
    | pred k ih =>
      rw [← hstep, show x + (-(k : ℤ) - 1) * (p : ℤ) + (p : ℤ) =
        x + (-(k : ℤ)) * (p : ℤ) by ring, ih]
  set r : ℕ := (n % (p : ℤ)).toNat
  have hr_lt : r < p := by
    have h1 := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < (p : ℤ))
    have h2 := Int.emod_nonneg n (by omega : (p : ℤ) ≠ 0)
    omega
  have hn_eq : n = (r : ℤ) + (n / (p : ℤ)) * (p : ℤ) := by
    have h2 := Int.emod_nonneg n (by omega : (p : ℤ) ≠ 0)
    have hdiv := Int.mul_ediv_add_emod n (p : ℤ)
    have hr_cast : (r : ℤ) = n % (p : ℤ) := Int.toNat_of_nonneg h2
    linarith
  rw [hn_eq, hshift_k]
  -- Base check for `0 ≤ r < p`
  rcases eq_or_ne r 0 with hr0 | hr0
  · simp [hr0]
  · have hpr_lt : p - r < p := by omega
    have hsh := dualG_shift q p s hp g (a - (r : ℤ))
    rw [show a - (r : ℤ) + (p : ℤ) = a + ((p - r : ℕ) : ℤ) by omega] at hsh
    -- Evaluate `dualG` at `a + r` and `a + (p - r)`
    have eval_lt (u : ℕ) (hu : u < p) :
        dualG q p s g (a + (u : ℤ)) =
          if hle : u ≤ p / 2 then g ⟨u, by omega⟩
          else
            (((periodSign (K := K) s *
                q ^ (2 + s * (2 * (a - ((p - u : ℕ) : ℤ)) + (p : ℤ)) -
                  4 * b * ((p - u : ℕ) : ℤ)) : Kˣ) : K)) *
              g ⟨p - u, by omega⟩ := by
      have hdiv : ((u : ℤ)) / (p : ℤ) = 0 := Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)
      have hmod : ((u : ℤ)) % (p : ℤ) = (u : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
      simp only [dualG, a, b, add_sub_cancel_left, hdiv, hmod, Int.toNat_natCast, zpow_zero,
        mul_zero, zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0), one_mul, Units.val_one]
    have hmul_sh : dualG q p s g (a - (r : ℤ)) =
        (((periodSign (K := K) s * q ^ (2 + s * (2 * (a - (r : ℤ)) + (p : ℤ))) : Kˣ)⁻¹ : Kˣ) : K) *
          dualG q p s g (a + ((p - r : ℕ) : ℤ)) := by
      rw [hsh, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [hmul_sh, eval_lt r hr_lt, eval_lt (p - r) hpr_lt]
    by_cases h1 : r ≤ p / 2
    · by_cases h2 : p - r ≤ p / 2
      · -- Only possible when `p` is even and `r = p / 2 = p - r`!
        have hr_half : 2 * r = p := by omega
        have hpr_eq : p - r = r := by omega
        have hs_odd : Odd s := by
          by_contra hnot
          have hev : Even s := Int.not_odd_iff_even.mp hnot
          rcases hev with ⟨t, ht⟩
          have hr2 : (p : ℤ) = 2 * (r : ℤ) := by omega
          have ht2 : s = 2 * t := by omega
          have hbez' := hbez
          rw [hr2, ht2] at hbez'
          have hdiv2 : (2 : ℤ) ∣ 1 := ⟨(r : ℤ) * b - t * a, by linear_combination hbez'⟩
          omega
        have hps : periodSign (K := K) s = 1 := by
          rcases hs_odd with ⟨t, rfl⟩
          have hneg2 : (-1 : Kˣ) ^ (2 : ℤ) = 1 := by
            rw [show (2 : ℤ) = 1 + 1 by norm_num, zpow_add, zpow_one]; ext; simp
          rw [periodSign, zpow_add, zpow_mul, hneg2, one_zpow, one_mul, zpow_one, neg_neg]
        simp only [h1, ↓reduceDIte, hpr_eq, ← mul_assoc, ← Units.val_mul]
        have heq1 :
            q ^ (4 * b * (r : ℤ)) *
              (periodSign (K := K) s * q ^ (2 + s * (2 * (a - (r : ℤ)) + (p : ℤ))))⁻¹ = 1 := by
          rw [hps, one_mul, ← zpow_neg, ← zpow_add]
          have hexp : 4 * b * (r : ℤ) + -(2 + s * (2 * (a - (r : ℤ)) + (p : ℤ))) = 0 := by
            have hp2r : (p : ℤ) = 2 * (r : ℤ) := by omega
            rw [hp2r] at hbez ⊢
            linear_combination -2 * hbez
          rw [hexp, zpow_zero]
        rw [heq1, Units.val_one, one_mul]
      · -- `r ≤ p / 2` and `p - r > p / 2`
        have hpp : p - (p - r) = r := by omega
        simp only [h1, h2, ↓reduceDIte, hpp, ← mul_assoc, ← Units.val_mul]
        have heq1 :
            q ^ (4 * b * (r : ℤ)) *
              (periodSign (K := K) s * q ^ (2 + s * (2 * (a - (r : ℤ)) + (p : ℤ))))⁻¹ *
              periodSign (K := K) s *
                q ^ (2 + s * (2 * (a - (r : ℤ)) + (p : ℤ)) - 4 * b * (r : ℤ)) = 1 := by
          have hps_inv : (periodSign (K := K) s)⁻¹ = periodSign (K := K) s := by
            rw [inv_eq_iff_mul_eq_one, ← pow_two, periodSign_sq]
          calc q ^ (4 * b * (r : ℤ)) *
                (periodSign (K := K) s * q ^ (2 + s * (2 * (a - (r : ℤ)) + (p : ℤ))))⁻¹ *
                periodSign (K := K) s *
                q ^ (2 + s * (2 * (a - (r : ℤ)) + (p : ℤ)) - 4 * b * (r : ℤ))
              = (periodSign (K := K) s * periodSign (K := K) s) *
                  (q ^ (4 * b * (r : ℤ)) * q ^ (-(2 + s * (2 * (a - (r : ℤ)) + (p : ℤ)))) *
                    q ^ (2 + s * (2 * (a - (r : ℤ)) + (p : ℤ)) - 4 * b * (r : ℤ))) := by
                rw [mul_inv, hps_inv, ← zpow_neg]
                simp only [mul_assoc, mul_left_comm, mul_comm]
            _ = 1 := by
                rw [← pow_two, periodSign_sq, one_mul, ← zpow_add, ← zpow_add]
                have : 4 * b * (r : ℤ) + -(2 + s * (2 * (a - (r : ℤ)) + (p : ℤ))) +
                    (2 + s * (2 * (a - (r : ℤ)) + (p : ℤ)) - 4 * b * (r : ℤ)) = 0 := by ring
                rw [this, zpow_zero]
        rw [heq1, Units.val_one, one_mul]
    · -- `r > p / 2`, so `p - r ≤ p / 2`
      have h2 : p - r ≤ p / 2 := by omega
      simp only [h1, h2, ↓reduceDIte, ← mul_assoc, ← Units.val_mul]
      congr 2
      rw [mul_inv, ← zpow_neg, mul_left_comm, ← zpow_add]
      have hps_inv : (periodSign (K := K) s)⁻¹ = periodSign (K := K) s := by
        rw [inv_eq_iff_mul_eq_one, ← pow_two, periodSign_sq]
      rw [hps_inv]
      congr 1
      congr 1
      have hcast : ((p - r : ℕ) : ℤ) = (p : ℤ) - (r : ℤ) := by omega
      rw [hcast]
      linear_combination 4 * hbez

private theorem one_sub_q_neg_four_ne_zero (q : Kˣ) (hq4 : (q : K) ^ 4 ≠ 1) :
    (1 : K) - ((q ^ (-4 : ℤ) : Kˣ) : K) ≠ 0 := by
  intro h
  have h1 : ((q ^ (-4 : ℤ) : Kˣ) : K) = 1 := (sub_eq_zero.mp h).symm
  have h2 : (q : K) ^ 4 * ((q ^ (-4 : ℤ) : Kˣ) : K) = 1 := by
    have : (q ^ (4 : ℤ) * q ^ (-4 : ℤ) : Kˣ) = 1 := by rw [← zpow_add]; norm_num
    have hv := congrArg Units.val this
    simp only [Units.val_mul, Units.val_one] at hv
    exact hv
  rw [h1, mul_one] at h2
  exact hq4 h2

/-- Base values `ψ_base(k)` on `0 ≤ k < p` constructed from `dualG q p s g`. -/
private noncomputable def dualPsiBase (q : Kˣ) (p : ℕ) (s : ℤ)
    (g : Fin (p / 2 + 1) → K) (k : ℕ) : K :=
  if k = 0 then 0
  else
    ((1 : K) - ((q ^ (-4 : ℤ) : Kˣ) : K))⁻¹ *
      (((q ^ (-2 : ℤ) : Kˣ) : K) * dualG q p s g (-(k : ℤ)) +
        (((-1 : Kˣ) ^ s * q ^ (-s * ((p : ℤ) - 2 * (k : ℤ))) : Kˣ) : K) *
          dualG q p s g ((k : ℤ) - (p : ℤ)))

private theorem dualPsiBase_eq (q : Kˣ) (hq4 : (q : K) ^ 4 ≠ 1) (p : ℕ) (s : ℤ)
    (g : Fin (p / 2 + 1) → K) (k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p) :
    (((-1 : Kˣ) ^ s * q ^ (-s * ((p : ℤ) - 2 * (k : ℤ))) : Kˣ) : K) *
        dualPsiBase q p s g (p - k) -
      ((q ^ (-2 : ℤ) : Kˣ) : K) * dualPsiBase q p s g k =
    dualG q p s g (-(k : ℤ)) := by
  have hk0 : k ≠ 0 := by omega
  have hpk0 : p - k ≠ 0 := by omega
  have hpk_cast : ((p - k : ℕ) : ℤ) = (p : ℤ) - (k : ℤ) := by omega
  simp only [dualPsiBase, hk0, hpk0, ↓reduceIte, hpk_cast]
  have hne := one_sub_q_neg_four_ne_zero q hq4
  have h1 : -((p : ℤ) - (k : ℤ)) = (k : ℤ) - (p : ℤ) := by ring
  have h2 : (p : ℤ) - (k : ℤ) - (p : ℤ) = -(k : ℤ) := by ring
  have h3 : (p : ℤ) - 2 * ((p : ℤ) - (k : ℤ)) = -((p : ℤ) - 2 * (k : ℤ)) := by ring
  rw [h1, h2, h3]
  have hmul1 :
      (((-1 : Kˣ) ^ s * q ^ (-s * ((p : ℤ) - 2 * (k : ℤ))) : Kˣ) : K) *
        (((-1 : Kˣ) ^ s * q ^ (-s * -((p : ℤ) - 2 * (k : ℤ))) : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, mul_mul_mul_comm, negOne_zpow_mul_self, one_mul, ← zpow_add]
    have : -s * ((p : ℤ) - 2 * (k : ℤ)) + -s * -((p : ℤ) - 2 * (k : ℤ)) = 0 := by ring
    rw [this, zpow_zero, Units.val_one]
  have hmul2 :
      ((q ^ (-2 : ℤ) : Kˣ) : K) * ((q ^ (-2 : ℤ) : Kˣ) : K) = ((q ^ (-4 : ℤ) : Kˣ) : K) := by
    rw [← Units.val_mul, ← zpow_add]; norm_num
  have hdiff :
      (((-1 : Kˣ) ^ s * q ^ (-s * ((p : ℤ) - 2 * (k : ℤ))) : Kˣ) : K) *
        (((q ^ (-2 : ℤ) : Kˣ) : K) * dualG q p s g ((k : ℤ) - (p : ℤ)) +
          (((-1 : Kˣ) ^ s * q ^ (-s * -((p : ℤ) - 2 * (k : ℤ))) : Kˣ) : K) *
            dualG q p s g (-(k : ℤ))) -
      ((q ^ (-2 : ℤ) : Kˣ) : K) *
        (((q ^ (-2 : ℤ) : Kˣ) : K) * dualG q p s g (-(k : ℤ)) +
          (((-1 : Kˣ) ^ s * q ^ (-s * ((p : ℤ) - 2 * (k : ℤ))) : Kˣ) : K) *
            dualG q p s g ((k : ℤ) - (p : ℤ))) =
      ((1 : K) - ((q ^ (-4 : ℤ) : Kˣ) : K)) * dualG q p s g (-(k : ℤ)) := by
    linear_combination dualG q p s g (-(k : ℤ)) * hmul1 - dualG q p s g (-(k : ℤ)) * hmul2
  calc
    (((-1 : Kˣ) ^ s * q ^ (-s * ((p : ℤ) - 2 * (k : ℤ))) : Kˣ) : K) *
          (((1 : K) - ((q ^ (-4 : ℤ) : Kˣ) : K))⁻¹ *
            (((q ^ (-2 : ℤ) : Kˣ) : K) * dualG q p s g ((k : ℤ) - (p : ℤ)) +
              (((-1 : Kˣ) ^ s * q ^ (-s * -((p : ℤ) - 2 * (k : ℤ))) : Kˣ) : K) *
                dualG q p s g (-(k : ℤ)))) -
        ((q ^ (-2 : ℤ) : Kˣ) : K) *
          (((1 : K) - ((q ^ (-4 : ℤ) : Kˣ) : K))⁻¹ *
            (((q ^ (-2 : ℤ) : Kˣ) : K) * dualG q p s g (-(k : ℤ)) +
              (((-1 : Kˣ) ^ s * q ^ (-s * ((p : ℤ) - 2 * (k : ℤ))) : Kˣ) : K) *
                dualG q p s g ((k : ℤ) - (p : ℤ))))
      = ((1 : K) - ((q ^ (-4 : ℤ) : Kˣ) : K))⁻¹ *
          (((((-1 : Kˣ) ^ s * q ^ (-s * ((p : ℤ) - 2 * (k : ℤ))) : Kˣ) : K) *
            (((q ^ (-2 : ℤ) : Kˣ) : K) * dualG q p s g ((k : ℤ) - (p : ℤ)) +
              (((-1 : Kˣ) ^ s * q ^ (-s * -((p : ℤ) - 2 * (k : ℤ))) : Kˣ) : K) *
                dualG q p s g (-(k : ℤ)))) -
          ((q ^ (-2 : ℤ) : Kˣ) : K) *
            (((q ^ (-2 : ℤ) : Kˣ) : K) * dualG q p s g (-(k : ℤ)) +
              (((-1 : Kˣ) ^ s * q ^ (-s * ((p : ℤ) - 2 * (k : ℤ))) : Kˣ) : K) *
                dualG q p s g ((k : ℤ) - (p : ℤ)))) := by ring
    _ = ((1 : K) - ((q ^ (-4 : ℤ) : Kˣ) : K))⁻¹ *
          (((1 : K) - ((q ^ (-4 : ℤ) : Kˣ) : K)) * dualG q p s g (-(k : ℤ))) := by rw [hdiff]
    _ = dualG q p s g (-(k : ℤ)) := by rw [inv_mul_cancel_left₀ hne]

private noncomputable def dualPsiPos (q : Kˣ) (p : ℕ) (s : ℤ)
    (g : Fin (p / 2 + 1) → K) (r : ℕ) : ℕ → K
  | 0 => dualPsiBase q p s g r
  | t + 1 =>
    let m : ℤ := (t : ℤ) * (p : ℤ) + (r : ℤ)
    (((-1 : Kˣ) ^ s * q ^ (s * ((p : ℤ) + 2 * m)) : Kˣ) : K) *
      (dualG q p s g m - ((q ^ (-2 : ℤ) : Kˣ) : K) * dualPsiPos q p s g r t)

private noncomputable def dualPsiNeg (q : Kˣ) (p : ℕ) (s : ℤ)
    (g : Fin (p / 2 + 1) → K) (r : ℕ) : ℕ → K
  | 0 => dualPsiBase q p s g r
  | u + 1 =>
    let m : ℤ := -((u + 1 : ℕ) : ℤ) * (p : ℤ) + (r : ℤ)
    ((q ^ (2 : ℤ) : Kˣ) : K) *
      (dualG q p s g m -
        (((-1 : Kˣ) ^ s * q ^ (-s * ((p : ℤ) + 2 * m)) : Kˣ) : K) * dualPsiNeg q p s g r u)

/-- Full integer sequence `ψ : ℤ → K` recovered from `dualG q p s g`. -/
private noncomputable def dualPsi (q : Kˣ) (p : ℕ) (s : ℤ)
    (g : Fin (p / 2 + 1) → K) (n : ℤ) : K :=
  let t : ℤ := n / (p : ℤ)
  let r : ℕ := (n % (p : ℤ)).toNat
  if 0 ≤ t then dualPsiPos q p s g r t.toNat
  else dualPsiNeg q p s g r (-t).toNat

private theorem dualPsi_rec (q : Kˣ) (p : ℕ) (s : ℤ) (hp : 1 ≤ p)
    (g : Fin (p / 2 + 1) → K) (m : ℤ) :
    (((-1 : Kˣ) ^ s * q ^ (-s * ((p : ℤ) + 2 * m)) : Kˣ) : K) * dualPsi q p s g (m + (p : ℤ)) +
      ((q ^ (-2 : ℤ) : Kˣ) : K) * dualPsi q p s g m =
    dualG q p s g m := by
  have hp0 : (p : ℤ) ≠ 0 := by omega
  set t : ℤ := m / (p : ℤ)
  set r : ℕ := (m % (p : ℤ)).toNat
  have hdiv : (m + (p : ℤ)) / (p : ℤ) = t + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hp0]
  have hmod : (m + (p : ℤ)) % (p : ℤ) = m % (p : ℤ) := Int.add_emod_right _ _
  have hm_eq : m = t * (p : ℤ) + (r : ℤ) := by
    have hnn := Int.emod_nonneg m hp0
    have hcast : (r : ℤ) = m % (p : ℤ) := Int.toNat_of_nonneg hnn
    have hd := Int.mul_ediv_add_emod m (p : ℤ)
    linarith
  dsimp only [dualPsi]
  simp only [hdiv, hmod, show m / (p : ℤ) = t from rfl, show (m % (p : ℤ)).toNat = r from rfl]
  by_cases ht0 : 0 ≤ t
  · have ht1 : 0 ≤ t + 1 := by omega
    have htoNat : (t + 1).toNat = t.toNat + 1 := by omega
    have ht_cast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht0
    simp only [ht0, ht1, ↓reduceIte, htoNat, dualPsiPos, ht_cast, ← hm_eq]
    rw [← mul_assoc, ← Units.val_mul, mul_mul_mul_comm, negOne_zpow_mul_self, one_mul, ← zpow_add]
    have : -s * ((p : ℤ) + 2 * m) + s * ((p : ℤ) + 2 * m) = 0 := by ring
    rw [this, zpow_zero, Units.val_one, one_mul, sub_add_cancel]
  · by_cases ht1 : t = -1
    · have h0 : (0 : ℤ) ≤ t + 1 := by omega
      have hto0 : (t + 1).toNat = 0 := by omega
      have hto1 : (-t).toNat = 1 := by omega
      simp only [ht0, h0, ↓reduceIte, hto0, hto1, dualPsiPos, dualPsiNeg]
      have hm1 : -((1 : ℕ) : ℤ) * (p : ℤ) + (r : ℤ) = m := by rw [hm_eq, ht1]; ring
      rw [hm1, ← mul_assoc, ← Units.val_mul, ← zpow_add]
      norm_num
    · have hnt1 : ¬ (0 : ℤ) ≤ t + 1 := by omega
      have hto : (-t).toNat = (-(t + 1)).toNat + 1 := by omega
      have hcast : (((-(t + 1)).toNat + 1 : ℕ) : ℤ) = -t := by omega
      simp only [ht0, hnt1, ↓reduceIte, hto, dualPsiNeg]
      have hm1 : -((((-(t + 1)).toNat + 1 : ℕ) : ℤ)) * (p : ℤ) + (r : ℤ) = m := by
        rw [hcast, hm_eq]; ring
      rw [hm1, ← mul_assoc, ← Units.val_mul, ← zpow_add]
      norm_num

private theorem dualPsi_meridian (q : Kˣ) (p : ℕ) (s : ℤ) (hp : 1 ≤ p)
    (g : Fin (p / 2 + 1) → K) (n : ℤ) :
    (((-1 : Kˣ) ^ s * q ^ (-s * ((p : ℤ) + 2 * n)) : Kˣ) : K) * dualPsi q p s g (n + (p : ℤ)) +
      (((q ^ 2 : Kˣ) : K) + ((q ^ (-2 : ℤ) : Kˣ) : K)) * dualPsi q p s g n +
      (((-1 : Kˣ) ^ s * q ^ (s * (-(p : ℤ) + 2 * n)) : Kˣ) : K) *
        dualPsi q p s g (n - (p : ℤ)) = 0 := by
  have h1 := dualPsi_rec q p s hp g n
  have h2 := dualPsi_rec q p s hp g (n - (p : ℤ))
  rw [sub_add_cancel] at h2
  have hsh := dualG_shift q p s hp g (n - (p : ℤ))
  rw [sub_add_cancel] at hsh
  have hc1 :
      (((-1 : Kˣ) ^ s * q ^ (2 + s * (2 * n - (p : ℤ))) : Kˣ) : K) *
        (((-1 : Kˣ) ^ s * q ^ (-s * ((p : ℤ) + 2 * (n - (p : ℤ)))) : Kˣ) : K) =
      ((q ^ 2 : Kˣ) : K) := by
    rw [← Units.val_mul, mul_mul_mul_comm, negOne_zpow_mul_self, one_mul, ← zpow_add]
    have : 2 + s * (2 * n - (p : ℤ)) + -s * ((p : ℤ) + 2 * (n - (p : ℤ))) = (2 : ℕ) := by ring
    rw [this, zpow_natCast]
  have hc2 :
      (((-1 : Kˣ) ^ s * q ^ (2 + s * (2 * n - (p : ℤ))) : Kˣ) : K) *
        ((q ^ (-2 : ℤ) : Kˣ) : K) =
      (((-1 : Kˣ) ^ s * q ^ (s * (-(p : ℤ) + 2 * n)) : Kˣ) : K) := by
    rw [← Units.val_mul, mul_assoc, ← zpow_add]
    congr 3; ring
  have hGsum :
      dualG q p s g n +
        (((-1 : Kˣ) ^ s * q ^ (2 + s * (2 * n - (p : ℤ))) : Kˣ) : K) *
          dualG q p s g (n - (p : ℤ)) = 0 := by
    rw [hsh]
    have heq : 2 + s * (2 * (n - (p : ℤ)) + (p : ℤ)) = 2 + s * (2 * n - (p : ℤ)) := by ring
    rw [heq]
    have hps : ((periodSign (K := K) s * q ^ (2 + s * (2 * n - (p : ℤ))) : Kˣ) : K) =
        -((((-1 : Kˣ) ^ s * q ^ (2 + s * (2 * n - (p : ℤ))) : Kˣ) : K)) := by
      simp [periodSign, Units.val_mul]
    rw [hps]; ring
  rw [← hc1, ← hc2]
  linear_combination h1 +
    (((-1 : Kˣ) ^ s * q ^ (2 + s * (2 * n - (p : ℤ))) : Kˣ) : K) * h2 + hGsum

private theorem dualPsi_odd (q : Kˣ) (hq4 : (q : K) ^ 4 ≠ 1) (p : ℕ) (s : ℤ)
    (hp : 1 ≤ p) (g : Fin (p / 2 + 1) → K) (n : ℤ) :
    dualPsi q p s g (-n) = -dualPsi q p s g n := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
  -- Helper: `h m = dualPsi m + dualPsi (-m)`
  let h : ℤ → K := fun m ↦ dualPsi q p s g m + dualPsi q p s g (-m)
  -- Step 1: `h` satisfies the Meridian recurrence
  have hM (m : ℤ) :
      (((-1 : Kˣ) ^ s * q ^ (-s * ((p : ℤ) + 2 * m)) : Kˣ) : K) * h (m + (p : ℤ)) +
        (((q ^ 2 : Kˣ) : K) + ((q ^ (-2 : ℤ) : Kˣ) : K)) * h m +
        (((-1 : Kˣ) ^ s * q ^ (s * (-(p : ℤ) + 2 * m)) : Kˣ) : K) * h (m - (p : ℤ)) = 0 := by
    have h1 := dualPsi_meridian q p s hp g m
    have h2 := dualPsi_meridian q p s hp g (-m)
    have e1 : -m + (p : ℤ) = -(m - (p : ℤ)) := by ring
    have e2 : -m - (p : ℤ) = -(m + (p : ℤ)) := by ring
    have c1 : -s * ((p : ℤ) + 2 * -m) = s * (-(p : ℤ) + 2 * m) := by ring
    have c2 : s * (-(p : ℤ) + 2 * -m) = -s * ((p : ℤ) + 2 * m) := by ring
    rw [e1, e2, c1, c2] at h2
    simp only [h]
    linear_combination h1 + h2
  -- Step 2: `h r = 0` for `0 ≤ r ≤ p`
  have h_zero : dualPsi q p s g 0 = 0 := by
    have hdiv : (0 : ℤ) / (p : ℤ) = 0 := Int.zero_ediv _
    have hmod : (0 : ℤ) % (p : ℤ) = 0 := Int.zero_emod _
    simp [dualPsi, hdiv, hmod, dualPsiPos, dualPsiBase]
  have h_base (r : ℕ) (hr : r < p) : h (r : ℤ) = 0 := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [h, h_zero]
    · have hrec := dualPsi_rec q p s hp g (-(r : ℤ))
      have hr_pos : dualPsi q p s g (r : ℤ) = dualPsiBase q p s g r := by
        have hdiv : (r : ℤ) / (p : ℤ) = 0 := Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)
        have hmod : (r : ℤ) % (p : ℤ) = (r : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
        simp [dualPsi, hdiv, hmod, dualPsiPos]
      have hpr_pos : dualPsi q p s g (-(r : ℤ) + (p : ℤ)) = dualPsiBase q p s g (p - r) := by
        have heq : -(r : ℤ) + (p : ℤ) = ((p - r : ℕ) : ℤ) := by omega
        have hdiv : ((p - r : ℕ) : ℤ) / (p : ℤ) = 0 :=
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)
        have hmod : ((p - r : ℕ) : ℤ) % (p : ℤ) = ((p - r : ℕ) : ℤ) :=
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
        rw [heq]; simp [dualPsi, hdiv, hmod, dualPsiPos]
      have hbase := dualPsiBase_eq q hq4 p s g r (by omega) hr
      rw [hpr_pos] at hrec
      have he1 : (p : ℤ) + 2 * -(r : ℤ) = (p : ℤ) - 2 * (r : ℤ) := by ring
      rw [he1] at hrec
      have hdiff : ((q ^ (-2 : ℤ) : Kˣ) : K) * (dualPsi q p s g (-(r : ℤ)) +
          dualPsiBase q p s g r) = 0 := by
        linear_combination hrec - hbase
      have hqne : ((q ^ (-2 : ℤ) : Kˣ) : K) ≠ 0 := Units.ne_zero _
      have hsum := (mul_eq_zero.mp hdiff).resolve_left hqne
      simp only [h, hr_pos, add_comm]
      exact hsum
  have h_p : h (p : ℤ) = 0 := by
    have h1 := dualPsi_rec q p s hp g 0
    have h2 := dualPsi_rec q p s hp g (-(p : ℤ))
    rw [zero_add, h_zero, mul_zero, add_zero] at h1
    rw [neg_add_cancel, h_zero, mul_zero, zero_add] at h2
    have hsh := dualG_shift q p s hp g (-(p : ℤ))
    rw [neg_add_cancel] at hsh
    have hcoef :
        (((-1 : Kˣ) ^ s * q ^ (-s * ((p : ℤ) + 2 * 0)) : Kˣ) : K) *
          (((periodSign (K := K) s * q ^ (2 + s * (2 * -(p : ℤ) + (p : ℤ))) : Kˣ) : K))⁻¹ =
        -((q ^ (-2 : ℤ) : Kˣ) : K) := by
      have hinv : (((periodSign (K := K) s * q ^ (2 + s * (2 * -(p : ℤ) + (p : ℤ))) : Kˣ) : K))⁻¹ =
          (((periodSign (K := K) s * q ^ (2 + s * (2 * -(p : ℤ) + (p : ℤ))) : Kˣ)⁻¹ : Kˣ) : K) :=
        (Units.val_inv_eq_inv_val _).symm
      rw [hinv, ← Units.val_mul, mul_inv, ← zpow_neg]
      have hps : (periodSign (K := K) s)⁻¹ = periodSign (K := K) s := by
        rw [inv_eq_iff_mul_eq_one, ← pow_two, periodSign_sq]
      rw [hps, periodSign]
      have hneg : ((-1 : Kˣ) ^ s * q ^ (-s * ((p : ℤ) + 2 * 0))) *
          ((-((-1 : Kˣ) ^ s)) * q ^ (-(2 + s * (2 * -(p : ℤ) + (p : ℤ))))) =
          -(q ^ (-2 : ℤ)) := by
        have h1' : ((-1 : Kˣ) ^ s) * (-((-1 : Kˣ) ^ s)) = -1 := by
          rw [mul_neg, negOne_zpow_mul_self]
        calc
          ((-1 : Kˣ) ^ s * q ^ (-s * ((p : ℤ) + 2 * 0))) *
              ((-((-1 : Kˣ) ^ s)) * q ^ (-(2 + s * (2 * -(p : ℤ) + (p : ℤ)))))
            = (((-1 : Kˣ) ^ s) * (-((-1 : Kˣ) ^ s))) *
                (q ^ (-s * ((p : ℤ) + 2 * 0)) *
                  q ^ (-(2 + s * (2 * -(p : ℤ) + (p : ℤ))))) := by
              simp only [mul_assoc, mul_left_comm, mul_comm]
          _ = (-1) * q ^ (-2 : ℤ) := by
              rw [h1', ← zpow_add]
              congr 2; ring
          _ = -(q ^ (-2 : ℤ)) := by simp
      rw [hneg]; simp
    have hq2ne : ((q ^ (-2 : ℤ) : Kˣ) : K) ≠ 0 := Units.ne_zero _
    have hpne : ((periodSign (K := K) s * q ^ (2 + s * (2 * -(p : ℤ) + (p : ℤ))) : Kˣ) : K) ≠ 0 :=
      Units.ne_zero _
    have hmul : ((q ^ (-2 : ℤ) : Kˣ) : K) * h (p : ℤ) = 0 := by
      simp only [h]
      have h1' : dualG q p s g (-(p : ℤ)) =
          (((periodSign (K := K) s * q ^ (2 + s * (2 * -(p : ℤ) + (p : ℤ))) : Kˣ) : K))⁻¹ *
            dualG q p s g 0 := by
        rw [hsh, inv_mul_cancel_left₀ hpne]
      rw [← h1] at h1'
      simp only [mul_zero, add_zero] at h1' hcoef
      rw [mul_comm _ (_ * _), mul_assoc, mul_comm (dualPsi q p s g (p : ℤ)), ← mul_assoc,
        hcoef] at h1'
      linear_combination h2 + h1'
    exact (mul_eq_zero.mp hmul).resolve_left hq2ne
  -- Step 3: `h` vanishes on all integers in `[0, p]` and hence on `[-p, p]`
  have h_even (m : ℤ) : h (-m) = h m := by simp [h, add_comm]
  have h_nat (k : ℕ) : h (k : ℤ) = 0 := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases hlt : k < p
      · exact h_base k hlt
      · by_cases heq : k = p
        · rw [heq]; exact h_p
        · have hm := hM ((k - p : ℕ) : ℤ)
          have e1 : ((k - p : ℕ) : ℤ) + (p : ℤ) = (k : ℤ) := by omega
          rw [e1] at hm
          have hz1 : h ((k - p : ℕ) : ℤ) = 0 := ih (k - p) (by omega)
          have hz2 : h (((k - p : ℕ) : ℤ) - (p : ℤ)) = 0 := by
            by_cases h2p : 2 * p ≤ k
            · have e2 : ((k - p : ℕ) : ℤ) - (p : ℤ) = ((k - 2 * p : ℕ) : ℤ) := by omega
              rw [e2]; exact ih (k - 2 * p) (by omega)
            · have e2 : ((k - p : ℕ) : ℤ) - (p : ℤ) = -((2 * p - k : ℕ) : ℤ) := by omega
              rw [e2, h_even]; exact ih (2 * p - k) (by omega)
          rw [hz1, hz2, mul_zero, mul_zero, add_zero, add_zero] at hm
          exact (mul_eq_zero.mp hm).resolve_left (Units.ne_zero _)
  have hall (m : ℤ) : h m = 0 := by
    rcases Int.natAbs_eq m with hm | hm
    · rw [hm]; exact h_nat m.natAbs
    · rw [hm, h_even]; exact h_nat m.natAbs
  have hn0 := hall n
  simp only [h] at hn0
  linear_combination hn0

/-- The `K`-linear functional on `LensSkeinModule K q p s hcop` associated to
`g : Fin (p / 2 + 1) → K`. -/
private noncomputable def dualFunctional (q : Kˣ) (hq4 : (q : K) ^ 4 ≠ 1) (p : ℕ) (s : ℤ)
    (hp : 1 ≤ p) (hcop : Int.gcd (p : ℤ) s = 1) (g : Fin (p / 2 + 1) → K) :
    LensSkeinModule K q p s hcop →ₗ[K] K :=
  liftQ K q p s hcop (chebyshevLinearMap (dualPsi q p s g)) (by
    have h0 : dualPsi q p s g 0 = 0 := by
      have hdiv : (0 : ℤ) / (p : ℤ) = 0 := Int.zero_ediv _
      have hmod : (0 : ℤ) % (p : ℤ) = 0 := Int.zero_emod _
      simp [dualPsi, hdiv, hmod, dualPsiPos, dualPsiBase]
    have hodd := dualPsi_odd q hq4 p s hp g
    have hφS (n : ℤ) :
        chebyshevLinearMap (dualPsi q p s g) (Polynomial.Chebyshev.S K (n - 1)) =
          dualPsi q p s g n :=
      chebyshevLinearMap_chebyshev_S h0 hodd n
    have hφH (m : ℤ) :
        chebyshevLinearMap (dualPsi q p s g) (auxH K q p s m) = dualG q p s g m := by
      simp only [auxH_def, map_add, map_smul, hφS, smul_eq_mul]
      exact dualPsi_rec q p s hp g m
    rw [lensSkeinRel_def, heegaardSkeinRel_eq_two_generators, Submodule.span_le]
    rintro _ (⟨f, rfl⟩ | ⟨f, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      refine Submodule.span_induction ?_ (by
        dsimp only; rw [solidTorusAct_zero_left, map_zero])
        (fun u v _ _ hu hv ↦ by
          dsimp only; rw [solidTorusAct_add_left, map_add, hu, hv, add_zero])
        (fun c u _ hu ↦ by
          dsimp only; rw [solidTorusAct_smul_left, map_smul, hu, smul_zero])
        (mem_span_chebyshev_S_nat K f)
      rintro _ ⟨d, rfl⟩
      dsimp only
      have hd : Polynomial.Chebyshev.S K (d : ℕ) =
          Polynomial.Chebyshev.S K (((d + 1 : ℕ) : ℤ) - 1) := by congr 1; omega
      rw [hd, meridian_rel_eq_auxH K q p s hcop, map_add, map_smul, hφH, hφH, smul_eq_mul]
      have hsh := dualG_shift q p s hp g (((d + 1 : ℕ) : ℤ) - (p : ℤ))
      rw [sub_add_cancel] at hsh
      rw [hsh]
      have heq : 2 + s * (2 * (((d + 1 : ℕ) : ℤ) - (p : ℤ)) + (p : ℤ)) =
          2 + s * (2 * ((d + 1 : ℕ) : ℤ) - (p : ℤ)) := by ring
      rw [heq]
      have hps : ((periodSign (K := K) s *
            q ^ (2 + s * (2 * ((d + 1 : ℕ) : ℤ) - (p : ℤ))) : Kˣ) : K) =
          -((((-1 : Kˣ) ^ s * q ^ (2 + s * (2 * ((d + 1 : ℕ) : ℤ) - (p : ℤ))) : Kˣ) : K)) := by
        simp [periodSign, Units.val_mul]
      rw [hps]; ring
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      refine Submodule.span_induction ?_ (by
        dsimp only; rw [solidTorusAct_zero_left, map_zero])
        (fun u v _ _ hu hv ↦ by
          dsimp only; rw [solidTorusAct_add_left, map_add, hu, hv, add_zero])
        (fun c u _ hu ↦ by
          dsimp only; rw [solidTorusAct_smul_left, map_smul, hu, smul_zero])
        (mem_span_chebyshev_S_nat K f)
      rintro _ ⟨d, rfl⟩
      dsimp only
      have hd : Polynomial.Chebyshev.S K (d : ℕ) =
          Polynomial.Chebyshev.S K (((d + 1 : ℕ) : ℤ) - 1) := by congr 1; omega
      rw [hd, twist_rel_eq_auxH K q p s hcop, map_sub, map_smul, map_smul, hφH, hφH,
        smul_eq_mul, smul_eq_mul]
      set n : ℤ := ((d + 1 : ℕ) : ℤ)
      set a := TorusSkein.lensGluingA p s
      set b := TorusSkein.lensGluingB p s
      rw [add_comm n a, dualG_refl q p s hp hcop g n, ← mul_assoc, ← Units.val_mul]
      have hexp :
          ((-1 : Kˣ) ^ b * q ^ (-b * (a + 2 * n) - 1)) * q ^ (4 * b * n) =
            (-1 : Kˣ) ^ b * q ^ (b * (-a + 2 * n) - 1) := by
        rw [mul_assoc, ← zpow_add]; congr 2; ring
      rw [hexp, sub_self])

private theorem dualFunctional_injective (q : Kˣ) (hq4 : (q : K) ^ 4 ≠ 1) (p : ℕ) (s : ℤ)
    (hp : 1 ≤ p) (hcop : Int.gcd (p : ℤ) s = 1) :
    Function.Injective (fun g : Fin (p / 2 + 1) → K ↦ dualFunctional q hq4 p s hp hcop g) := by
  intro g₁ g₂ h12
  have h0_1 : dualPsi q p s g₁ 0 = 0 := by
    simp [dualPsi, dualPsiPos, dualPsiBase]
  have h0_2 : dualPsi q p s g₂ 0 = 0 := by
    simp [dualPsi, dualPsiPos, dualPsiBase]
  have hpsi_pos (d : ℕ) :
      dualPsi q p s g₁ ((d + 1 : ℕ) : ℤ) = dualPsi q p s g₂ ((d + 1 : ℕ) : ℤ) := by
    have hev := DFunLike.congr_fun h12 (mkQ K q p s hcop (Polynomial.Chebyshev.S K (d : ℕ)))
    simp only [dualFunctional, liftQ_mkQ] at hev
    have hd : Polynomial.Chebyshev.S K (d : ℕ) =
        Polynomial.Chebyshev.S K (((d + 1 : ℕ) : ℤ) - 1) := by congr 1; omega
    rw [hd, chebyshevLinearMap_chebyshev_S h0_1 (dualPsi_odd q hq4 p s hp g₁),
      chebyshevLinearMap_chebyshev_S h0_2 (dualPsi_odd q hq4 p s hp g₂)] at hev
    exact hev
  have hpsi_all (n : ℤ) : dualPsi q p s g₁ n = dualPsi q p s g₂ n := by
    rcases lt_trichotomy 0 n with hn | rfl | hn
    · have : n = (((n.toNat - 1) + 1 : ℕ) : ℤ) := by omega
      rw [this]; exact hpsi_pos (n.toNat - 1)
    · rw [h0_1, h0_2]
    · have : -n = ((((-n).toNat - 1) + 1 : ℕ) : ℤ) := by omega
      have hneg := hpsi_pos ((-n).toNat - 1)
      rw [← this, dualPsi_odd q hq4 p s hp g₁, dualPsi_odd q hq4 p s hp g₂] at hneg
      exact neg_inj.mp hneg
  have hG_all (m : ℤ) : dualG q p s g₁ m = dualG q p s g₂ m := by
    rw [← dualPsi_rec q p s hp g₁ m, ← dualPsi_rec q p s hp g₂ m, hpsi_all, hpsi_all]
  ext j
  rw [← dualG_at_base q p s hp g₁ j, ← dualG_at_base q p s hp g₂ j, hG_all]

private theorem dualG_add (q : Kˣ) (p : ℕ) (s : ℤ) (g₁ g₂ : Fin (p / 2 + 1) → K) (m : ℤ) :
    dualG q p s (g₁ + g₂) m = dualG q p s g₁ m + dualG q p s g₂ m := by
  simp only [dualG, Pi.add_apply]
  split_ifs <;> ring

private theorem dualG_smul (q : Kˣ) (p : ℕ) (s : ℤ) (c : K) (g : Fin (p / 2 + 1) → K)
    (m : ℤ) :
    dualG q p s (c • g) m = c * dualG q p s g m := by
  simp only [dualG, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem dualPsiBase_add (q : Kˣ) (p : ℕ) (s : ℤ)
    (g₁ g₂ : Fin (p / 2 + 1) → K) (k : ℕ) :
    dualPsiBase q p s (g₁ + g₂) k = dualPsiBase q p s g₁ k + dualPsiBase q p s g₂ k := by
  simp only [dualPsiBase, dualG_add]
  split_ifs <;> ring

private theorem dualPsiBase_smul (q : Kˣ) (p : ℕ) (s : ℤ) (c : K)
    (g : Fin (p / 2 + 1) → K) (k : ℕ) :
    dualPsiBase q p s (c • g) k = c * dualPsiBase q p s g k := by
  simp only [dualPsiBase, dualG_smul]
  split_ifs <;> ring

private theorem dualPsiPos_add (q : Kˣ) (p : ℕ) (s : ℤ)
    (g₁ g₂ : Fin (p / 2 + 1) → K) (r t : ℕ) :
    dualPsiPos q p s (g₁ + g₂) r t = dualPsiPos q p s g₁ r t + dualPsiPos q p s g₂ r t := by
  induction t with
  | zero => exact dualPsiBase_add q p s g₁ g₂ r
  | succ t ih => simp only [dualPsiPos, dualG_add, ih]; ring

private theorem dualPsiPos_smul (q : Kˣ) (p : ℕ) (s : ℤ) (c : K)
    (g : Fin (p / 2 + 1) → K) (r t : ℕ) :
    dualPsiPos q p s (c • g) r t = c * dualPsiPos q p s g r t := by
  induction t with
  | zero => exact dualPsiBase_smul q p s c g r
  | succ t ih => simp only [dualPsiPos, dualG_smul, ih]; ring

private theorem dualPsiNeg_add (q : Kˣ) (p : ℕ) (s : ℤ)
    (g₁ g₂ : Fin (p / 2 + 1) → K) (r u : ℕ) :
    dualPsiNeg q p s (g₁ + g₂) r u = dualPsiNeg q p s g₁ r u + dualPsiNeg q p s g₂ r u := by
  induction u with
  | zero => exact dualPsiBase_add q p s g₁ g₂ r
  | succ u ih => simp only [dualPsiNeg, dualG_add, ih]; ring

private theorem dualPsiNeg_smul (q : Kˣ) (p : ℕ) (s : ℤ) (c : K)
    (g : Fin (p / 2 + 1) → K) (r u : ℕ) :
    dualPsiNeg q p s (c • g) r u = c * dualPsiNeg q p s g r u := by
  induction u with
  | zero => exact dualPsiBase_smul q p s c g r
  | succ u ih => simp only [dualPsiNeg, dualG_smul, ih]; ring

private theorem dualPsi_add (q : Kˣ) (p : ℕ) (s : ℤ)
    (g₁ g₂ : Fin (p / 2 + 1) → K) (n : ℤ) :
    dualPsi q p s (g₁ + g₂) n = dualPsi q p s g₁ n + dualPsi q p s g₂ n := by
  simp only [dualPsi]
  split_ifs
  · exact dualPsiPos_add q p s g₁ g₂ _ _
  · exact dualPsiNeg_add q p s g₁ g₂ _ _

private theorem dualPsi_smul (q : Kˣ) (p : ℕ) (s : ℤ) (c : K)
    (g : Fin (p / 2 + 1) → K) (n : ℤ) :
    dualPsi q p s (c • g) n = c * dualPsi q p s g n := by
  simp only [dualPsi]
  split_ifs
  · exact dualPsiPos_smul q p s c g _ _
  · exact dualPsiNeg_smul q p s c g _ _

/-- Linear independence of `{mkQ (S_0), ..., mkQ (S_{p/2})}` over any field `K` with `q^4 ≠ 1`. -/
private theorem linearIndependent_chebyshev_field (q : Kˣ) (hq4 : (q : K) ^ 4 ≠ 1)
    (p : ℕ) (s : ℤ) (hp : 1 ≤ p) (hcop : Int.gcd (p : ℤ) s = 1) :
    LinearIndependent K (fun i : Fin (p / 2 + 1) ↦
      mkQ K q p s hcop (Polynomial.Chebyshev.S K (i : ℕ))) := by
  -- Define `E : (Fin d → K) →ₗ[K] (Fin d → K)` by `E g i = dualFunctional g (mkQ S_i)`
  let E : (Fin (p / 2 + 1) → K) →ₗ[K] (Fin (p / 2 + 1) → K) :=
    { toFun := fun g i ↦
        dualFunctional q hq4 p s hp hcop g (mkQ K q p s hcop (Polynomial.Chebyshev.S K (i : ℕ)))
      map_add' := fun g₁ g₂ ↦ by
        ext i
        have h0_1 : dualPsi q p s g₁ 0 = 0 := by
          simp [dualPsi, dualPsiPos, dualPsiBase]
        have h0_2 : dualPsi q p s g₂ 0 = 0 := by
          simp [dualPsi, dualPsiPos, dualPsiBase]
        have h0_12 : dualPsi q p s (g₁ + g₂) 0 = 0 := by rw [dualPsi_add, h0_1, h0_2, add_zero]
        have hd : Polynomial.Chebyshev.S K (i : ℕ) =
            Polynomial.Chebyshev.S K (((i + 1 : ℕ) : ℤ) - 1) := by congr 1; omega
        simp only [dualFunctional, liftQ_mkQ, Pi.add_apply, hd]
        rw [chebyshevLinearMap_chebyshev_S h0_12 (dualPsi_odd q hq4 p s hp _),
          chebyshevLinearMap_chebyshev_S h0_1 (dualPsi_odd q hq4 p s hp _),
          chebyshevLinearMap_chebyshev_S h0_2 (dualPsi_odd q hq4 p s hp _), dualPsi_add]
      map_smul' := fun c g ↦ by
        ext i
        have h0 : dualPsi q p s g 0 = 0 := by
          simp [dualPsi, dualPsiPos, dualPsiBase]
        have h0c : dualPsi q p s (c • g) 0 = 0 := by rw [dualPsi_smul, h0, mul_zero]
        have hd : Polynomial.Chebyshev.S K (i : ℕ) =
            Polynomial.Chebyshev.S K (((i + 1 : ℕ) : ℤ) - 1) := by congr 1; omega
        simp only [dualFunctional, liftQ_mkQ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hd]
        rw [chebyshevLinearMap_chebyshev_S h0c (dualPsi_odd q hq4 p s hp _),
          chebyshevLinearMap_chebyshev_S h0 (dualPsi_odd q hq4 p s hp _), dualPsi_smul] }
  have hE_inj : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have hzero : dualFunctional q hq4 p s hp hcop g = 0 := by
      have hspan := span_chebyshev_eq_top K q p s hp hcop
      refine LinearMap.ext fun x ↦ ?_
      have hx : x ∈ Submodule.span K (Set.range fun i : Fin (p / 2 + 1) ↦
          mkQ K q p s hcop (Polynomial.Chebyshev.S K (i : ℕ))) := by rw [hspan]; trivial
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by simp [map_add, ha, hb])
        (fun c a _ ha ↦ by simp [map_smul, ha]) hx
      rintro _ ⟨i, rfl⟩
      exact congrFun hg i
    have hzero0 : dualFunctional q hq4 p s hp hcop 0 = 0 := by
      refine LinearMap.ext fun x ↦ ?_
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (lensSkeinRel K q p s hcop) x
      rw [LinearMap.zero_apply, ← mkQ_def]
      simp only [dualFunctional, liftQ_mkQ]
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [map_smul, ha, smul_zero]) (mem_span_chebyshev_S_nat K f)
      rintro _ ⟨d, rfl⟩
      dsimp only
      have h0 : dualPsi q p s (0 : Fin (p / 2 + 1) → K) 0 = 0 := by
        simp [dualPsi, dualPsiPos, dualPsiBase]
      have hd : Polynomial.Chebyshev.S K (d : ℕ) =
          Polynomial.Chebyshev.S K (((d + 1 : ℕ) : ℤ) - 1) := by congr 1; omega
      rw [hd, chebyshevLinearMap_chebyshev_S h0 (dualPsi_odd q hq4 p s hp 0)]
      have hsm := dualPsi_smul q p s (0 : K) 0 ((d + 1 : ℕ) : ℤ)
      simpa using hsm
    exact dualFunctional_injective q hq4 p s hp hcop (hzero.trans hzero0.symm)
  have hE_surj : Function.Surjective E := LinearMap.injective_iff_surjective.mp hE_inj
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨g, hg⟩ := hE_surj (Pi.single (M := fun _ ↦ K) i 1)
  have happly := congrArg (dualFunctional q hq4 p s hp hcop g) hc
  rw [map_sum, map_zero] at happly
  have hsum :
      ∑ j : Fin (p / 2 + 1),
          dualFunctional q hq4 p s hp hcop g
            (c j • mkQ K q p s hcop (Polynomial.Chebyshev.S K (j : ℕ))) = c i := by
    simp only [map_smul, smul_eq_mul]
    have hcoeff (j : Fin (p / 2 + 1)) :
        dualFunctional q hq4 p s hp hcop g
          (mkQ K q p s hcop (Polynomial.Chebyshev.S K (j : ℕ))) =
            Pi.single (M := fun _ ↦ K) i (1 : K) j :=
      congrFun hg j
    simp [hcoeff, Pi.single_apply]
  exact hsum.symm.trans happly

end FieldDual

/-! #### 1b. Base Change from `LaurentPolynomial ℤ` to an Arbitrary Commutative Ring `R` -/

private noncomputable def univQ : (LaurentPolynomial ℤ)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
    by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩

/-- Universal ring homomorphism `LaurentPolynomial ℤ →+* R` evaluating `T 1 ↦ q`. -/
private noncomputable def evalUniv {R : Type*} [CommRing R] (q : Rˣ) :
    LaurentPolynomial ℤ →+* R :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom R)
    { toFun := fun n : Multiplicative ℤ ↦ ((q ^ Multiplicative.toAdd n : Rˣ) : R)
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [toAdd_mul, zpow_add, Units.val_mul] }
    (fun _ _ ↦ Commute.all _ _)

private theorem evalUniv_univQ {R : Type*} [CommRing R] (q : Rˣ) :
    Units.map (evalUniv q).toMonoidHom univQ = q := by
  ext
  change evalUniv q (LaurentPolynomial.T 1) = (q : R)
  unfold evalUniv
  erw [AddMonoidAlgebra.liftNCRingHom_single]
  simp

private theorem univQ_frac_pow_four_ne_one :
    ((Units.map (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))).toMonoidHom
      univQ : (FractionRing (LaurentPolynomial ℤ))ˣ) :
        FractionRing (LaurentPolynomial ℤ)) ^ 4 ≠ 1 := by
  intro h
  have h1 :
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
        ((univQ : LaurentPolynomial ℤ) ^ 4) =
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) 1 := by
    rw [map_pow, map_one]
    exact h
  have h2 := IsFractionRing.injective (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) h1
  let q2 : ℚˣ := Units.mk0 2 (by norm_num)
  have h3 := congrArg (evalUniv q2) h2
  have hq2 : evalUniv q2 (univQ : LaurentPolynomial ℤ) = (2 : ℚ) :=
    congrArg Units.val (evalUniv_univQ q2)
  rw [map_pow, map_one, hq2] at h3
  norm_num at h3

private theorem polynomial_map_chebyshev_S {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (f : R₁ →+* R₂) (n : ℤ) :
    Polynomial.map f (Polynomial.Chebyshev.S R₁ n) = Polynomial.Chebyshev.S R₂ n := by
  induction n using Polynomial.Chebyshev.induct with
  | zero => simp
  | one => simp
  | add_two k ih1 ih0 =>
    rw [Polynomial.Chebyshev.S_add_two, Polynomial.Chebyshev.S_add_two, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_X, ih1, ih0]
  | neg_add_one k ih0 ih1 =>
    rw [Polynomial.Chebyshev.S_sub_one, Polynomial.Chebyshev.S_sub_one, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_X, ih0, ih1]

private theorem map_unit_zpow_mul {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (f : R₁ →+* R₂) (q₁ : R₁ˣ) (a b : ℤ) :
    f (((-1 : R₁ˣ) ^ a * q₁ ^ b : R₁ˣ) : R₁) =
      (((-1 : R₂ˣ) ^ a * (Units.map f.toMonoidHom q₁) ^ b : R₂ˣ) : R₂) := by
  change (((Units.map f.toMonoidHom ((-1 : R₁ˣ) ^ a * q₁ ^ b)) : R₂ˣ) : R₂) = _
  congr 1
  simp [map_mul, map_zpow]

private theorem polynomial_map_auxH {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (f : R₁ →+* R₂) (q₁ : R₁ˣ) (p : ℕ) (s m : ℤ) :
    Polynomial.map f (auxH R₁ q₁ p s m) =
      auxH R₂ (Units.map f.toMonoidHom q₁) p s m := by
  rw [auxH_def, auxH_def, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
    polynomial_map_chebyshev_S, polynomial_map_chebyshev_S]
  congr 2
  · rw [map_unit_zpow_mul]
  · have h := map_unit_zpow_mul f q₁ 0 (-2)
    simp only [zpow_zero, one_mul] at h
    exact congrArg C h

private theorem polynomial_map_lensSkeinRel {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (f : R₁ →+* R₂) (q₁ : R₁ˣ) (p : ℕ) (s : ℤ) (hcop : Int.gcd (p : ℤ) s = 1)
    {g : Polynomial R₁} (hg : g ∈ lensSkeinRel R₁ q₁ p s hcop) :
    Polynomial.map f g ∈ lensSkeinRel R₂ (Units.map f.toMonoidHom q₁) p s hcop := by
  set q₂ := Units.map f.toMonoidHom q₁
  rw [lensSkeinRel_def, heegaardSkeinRel_eq_two_generators] at hg ⊢
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [Polynomial.map_add]; exact add_mem ha hb)
    (fun c a _ ha ↦ by
      rw [smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, ← smul_eq_C_mul]
      exact Submodule.smul_mem _ (f c) ha) hg
  rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
  · refine Submodule.span_induction ?_ (by
      dsimp only; rw [solidTorusAct_zero_left, Polynomial.map_zero]; exact zero_mem _)
      (fun a b _ _ ha hb ↦ by
        dsimp only; rw [solidTorusAct_add_left, Polynomial.map_add]
        exact add_mem ha hb)
      (fun c a _ ha ↦ by
        dsimp only; rw [solidTorusAct_smul_left, smul_eq_C_mul, Polynomial.map_mul,
          Polynomial.map_C, ← smul_eq_C_mul]
        exact Submodule.smul_mem _ (f c) ha) (mem_span_chebyshev_S_nat R₁ u)
    rintro _ ⟨d, rfl⟩
    dsimp only
    have hd1 : Polynomial.Chebyshev.S R₁ (d : ℕ) =
        Polynomial.Chebyshev.S R₁ (((d + 1 : ℕ) : ℤ) - 1) := by congr 1; omega
    have hd2 : Polynomial.Chebyshev.S R₂ (d : ℕ) =
        Polynomial.Chebyshev.S R₂ (((d + 1 : ℕ) : ℤ) - 1) := by congr 1; omega
    rw [hd1, meridian_rel_eq_auxH R₁ q₁ p s hcop, Polynomial.map_add, smul_eq_C_mul,
      Polynomial.map_mul, Polynomial.map_C, polynomial_map_auxH, polynomial_map_auxH,
      ← smul_eq_C_mul]
    have hcoef :
        f (((-1 : R₁ˣ) ^ s * q₁ ^ (2 + s * (2 * ((d + 1 : ℕ) : ℤ) - (p : ℤ))) : R₁ˣ) : R₁) =
          (((-1 : R₂ˣ) ^ s * q₂ ^ (2 + s * (2 * ((d + 1 : ℕ) : ℤ) - (p : ℤ))) : R₂ˣ) : R₂) := by
      exact map_unit_zpow_mul f q₁ _ _
    rw [hcoef, ← meridian_rel_eq_auxH R₂ q₂ p s hcop]
    exact Submodule.subset_span (Set.mem_union_left _ ⟨_, rfl⟩)
  · refine Submodule.span_induction ?_ (by
      dsimp only; rw [solidTorusAct_zero_left, Polynomial.map_zero]; exact zero_mem _)
      (fun a b _ _ ha hb ↦ by
        dsimp only; rw [solidTorusAct_add_left, Polynomial.map_add]
        exact add_mem ha hb)
      (fun c a _ ha ↦ by
        dsimp only; rw [solidTorusAct_smul_left, smul_eq_C_mul, Polynomial.map_mul,
          Polynomial.map_C, ← smul_eq_C_mul]
        exact Submodule.smul_mem _ (f c) ha) (mem_span_chebyshev_S_nat R₁ u)
    rintro _ ⟨d, rfl⟩
    dsimp only
    have hd1 : Polynomial.Chebyshev.S R₁ (d : ℕ) =
        Polynomial.Chebyshev.S R₁ (((d + 1 : ℕ) : ℤ) - 1) := by congr 1; omega
    rw [hd1, twist_rel_eq_auxH R₁ q₁ p s hcop, Polynomial.map_sub, smul_eq_C_mul, smul_eq_C_mul,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      polynomial_map_auxH, polynomial_map_auxH, ← smul_eq_C_mul, ← smul_eq_C_mul]
    have hc1 :
        f (((-1 : R₁ˣ) ^ TorusSkein.lensGluingB p s *
            q₁ ^ (-TorusSkein.lensGluingB p s *
              (TorusSkein.lensGluingA p s + 2 * ((d + 1 : ℕ) : ℤ)) - 1) : R₁ˣ) : R₁) =
          (((-1 : R₂ˣ) ^ TorusSkein.lensGluingB p s *
            q₂ ^ (-TorusSkein.lensGluingB p s *
              (TorusSkein.lensGluingA p s + 2 * ((d + 1 : ℕ) : ℤ)) - 1) : R₂ˣ) : R₂) := by
      exact map_unit_zpow_mul f q₁ _ _
    have hc2 :
        f (((-1 : R₁ˣ) ^ TorusSkein.lensGluingB p s *
            q₁ ^ (TorusSkein.lensGluingB p s *
              (-TorusSkein.lensGluingA p s + 2 * ((d + 1 : ℕ) : ℤ)) - 1) : R₁ˣ) : R₁) =
          (((-1 : R₂ˣ) ^ TorusSkein.lensGluingB p s *
            q₂ ^ (TorusSkein.lensGluingB p s *
              (-TorusSkein.lensGluingA p s + 2 * ((d + 1 : ℕ) : ℤ)) - 1) : R₂ˣ) : R₂) := by
      exact map_unit_zpow_mul f q₁ _ _
    rw [hc1, hc2, ← twist_rel_eq_auxH R₂ q₂ p s hcop]
    exact Submodule.subset_span (Set.mem_union_right _ ⟨_, rfl⟩)

/-- Over the universal ring `R₀ = LaurentPolynomial ℤ`, `{mkQ (S_0), ..., mkQ (S_{p/2})}` is
an `R₀`-basis of `LensSkeinModule R₀ univQ p s hcop`. -/
private noncomputable def chebyshevBasisUniv (p : ℕ) (s : ℤ) (hp : 1 ≤ p)
    (hcop : Int.gcd (p : ℤ) s = 1) :
    Module.Basis (Fin (p / 2 + 1)) (LaurentPolynomial ℤ)
      (LensSkeinModule (LaurentPolynomial ℤ) univQ p s hcop) := by
  refine Module.Basis.mk ?_ (le_of_eq (span_chebyshev_eq_top _ _ p s hp hcop).symm)
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  set K := FractionRing (LaurentPolynomial ℤ)
  set ι : LaurentPolynomial ℤ →+* K := algebraMap (LaurentPolynomial ℤ) K
  set qK : Kˣ := Units.map ι.toMonoidHom univQ
  have hrel0 : ∑ j : Fin (p / 2 + 1), c j • Polynomial.Chebyshev.S (LaurentPolynomial ℤ) (j : ℕ) ∈
      lensSkeinRel (LaurentPolynomial ℤ) univQ p s hcop := by
    rw [← mkQ_eq_zero_iff, map_sum]
    simpa only [map_smul] using hc
  have hrelK := polynomial_map_lensSkeinRel ι univQ p s hcop hrel0
  have hsumK :
      ∑ j : Fin (p / 2 + 1),
        ι (c j) • mkQ K qK p s hcop (Polynomial.Chebyshev.S K (j : ℕ)) = 0 := by
    have h0 := (mkQ_eq_zero_iff K qK p s hcop _).2 hrelK
    rw [Polynomial.map_sum, map_sum] at h0
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans h0
    rw [smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, polynomial_map_chebyshev_S,
      ← smul_eq_C_mul, map_smul]
  have hliK := linearIndependent_chebyshev_field qK univQ_frac_pow_four_ne_one p s hp hcop
  have hciK : ι (c i) = 0 := Fintype.linearIndependent_iff.mp hliK (fun j ↦ ι (c j)) hsumK i
  exact (IsFractionRing.injective (LaurentPolynomial ℤ) K) (by rw [hciK, map_zero])

/-- Linear independence of `{mkQ (S_0), ..., mkQ (S_{p/2})}` over ANY commutative ring `R` and
unit `q : Rˣ`, proved by base change from `chebyshevBasisUniv`. -/
private theorem linearIndependent_chebyshev (R : Type*) [CommRing R] (q : Rˣ)
    (p : ℕ) (s : ℤ) (hp : 1 ≤ p) (hcop : Int.gcd (p : ℤ) s = 1) :
    LinearIndependent R (fun i : Fin (p / 2 + 1) ↦
      mkQ R q p s hcop (Polynomial.Chebyshev.S R (i : ℕ))) := by
  set b0 := chebyshevBasisUniv p s hp hcop
  set ρ0 : Polynomial (LaurentPolynomial ℤ) →ₗ[LaurentPolynomial ℤ]
      (Fin (p / 2 + 1) → LaurentPolynomial ℤ) :=
    b0.equivFun.toLinearMap ∘ₗ mkQ (LaurentPolynomial ℤ) univQ p s hcop
  set f : LaurentPolynomial ℤ →+* R := evalUniv q
  -- Define `ψ : ℤ → (Fin (p/2 + 1) → R)` by `f ∘ ρ0 (S_{k - 1})`
  let ψ : ℤ → (Fin (p / 2 + 1) → R) :=
    fun k i ↦ f (ρ0 (Polynomial.Chebyshev.S (LaurentPolynomial ℤ) (k - 1)) i)
  have hψ0 : ψ 0 = 0 := by
    ext i
    simp [ψ]
  have hψodd (k : ℤ) : ψ (-k) = -ψ k := by
    ext i
    simp only [ψ, Pi.neg_apply]
    rw [chebyshev_S_neg_sub, map_neg, Pi.neg_apply, map_neg]
  let ρ : Polynomial R →ₗ[R] (Fin (p / 2 + 1) → R) := chebyshevLinearMap ψ
  have hρS (k : ℤ) : ρ (Polynomial.Chebyshev.S R (k - 1)) = ψ k :=
    chebyshevLinearMap_chebyshev_S hψ0 hψodd k
  have hρ_map (g : Polynomial (LaurentPolynomial ℤ)) (i : Fin (p / 2 + 1)) :
      ρ (Polynomial.map f g) i = f (ρ0 g i) := by
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by simp [Polynomial.map_add, map_add, ha, hb])
      (fun c a _ ha ↦ by
        rw [smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, ← smul_eq_C_mul,
          map_smul, Pi.smul_apply, smul_eq_mul, ha, ← smul_eq_C_mul, map_smul, Pi.smul_apply,
          smul_eq_mul, map_mul])
      (mem_span_chebyshev_S_nat (LaurentPolynomial ℤ) g)
    rintro _ ⟨d, rfl⟩
    dsimp only
    have hd : Polynomial.Chebyshev.S R (d : ℕ) =
        Polynomial.Chebyshev.S R (((d + 1 : ℕ) : ℤ) - 1) := by congr 1; omega
    have hd0 : Polynomial.Chebyshev.S (LaurentPolynomial ℤ) (d : ℕ) =
        Polynomial.Chebyshev.S (LaurentPolynomial ℤ) (((d + 1 : ℕ) : ℤ) - 1) := by congr 1; omega
    rw [polynomial_map_chebyshev_S, hd, hρS]
    simp only [ψ, ← hd0]
  have hρ_vanish : lensSkeinRel R q p s hcop ≤ LinearMap.ker ρ := by
    rw [lensSkeinRel_def, heegaardSkeinRel_eq_two_generators, Submodule.span_le]
    rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      refine Submodule.span_induction ?_ (by
        dsimp only; rw [solidTorusAct_zero_left, map_zero])
        (fun a b _ _ ha hb ↦ by
          dsimp only; rw [solidTorusAct_add_left, map_add, ha, hb, add_zero])
        (fun c a _ ha ↦ by
          dsimp only; rw [solidTorusAct_smul_left, map_smul, ha, smul_zero])
        (mem_span_chebyshev_S_nat R u)
      rintro _ ⟨d, rfl⟩
      dsimp only
      ext i
      have hd : Polynomial.Chebyshev.S R (d : ℕ) =
          Polynomial.Chebyshev.S R (((d + 1 : ℕ) : ℤ) - 1) := by congr 1; omega
      have hd0 : Polynomial.Chebyshev.S (LaurentPolynomial ℤ) (d : ℕ) =
          Polynomial.Chebyshev.S (LaurentPolynomial ℤ) (((d + 1 : ℕ) : ℤ) - 1) := by congr 1; omega
      set m0 := solidTorusAct (LaurentPolynomial ℤ) univQ
        (Polynomial.Chebyshev.S (LaurentPolynomial ℤ) (d : ℕ))
        (TorusSkein.gl2NegLinear (LaurentPolynomial ℤ) univQ
          (TorusSkein.lensGluingMatrix p s hcop) (meridianRelator (LaurentPolynomial ℤ) univQ))
      have hm_map : Polynomial.map f m0 =
          solidTorusAct R q (Polynomial.Chebyshev.S R (d : ℕ))
            (TorusSkein.gl2NegLinear R q (TorusSkein.lensGluingMatrix p s hcop)
              (meridianRelator R q)) := by
        simp only [m0]
        rw [hd0, hd, meridian_rel_eq_auxH _ univQ p s hcop, meridian_rel_eq_auxH R q p s hcop,
          Polynomial.map_add, smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C,
          polynomial_map_auxH, polynomial_map_auxH, evalUniv_univQ, ← smul_eq_C_mul]
        congr 2
        rw [map_unit_zpow_mul, evalUniv_univQ]
      have hm0_mem : m0 ∈ lensSkeinRel (LaurentPolynomial ℤ) univQ p s hcop := by
        rw [lensSkeinRel_def, heegaardSkeinRel_eq_two_generators]
        exact Submodule.subset_span (Set.mem_union_left _ ⟨_, rfl⟩)
      have hρ0_m0 : ρ0 m0 = 0 := by
        simp only [ρ0, LinearMap.comp_apply, (mkQ_eq_zero_iff _ _ _ _ _ _).2 hm0_mem, map_zero]
      rw [← hm_map, hρ_map, hρ0_m0, Pi.zero_apply, map_zero, Pi.zero_apply]
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      refine Submodule.span_induction ?_ (by
        dsimp only; rw [solidTorusAct_zero_left, map_zero])
        (fun a b _ _ ha hb ↦ by
          dsimp only; rw [solidTorusAct_add_left, map_add, ha, hb, add_zero])
        (fun c a _ ha ↦ by
          dsimp only; rw [solidTorusAct_smul_left, map_smul, ha, smul_zero])
        (mem_span_chebyshev_S_nat R u)
      rintro _ ⟨d, rfl⟩
      dsimp only
      ext i
      have hd : Polynomial.Chebyshev.S R (d : ℕ) =
          Polynomial.Chebyshev.S R (((d + 1 : ℕ) : ℤ) - 1) := by congr 1; omega
      have hd0 : Polynomial.Chebyshev.S (LaurentPolynomial ℤ) (d : ℕ) =
          Polynomial.Chebyshev.S (LaurentPolynomial ℤ) (((d + 1 : ℕ) : ℤ) - 1) := by congr 1; omega
      set t0 := solidTorusAct (LaurentPolynomial ℤ) univQ
        (Polynomial.Chebyshev.S (LaurentPolynomial ℤ) (d : ℕ))
        (TorusSkein.gl2NegLinear (LaurentPolynomial ℤ) univQ
          (TorusSkein.lensGluingMatrix p s hcop) (twistRelator (LaurentPolynomial ℤ) univQ))
      have ht_map : Polynomial.map f t0 =
          solidTorusAct R q (Polynomial.Chebyshev.S R (d : ℕ))
            (TorusSkein.gl2NegLinear R q (TorusSkein.lensGluingMatrix p s hcop)
              (twistRelator R q)) := by
        simp only [t0]
        rw [hd0, hd, twist_rel_eq_auxH _ univQ p s hcop, twist_rel_eq_auxH R q p s hcop,
          Polynomial.map_sub, smul_eq_C_mul, smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_C, polynomial_map_auxH, polynomial_map_auxH,
          evalUniv_univQ, ← smul_eq_C_mul, ← smul_eq_C_mul]
        congr 2 <;> rw [map_unit_zpow_mul, evalUniv_univQ]
      have ht0_mem : t0 ∈ lensSkeinRel (LaurentPolynomial ℤ) univQ p s hcop := by
        rw [lensSkeinRel_def, heegaardSkeinRel_eq_two_generators]
        exact Submodule.subset_span (Set.mem_union_right _ ⟨_, rfl⟩)
      have hρ0_t0 : ρ0 t0 = 0 := by
        simp only [ρ0, LinearMap.comp_apply, (mkQ_eq_zero_iff _ _ _ _ _ _).2 ht0_mem, map_zero]
      rw [← ht_map, hρ_map, hρ0_t0, Pi.zero_apply, map_zero, Pi.zero_apply]
  -- Descend `ρ` to `LensSkeinModule R q p s hcop` and conclude linear independence!
  let retract := liftQ R q p s hcop ρ hρ_vanish
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have happly := congrFun (congrArg retract hc) i
  rw [map_sum, map_zero, Finset.sum_apply, Pi.zero_apply] at happly
  have hterm (j : Fin (p / 2 + 1)) :
      retract (c j • mkQ R q p s hcop (Polynomial.Chebyshev.S R (j : ℕ))) i =
        c j * Pi.single (M := fun _ ↦ R) j (1 : R) i := by
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    simp only [retract, liftQ_mkQ]
    have hj : Polynomial.Chebyshev.S R (j : ℕ) =
        Polynomial.map f (Polynomial.Chebyshev.S (LaurentPolynomial ℤ) (j : ℕ)) :=
      (polynomial_map_chebyshev_S f (j : ℕ)).symm
    rw [hj, hρ_map]
    have hb : ρ0 (Polynomial.Chebyshev.S (LaurentPolynomial ℤ) (j : ℕ)) =
        Pi.single (M := fun _ ↦ LaurentPolynomial ℤ) j 1 := by
      simp only [ρ0, LinearMap.comp_apply]
      have hbj : mkQ (LaurentPolynomial ℤ) univQ p s hcop
          (Polynomial.Chebyshev.S (LaurentPolynomial ℤ) (j : ℕ)) = b0 j := by
        simp [b0, chebyshevBasisUniv]
      rw [hbj]
      ext k
      simp [b0.equivFun_self, Pi.single_apply, eq_comm]
    rw [hb]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]
  simp only [hterm, Pi.single_apply, mul_ite, mul_one, mul_zero] at happly
  simpa using happly

/-- Hoste–Przytycki (1993) Theorem 4 (Chebyshev basis): for `1 ≤ p` and `Int.gcd p s = 1`,
`{mkQ (S_0), ..., mkQ (S_{p/2})}` is an `R`-basis of `LensSkeinModule R q p s hcop`. -/
noncomputable def chebyshevBasis (R : Type*) [CommRing R] (q : Rˣ) (p : ℕ) (s : ℤ)
    (hp : 1 ≤ p) (hcop : Int.gcd (p : ℤ) s = 1) :
    Module.Basis (Fin (p / 2 + 1)) R (LensSkeinModule R q p s hcop) :=
  Module.Basis.mk (linearIndependent_chebyshev R q p s hp hcop)
    (le_of_eq (span_chebyshev_eq_top R q p s hp hcop).symm)

@[simp, grind =]
theorem chebyshevBasis_apply (R : Type*) [CommRing R] (q : Rˣ) (p : ℕ) (s : ℤ)
    (hp : 1 ≤ p) (hcop : Int.gcd (p : ℤ) s = 1) (i : Fin (p / 2 + 1)) :
    chebyshevBasis R q p s hp hcop i = mkQ R q p s hcop (Polynomial.Chebyshev.S R (i : ℕ)) := by
  simp [chebyshevBasis]

private theorem chebyshev_S_sub_X_pow_mem (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.Chebyshev.S R (n : ℕ) - (X : Polynomial R) ^ n ∈
      Submodule.span R ((fun k : ℕ ↦ (X : Polynomial R) ^ k) '' Set.Iio n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      set U := Submodule.span R ((fun j : ℕ ↦ (X : Polynomial R) ^ j) '' Set.Iio (k + 2))
      have hmulX (f : Polynomial R)
          (hf : f ∈ Submodule.span R ((fun j : ℕ ↦ (X : Polynomial R) ^ j) '' Set.Iio (k + 1))) :
          X * f ∈ U := by
        refine Submodule.span_induction ?_ (by rw [mul_zero]; exact zero_mem U)
          (fun a b _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
          (fun c a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem U c ha) hf
        rintro _ ⟨j, hj, rfl⟩
        rw [← pow_succ']
        exact Submodule.subset_span ⟨j + 1, by simpa using Nat.succ_lt_succ hj, rfl⟩
      have hmono :
          Submodule.span R ((fun j : ℕ ↦ (X : Polynomial R) ^ j) '' Set.Iio k) ≤ U :=
        Submodule.span_mono
          (Set.image_mono fun _ h ↦ Set.mem_Iio.mpr (lt_trans (Set.mem_Iio.mp h) (by omega)))
      have hSk : Polynomial.Chebyshev.S R (k : ℕ) ∈ U := by
        have h1 := hmono (ih k (by omega))
        have h2 : (X : Polynomial R) ^ k ∈ U :=
          Submodule.subset_span ⟨k, Set.mem_Iio.mpr (by omega), rfl⟩
        simpa [sub_add_cancel] using add_mem h1 h2
      have hrec :
          Polynomial.Chebyshev.S R ((k + 2 : ℕ) : ℤ) - (X : Polynomial R) ^ (k + 2) =
            X * (Polynomial.Chebyshev.S R ((k + 1 : ℕ) : ℤ) - (X : Polynomial R) ^ (k + 1)) -
              Polynomial.Chebyshev.S R (k : ℕ) := by
        have hS := Polynomial.Chebyshev.S_add_two R (k : ℤ)
        have h1 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
        have h2 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
        rw [h1, h2, hS, pow_succ']
        ring
      rw [hrec]
      exact sub_mem (hmulX _ (ih (k + 1) (by omega))) hSk

/-- Hoste–Przytycki (1993) Theorem 4 (monomial basis): for `1 ≤ p` and `Int.gcd p s = 1`,
`{mkQ 1, mkQ X, ..., mkQ (X^{p/2})}` is an `R`-basis of `LensSkeinModule R q p s hcop`. -/
noncomputable def monomialBasis (R : Type*) [CommRing R] (q : Rˣ) (p : ℕ) (s : ℤ)
    (hp : 1 ≤ p) (hcop : Int.gcd (p : ℤ) s = 1) :
    Module.Basis (Fin (p / 2 + 1)) R (LensSkeinModule R q p s hcop) := by
  set d := p / 2 + 1
  set U : Submodule R (Polynomial R) :=
    Submodule.span R (Set.range fun i : Fin d ↦ (X : Polynomial R) ^ (i : ℕ))
  have hS_mem (i : Fin d) : Polynomial.Chebyshev.S R (i : ℕ) ∈ U := by
    have hsub : Submodule.span R ((fun k : ℕ ↦ (X : Polynomial R) ^ k) '' Set.Iio (i : ℕ)) ≤ U := by
      rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      exact Submodule.subset_span ⟨⟨k, lt_trans hk i.2⟩, rfl⟩
    have h1 := hsub (chebyshev_S_sub_X_pow_mem R i)
    have h2 : (X : Polynomial R) ^ (i : ℕ) ∈ U := Submodule.subset_span ⟨i, rfl⟩
    simpa [sub_add_cancel] using add_mem h1 h2
  -- Monomials form a basis of `U`
  have hli_X : LinearIndependent R
      (fun i : Fin d ↦ (⟨(X : Polynomial R) ^ (i : ℕ), Submodule.subset_span ⟨i, rfl⟩⟩ : U)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let φ : U →ₗ[R] R := (Polynomial.lcoeff R (i : ℕ)).comp U.subtype
    have hval := congrArg φ hc
    simp only [φ, map_sum, map_smul, map_zero, LinearMap.comp_apply, Submodule.coe_subtype,
      Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, smul_eq_mul] at hval
    have hsum :
        ∑ j : Fin d, c j * (if (i : ℕ) = (j : ℕ) then (1 : R) else 0) = c i := by
      simp only [mul_ite, mul_one, mul_zero, ← Fin.ext_iff, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    exact hsum.symm.trans hval
  have hsp_X :
      ⊤ ≤ Submodule.span R
        (Set.range fun i : Fin d ↦
          (⟨(X : Polynomial R) ^ (i : ℕ), Submodule.subset_span ⟨i, rfl⟩⟩ : U)) := by
    intro x _
    have hx : (x : Polynomial R) ∈ U := x.2
    refine Submodule.span_induction (p := fun y hy ↦ (⟨y, hy⟩ : U) ∈ _)
      (fun y hy ↦ by
        rcases hy with ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, rfl⟩)
      (zero_mem _) (fun _ _ _ _ ha hb ↦ add_mem ha hb)
      (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hx
  let bX : Module.Basis (Fin d) R U := Module.Basis.mk hli_X hsp_X
  -- Chebyshev polynomials also span `U` (by strong induction on `i`)
  have hX_in_S (n : ℕ) (hn : n < d) :
      (⟨(X : Polynomial R) ^ n, Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩⟩ : U) ∈
        Submodule.span R (Set.range fun i : Fin d ↦
          (⟨Polynomial.Chebyshev.S R (i : ℕ), hS_mem i⟩ : U)) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have hdiff := chebyshev_S_sub_X_pow_mem R n
      have hspan_lt :
          ∀ f, f ∈ Submodule.span R ((fun k : ℕ ↦ (X : Polynomial R) ^ k) '' Set.Iio n) →
            ∃ hmem : f ∈ U, (⟨f, hmem⟩ : U) ∈
              Submodule.span R (Set.range fun i : Fin d ↦
                (⟨Polynomial.Chebyshev.S R (i : ℕ), hS_mem i⟩ : U)) := by
        intro f hf
        refine Submodule.span_induction ?_ ⟨zero_mem U, zero_mem _⟩
          (fun a b _ _ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦ ⟨add_mem ha1 hb1, add_mem ha2 hb2⟩)
          (fun c a _ ⟨ha1, ha2⟩ ↦ ⟨Submodule.smul_mem U c ha1, Submodule.smul_mem _ c ha2⟩) hf
        rintro _ ⟨k, hk, rfl⟩
        exact ⟨Submodule.subset_span ⟨⟨k, lt_trans hk hn⟩, rfl⟩, ih k hk (lt_trans hk hn)⟩
      rcases hspan_lt _ hdiff with ⟨_, hd_in⟩
      have hSn_in :
          (⟨Polynomial.Chebyshev.S R (n : ℕ), hS_mem ⟨n, hn⟩⟩ : U) ∈
            Submodule.span R (Set.range fun i : Fin d ↦
              (⟨Polynomial.Chebyshev.S R (i : ℕ), hS_mem i⟩ : U)) :=
        Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
      have hsub := sub_mem hSn_in hd_in
      convert hsub using 1
      ext; simp
  -- Restrict `mkQ` to `U →ₗ[R] LensSkeinModule R q p s hcop` and show it is bijective!
  let res : U →ₗ[R] LensSkeinModule R q p s hcop := (mkQ R q p s hcop).comp U.subtype
  have hres_bij : Function.Bijective res := by
    set bS := chebyshevBasis R q p s hp hcop
    -- Construct inverse `bS.constr R (fun i ↦ ⟨S_i, hS_mem i⟩)`
    let inv : LensSkeinModule R q p s hcop →ₗ[R] U :=
      bS.constr R fun i ↦ ⟨Polynomial.Chebyshev.S R (i : ℕ), hS_mem i⟩
    have hleft : inv.comp res = LinearMap.id := by
      refine bX.ext fun i ↦ ?_
      have hi : bX i ∈ Submodule.span R (Set.range fun j : Fin d ↦
          (⟨Polynomial.Chebyshev.S R (j : ℕ), hS_mem j⟩ : U)) := by
        simpa [bX] using hX_in_S i.1 i.2
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by simp [map_add, ha, hb])
        (fun c a _ ha ↦ by simp [map_smul, ha]) hi
      rintro _ ⟨j, rfl⟩
      change inv (mkQ R q p s hcop (Polynomial.Chebyshev.S R (j : ℕ))) = _
      rw [← chebyshevBasis_apply R q p s hp hcop j]
      exact bS.constr_basis R _ j
    have hright : res.comp inv = LinearMap.id := by
      refine bS.ext fun i ↦ ?_
      change res (inv (bS i)) = bS i
      rw [bS.constr_basis R _ i]
      exact (chebyshevBasis_apply R q p s hp hcop i).symm
    exact Function.bijective_iff_has_inverse.mpr
      ⟨inv, fun x ↦ DFunLike.congr_fun hleft x, fun y ↦ DFunLike.congr_fun hright y⟩
  exact bX.map (LinearEquiv.ofBijective res hres_bij)

@[simp, grind =]
theorem monomialBasis_apply (R : Type*) [CommRing R] (q : Rˣ) (p : ℕ) (s : ℤ)
    (hp : 1 ≤ p) (hcop : Int.gcd (p : ℤ) s = 1) (i : Fin (p / 2 + 1)) :
    monomialBasis R q p s hp hcop i = mkQ R q p s hcop ((X : Polynomial R) ^ (i : ℕ)) := by
  simp [monomialBasis]

/-- `LensSkeinModule R q p s hcop` is a free `R`-module whenever `p ≠ 0`. -/
instance instModuleFree (R : Type*) [CommRing R] (q : Rˣ) (p : ℕ) [NeZero p] (s : ℤ)
    (hcop : Int.gcd (p : ℤ) s = 1) : Module.Free R (LensSkeinModule R q p s hcop) :=
  Module.Free.of_basis
    (chebyshevBasis R q p s (Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)) hcop)

/-- Hoste–Przytycki rank formula: for `1 ≤ p` and any nontrivial commutative ring `R`,
`Module.finrank R (LensSkeinModule R q p s hcop) = p / 2 + 1`. -/
theorem finrank_eq (R : Type*) [CommRing R] [Nontrivial R] (q : Rˣ) (p : ℕ) (s : ℤ)
    (hp : 1 ≤ p) (hcop : Int.gcd (p : ℤ) s = 1) :
    Module.finrank R (LensSkeinModule R q p s hcop) = p / 2 + 1 := by
  rw [Module.finrank_eq_card_basis (chebyshevBasis R q p s hp hcop), Fintype.card_fin]

end HostePrzytycki

end LensSkeinModule

end KnotTheory
