module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.Combinatorics.SymmetricFunction.HookContent
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.PowerSeries.Geometric
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# Principal Specialization of Complete Homogeneous Symmetric Polynomials and $q$-Lucas Roots

This module develops, under standard Lean axioms, the principal specialization theory of complete
homogeneous symmetric polynomials $h_n(1, q, \dots, q^{k - 1})$ and their evaluation at
primitive roots of unity ($q$-Lucas specializations):

1. **Principal complete polynomial and Gaussian $q$-binomial identity**:
   `CyclicSieving.hsymmPrincipalPoly k n : ℕ[X]` realizes
   $h_n(1, q, \dots, q^{k - 1}) \in \mathbb{N}[q]$ via `MvPolynomial.hsymm`. Over any
   commutative semiring `R`, for $1 \le k \lor n = 0$,
   $h_n(1, q, \dots, q^{k - 1}) = \binom{n + k - 1}{n}_q$
   (`CyclicSieving.eval_pow_hsymm_eq_qBinom`).
2. **Root-of-unity evaluation when $r \mid N$**:
   over any field `K`, for $N, r > 0$ with $r \mid N$ and a primitive $r$-th root of unity
   $\zeta \in K$,
   $h_n(1, \zeta, \dots, \zeta^{N - 1}) = \binom{n / r + N / r - 1}{n / r}$ if $r \mid n$ and
   $0$ otherwise (`CyclicSieving.eval_hsymmPrincipalPoly_primitiveRoot`), proved from the
   generating function $(1 - X^r)^t \sum_{n \ge 0} h_n(1, \zeta, \dots, \zeta^{r t - 1}) X^n = 1$
   in `PowerSeries K`.
3. **Root-of-unity evaluation when $r \mid N - 1$**:
   over any field `K`, for $N, r > 0$ with $r \mid N - 1$ and a primitive $r$-th root of unity
   $\zeta \in K$,
   $h_n(1, \zeta, \dots, \zeta^{N - 1}) = \binom{n / r + (N - 1) / r}{n / r}$ unconditionally for
   all $n \in \mathbb{N}$ (`CyclicSieving.eval_hsymmPrincipalPoly_primitiveRoot_add_one`), proved
   via the extra $(1 - X)^{-1}$ factor and Zhu Shijie's hockey-stick binomial identity.

## Main declarations

* `CyclicSieving.hsymmPrincipalPoly`, `CyclicSieving.hsymmPrincipalPoly_def`,
  `CyclicSieving.hsymmPrincipalPoly_zero`, `CyclicSieving.hsymmPrincipalPoly_zero_left_succ`.
* `CyclicSieving.eval_hsymmPrincipalPoly`, `CyclicSieving.aeval_map_hsymmPrincipalPoly`,
  `CyclicSieving.eval_nat_hsymmPrincipalPoly`, `CyclicSieving.eval_hsymmPrincipalPoly_one`,
  `CyclicSieving.eval_pow_hsymm_eq_qBinom`.
* `CyclicSieving.eval_hsymmPrincipalPoly_primitiveRoot`,
  `CyclicSieving.eval_hsymmPrincipalPoly_primitiveRoot_add_one`.
* `CyclicSieving.principalCompletePoly_witness`.
-/

public section

namespace CyclicSieving

open Polynomial Finset

/-! ### Principal Specialization of Complete Homogeneous Symmetric Polynomials -/

section PrincipalPoly

/-- The polynomial $h_n(1, q, \dots, q^{k - 1}) \in \mathbb{N}[q]$, defined as the evaluation
of `MvPolynomial.hsymm (Fin k) ℕ[X] n` at $x_i = q^i$. -/
noncomputable def hsymmPrincipalPoly (k n : ℕ) : ℕ[X] :=
  MvPolynomial.eval (fun i : Fin k ↦ (Polynomial.X : ℕ[X]) ^ (i : ℕ))
    (MvPolynomial.hsymm (Fin k) ℕ[X] n)

/-- Definitional expansion of `CyclicSieving.hsymmPrincipalPoly`. -/
theorem hsymmPrincipalPoly_def (k n : ℕ) :
    hsymmPrincipalPoly k n =
      MvPolynomial.eval (fun i : Fin k ↦ (Polynomial.X : ℕ[X]) ^ (i : ℕ))
        (MvPolynomial.hsymm (Fin k) ℕ[X] n) := by
  rfl

@[simp, grind =]
theorem hsymmPrincipalPoly_zero (k : ℕ) : hsymmPrincipalPoly k 0 = 1 := by
  simp [hsymmPrincipalPoly_def]

@[simp, grind =]
theorem hsymmPrincipalPoly_zero_left_succ (n : ℕ) : hsymmPrincipalPoly 0 (n + 1) = 0 := by
  rw [hsymmPrincipalPoly_def, TauCeti.eval_hsymm]
  have hcard : Fintype.card (Sym (Fin 0) (n + 1)) = 0 := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
    simp
  rw [Finset.univ_eq_empty_iff.mpr (Fintype.card_eq_zero_iff.mp hcard), Finset.sum_empty]

/-- Evaluating `hsymmPrincipalPoly k n` at $q \in R$ (in any commutative semiring `R`) computes
$h_n(1, q, \dots, q^{k - 1})$. -/
theorem eval_hsymmPrincipalPoly {R : Type*} [CommSemiring R] (k n : ℕ) (q : R) :
    Polynomial.aeval q (hsymmPrincipalPoly k n) =
      MvPolynomial.eval (fun i : Fin k ↦ q ^ (i : ℕ)) (MvPolynomial.hsymm (Fin k) R n) := by
  rw [hsymmPrincipalPoly_def, Polynomial.aeval_def,
    ← MvPolynomial.map_hsymm (Fin k) ℕ n (Polynomial.C : ℕ →+* ℕ[X]), MvPolynomial.eval_map]
  change (Polynomial.eval₂RingHom (algebraMap ℕ R) q)
      (MvPolynomial.eval₂ (Polynomial.C : ℕ →+* ℕ[X])
        (fun i : Fin k ↦ (Polynomial.X : ℕ[X]) ^ (i : ℕ)) (MvPolynomial.hsymm (Fin k) ℕ n)) =
    MvPolynomial.eval (fun i : Fin k ↦ q ^ (i : ℕ)) (MvPolynomial.hsymm (Fin k) R n)
  rw [MvPolynomial.hom_eval₂]
  have hf : (fun i : Fin k ↦ (Polynomial.eval₂RingHom (algebraMap ℕ R) q)
      ((Polynomial.X : ℕ[X]) ^ (i : ℕ))) = fun i : Fin k ↦ q ^ (i : ℕ) := by
    ext i
    simp [Polynomial.coe_eval₂RingHom]
  have hc : (Polynomial.eval₂RingHom (algebraMap ℕ R) q).comp (Polynomial.C : ℕ →+* ℕ[X]) =
      algebraMap ℕ R := by
    ext1
    simp
  rw [hf, hc, ← MvPolynomial.map_hsymm (Fin k) ℕ n (algebraMap ℕ R), MvPolynomial.eval_map]

/-- Integer-polynomial version of `hsymmPrincipalPoly k n` evaluates at $q \in R$ to
`MvPolynomial.eval (fun i ↦ q ^ i) (MvPolynomial.hsymm (Fin k) R n)`. -/
theorem aeval_map_hsymmPrincipalPoly {R : Type*} [CommRing R] (k n : ℕ) (q : R) :
    Polynomial.aeval q ((hsymmPrincipalPoly k n).map (Nat.castRingHom ℤ)) =
      MvPolynomial.eval (fun i : Fin k ↦ q ^ (i : ℕ)) (MvPolynomial.hsymm (Fin k) R n) := by
  have h1 :
      Polynomial.aeval q ((hsymmPrincipalPoly k n).map (Nat.castRingHom ℤ)) =
        Polynomial.aeval q (hsymmPrincipalPoly k n) := by
    simp only [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap ℤ R).comp (Nat.castRingHom ℤ) = algebraMap ℕ R := by
      ext1
      simp
    rw [hc]
  rw [h1, eval_hsymmPrincipalPoly]

/-- `hsymmPrincipalPoly k n` evaluated at $q \in \mathbb{N}$ agrees with `Polynomial.eval`. -/
theorem eval_nat_hsymmPrincipalPoly (k n : ℕ) (q : ℕ) :
    (hsymmPrincipalPoly k n).eval q =
      MvPolynomial.eval (fun i : Fin k ↦ q ^ (i : ℕ)) (MvPolynomial.hsymm (Fin k) ℕ n) := by
  have h := eval_hsymmPrincipalPoly (R := ℕ) k n q
  simpa [Polynomial.aeval_def] using h

/-- At $q = 1$, `hsymmPrincipalPoly k n` equals `Nat.choose (n + k - 1) n` whenever
$1 \le k \lor n = 0$. -/
@[simp]
theorem eval_hsymmPrincipalPoly_one {k n : ℕ} (hkn : 1 ≤ k ∨ n = 0) :
    (hsymmPrincipalPoly k n).eval 1 = Nat.choose (n + k - 1) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hk : 1 ≤ k := hkn.resolve_right hn.ne'
    rw [eval_nat_hsymmPrincipalPoly]
    simp only [one_pow]
    rw [TauCeti.eval_hsymm]
    have hcard : Fintype.card (Sym (Fin k) n) = Nat.choose (n + k - 1) n := by
      rw [Sym.card_sym_eq_choose, Fintype.card_fin]
      congr 1
      omega
    simp [hcard]

/-- **Principal specialization as Gaussian $q$-binomial coefficient**:
over any commutative semiring `R`, for $1 \le k \lor n = 0$,
$h_n(1, q, \dots, q^{k - 1}) = \binom{n + k - 1}{n}_q$. -/
theorem eval_pow_hsymm_eq_qBinom {R : Type*} [CommSemiring R] {k n : ℕ} (hkn : 1 ≤ k ∨ n = 0)
    (q : R) :
    MvPolynomial.eval (fun i : Fin k ↦ q ^ (i : ℕ)) (MvPolynomial.hsymm (Fin k) R n) =
      QAnalogue.qBinom q (n + k - 1) n := by
  have hpoly :
      hsymmPrincipalPoly k n = QAnalogue.qBinom (Polynomial.X : ℕ[X]) (n + k - 1) n := by
    apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    have hZ :
        MvPolynomial.eval (fun i : Fin k ↦ (Polynomial.X : ℤ[X]) ^ (i : ℕ))
            (MvPolynomial.hsymm (Fin k) ℤ[X] n) *
          QAnalogue.qFactorial (Polynomial.X : ℤ[X]) n =
        QAnalogue.qBinom (Polynomial.X : ℤ[X]) (n + k - 1) n *
          QAnalogue.qFactorial (Polynomial.X : ℤ[X]) n := by
      have hhc := TauCeti.eval_pow_hsymm_mul_prod_qInt (R := ℤ[X]) hkn (Polynomial.X : ℤ[X])
      have hfac :
          ∏ m ∈ Finset.range n, QAnalogue.qInt (Polynomial.X : ℤ[X]) (m + 1) =
            QAnalogue.qFactorial (Polynomial.X : ℤ[X]) n :=
        (QAnalogue.qFactorial_def (Polynomial.X : ℤ[X]) n).symm
      rw [hfac] at hhc
      rw [hhc]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hk : 1 ≤ k := hkn.resolve_right hn.ne'
        have hle : n ≤ n + k - 1 := by omega
        have hqb := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial (Polynomial.X : ℤ[X]) hle
        have hsub : n + k - 1 - n = k - 1 := by omega
        rw [hsub] at hqb
        have hprod_eq :
            ∀ n' : ℕ,
              QAnalogue.qFactorial (Polynomial.X : ℤ[X]) (k - 1) *
                (∏ m ∈ Finset.range n', QAnalogue.qInt (Polynomial.X : ℤ[X]) (k + m)) =
              QAnalogue.qFactorial (Polynomial.X : ℤ[X]) (n' + k - 1) := by
          intro n'
          induction n' with
          | zero => simp
          | succ m ih =>
            rw [Finset.prod_range_succ, ← mul_assoc, ih]
            have hadd : m + k - 1 + 1 = m + 1 + k - 1 := by omega
            have hkm : k + m = m + 1 + k - 1 := by omega
            have hsucc : QAnalogue.qFactorial (Polynomial.X : ℤ[X]) (m + k - 1 + 1) =
                QAnalogue.qFactorial (Polynomial.X : ℤ[X]) (m + k - 1) *
                  QAnalogue.qInt (Polynomial.X : ℤ[X]) (m + k - 1 + 1) :=
              QAnalogue.qFactorial_succ (Polynomial.X : ℤ[X]) (m + k - 1)
            rw [hadd] at hsucc
            rw [hkm]
            exact hsucc.symm
        have hnz_k : QAnalogue.qFactorial (Polynomial.X : ℤ[X]) (k - 1) ≠ 0 := by
          have hmon : (QAnalogue.polyQFactorial ℤ (k - 1)).Monic :=
            QAnalogue.monic_polyQFactorial ℤ (k - 1)
          rw [QAnalogue.polyQFactorial_def] at hmon
          exact hmon.ne_zero
        have hprod_mul :
            QAnalogue.qFactorial (Polynomial.X : ℤ[X]) (k - 1) *
                (∏ m ∈ Finset.range n, QAnalogue.qInt (Polynomial.X : ℤ[X]) (k + m)) =
              QAnalogue.qFactorial (Polynomial.X : ℤ[X]) (k - 1) *
                (QAnalogue.qBinom (Polynomial.X : ℤ[X]) (n + k - 1) n *
                  QAnalogue.qFactorial (Polynomial.X : ℤ[X]) n) := by
          rw [hprod_eq n, ← hqb]
          ring
        exact mul_left_cancel₀ hnz_k hprod_mul
    have hnz_n : QAnalogue.qFactorial (Polynomial.X : ℤ[X]) n ≠ 0 := by
      have hmon : (QAnalogue.polyQFactorial ℤ n).Monic := QAnalogue.monic_polyQFactorial ℤ n
      rw [QAnalogue.polyQFactorial_def] at hmon
      exact hmon.ne_zero
    have hpolyZ := mul_right_cancel₀ hnz_n hZ
    have hlhs :
        (hsymmPrincipalPoly k n).map (Nat.castRingHom ℤ) =
          MvPolynomial.eval (fun i : Fin k ↦ (Polynomial.X : ℤ[X]) ^ (i : ℕ))
            (MvPolynomial.hsymm (Fin k) ℤ[X] n) := by
      have h1 := eval_hsymmPrincipalPoly (R := ℤ[X]) k n Polynomial.X
      have h2 :
          Polynomial.aeval (Polynomial.X : ℤ[X]) (hsymmPrincipalPoly k n) =
            (hsymmPrincipalPoly k n).map (Nat.castRingHom ℤ) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        have hmap_eq : (hsymmPrincipalPoly k n).map (algebraMap ℕ ℤ[X]) =
            ((hsymmPrincipalPoly k n).map (Nat.castRingHom ℤ)).map Polynomial.C := by
          rw [Polynomial.map_map]
          rfl
        rw [hmap_eq, ← Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_C_X]
      exact h2.symm.trans h1
    have hrhs :
        (QAnalogue.qBinom (Polynomial.X : ℕ[X]) (n + k - 1) n).map (Nat.castRingHom ℤ) =
          QAnalogue.qBinom (Polynomial.X : ℤ[X]) (n + k - 1) n := by
      rw [← Polynomial.coe_mapRingHom, QAnalogue.map_qBinom]
      simp
    rw [hlhs, hrhs, hpolyZ]
  have hev := eval_hsymmPrincipalPoly (R := R) k n q
  rw [← hev, hpoly, Polynomial.aeval_def, ← Polynomial.coe_eval₂RingHom, QAnalogue.map_qBinom]
  simp

end PrincipalPoly

/-! ### Root-of-Unity Evaluations ($q$-Lucas Specializations) -/

section RootOfUnity

private lemma prod_one_sub_C_mul_X_of_isPrimitiveRoot {K : Type*} [Field K] {ζ : K} {r : ℕ}
    (hr : 0 < r) (hζ : IsPrimitiveRoot ζ r) :
    ∏ i : Fin r, (1 - Polynomial.C (ζ ^ (i : ℕ)) * Polynomial.X : K[X]) =
      1 - Polynomial.X ^ r := by
  classical
  have _ : NeZero r := ⟨hr.ne'⟩
  have himg : Polynomial.nthRootsFinset r (1 : K) =
      Finset.univ.image (fun i : Fin r ↦ ζ ^ (i : ℕ)) := by
    ext x
    rw [Polynomial.mem_nthRootsFinset hr]
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
      exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
    · intro hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hprod : ∏ i : Fin r, (Polynomial.X - Polynomial.C (ζ ^ (i : ℕ)) : K[X]) =
      Polynomial.X ^ r - 1 := by
    rw [Polynomial.X_pow_sub_one_eq_prod hr hζ, himg, Finset.prod_image]
    intro i _ j _ hij
    exact Fin.ext (hζ.pow_inj i.isLt j.isLt hij)
  have hrev := congrArg Polynomial.reverse hprod
  rw [← Polynomial.C_1, Polynomial.reverse_X_pow_sub_C, map_one, one_mul] at hrev
  rw [Finset.prod_eq_multiset_prod, Polynomial.reverse_multiset_prod_of_monic] at hrev
  · rw [Multiset.map_map] at hrev
    have hmap :
        Multiset.map (Polynomial.reverse ∘ fun i : Fin r ↦
            (Polynomial.X - Polynomial.C (ζ ^ (i : ℕ)) : K[X])) (Finset.univ : Finset (Fin r)).1 =
          Multiset.map (fun i : Fin r ↦
            (1 - Polynomial.C (ζ ^ (i : ℕ)) * Polynomial.X : K[X]))
            (Finset.univ : Finset (Fin r)).1 := by
      refine Multiset.map_congr rfl fun i _ ↦ ?_
      simpa [Function.comp_apply, pow_one] using
        Polynomial.reverse_X_sub_C_pow (ζ ^ (i : ℕ)) 1
    rw [hmap, ← Finset.prod_eq_multiset_prod] at hrev
    exact hrev
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hp
    exact Polynomial.monic_X_sub_C _

private lemma prod_one_sub_C_mul_X_mul_eq {K : Type*} [Field K] {ζ : K} {r : ℕ}
    (hr : 0 < r) (hζ : IsPrimitiveRoot ζ r) (t : ℕ) :
    (∏ i : Fin (r * t), (1 - PowerSeries.C (ζ ^ (i : ℕ)) * PowerSeries.X : PowerSeries K)) =
      (1 - PowerSeries.X ^ r) ^ t := by
  let e : Fin t × Fin r ≃ Fin (r * t) := finProdFinEquiv.trans (finCongr (mul_comm t r))
  have h1 :
      (∏ i : Fin (r * t), (1 - PowerSeries.C (ζ ^ (i : ℕ)) * PowerSeries.X : PowerSeries K)) =
        ∏ p : Fin t × Fin r,
          (1 - PowerSeries.C (ζ ^ (e p : ℕ)) * PowerSeries.X : PowerSeries K) :=
    (Fintype.prod_equiv e
      (fun p ↦ (1 - PowerSeries.C (ζ ^ (e p : ℕ)) * PowerSeries.X : PowerSeries K))
      (fun i ↦ (1 - PowerSeries.C (ζ ^ (i : ℕ)) * PowerSeries.X : PowerSeries K))
      fun _ ↦ rfl).symm
  rw [h1, Fintype.prod_prod_type]
  have hrow : ∀ j : Fin t,
      (∏ i : Fin r,
          (1 - PowerSeries.C (ζ ^ (e (j, i) : ℕ)) * PowerSeries.X : PowerSeries K)) =
        1 - PowerSeries.X ^ r := by
    intro j
    have hcongr :
        (∏ i : Fin r,
            (1 - PowerSeries.C (ζ ^ (e (j, i) : ℕ)) * PowerSeries.X : PowerSeries K)) =
          ∏ i : Fin r, (1 - PowerSeries.C (ζ ^ (i : ℕ)) * PowerSeries.X : PowerSeries K) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have heval : (e (j, i) : ℕ) = (i : ℕ) + r * (j : ℕ) := by
        change (finProdFinEquiv (j, i) : ℕ) = (i : ℕ) + r * (j : ℕ)
        simp [finProdFinEquiv]
      rw [heval, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
    rw [hcongr]
    have hpoly := prod_one_sub_C_mul_X_of_isPrimitiveRoot hr hζ
    have hcoe_map := congrArg (Polynomial.coeToPowerSeries.ringHom (R := K)) hpoly
    simpa only [map_prod, map_sub, map_one, map_mul, map_pow,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] using
      hcoe_map
  simp_rw [hrow]
  simp

private lemma powerSeries_mk_eval_hsymm_mul_prod_eq_one {K : Type*} [Field K] (N : ℕ) (ζ : K) :
    PowerSeries.mk (fun m ↦ MvPolynomial.eval (fun i : Fin N ↦ ζ ^ (i : ℕ))
        (MvPolynomial.hsymm (Fin N) K m)) *
      (∏ i : Fin N, (1 - PowerSeries.C (ζ ^ (i : ℕ)) * PowerSeries.X : PowerSeries K)) = 1 := by
  have hF_prod :
      (PowerSeries.mk (fun m ↦ MvPolynomial.eval (fun i : Fin N ↦ ζ ^ (i : ℕ))
          (MvPolynomial.hsymm (Fin N) K m)) : PowerSeries K) =
        ∏ i : Fin N, PowerSeries.mk fun m ↦ (ζ ^ (i : ℕ)) ^ m := by
    simpa using TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (σ := Fin N) (R := K) (S := K)
      (fun i : Fin N ↦ ζ ^ (i : ℕ))
  rw [hF_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one _

private lemma powerSeries_eq_of_mul_eq_one {R : Type*} [CommRing R] {F G U : R}
    (hF : F * U = 1) (hG : G * U = 1) : F = G := by
  calc
    F = F * 1 := (mul_one F).symm
    _ = F * (G * U) := by rw [hG]
    _ = (F * U) * G := by ring
    _ = 1 * G := by rw [hF]
    _ = G := one_mul G

/-- **$q$-Lucas specialization of `hsymmPrincipalPoly` at a primitive $r$-th root of unity**:
over any field `K`, for $N, r > 0$ with $r \mid N$ and a primitive $r$-th root of unity
$\zeta \in K$, $h_n(1, \zeta, \dots, \zeta^{N - 1}) = \binom{n / r + N / r - 1}{n / r}$ when
$r \mid n$ and $0$ otherwise. -/
theorem eval_hsymmPrincipalPoly_primitiveRoot {K : Type*} [Field K] {N r : ℕ}
    (hN : 0 < N) (hr : 0 < r) (hrN : r ∣ N) {ζ : K} (hζ : IsPrimitiveRoot ζ r) (n : ℕ) :
    Polynomial.aeval ζ (hsymmPrincipalPoly N n) =
      if r ∣ n then (Nat.choose (n / r + N / r - 1) (n / r) : K) else 0 := by
  rw [eval_hsymmPrincipalPoly]
  obtain ⟨t, rfl⟩ := hrN
  have ht : 0 < t := Nat.pos_of_mul_pos_left hN
  have hdiv_eq : r * t / r = t := Nat.mul_div_cancel_left t hr
  let F : PowerSeries K :=
    PowerSeries.mk fun m ↦ MvPolynomial.eval (fun i : Fin (r * t) ↦ ζ ^ (i : ℕ))
      (MvPolynomial.hsymm (Fin (r * t)) K m)
  have hFinv : F * (1 - PowerSeries.X ^ r) ^ t = 1 := by
    rw [← prod_one_sub_C_mul_X_mul_eq hr hζ t]
    exact powerSeries_mk_eval_hsymm_mul_prod_eq_one (r * t) ζ
  let G : PowerSeries K := PowerSeries.expand r hr.ne' ((PowerSeries.mk 1 : PowerSeries K) ^ t)
  have hGinv : G * (1 - PowerSeries.X ^ r) ^ t = 1 := by
    dsimp [G]
    rw [map_pow, ← mul_pow, PowerSeries.expand_mk_one_mul_one_sub_X_pow r hr.ne', one_pow]
  have hFG : F = G := powerSeries_eq_of_mul_eq_one hFinv hGinv
  have hcoeff := congrArg (PowerSeries.coeff n) hFG
  rw [PowerSeries.coeff_mk] at hcoeff
  rw [hcoeff]
  simp only [G, PowerSeries.coeff_expand, hdiv_eq]
  split_ifs with hrm
  · have ht1 : t = (t - 1) + 1 := (Nat.sub_add_cancel ht).symm
    have hpow : (PowerSeries.mk 1 : PowerSeries K) ^ t =
        (PowerSeries.mk 1 : PowerSeries K) ^ ((t - 1) + 1) := by rw [← ht1]
    rw [hpow, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk]
    congr 1
    rw [add_comm (t - 1) (n / r), Nat.add_sub_assoc ht (n / r), Nat.choose_symm_add]
  · rfl

/-- **Shifted $q$-Lucas specialization of `hsymmPrincipalPoly` at a primitive $r$-th root of
unity**: over any field `K`, for $N, r > 0$ with $r \mid N - 1$ and a primitive $r$-th root of
unity $\zeta \in K$,
$h_n(1, \zeta, \dots, \zeta^{N - 1}) = \binom{n / r + (N - 1) / r}{n / r}$ for all
$n \in \mathbb{N}$. -/
theorem eval_hsymmPrincipalPoly_primitiveRoot_add_one {K : Type*} [Field K] {N r : ℕ}
    (hN : 0 < N) (hr : 0 < r) (hrN : r ∣ N - 1) {ζ : K} (hζ : IsPrimitiveRoot ζ r) (n : ℕ) :
    Polynomial.aeval ζ (hsymmPrincipalPoly N n) =
      (Nat.choose (n / r + (N - 1) / r) (n / r) : K) := by
  rw [eval_hsymmPrincipalPoly]
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [Nat.succ_sub_one] at hrN ⊢
  obtain ⟨t, rfl⟩ := hrN
  rw [Nat.mul_div_cancel_left t hr]
  let F : PowerSeries K :=
    PowerSeries.mk fun m ↦ MvPolynomial.eval (fun i : Fin (r * t + 1) ↦ ζ ^ (i : ℕ))
      (MvPolynomial.hsymm (Fin (r * t + 1)) K m)
  have hprod_split :
      (∏ i : Fin (r * t + 1),
          (1 - PowerSeries.C (ζ ^ (i : ℕ)) * PowerSeries.X : PowerSeries K)) =
        (1 - PowerSeries.X ^ r) ^ t * (1 - PowerSeries.X) := by
    rw [Fin.prod_univ_castSucc]
    have hlast : ζ ^ ((Fin.last (r * t) : Fin (r * t + 1)) : ℕ) = 1 := by
      simp [pow_mul, hζ.pow_eq_one]
    have hcast :
        (∏ i : Fin (r * t),
            (1 - PowerSeries.C (ζ ^ ((i.castSucc : Fin (r * t + 1)) : ℕ)) * PowerSeries.X :
              PowerSeries K)) =
          ∏ i : Fin (r * t),
            (1 - PowerSeries.C (ζ ^ (i : ℕ)) * PowerSeries.X : PowerSeries K) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp
    rw [hcast, prod_one_sub_C_mul_X_mul_eq hr hζ t, hlast, map_one, one_mul]
  have hFinv : F * ((1 - PowerSeries.X ^ r) ^ t * (1 - PowerSeries.X)) = 1 := by
    rw [← hprod_split]
    exact powerSeries_mk_eval_hsymm_mul_prod_eq_one (r * t + 1) ζ
  let G : PowerSeries K :=
    (PowerSeries.mk 1 : PowerSeries K) *
      PowerSeries.expand r hr.ne' ((PowerSeries.mk 1 : PowerSeries K) ^ t)
  have hGinv : G * ((1 - PowerSeries.X ^ r) ^ t * (1 - PowerSeries.X)) = 1 := by
    calc
      G * ((1 - PowerSeries.X ^ r) ^ t * (1 - PowerSeries.X)) =
          ((PowerSeries.mk 1 : PowerSeries K) * (1 - PowerSeries.X)) *
            (PowerSeries.expand r hr.ne' (PowerSeries.mk 1 : PowerSeries K) *
              (1 - PowerSeries.X ^ r)) ^ t := by
        dsimp [G]
        rw [map_pow, mul_pow]
        ring
      _ = 1 * 1 ^ t := by
        rw [PowerSeries.mk_one_mul_one_sub_eq_one,
          PowerSeries.expand_mk_one_mul_one_sub_X_pow r hr.ne']
      _ = 1 := by simp
  have hFG : F = G := powerSeries_eq_of_mul_eq_one hFinv hGinv
  have hcoeff := congrArg (PowerSeries.coeff n) hFG
  rw [PowerSeries.coeff_mk] at hcoeff
  rw [hcoeff]
  cases t with
  | zero =>
    simp [G]
  | succ t' =>
    dsimp [G]
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_eq_image', Finset.sum_image]
    · have hterm :
          ∑ i ∈ Finset.range (n + 1),
              (PowerSeries.mk 1 : PowerSeries K).coeff (n - i) *
                (PowerSeries.expand r hr.ne'
                  ((PowerSeries.mk 1 : PowerSeries K) ^ (t' + 1))).coeff i =
            ∑ i ∈ (Finset.range (n + 1)).filter (fun i ↦ r ∣ i),
              (Nat.choose (t' + i / r) t' : K) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PowerSeries.coeff_mk, Pi.one_apply, one_mul, PowerSeries.coeff_expand,
          PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk]
      rw [hterm]
      have himg :
          (Finset.range (n / r + 1)).image (fun j ↦ r * j) =
            (Finset.range (n + 1)).filter (fun i ↦ r ∣ i) := by
        ext i
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hjle : j ≤ n / r := Nat.lt_succ_iff.mp hj
          have hmul_le : r * j ≤ n := by
            calc
              r * j ≤ r * (n / r) := Nat.mul_le_mul_left r hjle
              _ ≤ n := Nat.mul_div_le n r
          exact ⟨Nat.lt_succ_of_le hmul_le, dvd_mul_right r j⟩
        · rintro ⟨hi, ⟨j, rfl⟩⟩
          have hle : j * r ≤ n := by
            rw [mul_comm]
            exact Nat.lt_succ_iff.mp hi
          exact ⟨j, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hr).mpr hle), rfl⟩
      rw [← himg, Finset.sum_image]
      · have hsum_eq :
            ∑ j ∈ Finset.range (n / r + 1), (Nat.choose (t' + r * j / r) t' : K) =
              ((∑ j ∈ Finset.range (n / r + 1), Nat.choose (j + t') t' : ℕ) : K) := by
          push_cast
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Nat.mul_div_cancel_left j hr, add_comm t' j]
        rw [hsum_eq, Nat.sum_range_add_choose]
        congr 1
        rw [add_assoc, Nat.choose_symm_add]
      · intro j₁ _ j₂ _ hj
        exact Nat.eq_of_mul_eq_mul_left hr hj
    · intro i₁ _ i₂ _ hi
      simp only [Prod.mk.injEq] at hi
      exact hi.2

end RootOfUnity

/-! ### Non-Vacuity and Sharpness Witness -/

section Witness

/-- Concrete non-vacuity and sharpness witness for `hsymmPrincipalPoly`,
`eval_pow_hsymm_eq_qBinom`, `eval_hsymmPrincipalPoly_primitiveRoot`, and
`eval_hsymmPrincipalPoly_primitiveRoot_add_one`:
1. $h_2(1, 2, 4) = \binom{4}{2}_2 = 35$ over $\mathbb{Z}$.
2. At the primitive $4$-th root of unity $i \in \mathbb{C}$, $h_8(1, i, \dots, i^7) = 3$ and
   $h_5(1, i, \dots, i^7) = 0$.
3. At $N = 9$ (so $4 \mid 9 - 1$), $h_5(1, i, \dots, i^8) = \binom{3}{1} = 3 \neq 0$ even though
   $4 \nmid 5$.
4. At $N = 6$ (where $4 \nmid 6$ and $4 \nmid 5$),
   $h_1(1, i, \dots, i^5) = 1 + i \notin \mathbb{Z}$, showing that both divisibility hypotheses
   are sharp. -/
theorem principalCompletePoly_witness :
    (MvPolynomial.eval (fun i : Fin 3 ↦ (2 : ℤ) ^ (i : ℕ)) (MvPolynomial.hsymm (Fin 3) ℤ 2) =
        QAnalogue.qBinom (2 : ℤ) 4 2 ∧
      QAnalogue.qBinom (2 : ℤ) 4 2 = 35) ∧
    Polynomial.aeval Complex.I (hsymmPrincipalPoly 8 8) = (3 : ℂ) ∧
    Polynomial.aeval Complex.I (hsymmPrincipalPoly 8 5) = 0 ∧
    Polynomial.aeval Complex.I (hsymmPrincipalPoly 9 5) = (3 : ℂ) ∧
    (Polynomial.aeval Complex.I (hsymmPrincipalPoly 6 1) = 1 + Complex.I ∧
      ∀ m : ℤ, Polynomial.aeval Complex.I (hsymmPrincipalPoly 6 1) ≠ (m : ℂ)) := by
  have hqb :
      MvPolynomial.eval (fun i : Fin 3 ↦ (2 : ℤ) ^ (i : ℕ)) (MvPolynomial.hsymm (Fin 3) ℤ 2) =
        QAnalogue.qBinom (2 : ℤ) 4 2 :=
    eval_pow_hsymm_eq_qBinom (Or.inl (by norm_num)) (2 : ℤ)
  have h35 : QAnalogue.qBinom (2 : ℤ) 4 2 = 35 := by
    norm_num [QAnalogue.qBinom_def, QAnalogue.qInt_def, Finset.sum_range_succ]
  have hI : IsPrimitiveRoot Complex.I 4 := Complex.isPrimitiveRoot_I
  have h88 : Polynomial.aeval Complex.I (hsymmPrincipalPoly 8 8) = (3 : ℂ) := by
    rw [eval_hsymmPrincipalPoly_primitiveRoot (by norm_num) (by norm_num) (by norm_num) hI 8]
    have h48 : (4 : ℕ) ∣ 8 := by decide
    simp [h48]
  have h85 : Polynomial.aeval Complex.I (hsymmPrincipalPoly 8 5) = 0 := by
    rw [eval_hsymmPrincipalPoly_primitiveRoot (by norm_num) (by norm_num) (by norm_num) hI 5]
    have h45 : ¬ (4 : ℕ) ∣ 5 := by decide
    simp [h45]
  have h95 : Polynomial.aeval Complex.I (hsymmPrincipalPoly 9 5) = (3 : ℂ) := by
    rw [eval_hsymmPrincipalPoly_primitiveRoot_add_one (by norm_num) (by norm_num) (by norm_num)
      hI 5]
    simp
  have h61 : Polynomial.aeval Complex.I (hsymmPrincipalPoly 6 1) = 1 + Complex.I := by
    rw [eval_hsymmPrincipalPoly, MvPolynomial.hsymm_one, map_sum]
    simp only [MvPolynomial.eval_X, Fin.sum_univ_six, Fin.val_zero, Fin.val_one, pow_zero,
      pow_one]
    calc
      1 + Complex.I + Complex.I ^ 2 + Complex.I ^ 3 + Complex.I ^ 4 + Complex.I ^ 5 =
          1 + Complex.I + Complex.I ^ 2 * (1 + Complex.I) +
            (Complex.I ^ 2) ^ 2 * (1 + Complex.I) := by
        ring
      _ = 1 + Complex.I := by rw [Complex.I_sq]; ring
  have h61_ne : ∀ m : ℤ, Polynomial.aeval Complex.I (hsymmPrincipalPoly 6 1) ≠ (m : ℂ) := by
    intro m hm
    rw [h61] at hm
    have him := congrArg Complex.im hm
    simp at him
  exact ⟨⟨hqb, h35⟩, h88, h85, h95, ⟨h61, h61_ne⟩⟩

end Witness

end CyclicSieving
