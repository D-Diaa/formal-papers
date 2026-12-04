module

public import PaperLib.NumberTheory.FunctionField.CarlitzModule
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Hayes's Carlitz Cyclotomic Extension Theorem

Over a finite field $F$ ($q = \lvert F \rvert \ge 2$) and $K = F(T)$ ($A = F[T]$), the $N$-th
Carlitz cyclotomic extension $K(C[N])$ is generated over $K$ by the roots of $C_N(X) \in A[X]$ in
`AlgebraicClosure (RatFunc F)`. Following Hayes (1974) and Rosen (2002, Ch. 12), we establish:

1. $C_P(X) \equiv X^{q^{\deg P}} \pmod{P}$, $\Phi_{P^n}(X) = (C_P / X)(C_{P^{n-1}}(X))$, its
   Eisenstein criterion at $(P)$, and its irreducibility over $F[T]$ and $F(T)$.
2. `Carlitz.cyclotomicSubfield F N`, its splitting-field, Galois, and compositum properties, and the
   injective Galois representation `Carlitz.galToUnitsQuot` into $(F[T]/(N))^\times$.
3. Unramifiedness outside $N$, total ramification for $N = P^n$, **Hayes's isomorphism**
   $\mathrm{Gal}(K(C[N])/K) \simeq^* (F[T]/(N))^\times$ for all $N \neq 0$, exactness of $F$ in
   $K(C[N])$, and a concrete $\mathbb{F}_2[T]$ witness.

## References

* D. R. Hayes, *Explicit class field theory for rational function fields*, Trans. Amer. Math. Soc.
  189 (1974), 77--91.
* M. Rosen, *Number Theory in Function Fields*, GTM 210, Springer, 2002, Chapter 12.
-/

public section

open Polynomial

/-! ### 1. Congruence Modulo $P$ and the Carlitz Cyclotomic Polynomial $\Phi_{P^n}$ -/

namespace Polynomial

section CongruenceModP

variable {F : Type*} [Field F] [Finite F]

private theorem add_pow_natCard_pow {A : Type*} [CommRing A] [Algebra F A] (k : ℕ) (x y : A) :
    (x + y) ^ (Nat.card F ^ k) = x ^ (Nat.card F ^ k) + y ^ (Nat.card F ^ k) := by
  let _ := Fintype.ofFinite F
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih]
    have h := map_add (FiniteField.frobeniusAlgHom F A) (x ^ Nat.card F ^ k) (y ^ Nat.card F ^ k)
    simpa only [FiniteField.coe_frobeniusAlgHom, ← Nat.card_eq_fintype_card, ← pow_mul] using h

private theorem pow_natCard_pow_eq_self (k : ℕ) (c : F) : c ^ (Nat.card F ^ k) = c := by
  let _ := Fintype.ofFinite F
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, Nat.card_eq_fintype_card, FiniteField.pow_card]

private theorem sum_range_coeff_pow_shift {R : Type*} [CommRing R] {q : ℕ} (hq : 1 < q)
    (n r k : ℕ) (f : ℕ → R) (hrk : r ≤ k) (hkn : k - r < n) :
    (∑ i ∈ Finset.range n, C (f i) * X ^ (q ^ (i + r))).coeff (q ^ k) = f (k - r) := by
  rw [finsetSum_coeff, Finset.sum_eq_single (k - r)]
  · rw [Nat.sub_add_cancel hrk]; simp
  · intro i _ hi
    rw [coeff_C_mul, coeff_X_pow,
      ite_eq_right (fun h ↦ hi (by have := Nat.pow_right_injective hq h; omega)), mul_zero]
  · intro h; exact False.elim (h (Finset.mem_range.mpr hkn))

/-- **Congruence for the Carlitz polynomial modulo a monic irreducible**:
for monic irreducible $P \in F[T]$, $C_P(X) \equiv X^{q^{\deg P}} \pmod{P}$. -/
theorem carlitzPoly_map_quotient_eq_X_pow {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) :
    (carlitzPoly F P).map (Ideal.Quotient.mk (Ideal.span {P})) =
      X ^ (Nat.card F ^ P.natDegree) := by
  classical
  have hq : 1 < Nat.card F := Finite.one_lt_card
  let I : Ideal F[X] := Ideal.span {P}
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hPi
  let _ : Field (F[X] ⧸ I) := Ideal.Quotient.field I
  let π : F[X] →+* (F[X] ⧸ I) := Ideal.Quotient.mk I
  let g : (F[X] ⧸ I)[X] := (carlitzPoly F P).map π
  let t : F[X] ⧸ I := π X
  set d := P.natDegree; set q := Nat.card F
  have hP0 : P ≠ 0 := hPi.ne_zero
  have hg_monic : g.Monic := (monic_carlitzPoly_iff.mpr hPm).map π
  have hg_deg : g.natDegree = q ^ d := by
    change ((carlitzPoly F P).map π).natDegree = q ^ d
    rw [(monic_carlitzPoly_iff.mpr hPm).natDegree_map π, natDegree_carlitzPoly hP0]
  have hg_c1 : g.coeff 1 = 0 := by
    change ((carlitzPoly F P).map π).coeff 1 = 0
    rw [coeff_map, coeff_carlitzPoly_one, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton P)
  have hg_sum : g = ∑ i ∈ Finset.range (d + 1), C (g.coeff (q ^ i)) * X ^ (q ^ i) := by
    ext m; rw [finsetSum_coeff]
    by_cases hm : g.coeff m = 0
    · rw [hm]; symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [coeff_C_mul, coeff_X_pow]; split_ifs with h
      · rw [← h, hm, mul_one]
      · rw [mul_zero]
    · obtain ⟨j, rfl⟩ := isQLinearized_iff.mp ((isQLinearized_carlitzPoly P).map π) m hm
      have hjd : j ≤ d := (Nat.pow_le_pow_iff_right hq).mp (hg_deg ▸ le_natDegree_of_ne_zero hm)
      rw [Finset.sum_eq_single j]
      · simp [q]
      · intro i _ hij
        rw [coeff_C_mul, coeff_X_pow,
          ite_eq_right (fun h ↦ hij (Nat.pow_right_injective hq h).symm), mul_zero]
      · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
  have hcomm : C t * g + g ^ q = g.comp (C t * X + X ^ q) := by
    have h0 := congrArg (Polynomial.map π) (carlitzPoly_comp_comm (F := F) X P)
    rw [Polynomial.map_comp, Polynomial.map_comp] at h0
    have hX : (carlitzPoly F X).map π = C t * X + X ^ q := by
      rw [carlitzPoly_X, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, Polynomial.map_pow, Polynomial.map_X]
    simpa [hX, add_comp, mul_comp, C_comp, X_comp, pow_comp] using h0
  have hvanish : ∀ i < d, g.coeff (q ^ i) = 0 := by
    by_contra hne; push Not at hne
    let k := Nat.find hne
    have hk_spec : k < d ∧ g.coeff (q ^ k) ≠ 0 := Nat.find_spec hne
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ hk_spec.2 (by rw [hk0, pow_zero, hg_c1])
    have hprev : g.coeff (q ^ (k - 1)) = 0 := by
      by_contra h0; exact Nat.find_min hne (by omega : k - 1 < k) ⟨by omega, h0⟩
    have hgp : g ^ q =
        ∑ i ∈ Finset.range (d + 1), C (g.coeff (q ^ i) ^ q) * X ^ (q ^ (i + 1)) := by
      let _ := Fintype.ofFinite F
      have hfrob : ∀ p : (F[X] ⧸ I)[X],
          p ^ q = FiniteField.frobeniusAlgHom F (F[X] ⧸ I)[X] p := fun p ↦ by
        simp [q, Nat.card_eq_fintype_card]
      conv_lhs => rw [hg_sum, hfrob]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hfrob, mul_pow, ← C_pow, ← pow_mul, ← pow_succ]
    have hcomp_exp : g.comp (C t * X + X ^ q) =
        (∑ i ∈ Finset.range (d + 1), C (g.coeff (q ^ i) * t ^ (q ^ i)) * X ^ (q ^ (i + 0))) +
        (∑ i ∈ Finset.range (d + 1), C (g.coeff (q ^ i)) * X ^ (q ^ (i + 1))) := by
      conv_lhs => rw [hg_sum]
      rw [sum_comp, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comp, C_comp, pow_comp, X_comp, add_pow_natCard_pow (F := F), mul_pow, ← C_pow,
        ← pow_mul, ← pow_succ', add_zero, mul_add, ← mul_assoc, ← C_mul]
    have hcoeff := congrArg (fun p : (F[X] ⧸ I)[X] ↦ p.coeff (q ^ k)) hcomm
    rw [coeff_add, coeff_C_mul, hgp,
      sum_range_coeff_pow_shift hq (d + 1) 1 k _ hk1 (by omega), hprev, zero_pow (by omega),
      add_zero, hcomp_exp, coeff_add,
      sum_range_coeff_pow_shift hq (d + 1) 0 k _ (Nat.zero_le k) (by omega), Nat.sub_zero,
      sum_range_coeff_pow_shift hq (d + 1) 1 k _ hk1 (by omega), hprev, add_zero] at hcoeff
    have ht_fix : t ^ (q ^ k) = t := mul_left_cancel₀ hk_spec.2 (by rw [← hcoeff, mul_comm])
    have hall : ∀ x : F[X] ⧸ I, x ^ (q ^ k) = x := fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add, add_pow_natCard_pow (F := F), h₁, h₂]
      | monomial m c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_pow, ← map_pow, ← C_pow,
          pow_natCard_pow_eq_self k c, pow_right_comm, show π X = t from rfl, ht_fix]
    let Qpoly : (F[X] ⧸ I)[X] := X ^ (q ^ k) - X
    have hqk_gt : 1 < q ^ k :=
      hq.trans_le ((pow_one q).symm.trans_le (Nat.pow_le_pow_right (by omega) hk1))
    have hQne : Qpoly ≠ 0 := fun h0 ↦ one_ne_zero <| by
      have hc := congrArg (fun p : (F[X] ⧸ I)[X] ↦ p.coeff (q ^ k)) h0
      rwa [coeff_sub, coeff_X_pow, ite_eq_left rfl, coeff_X, ite_eq_right (by omega), sub_zero,
        coeff_zero] at hc
    have hQdeg : Qpoly.natDegree ≤ q ^ k := (natDegree_sub_le _ _).trans <| by
      rw [natDegree_X_pow, natDegree_X]; exact max_le le_rfl (by omega)
    have : Finite (F[X] ⧸ I) := Nat.finite_of_card_ne_zero
      (by rw [natCard_quotient_span_eq_polyNorm hP0]; exact (polyNorm_pos_iff.mpr hP0).ne')
    let _ := Fintype.ofFinite (F[X] ⧸ I)
    have hcard_le : Nat.card (F[X] ⧸ I) ≤ q ^ k := by
      rw [Nat.card_eq_fintype_card]
      refine (Finset.card_le_card (t := Qpoly.roots.toFinset) fun x _ ↦ ?_).trans
        ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Qpoly).trans hQdeg))
      rw [Multiset.mem_toFinset, mem_roots hQne, IsRoot.def, eval_sub, eval_pow, eval_X, hall x,
        sub_self]
    rw [natCard_quotient_span_eq_polyNorm hP0, hPm.polyNorm] at hcard_le
    have := (Nat.pow_le_pow_iff_right hq).mp hcard_le; omega
  change g = X ^ (q ^ d)
  rw [hg_sum, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun i hi ↦ by rw [hvanish i (Finset.mem_range.mp hi), map_zero, zero_mul]),
    zero_add, ← hg_deg, ← leadingCoeff, hg_monic.leadingCoeff, map_one, one_mul, hg_deg]

end CongruenceModP

section CarlitzCyclotomicPoly

variable {F : Type*} [Field F] [Finite F]

variable (F) in
/-- The exact quotient $C_a(X) / X \in (F[T])[X]$ of the universal Carlitz polynomial by $X$. -/
noncomputable def carlitzQuotPoly (a : F[X]) : Polynomial F[X] := carlitzPoly F a /ₘ X

variable (F) in
/-- Explicit definitional unfolding of `Polynomial.carlitzQuotPoly`. -/
theorem carlitzQuotPoly_def (a : F[X]) : carlitzQuotPoly F a = carlitzPoly F a /ₘ X := by
  unfold carlitzQuotPoly; rfl

/-- Exact factorization $X \cdot (C_a / X) = C_a$ in $(F[T])[X]$. -/
@[simp] theorem X_mul_carlitzQuotPoly (a : F[X]) : X * carlitzQuotPoly F a = carlitzPoly F a := by
  rw [carlitzQuotPoly_def]
  have hmod : carlitzPoly F a %ₘ X = 0 :=
    (modByMonic_eq_zero_iff_dvd monic_X).mpr (X_dvd_carlitzPoly a)
  have hdiv := modByMonic_add_div (carlitzPoly F a) X; rwa [hmod, zero_add] at hdiv

/-- The constant term of $C_a(X) / X$ equals $a$. -/
@[simp] theorem coeff_zero_carlitzQuotPoly (a : F[X]) : (carlitzQuotPoly F a).coeff 0 = a := by
  have h := congrArg (fun p : Polynomial F[X] ↦ p.coeff 1) (X_mul_carlitzQuotPoly (F := F) a)
  rwa [coeff_X_mul, coeff_carlitzPoly_one] at h

/-- When $a \in F[T]$ is monic, $C_a(X) / X$ is monic in $(F[T])[X]$. -/
theorem monic_carlitzQuotPoly {a : F[X]} (ha : a.Monic) : (carlitzQuotPoly F a).Monic := by
  have hm : (X * carlitzQuotPoly F a).Monic := by
    rw [X_mul_carlitzQuotPoly]; exact monic_carlitzPoly_iff.mpr ha
  rwa [Monic.def, leadingCoeff_mul, leadingCoeff_X, one_mul] at hm

/-- For nonzero $a \in F[T]$, $\deg(C_a / X) = q^{\deg a} - 1$. -/
theorem natDegree_carlitzQuotPoly {a : F[X]} (ha : a ≠ 0) :
    (carlitzQuotPoly F a).natDegree = Nat.card F ^ a.natDegree - 1 := by
  have hne : carlitzQuotPoly F a ≠ 0 := fun h0 ↦
    carlitzPoly_ne_zero ha (by rw [← X_mul_carlitzQuotPoly (F := F) a, h0, mul_zero])
  have hdeg := congrArg natDegree (X_mul_carlitzQuotPoly (F := F) a)
  rw [natDegree_mul X_ne_zero hne, natDegree_X, natDegree_carlitzPoly ha] at hdeg; omega

/-- Modulo a monic irreducible $P$, $(C_P / X)(X) \equiv X^{q^{\deg P} - 1} \pmod{P}$. -/
theorem carlitzQuotPoly_map_quotient_eq_X_pow {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) :
    (carlitzQuotPoly F P).map (Ideal.Quotient.mk (Ideal.span {P})) =
      X ^ (Nat.card F ^ P.natDegree - 1) := by
  let I : Ideal F[X] := Ideal.span {P}
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hPi
  let _ : Field (F[X] ⧸ I) := Ideal.Quotient.field I
  let π := Ideal.Quotient.mk I
  have hpos : 1 ≤ Nat.card F ^ P.natDegree := Nat.one_le_pow _ _ Nat.card_pos
  have hmul : (X : (F[X] ⧸ I)[X]) * (carlitzQuotPoly F P).map π =
      X * X ^ (Nat.card F ^ P.natDegree - 1) := by
    conv_lhs => rw [← Polynomial.map_X (f := π), ← Polynomial.map_mul, X_mul_carlitzQuotPoly]
    rw [carlitzPoly_map_quotient_eq_X_pow hPm hPi, ← pow_succ', Nat.sub_add_cancel hpos]
  exact mul_left_cancel₀ X_ne_zero hmul

variable (F) in
/-- The $P^n$-th Carlitz cyclotomic polynomial $\Phi_{P^n}(X) \in (F[T])[X]$:
$\Phi_{P^0} = 1$ and $\Phi_{P^{n+1}}(X) = (C_P / X)(C_{P^n}(X))$. -/
noncomputable def carlitzPrimePowPoly (P : F[X]) : ℕ → Polynomial F[X]
  | 0 => 1
  | n + 1 => (carlitzQuotPoly F P).comp (carlitzPoly F (P ^ n))

/-- $\Phi_{P^0} = 1$. -/
@[simp] theorem carlitzPrimePowPoly_zero (P : F[X]) : carlitzPrimePowPoly F P 0 = 1 := by
  unfold carlitzPrimePowPoly; rfl

/-- $\Phi_{P^{n+1}}(X) = (C_P / X)(C_{P^n}(X))$. -/
theorem carlitzPrimePowPoly_succ (P : F[X]) (n : ℕ) :
    carlitzPrimePowPoly F P (n + 1) = (carlitzQuotPoly F P).comp (carlitzPoly F (P ^ n)) := by
  unfold carlitzPrimePowPoly; rfl

/-- For $n \ge 1$, $\Phi_{P^n}(X) = (C_P / X)(C_{P^{n-1}}(X))$. -/
theorem carlitzPrimePowPoly_of_pos (P : F[X]) {n : ℕ} (hn : 1 ≤ n) :
    carlitzPrimePowPoly F P n = (carlitzQuotPoly F P).comp (carlitzPoly F (P ^ (n - 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [carlitzPrimePowPoly_succ, Nat.succ_sub_one]

/-- Exact factorization $C_{P^n}(X) = C_{P^{n-1}}(X) \cdot \Phi_{P^n}(X)$ for $n \ge 1$. -/
theorem carlitzPoly_pow_eq_mul_carlitzPrimePowPoly (P : F[X]) {n : ℕ} (hn : 1 ≤ n) :
    carlitzPoly F (P ^ n) = carlitzPoly F (P ^ (n - 1)) * carlitzPrimePowPoly F P n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [carlitzPrimePowPoly_succ, Nat.succ_sub_one, pow_succ', ← carlitzPoly_comp,
    ← X_mul_carlitzQuotPoly P, mul_comp, X_comp]

/-- Divisibility $\Phi_{P^n}(X) \mid C_{P^n}(X)$ in $(F[T])[X]$ for $n \ge 1$. -/
theorem carlitzPrimePowPoly_dvd_carlitzPoly_pow (P : F[X]) {n : ℕ} (hn : 1 ≤ n) :
    carlitzPrimePowPoly F P n ∣ carlitzPoly F (P ^ n) :=
  ⟨carlitzPoly F (P ^ (n - 1)), by rw [carlitzPoly_pow_eq_mul_carlitzPrimePowPoly P hn, mul_comm]⟩

/-- When $P$ is monic and $n \ge 1$, $\Phi_{P^n}(X)$ is monic in $(F[T])[X]$. -/
theorem monic_carlitzPrimePowPoly {P : F[X]} (hPm : P.Monic) {n : ℕ} (hn : 1 ≤ n) :
    (carlitzPrimePowPoly F P n).Monic := by
  rw [carlitzPrimePowPoly_of_pos P hn]
  refine (monic_carlitzQuotPoly hPm).comp (monic_carlitzPoly_iff.mpr (hPm.pow _)) ?_
  rw [natDegree_carlitzPoly (pow_ne_zero _ hPm.ne_zero)]; exact (pow_pos Nat.card_pos _).ne'

/-- For monic $P$ and $n \ge 1$, $\deg(\Phi_{P^n}) = q^{(n-1)\deg P} (q^{\deg P} - 1)$. -/
theorem natDegree_carlitzPrimePowPoly {P : F[X]} (hPm : P.Monic) {n : ℕ} (hn : 1 ≤ n) :
    (carlitzPrimePowPoly F P n).natDegree =
      Nat.card F ^ ((n - 1) * P.natDegree) * (Nat.card F ^ P.natDegree - 1) := by
  rw [carlitzPrimePowPoly_of_pos P hn, natDegree_comp, natDegree_carlitzQuotPoly hPm.ne_zero,
    natDegree_carlitzPoly (pow_ne_zero _ hPm.ne_zero), hPm.natDegree_pow, mul_comm]

/-- For monic irreducible $P$ and $n \ge 1$, $\deg(\Phi_{P^n}) = \varphi(P^n)$. -/
theorem natDegree_carlitzPrimePowPoly_eq_polyTotient {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) {n : ℕ} (hn : 1 ≤ n) :
    (carlitzPrimePowPoly F P n).natDegree = polyTotient (P ^ n) := by
  rw [natDegree_carlitzPrimePowPoly hPm hn, polyTotient_prime_pow hPi hn, hPm.polyNorm,
    ← pow_mul, ← pow_mul, mul_comm P.natDegree n, mul_comm P.natDegree (n - 1), Nat.mul_sub_one,
    ← pow_add, show (n - 1) * P.natDegree + P.natDegree = n * P.natDegree by
      rw [← add_one_mul, Nat.sub_add_cancel hn]]

/-- For $n \ge 1$, the constant term of $\Phi_{P^n}(X)$ is $P$. -/
@[simp] theorem coeff_zero_carlitzPrimePowPoly (P : F[X]) {n : ℕ} (hn : 1 ≤ n) :
    (carlitzPrimePowPoly F P n).coeff 0 = P := by
  rw [carlitzPrimePowPoly_of_pos P hn, coeff_zero_eq_eval_zero, eval_comp, eval_zero_carlitzPoly,
    ← coeff_zero_eq_eval_zero, coeff_zero_carlitzQuotPoly]

private theorem carlitzPoly_pow_map_quotient {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (m : ℕ) :
    (carlitzPoly F (P ^ m)).map (Ideal.Quotient.mk (Ideal.span {P})) =
      X ^ (Nat.card F ^ (m * P.natDegree)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← carlitzPoly_comp, Polynomial.map_comp,
      carlitzPoly_map_quotient_eq_X_pow hPm hPi, ih, pow_comp, X_comp, ← pow_mul, ← pow_add,
      add_mul, one_mul, add_comm]

/-- **Eisenstein criterion for $\Phi_{P^n}$**: for monic irreducible $P \in F[T]$ and $n \ge 1$,
$\Phi_{P^n}(X)$ is Eisenstein at $(P)$ in $F[T]$. -/
theorem isEisensteinAt_carlitzPrimePowPoly {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    {n : ℕ} (hn : 1 ≤ n) :
    (carlitzPrimePowPoly F P n).IsEisensteinAt (Ideal.span {P}) where
  leading := by
    rw [(monic_carlitzPrimePowPoly hPm hn).leadingCoeff, Ideal.mem_span_singleton]
    exact fun h ↦ hPi.not_isUnit (isUnit_of_dvd_one h)
  mem := by
    intro k hk
    have hq_map : (carlitzPrimePowPoly F P n).map (Ideal.Quotient.mk (Ideal.span {P})) =
        X ^ (carlitzPrimePowPoly F P n).natDegree := by
      rw [natDegree_carlitzPrimePowPoly hPm hn, carlitzPrimePowPoly_of_pos P hn,
        Polynomial.map_comp, carlitzQuotPoly_map_quotient_eq_X_pow hPm hPi,
        carlitzPoly_pow_map_quotient hPm hPi, pow_comp, X_comp, ← pow_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mp <| by
      rw [← coeff_map, hq_map, coeff_X_pow, ite_eq_right hk.ne]
  notMem := by
    rw [coeff_zero_carlitzPrimePowPoly P hn, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨r, hr⟩
    have h1 : P * (P * r) = P * 1 := by rw [mul_one, ← mul_assoc, ← sq, ← hr]
    exact hPi.not_isUnit (isUnit_iff_exists_inv.mpr ⟨r, mul_left_cancel₀ hPi.ne_zero h1⟩)

/-- **Irreducibility of $\Phi_{P^n}$ over $F[T]$**: for monic irreducible $P$ and $n \ge 1$,
$\Phi_{P^n}(X)$ is irreducible in $(F[T])[X]$. -/
theorem irreducible_carlitzPrimePowPoly {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    {n : ℕ} (hn : 1 ≤ n) : Irreducible (carlitzPrimePowPoly F P n) := by
  have hPprime : (Ideal.span ({P} : Set F[X])).IsPrime :=
    (PrincipalIdealRing.isMaximal_of_irreducible hPi).isPrime
  have hEis := isEisensteinAt_carlitzPrimePowPoly hPm hPi hn
  have hm := monic_carlitzPrimePowPoly hPm hn
  have hdeg_pos : 0 < (carlitzPrimePowPoly F P n).natDegree := by
    rw [natDegree_carlitzPrimePowPoly hPm hn]
    have h2 : 2 ≤ Nat.card F ^ P.natDegree := (Finite.one_lt_card (α := F)).trans_le <|
      (pow_one _).symm.trans_le (Nat.pow_le_pow_right Nat.card_pos hPi.natDegree_pos)
    exact Nat.mul_pos (pow_pos Nat.card_pos _) (by omega)
  exact Polynomial.irreducible_of_eisenstein_criterion hPprime hEis.leading
    (fun k hk ↦ hEis.mem (by
      rw [degree_eq_natDegree hm.ne_zero] at hk; exact WithBot.coe_lt_coe.mp hk))
    (by rw [degree_eq_natDegree hm.ne_zero]; exact WithBot.coe_pos.mpr hdeg_pos)
    hEis.notMem hm.isPrimitive

/-- **Irreducibility of $\Phi_{P^n}$ over $F(T)$**: for monic irreducible $P$ and $n \ge 1$,
the image of $\Phi_{P^n}(X)$ in $F(T)[X]$ is irreducible. -/
theorem irreducible_carlitzPrimePowPoly_ratFunc {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    {n : ℕ} (hn : 1 ≤ n) :
    Irreducible ((carlitzPrimePowPoly F P n).map (algebraMap F[X] (RatFunc F))) :=
  ((monic_carlitzPrimePowPoly hPm hn).isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp
    (irreducible_carlitzPrimePowPoly hPm hPi hn)

/-- The mapped Carlitz cyclotomic polynomial $\Phi_{P^n} \in F(T)[X]$ is Eisenstein at the
$P$-adic place of $F(T)$. -/
theorem isEisensteinAt_adicOfIrreducible_carlitzPrimePowPoly {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) {n : ℕ} (hn : 1 ≤ n) :
    (TauCeti.Place.adicOfIrreducible hPi).IsEisensteinAt
      ((carlitzPrimePowPoly F P n).map (algebraMap F[X] (RatFunc F))) := by
  have hm := monic_carlitzPrimePowPoly hPm hn
  have hEis := isEisensteinAt_carlitzPrimePowPoly hPm hPi hn
  refine ⟨?_, ?_, ?_⟩
  · rw [(hm.map (algebraMap F[X] (RatFunc F))).leadingCoeff, TauCeti.Place.ord_one]
  · intro i hi
    rw [hm.natDegree_map] at hi
    rw [coeff_map]
    set c := (carlitzPrimePowPoly F P n).coeff i
    by_cases hc : c = 0
    · simp [hc]
    · have hcR : algebraMap F[X] (RatFunc F) c ≠ 0 :=
        fun h0 ↦ hc (IsFractionRing.injective F[X] (RatFunc F) (h0.trans (map_zero _).symm))
      rw [TauCeti.Place.valuation_lt_one_iff_ord_pos _ hcR,
        TauCeti.Place.ord_adicOfIrreducible_algebraMap]
      have hPdvd : P ∣ c := Ideal.mem_span_singleton.mp (hEis.mem hi)
      have hfin : FiniteMultiplicity P c := FiniteMultiplicity.of_not_isUnit hPi.not_isUnit hc
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦
        ((multiplicity_eq_zero hfin).mp h0) hPdvd)
  · rw [coeff_map, coeff_zero_carlitzPrimePowPoly P hn,
      TauCeti.Place.ord_adicOfIrreducible_algebraMap_irreducible hPi hPi]
    simp

end CarlitzCyclotomicPoly

end Polynomial

/-! ### 2. Carlitz Cyclotomic Fields and the Galois Representation -/

namespace Carlitz

section CyclotomicField

variable {F : Type*} [Field F]

private theorem algebraMap_poly_ratFunc_injective :
    Function.Injective (algebraMap F[X] (RatFunc F)) :=
  IsFractionRing.injective F[X] (RatFunc F)

private theorem algebraMap_poly_intermediateField_injective
    (E : IntermediateField (RatFunc F) (AlgebraicClosure (RatFunc F))) :
    Function.Injective (algebraMap F[X] E) := by
  have hcomp : (algebraMap F[X] E : F[X] → E) =
      (algebraMap (RatFunc F) E) ∘ (algebraMap F[X] (RatFunc F)) := by
    funext p; exact IsScalarTower.algebraMap_apply F[X] (RatFunc F) E p
  rw [hcomp]
  exact (RingHom.injective (algebraMap (RatFunc F) E)).comp algebraMap_poly_ratFunc_injective

private theorem isScalarTower_poly_intermediateField
    (E : IntermediateField (RatFunc F) (AlgebraicClosure (RatFunc F))) :
    IsScalarTower F F[X] E :=
  IsScalarTower.of_algebraMap_smul fun c x ↦
    Subtype.ext (IsScalarTower.algebraMap_smul F[X] c x.1)

variable [Finite F]

variable (F) in
/-- The $N$-th **Carlitz cyclotomic extension** $K(C[N])$ inside $\overline{F(T)}$, generated
over $F(T)$ by all roots of $C_N(X)$ in `AlgebraicClosure (RatFunc F)`. -/
noncomputable def cyclotomicSubfield (N : F[X]) :
    IntermediateField (RatFunc F) (AlgebraicClosure (RatFunc F)) :=
  IntermediateField.adjoin (RatFunc F)
    ((carlitzPolyMap F (RatFunc F) N).rootSet (AlgebraicClosure (RatFunc F)))

variable (F) in
/-- Explicit definitional unfolding of `Carlitz.cyclotomicSubfield`. -/
theorem cyclotomicSubfield_def (N : F[X]) :
    cyclotomicSubfield F N =
      IntermediateField.adjoin (RatFunc F)
        ((carlitzPolyMap F (RatFunc F) N).rootSet (AlgebraicClosure (RatFunc F))) := by
  unfold cyclotomicSubfield; rfl

/-- For every $N \in F[T]$, `Carlitz.cyclotomicSubfield F N` is a splitting field of $C_N$
over $F(T)$. -/
theorem cyclotomicSubfield_isSplittingField (N : F[X]) :
    (carlitzPolyMap F (RatFunc F) N).IsSplittingField (RatFunc F) (cyclotomicSubfield F N) := by
  rw [cyclotomicSubfield_def]
  exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

/-- For every $N \in F[T]$, `Carlitz.cyclotomicSubfield F N` is finite-dimensional over $F(T)$. -/
theorem cyclotomicSubfield_finiteDimensional (N : F[X]) :
    FiniteDimensional (RatFunc F) (cyclotomicSubfield F N) := by
  have := cyclotomicSubfield_isSplittingField (F := F) N
  exact Polynomial.IsSplittingField.finiteDimensional (cyclotomicSubfield F N)
    (carlitzPolyMap F (RatFunc F) N)

/-- For nonzero $N \in F[T]$, `Carlitz.cyclotomicSubfield F N` is a Galois extension of $F(T)$. -/
theorem cyclotomicSubfield_isGalois {N : F[X]} (hN : N ≠ 0) :
    IsGalois (RatFunc F) (cyclotomicSubfield F N) := by
  have := cyclotomicSubfield_isSplittingField (F := F) N
  have : Normal (RatFunc F) (cyclotomicSubfield F N) :=
    Normal.of_isSplittingField (carlitzPolyMap F (RatFunc F) N)
  have : Algebra.IsSeparable (RatFunc F) (cyclotomicSubfield F N) := by
    rw [cyclotomicSubfield_def, IntermediateField.isSeparable_adjoin_iff_isSeparable]
    intro x hx
    exact (separable_carlitzPolyMap (F := F) (L := RatFunc F)
      algebraMap_poly_ratFunc_injective hN).of_dvd
      (minpoly.dvd (RatFunc F) x (mem_rootSet.mp hx).2)
  exact ⟨⟩

/-- When $N \in F[T]^\times$ is a unit, $K(C[N]) = K$. -/
theorem cyclotomicSubfield_of_isUnit {N : F[X]} (hN : IsUnit N) : cyclotomicSubfield F N = ⊥ := by
  rw [cyclotomicSubfield_def, eq_bot_iff, IntermediateField.adjoin_le_iff]
  intro x hx
  have hroot : aeval x (carlitzPolyMap F (RatFunc F) N) = 0 := (mem_rootSet.mp hx).2
  obtain ⟨c, rfl⟩ : ∃ c : F, C c = N :=
    ⟨N.coeff 0, (Polynomial.eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hN)).symm⟩
  have hc0 : c ≠ 0 := fun h0 ↦ hN.ne_zero (by rw [h0, map_zero])
  have hzero : x = 0 := by
    rw [carlitzPolyMap_def, carlitzPoly_C, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, map_mul, aeval_C, aeval_X] at hroot
    refine (mul_eq_zero.mp hroot).resolve_left fun h0 ↦ hc0 ?_
    have h1 : algebraMap F[X] (RatFunc F) (C c) = 0 :=
      (RingHom.injective _).eq_iff.mp (h0.trans (map_zero _).symm)
    exact C_eq_zero.mp (algebraMap_poly_ratFunc_injective (h1.trans (map_zero _).symm))
  rw [hzero]; exact zero_mem _

/-- Divisibility monotonicity: if $M \mid N$ and $N \neq 0$, then $K(C[M]) \le K(C[N])$. -/
theorem cyclotomicSubfield_le_of_dvd {M N : F[X]} (hMN : M ∣ N) (hN : N ≠ 0) :
    cyclotomicSubfield F M ≤ cyclotomicSubfield F N := by
  rw [cyclotomicSubfield_def, cyclotomicSubfield_def, IntermediateField.adjoin_le_iff]
  intro x hx; apply IntermediateField.subset_adjoin
  rw [mem_rootSet_of_ne (carlitzPolyMap_ne_zero algebraMap_poly_ratFunc_injective hN)]
  obtain ⟨Q, hQ⟩ := carlitzPolyMap_dvd_of_dvd (F := F) (L := RatFunc F) hMN
  rw [hQ, map_mul, (mem_rootSet.mp hx).2, zero_mul]

/-- Associated moduli define the same Carlitz cyclotomic extension. -/
theorem cyclotomicSubfield_associated {M N : F[X]} (h : Associated M N) :
    cyclotomicSubfield F M = cyclotomicSubfield F N := by
  by_cases hN : N = 0
  · rw [hN, h.eq_zero_iff.mpr hN]
  · exact le_antisymm (cyclotomicSubfield_le_of_dvd h.dvd hN)
      (cyclotomicSubfield_le_of_dvd h.symm.dvd (fun h0 ↦ hN (h.eq_zero_iff.mp h0)))

/-- **Coprime compositum**: for coprime nonzero $M, N \in F[T]$,
$K(C[MN]) = K(C[M]) \sqcup K(C[N])$. -/
theorem cyclotomicSubfield_mul_eq_sup {M N : F[X]} (hM : M ≠ 0) (hN : N ≠ 0)
    (hcop : IsCoprime M N) :
    cyclotomicSubfield F (M * N) = cyclotomicSubfield F M ⊔ cyclotomicSubfield F N := by
  have hMN : M * N ≠ 0 := mul_ne_zero hM hN
  refine le_antisymm ?_ (sup_le (cyclotomicSubfield_le_of_dvd (dvd_mul_right M N) hMN)
    (cyclotomicSubfield_le_of_dvd (dvd_mul_left N M) hMN))
  rw [cyclotomicSubfield_def, IntermediateField.adjoin_le_iff]
  intro x hx
  have hroot : carlitzHom F (AlgebraicClosure (RatFunc F)) (M * N) x = 0 := by
    have h0 := (mem_rootSet.mp hx).2
    rwa [carlitzPolyMap_def, aeval_map_algebraMap, aeval_carlitzPoly] at h0
  obtain ⟨a, b, hab⟩ := hcop
  have hsplit : x = carlitzHom F (AlgebraicClosure (RatFunc F)) (a * M) x +
      carlitzHom F (AlgebraicClosure (RatFunc F)) (b * N) x := by
    rw [← carlitzHom_add_apply, hab, carlitzHom_one_apply]
  have hxN : carlitzHom F (AlgebraicClosure (RatFunc F)) (a * M) x ∈ cyclotomicSubfield F N := by
    apply IntermediateField.subset_adjoin
    rw [mem_rootSet_of_ne (carlitzPolyMap_ne_zero algebraMap_poly_ratFunc_injective hN),
      carlitzPolyMap_def, aeval_map_algebraMap, aeval_carlitzPoly, ← carlitzHom_mul_apply,
      show N * (a * M) = a * (M * N) by ring, carlitzHom_mul_apply, hroot, map_zero]
  have hxM : carlitzHom F (AlgebraicClosure (RatFunc F)) (b * N) x ∈ cyclotomicSubfield F M := by
    apply IntermediateField.subset_adjoin
    rw [mem_rootSet_of_ne (carlitzPolyMap_ne_zero algebraMap_poly_ratFunc_injective hM),
      carlitzPolyMap_def, aeval_map_algebraMap, aeval_carlitzPoly, ← carlitzHom_mul_apply,
      show M * (b * N) = b * (M * N) by ring, carlitzHom_mul_apply, hroot, map_zero]
  rw [hsplit]
  exact add_mem ((le_sup_right : cyclotomicSubfield F N ≤ _) hxN)
    ((le_sup_left : cyclotomicSubfield F M ≤ _) hxM)

private theorem splits_carlitzPolyMap_cyclotomicSubfield (N : F[X]) :
    (carlitzPolyMap F (cyclotomicSubfield F N) N).Splits := by
  have hsf := cyclotomicSubfield_isSplittingField (F := F) N
  have hmap : carlitzPolyMap F (cyclotomicSubfield F N) N =
      (carlitzPolyMap F (RatFunc F) N).map (algebraMap (RatFunc F) (cyclotomicSubfield F N)) := by
    rw [carlitzPolyMap_def, carlitzPolyMap_def, Polynomial.map_map,
      IsScalarTower.algebraMap_eq F[X] (RatFunc F) (cyclotomicSubfield F N)]
  rw [hmap]; exact hsf.splits

private noncomputable def galActionOnTorsion {N : F[X]} :
    (cyclotomicSubfield F N ≃ₐ[RatFunc F] cyclotomicSubfield F N) →*
      (torsion F (cyclotomicSubfield F N) N ≃ₗ[F[X]] torsion F (cyclotomicSubfield F N) N) where
  toFun σ :=
    have := isScalarTower_poly_intermediateField (cyclotomicSubfield F N)
    { toFun := fun x ↦ ⟨toCarlitz (σ x.1.ofCarlitz), by
        rw [mem_torsion_iff, ofCarlitz_toCarlitz]
        have h := algHom_carlitzHom (F := F) (σ.restrictScalars F[X]).toAlgHom N x.1.ofCarlitz
        exact h.symm.trans (by rw [mem_torsion_iff.mp x.2, map_zero])⟩
      invFun := fun x ↦ ⟨toCarlitz (σ.symm x.1.ofCarlitz), by
        rw [mem_torsion_iff, ofCarlitz_toCarlitz]
        have h := algHom_carlitzHom (F := F) (σ.symm.restrictScalars F[X]).toAlgHom N x.1.ofCarlitz
        exact h.symm.trans (by rw [mem_torsion_iff.mp x.2, map_zero])⟩
      left_inv := fun _ ↦ Subtype.ext (Carlitz.ext (by simp))
      right_inv := fun _ ↦ Subtype.ext (Carlitz.ext (by simp))
      map_add' := fun _ _ ↦ Subtype.ext (Carlitz.ext (by simp))
      map_smul' := fun a x ↦ Subtype.ext (Carlitz.ext <|
        algHom_carlitzHom (F := F) (σ.restrictScalars F[X]).toAlgHom a x.1.ofCarlitz) }
  map_one' := LinearEquiv.ext fun _ ↦ Subtype.ext (Carlitz.ext rfl)
  map_mul' := fun _ _ ↦ LinearEquiv.ext fun _ ↦ Subtype.ext (Carlitz.ext rfl)

variable (F) in
/-- **Carlitz cyclotomic Galois representation**: for nonzero $N \in F[T]$, the canonical group
homomorphism $\mathrm{Gal}(K(C[N])/K) \to^* (F[T]/(N))^\times$ recording the action of
$\mathrm{Gal}(K(C[N])/K)$ on $C[N]$. -/
noncomputable def galToUnitsQuot {N : F[X]} (hN : N ≠ 0) :
    (cyclotomicSubfield F N ≃ₐ[RatFunc F] cyclotomicSubfield F N) →* (F[X] ⧸ Ideal.span {N})ˣ :=
  have := isScalarTower_poly_intermediateField (cyclotomicSubfield F N)
  (torsionAutMulEquivUnits (algebraMap_poly_intermediateField_injective (cyclotomicSubfield F N)) hN
    (splits_carlitzPolyMap_cyclotomicSubfield N)).symm.toMonoidHom.comp galActionOnTorsion

/-- Action characterization of `Carlitz.galToUnitsQuot`: $\sigma \in \mathrm{Gal}(K(C[N])/K)$ acts
on $x \in C[N]$ by scalar multiplication with `galToUnitsQuot F hN σ`. -/
theorem galToUnitsQuot_apply_torsion {N : F[X]} (hN : N ≠ 0)
    (σ : cyclotomicSubfield F N ≃ₐ[RatFunc F] cyclotomicSubfield F N)
    (x : torsion F (cyclotomicSubfield F N) N) :
    (toCarlitz (σ x.1.ofCarlitz) : Carlitz F (cyclotomicSubfield F N)) =
      (((galToUnitsQuot F hN σ : F[X] ⧸ Ideal.span {N}) • x :
        torsion F (cyclotomicSubfield F N) N) : Carlitz F (cyclotomicSubfield F N)) := by
  have := isScalarTower_poly_intermediateField (cyclotomicSubfield F N)
  let e := torsionAutMulEquivUnits
    (algebraMap_poly_intermediateField_injective (cyclotomicSubfield F N)) hN
    (splits_carlitzPolyMap_cyclotomicSubfield N)
  have h : e (galToUnitsQuot F hN σ) = galActionOnTorsion σ := e.apply_symm_apply _
  have hx := congrArg (fun (f : torsion F (cyclotomicSubfield F N) N ≃ₗ[F[X]] _) ↦ (f x).1) h
  simpa [e, galActionOnTorsion] using hx.symm

/-- Representative form of `Carlitz.galToUnitsQuot`: if `galToUnitsQuot F hN σ` is the class of
$m \in F[T]$, then $\sigma(x) = \Phi(m)(x)$ for every $x \in C[N]$. -/
theorem galToUnitsQuot_mk_apply {N m : F[X]} (hN : N ≠ 0)
    (σ : cyclotomicSubfield F N ≃ₐ[RatFunc F] cyclotomicSubfield F N)
    (hm : (galToUnitsQuot F hN σ : F[X] ⧸ Ideal.span {N}) = Ideal.Quotient.mk (Ideal.span {N}) m)
    (x : torsion F (cyclotomicSubfield F N) N) :
    σ x.1.ofCarlitz = carlitzHom F (cyclotomicSubfield F N) m x.1.ofCarlitz := by
  have h := congrArg Carlitz.ofCarlitz (galToUnitsQuot_apply_torsion hN σ x)
  rwa [ofCarlitz_toCarlitz, hm, Submodule.torsionBy.mk_ideal_smul, SetLike.val_smul,
    ofCarlitz_smul] at h

private theorem eq_one_of_fixes_torsion {N : F[X]}
    (σ : cyclotomicSubfield F N ≃ₐ[RatFunc F] cyclotomicSubfield F N)
    (hfix : ∀ x : torsion F (cyclotomicSubfield F N) N, σ x.1.ofCarlitz = x.1.ofCarlitz) :
    σ = 1 := by
  have := isScalarTower_poly_intermediateField (cyclotomicSubfield F N)
  ext x
  have hind : ∀ y (hy : y ∈ IntermediateField.adjoin (RatFunc F)
      ((carlitzPolyMap F (RatFunc F) N).rootSet (AlgebraicClosure (RatFunc F)))),
      (σ ⟨y, cyclotomicSubfield_def F N ▸ hy⟩ : AlgebraicClosure (RatFunc F)) = y := by
    intro y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem z hz =>
      have hzL : z ∈ cyclotomicSubfield F N := cyclotomicSubfield_def F N ▸
        IntermediateField.subset_adjoin _ _ hz
      have htor : toCarlitz (⟨z, hzL⟩ : cyclotomicSubfield F N) ∈
          torsion F (cyclotomicSubfield F N) N := by
        rw [mem_torsion_iff, ofCarlitz_toCarlitz]; apply Subtype.ext
        have hroot : aeval z (carlitzPolyMap F (RatFunc F) N) = 0 := (mem_rootSet.mp hz).2
        rw [carlitzPolyMap_def, aeval_map_algebraMap, aeval_carlitzPoly] at hroot
        have hval := algHom_carlitzHom (F := F)
          ((cyclotomicSubfield F N).val.restrictScalars F[X]) N ⟨z, hzL⟩
        simpa using hval.trans hroot
      exact congrArg Subtype.val (hfix ⟨toCarlitz ⟨z, hzL⟩, htor⟩)
    | algebraMap r =>
      have heq : (⟨algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) r,
          cyclotomicSubfield_def F N ▸ IntermediateField.algebraMap_mem _ r⟩ :
          cyclotomicSubfield F N) =
          algebraMap (RatFunc F) (cyclotomicSubfield F N) r := rfl
      rw [heq, AlgEquiv.commutes]; rfl
    | add u v hu hv ihu ihv =>
      have heq : (⟨u + v, cyclotomicSubfield_def F N ▸ add_mem hu hv⟩ : cyclotomicSubfield F N) =
          ⟨u, cyclotomicSubfield_def F N ▸ hu⟩ + ⟨v, cyclotomicSubfield_def F N ▸ hv⟩ := rfl
      rw [heq, map_add]; exact congrArg₂ (· + ·) ihu ihv
    | mul u v hu hv ihu ihv =>
      have heq : (⟨u * v, cyclotomicSubfield_def F N ▸ mul_mem hu hv⟩ : cyclotomicSubfield F N) =
          ⟨u, cyclotomicSubfield_def F N ▸ hu⟩ * ⟨v, cyclotomicSubfield_def F N ▸ hv⟩ := rfl
      rw [heq, map_mul]; exact congrArg₂ (· * ·) ihu ihv
    | inv u hu ihu =>
      have heq : (⟨u⁻¹, cyclotomicSubfield_def F N ▸ inv_mem hu⟩ : cyclotomicSubfield F N) =
          (⟨u, cyclotomicSubfield_def F N ▸ hu⟩)⁻¹ := rfl
      rw [heq, map_inv₀]; exact congrArg Inv.inv ihu
  exact hind x.1 (cyclotomicSubfield_def F N ▸ x.2)

/-- **Injectivity of the Carlitz Galois representation**:
$\mathrm{Gal}(K(C[N])/K) \hookrightarrow (F[T]/(N))^\times$ is injective for every $N \neq 0$. -/
theorem galToUnitsQuot_injective {N : F[X]} (hN : N ≠ 0) :
    Function.Injective (galToUnitsQuot F hN) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  refine eq_one_of_fixes_torsion σ fun x ↦ ?_
  have h := congrArg Carlitz.ofCarlitz (galToUnitsQuot_apply_torsion hN σ x)
  rwa [hσ, Units.val_one, one_smul, ofCarlitz_toCarlitz] at h

variable (F) in
/-- Restriction of Galois automorphisms $\mathrm{Gal}(K(C[N])/K) \to^* \mathrm{Gal}(K(C[M])/K)$
for $M \mid N$ ($N \neq 0$). -/
noncomputable def restrictGalOfDvd {M N : F[X]} (hMN : M ∣ N) (hN : N ≠ 0) :
    (cyclotomicSubfield F N ≃ₐ[RatFunc F] cyclotomicSubfield F N) →*
      (cyclotomicSubfield F M ≃ₐ[RatFunc F] cyclotomicSubfield F M) := by
  have hM : M ≠ 0 := ne_zero_of_dvd_ne_zero hN hMN
  have := cyclotomicSubfield_isGalois (F := F) hM
  let _ : Algebra (cyclotomicSubfield F M) (cyclotomicSubfield F N) :=
    (IntermediateField.inclusion (cyclotomicSubfield_le_of_dvd hMN hN)).toRingHom.toAlgebra
  have : IsScalarTower (RatFunc F) (cyclotomicSubfield F M) (cyclotomicSubfield F N) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact AlgEquiv.restrictNormalHom (cyclotomicSubfield F M)

/-- Compatibility of `Carlitz.restrictGalOfDvd` with $K(C[M]) \hookrightarrow K(C[N])$. -/
theorem restrictGalOfDvd_apply {M N : F[X]} (hMN : M ∣ N) (hN : N ≠ 0)
    (σ : cyclotomicSubfield F N ≃ₐ[RatFunc F] cyclotomicSubfield F N) (x : cyclotomicSubfield F M) :
    IntermediateField.inclusion (cyclotomicSubfield_le_of_dvd hMN hN)
      (restrictGalOfDvd F hMN hN σ x) =
      σ (IntermediateField.inclusion (cyclotomicSubfield_le_of_dvd hMN hN) x) := by
  unfold restrictGalOfDvd
  have := cyclotomicSubfield_isGalois (F := F) (ne_zero_of_dvd_ne_zero hN hMN)
  let _ : Algebra (cyclotomicSubfield F M) (cyclotomicSubfield F N) :=
    (IntermediateField.inclusion (cyclotomicSubfield_le_of_dvd hMN hN)).toRingHom.toAlgebra
  have : IsScalarTower (RatFunc F) (cyclotomicSubfield F M) (cyclotomicSubfield F N) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact AlgEquiv.restrictNormal_commutes σ (cyclotomicSubfield F M) x

/-- **Compatibility of `Carlitz.galToUnitsQuot` under divisibility**: for $M \mid N$ ($N \neq 0$),
restricting $\sigma \in \mathrm{Gal}(K(C[N])/K)$ to $K(C[M])$ corresponds to reducing
`galToUnitsQuot F hN σ` modulo $(M)$. -/
theorem galToUnitsQuot_compat_dvd {M N : F[X]} (hMN : M ∣ N) (hN : N ≠ 0)
    (σ : cyclotomicSubfield F N ≃ₐ[RatFunc F] cyclotomicSubfield F N) :
    galToUnitsQuot F (ne_zero_of_dvd_ne_zero hN hMN) (restrictGalOfDvd F hMN hN σ) =
      Units.map (Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.mpr hMN)).toMonoidHom
        (galToUnitsQuot F hN σ) := by
  have hM : M ≠ 0 := ne_zero_of_dvd_ne_zero hN hMN
  have := isScalarTower_poly_intermediateField (cyclotomicSubfield F M)
  have := isScalarTower_poly_intermediateField (cyclotomicSubfield F N)
  obtain ⟨m, hm⟩ := Ideal.Quotient.mk_surjective (galToUnitsQuot F hN σ : F[X] ⧸ Ideal.span {N})
  let qMap := Units.map (Ideal.Quotient.factor
    (Ideal.span_singleton_le_span_singleton.mpr hMN)).toMonoidHom
  have hq_val : (qMap (galToUnitsQuot F hN σ) : F[X] ⧸ Ideal.span {M}) =
      Ideal.Quotient.mk (Ideal.span {M}) m := by
    change Ideal.Quotient.factor _ (galToUnitsQuot F hN σ : F[X] ⧸ Ideal.span {N}) = _
    rw [← hm]; rfl
  let eM := torsionAutMulEquivUnits
    (algebraMap_poly_intermediateField_injective (cyclotomicSubfield F M)) hM
    (splits_carlitzPolyMap_cyclotomicSubfield M)
  apply eM.injective
  rw [show eM (galToUnitsQuot F hM (restrictGalOfDvd F hMN hN σ)) =
      galActionOnTorsion (restrictGalOfDvd F hMN hN σ) from eM.apply_symm_apply _]
  apply LinearEquiv.ext; intro x; apply Subtype.ext; apply Carlitz.ext
  change restrictGalOfDvd F hMN hN σ x.1.ofCarlitz =
    (torsionAutOfUnits (qMap (galToUnitsQuot F hN σ)) x :
      Carlitz F (cyclotomicSubfield F M)).ofCarlitz
  rw [torsionAutOfUnits_mk _ hq_val]
  let ι := IntermediateField.inclusion (cyclotomicSubfield_le_of_dvd (F := F) hMN hN)
  apply ι.injective
  have hxN : toCarlitz (ι x.1.ofCarlitz) ∈ torsion F (cyclotomicSubfield F N) N := by
    rw [mem_torsion_iff, ofCarlitz_toCarlitz]
    have hcomm := algHom_carlitzHom (F := F) (ι.restrictScalars F[X]) N x.1.ofCarlitz
    obtain ⟨k, hk⟩ := hMN
    have hM0 : carlitzHom F (cyclotomicSubfield F M) N x.1.ofCarlitz = 0 := by
      rw [hk, mul_comm M k, carlitzHom_mul_apply, mem_torsion_iff.mp x.2, map_zero]
    exact hcomm.symm.trans (by rw [AlgHom.restrictScalars_apply, hM0, map_zero])
  change ι (restrictGalOfDvd F hMN hN σ x.1.ofCarlitz) =
    ι (carlitzHom F (cyclotomicSubfield F M) m x.1.ofCarlitz)
  rw [restrictGalOfDvd_apply hMN hN σ x.1.ofCarlitz,
    galToUnitsQuot_mk_apply hN σ hm.symm ⟨toCarlitz (ι x.1.ofCarlitz), hxN⟩,
    ofCarlitz_toCarlitz]
  exact (algHom_carlitzHom (F := F) (ι.restrictScalars F[X]) m x.1.ofCarlitz).symm

end CyclotomicField

/-! ### 3. Ramification, Prime-Power Case, Hayes's Theorem, and Constant Field Exactness -/

section HayesTheorem

variable {F : Type*} [Field F] [Finite F]

/-- **Unramifiedness outside $N$**: every finite place $Q \nmid N$ of $F(T)$ is unramified in
$K(C[N])$. -/
theorem ramificationIdx_cyclotomicSubfield_eq_one_of_not_dvd {N Q : F[X]} (hN : N ≠ 0)
    (hQ : Irreducible Q) (hQN : ¬ Q ∣ N) (P' : TauCeti.Place F (cyclotomicSubfield F N))
    (hP' : P'.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible hQ) :
    TauCeti.Place.ramificationIdx (RatFunc F) P' = 1 := by
  let L := cyclotomicSubfield F N
  have := cyclotomicSubfield_finiteDimensional (F := F) N
  have := cyclotomicSubfield_isGalois (F := F) hN
  have := isScalarTower_poly_intermediateField L
  have hpoly_int : ∀ a : F[X], algebraMap F[X] L a ∈ P'.integers := fun a ↦ by
    rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) L a,
      ← TauCeti.Place.mem_integers_restrict_iff F (RatFunc F) P', hP',
      TauCeti.Place.adicOfIrreducible_def]
    exact TauCeti.Place.algebraMap_mem_integers_ofPrime F (RatFunc F) _ a
  have htor_int : ∀ x : torsion F L N, x.1.ofCarlitz ∈ P'.integers := fun x ↦ by
    let N₀ : F[X] := C N.leadingCoeff⁻¹ * N
    have hN₀m : N₀.Monic := by
      rw [Monic.def, leadingCoeff_mul, leadingCoeff_C,
        inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hN)]
    refine TauCeti.Place.mem_integers_of_isIntegral P' hpoly_int ⟨carlitzPoly F N₀,
      monic_carlitzPoly_iff.mpr hN₀m, ?_⟩
    rw [← aeval_def, aeval_carlitzPoly, carlitzHom_mul_apply, mem_torsion_iff.mp x.2, map_zero]
  have hN_ord : P'.ord (algebraMap F[X] L N) = 0 := by
    rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) L N,
      TauCeti.Place.ord_algebraMap_restrict F (RatFunc F) P', hP',
      TauCeti.Place.ord_adicOfIrreducible_algebraMap, multiplicity_eq_zero_of_not_dvd hQN,
      Nat.cast_zero, mul_zero]
  have hN_ne : algebraMap F[X] L N ≠ 0 :=
    fun h0 ↦ hN (algebraMap_poly_intermediateField_injective L (h0.trans (map_zero _).symm))
  obtain ⟨R, hR⟩ : X ^ 2 ∣ carlitzPoly F N - C N * X := by
    rw [X_pow_dvd_iff]; intro i hi
    match i with
    | 0 => simp [coeff_zero_eq_eval_zero]
    | 1 => simp
  have hsub : Subsingleton (P'.integers.inertiaSubgroup (RatFunc F)) := by
    refine ⟨fun g₁ g₂ ↦ ?_⟩
    suffices h1 : ∀ g : P'.integers.inertiaSubgroup (RatFunc F), g = 1 by rw [h1 g₁, h1 g₂]
    intro g; apply Subtype.ext; apply Subtype.ext
    refine eq_one_of_fixes_torsion (g.1 : L ≃ₐ[RatFunc F] L) fun x ↦ ?_
    let σ : L ≃ₐ[RatFunc F] L := g.1
    set y : L := σ x.1.ofCarlitz - x.1.ofCarlitz
    have hx_int : x.1.ofCarlitz ∈ P'.integers := htor_int x
    have hy_int : y ∈ P'.integers :=
      sub_mem (g.1 • (⟨x.1.ofCarlitz, hx_int⟩ : P'.integers)).2 hx_int
    have hy_res : IsLocalRing.residue P'.integers ⟨y, hy_int⟩ = 0 := by
      have hg_ker : TauCeti.Place.residueAut (RatFunc F) P' g.1 = 1 := by
        rw [← MonoidHom.mem_ker, TauCeti.Place.ker_residueAut]; exact g.2
      have hres := congrArg (fun f ↦ f (IsLocalRing.residue P'.integers ⟨x.1.ofCarlitz, hx_int⟩))
        hg_ker
      rw [TauCeti.Place.residueAut_residue] at hres
      have hsub_val : (⟨y, hy_int⟩ : P'.integers) =
          (g.1 • ⟨x.1.ofCarlitz, hx_int⟩) - ⟨x.1.ofCarlitz, hx_int⟩ := rfl
      rw [hsub_val, RingHom.map_sub, hres, AlgEquiv.one_apply, sub_self]
    have hy_tor : carlitzHom F L N y = 0 := by
      have hcomm := algHom_carlitzHom (F := F) (σ.restrictScalars F[X]).toAlgHom N x.1.ofCarlitz
      change σ (carlitzHom F L N x.1.ofCarlitz) = carlitzHom F L N (σ x.1.ofCarlitz) at hcomm
      rw [map_sub, ← hcomm, mem_torsion_iff.mp x.2, map_zero, sub_self]
    have heq : algebraMap F[X] L N * y = -(y * y * aeval y R) := by
      have h0 : aeval y (carlitzPoly F N - C N * X) = aeval y (X ^ 2 * R) := congrArg (aeval y) hR
      rw [map_sub, aeval_carlitzPoly, hy_tor, map_mul, aeval_C, aeval_X, map_mul, map_pow,
        aeval_X, sq] at h0
      linear_combination -h0
    by_contra hne
    have hy0 : y ≠ 0 := sub_ne_zero.mpr hne
    have hy_pos : 0 < P'.ord y :=
      (TauCeti.Place.residue_eq_zero_iff_ord_pos (P := P') (f := ⟨y, hy_int⟩) hy0).mp hy_res
    have hR0 : aeval y R ≠ 0 := fun h0 ↦
      mul_ne_zero hN_ne hy0 (by rw [heq, h0, mul_zero, neg_zero])
    have hR_nonneg : 0 ≤ P'.ord (aeval y R) := by
      rw [← TauCeti.Place.mem_integers_iff_ord_nonneg, aeval_eq_sum_range]
      exact sum_mem fun i _ ↦ by
        rw [Algebra.smul_def]; exact mul_mem (hpoly_int _) (pow_mem hy_int _)
    have hord := congrArg P'.ord heq
    rw [TauCeti.Place.ord_mul _ hN_ne hy0, hN_ord, zero_add, TauCeti.Place.ord_neg,
      TauCeti.Place.ord_mul _ (mul_ne_zero hy0 hy0) hR0, TauCeti.Place.ord_mul _ hy0 hy0] at hord
    linarith
  have hcard :=
    TauCeti.Place.card_inertiaSubgroup_eq_ramificationIdx_mul_finInsepDegree (RatFunc F) P'
  rw [Nat.card_unique] at hcard; exact (mul_eq_one.mp hcard.symm).1

private theorem prime_pow_summary {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) {n : ℕ}
    (hn : 1 ≤ n) :
    Module.finrank (RatFunc F) (cyclotomicSubfield F (P ^ n)) = polyTotient (P ^ n) ∧
      Function.Bijective (galToUnitsQuot F (pow_ne_zero n hPi.ne_zero)) ∧
      (∀ P' : TauCeti.Place F (cyclotomicSubfield F (P ^ n)),
        P'.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible hPi →
        P'.IsTotallyRamified (RatFunc F)) := by
  let L := cyclotomicSubfield F (P ^ n)
  have hPn : P ^ n ≠ 0 := pow_ne_zero n hPi.ne_zero
  have := cyclotomicSubfield_finiteDimensional (F := F) (P ^ n)
  have := cyclotomicSubfield_isGalois (F := F) hPn
  let Φ : Polynomial (RatFunc F) := (carlitzPrimePowPoly F P n).map (algebraMap F[X] (RatFunc F))
  have hΦ_monic : Φ.Monic := (monic_carlitzPrimePowPoly hPm hn).map _
  have hΦ_irr : Irreducible Φ := irreducible_carlitzPrimePowPoly_ratFunc hPm hPi hn
  have hΦ_deg : Φ.natDegree = polyTotient (P ^ n) := by
    rw [show Φ = _ from rfl, (monic_carlitzPrimePowPoly hPm hn).natDegree_map,
      natDegree_carlitzPrimePowPoly_eq_polyTotient hPm hPi hn]
  have hΦ_splits : (Φ.map (algebraMap (RatFunc F) L)).Splits := by
    have hdvd : Φ ∣ carlitzPolyMap F (RatFunc F) (P ^ n) := by
      rw [carlitzPolyMap_def]
      exact Polynomial.map_dvd _ (carlitzPrimePowPoly_dvd_carlitzPoly_pow P hn)
    exact (cyclotomicSubfield_isSplittingField (F := F) (P ^ n)).splits.of_dvd
      (Polynomial.map_ne_zero (carlitzPolyMap_ne_zero algebraMap_poly_ratFunc_injective hPn))
      (Polynomial.map_dvd _ hdvd)
  have hΦ_deg_pos : 0 < Φ.natDegree := by
    rw [hΦ_deg, polyTotient_prime_pow hPi hn]
    have hlt : polyNorm P ^ (n - 1) < polyNorm P ^ n :=
      Nat.pow_lt_pow_right (two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos) (by omega)
    omega
  obtain ⟨ξ, hξ_root⟩ := Polynomial.Splits.exists_eval_eq_zero hΦ_splits <| by
    rw [degree_eq_natDegree (hΦ_monic.map _).ne_zero, hΦ_monic.natDegree_map]
    exact Nat.cast_ne_zero.mpr hΦ_deg_pos.ne'
  have hξ_aeval : aeval ξ Φ = 0 := by rwa [aeval_def, ← eval_map]
  have hmin : minpoly (RatFunc F) ξ = Φ :=
    (minpoly.eq_of_irreducible_of_monic hΦ_irr hξ_aeval hΦ_monic).symm
  have hle_fin : polyTotient (P ^ n) ≤ Module.finrank (RatFunc F) L := by
    calc polyTotient (P ^ n) = (minpoly (RatFunc F) ξ).natDegree := by rw [hmin, hΦ_deg]
      _ = Module.finrank (RatFunc F) (IntermediateField.adjoin (RatFunc F) ({ξ} : Set L)) :=
        (IntermediateField.adjoin.finrank (IsIntegral.of_finite (RatFunc F) ξ)).symm
      _ ≤ Module.finrank (RatFunc F) L :=
        Submodule.finrank_le (IntermediateField.adjoin (RatFunc F) ({ξ} : Set L)).toSubmodule
  have : Finite (F[X] ⧸ Ideal.span {P ^ n})ˣ := by
    have : Finite (F[X] ⧸ Ideal.span {P ^ n}) := Nat.finite_of_card_ne_zero
      (by rw [natCard_quotient_span_eq_polyNorm hPn]; exact (polyNorm_pos_iff.mpr hPn).ne')
    exact Finite.of_injective Units.val Units.val_injective
  have hcard_le : Module.finrank (RatFunc F) L ≤ polyTotient (P ^ n) := by
    rw [← IsGalois.card_aut_eq_finrank (RatFunc F) L, polyTotient_of_ne_zero hPn]
    exact Nat.card_le_card_of_injective _ (galToUnitsQuot_injective hPn)
  have hfin : Module.finrank (RatFunc F) L = polyTotient (P ^ n) := le_antisymm hcard_le hle_fin
  have hbij : Function.Bijective (galToUnitsQuot F hPn) := by
    let _ := Fintype.ofFinite (L ≃ₐ[RatFunc F] L)
    let _ := Fintype.ofFinite (F[X] ⧸ Ideal.span {P ^ n})ˣ
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨galToUnitsQuot_injective hPn, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      hfin, polyTotient_of_ne_zero hPn]
  have htop : IntermediateField.adjoin (RatFunc F) ({ξ} : Set L) = ⊤ := by
    have hfr : Module.finrank (RatFunc F) (IntermediateField.adjoin (RatFunc F) ({ξ} : Set L)) =
        Module.finrank (RatFunc F) L := by
      rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite (RatFunc F) ξ), hmin, hΦ_deg, hfin]
    have hsub : (IntermediateField.adjoin (RatFunc F) ({ξ} : Set L)).toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq hfr
    ext x; exact SetLike.ext_iff.mp hsub x
  refine ⟨hfin, hbij, fun P' hP' ↦ ?_⟩
  refine TauCeti.Place.isTotallyRamified_of_isEisensteinAt F (RatFunc F) htop ?_
  rw [hP', hmin]
  exact isEisensteinAt_adicOfIrreducible_carlitzPrimePowPoly hPm hPi hn

/-- For monic irreducible $P$ and $n \ge 1$, $[K(C[P^n]) : K] = \varphi(P^n)$. -/
theorem finrank_cyclotomicSubfield_prime_pow {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank (RatFunc F) (cyclotomicSubfield F (P ^ n)) = polyTotient (P ^ n) :=
  (prime_pow_summary hPm hPi hn).1

/-- For monic irreducible $P$ and $n \ge 1$, `Carlitz.galToUnitsQuot` is bijective. -/
theorem galToUnitsQuot_bijective_prime_pow {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    {n : ℕ} (hn : 1 ≤ n) :
    Function.Bijective (galToUnitsQuot F (pow_ne_zero n hPi.ne_zero)) :=
  (prime_pow_summary hPm hPi hn).2.1

/-- **Total ramification in prime-power Carlitz extensions**: for monic irreducible $P$ and
$n \ge 1$, every place of $K(C[P^n])$ above $P$ is totally ramified over $K$. -/
theorem isTotallyRamified_cyclotomicSubfield_prime_pow {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) {n : ℕ} (hn : 1 ≤ n)
    (P' : TauCeti.Place F (cyclotomicSubfield F (P ^ n)))
    (hP' : P'.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible hPi) :
    P'.IsTotallyRamified (RatFunc F) :=
  (prime_pow_summary hPm hPi hn).2.2 P' hP'

omit [Finite F] in
private theorem ramificationIdx_map_algEquiv {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    [Algebra F E₁] [Algebra F E₂] [Algebra (RatFunc F) E₁] [Algebra (RatFunc F) E₂]
    [IsScalarTower F (RatFunc F) E₁] [IsScalarTower F (RatFunc F) E₂]
    [Algebra.IsIntegral (RatFunc F) E₁] [Algebra.IsIntegral (RatFunc F) E₂]
    (e : E₁ ≃ₐ[RatFunc F] E₂) (P₁ : TauCeti.Place F E₁) :
    TauCeti.Place.ramificationIdx (RatFunc F) (P₁.map (e.restrictScalars F)) =
      TauCeti.Place.ramificationIdx (RatFunc F) P₁ := by
  refine TauCeti.Place.ramificationIdx_eq_of_forall_ord_eq F (RatFunc F) _ fun f ↦ ?_
  rw [TauCeti.Place.restrict_map_restrictScalars, TauCeti.Place.map_eq_equivOfRingEquiv,
    TauCeti.Place.ord_equivOfRingEquiv]
  change P₁.ord (e.symm (algebraMap (RatFunc F) E₂ f)) = _
  rw [AlgEquiv.commutes, TauCeti.Place.ord_algebraMap_restrict F (RatFunc F) P₁ f]

omit [Finite F] in
private theorem exists_prime_pow_split {M : F[X]} (hM0 : M ≠ 0) (hMu : ¬ IsUnit M) :
    ∃ (P : F[X]) (e : ℕ) (M' : F[X]), P.Monic ∧ Irreducible P ∧ 1 ≤ e ∧
      M = P ^ e * M' ∧ ¬ P ∣ M' ∧ M' ≠ 0 ∧ M'.natDegree < M.natDegree := by
  obtain ⟨P₀, hP₀i, hP₀d⟩ := WfDvdMonoid.exists_irreducible_factor hMu hM0
  let P : F[X] := C P₀.leadingCoeff⁻¹ * P₀
  have hlc : P₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP₀i.ne_zero
  have hassoc : Associated P₀ P :=
    (associated_unit_mul_left P₀ _ ((IsUnit.mk0 _ (inv_ne_zero hlc)).map C)).symm
  have hPm : P.Monic := by rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
  have hPi : Irreducible P := hassoc.irreducible_iff.mp hP₀i
  have hPd : P ∣ M := hassoc.dvd_iff_dvd_left.mp hP₀d
  have hfin : FiniteMultiplicity P M := FiniteMultiplicity.of_not_isUnit hPi.not_isUnit hM0
  let e := multiplicity P M
  have he1 : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ((multiplicity_eq_zero hfin).mp h0) hPd
  obtain ⟨M', hM'⟩ := pow_multiplicity_dvd P M
  have hndvd : ¬ P ∣ M' := fun ⟨r, hr⟩ ↦ by
    have hdvd_succ : P ^ (e + 1) ∣ M := ⟨r, by rw [hM', hr, pow_succ]; ring⟩
    exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self e) hdvd_succ
  have hM'0 : M' ≠ 0 := fun h0 ↦ hM0 (by rw [hM', h0, mul_zero])
  have hdeg_lt : M'.natDegree < M.natDegree := by
    rw [hM', natDegree_mul (pow_ne_zero e hPi.ne_zero) hM'0, hPm.natDegree_pow]
    have := hPi.natDegree_pos; nlinarith
  exact ⟨P, e, M', hPm, hPi, he1, hM', hndvd, hM'0, hdeg_lt⟩

private theorem perfectField_residueField_adicOfIrreducible {Q : F[X]} (hQ : Irreducible Q) :
    PerfectField (TauCeti.Place.adicOfIrreducible hQ).ResidueField := by
  have : Finite (F[X] ⧸ Ideal.span {Q}) := Nat.finite_of_card_ne_zero <| by
    rw [natCard_quotient_span_eq_polyNorm hQ.ne_zero]; exact (polyNorm_pos_iff.mpr hQ.ne_zero).ne'
  have : Finite (TauCeti.Place.adicOfIrreducible hQ).ResidueField :=
    Finite.of_equiv _ (TauCeti.Place.adicOfIrreducibleResidueFieldEquiv hQ).toEquiv
  exact inferInstance

omit [Finite F] in
private theorem inf_eq_bot_of_unramified_of_totallyRamified
    {G : Type*} [Field G] [Algebra F G] [Algebra (RatFunc F) G] [IsScalarTower F (RatFunc F) G]
    [FiniteDimensional (RatFunc F) G]
    (A B : IntermediateField (RatFunc F) G) (P_G : TauCeti.Place F G)
    (hB_unram : TauCeti.Place.ramificationIdx (RatFunc F) (P_G.restrict F B) = 1)
    (hA_tot : TauCeti.Place.ramificationIdx (RatFunc F) (P_G.restrict F A) =
      Module.finrank (RatFunc F) A) :
    A ⊓ B = ⊥ := by
  let D : IntermediateField (RatFunc F) G := A ⊓ B
  let _ : Algebra D A :=
    (IntermediateField.inclusion (inf_le_left : D ≤ A)).toRingHom.toAlgebra
  let _ : Algebra D B :=
    (IntermediateField.inclusion (inf_le_right : D ≤ B)).toRingHom.toAlgebra
  have : IsScalarTower (RatFunc F) D A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (RatFunc F) D B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F D A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F D B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower D A G := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower D B G := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional D A := FiniteDimensional.right (RatFunc F) D A
  have : FiniteDimensional D B := FiniteDimensional.right (RatFunc F) D B
  have : Algebra.IsIntegral D A := Algebra.IsIntegral.of_finite D A
  have : Algebra.IsIntegral D B := Algebra.IsIntegral.of_finite D B
  have hD_unram : TauCeti.Place.ramificationIdx (RatFunc F) (P_G.restrict F D) = 1 := by
    have hmul := TauCeti.Place.ramificationIdx_restrict_mul (k₁ := F) (k₂ := F)
      (F₀ := RatFunc F) (F₁ := D) (P_G.restrict F B)
    rw [TauCeti.Place.restrict_restrict, hB_unram] at hmul
    exact (mul_eq_one.mp hmul.symm).2
  have hle_rank : Module.finrank (RatFunc F) A ≤ Module.finrank D A := by
    have hmul := TauCeti.Place.ramificationIdx_restrict_mul (k₁ := F) (k₂ := F)
      (F₀ := RatFunc F) (F₁ := D) (P_G.restrict F A)
    rw [TauCeti.Place.restrict_restrict, hA_tot, hD_unram, mul_one] at hmul
    rw [hmul]; exact TauCeti.Place.ramificationIdx_le_finrank D (P_G.restrict F A)
  have hprod := Module.finrank_mul_finrank (RatFunc F) D A
  have hDA_pos : 0 < Module.finrank D A := Module.finrank_pos
  exact IntermediateField.finrank_eq_one_iff.mp
    (by nlinarith [Module.finrank_pos (R := RatFunc F) (M := D)])

private theorem finrank_sup_cyclotomicSubfield_of_unramified
    (G : IntermediateField (RatFunc F) (AlgebraicClosure (RatFunc F)))
    [FiniteDimensional (RatFunc F) G] [IsGalois (RatFunc F) G]
    (E : IntermediateField (RatFunc F) (AlgebraicClosure (RatFunc F))) (hEG : E ≤ G)
    (hunram : ∀ {Q : F[X]} (hQ : Irreducible Q) (P_G : TauCeti.Place F G),
      P_G.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible hQ →
      TauCeti.Place.ramificationIdx (RatFunc F) (P_G.restrict F (E.restrict hEG)) = 1) :
    ∀ {M : F[X]}, M ≠ 0 → cyclotomicSubfield F M ≤ G →
      Module.finrank (RatFunc F) (E ⊔ cyclotomicSubfield F M : IntermediateField _ _) =
        Module.finrank (RatFunc F) E * polyTotient M := by
  have : FiniteDimensional (RatFunc F) E :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hEG).toLinearMap
      (IntermediateField.inclusion hEG).injective
  suffices ∀ d : ℕ, ∀ {M : F[X]}, M.natDegree ≤ d → M ≠ 0 → cyclotomicSubfield F M ≤ G →
      Module.finrank (RatFunc F) (E ⊔ cyclotomicSubfield F M : IntermediateField _ _) =
        Module.finrank (RatFunc F) E * polyTotient M by
    intro M hM hMG; exact this M.natDegree le_rfl hM hMG
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro M hMd hM0 hMG
    by_cases hMu : IsUnit M
    · rw [cyclotomicSubfield_of_isUnit hMu, sup_bot_eq,
        (polyTotient_associated (associated_one_iff_isUnit.mpr hMu)).trans polyTotient_one, mul_one]
    · obtain ⟨P, e, M', hPm, hPi, he1, rfl, hndvd, hM'0, hdeg_lt⟩ :=
        exists_prime_pow_split hM0 hMu
      have hPe0 : P ^ e ≠ 0 := pow_ne_zero e hPi.ne_zero
      have hcop : IsCoprime (P ^ e) M' := by
        rw [IsCoprime.pow_left_iff (by omega), ← isRelPrime_iff_isCoprime]
        intro r ⟨c, hc⟩ hrM'
        exact (hPi.isUnit_or_isUnit hc).resolve_right fun ⟨u, hu⟩ ↦
          hndvd (dvd_trans ⟨↑u⁻¹, by rw [hc, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩ hrM')
      have hPeG : cyclotomicSubfield F (P ^ e) ≤ G :=
        (cyclotomicSubfield_le_of_dvd (dvd_mul_right _ _) hM0).trans hMG
      have hM'G : cyclotomicSubfield F M' ≤ G :=
        (cyclotomicSubfield_le_of_dvd (dvd_mul_left _ _) hM0).trans hMG
      let L := E ⊔ cyclotomicSubfield F M'
      have hLG : L ≤ G := sup_le hEG hM'G
      have hL_fin := ih M'.natDegree (hdeg_lt.trans_le hMd) le_rfl hM'0 hM'G
      obtain ⟨P_G, hP_G⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
        (TauCeti.IsFunctionField.ratFunc F)
        ((TauCeti.IsFunctionField.ratFunc F).finite_extension (E := G))
        (TauCeti.Place.adicOfIrreducible hPi)
      have : PerfectField (TauCeti.Place.adicOfIrreducible hPi).ResidueField :=
        perfectField_residueField_adicOfIrreducible hPi
      have : FiniteDimensional (RatFunc F) (E.restrict hEG) :=
        (IntermediateField.restrictAlgEquiv hEG).toLinearEquiv.finiteDimensional
      have hE_le : E.restrict hEG ≤ TauCeti.Place.inertiaField (RatFunc F) P_G := by
        rw [TauCeti.Place.le_inertiaField_iff]
        have hres : (P_G.restrict F (E.restrict hEG)).restrict F (RatFunc F) =
            TauCeti.Place.adicOfIrreducible hPi := by
          rw [TauCeti.Place.restrict_restrict]; exact hP_G
        have : PerfectField
            ((P_G.restrict F (E.restrict hEG)).restrict F (RatFunc F)).ResidueField :=
          hres ▸ inferInstance
        exact ⟨hunram hPi P_G hP_G, inferInstance⟩
      have hM'_le : (cyclotomicSubfield F M').restrict hM'G ≤
          TauCeti.Place.inertiaField (RatFunc F) P_G := by
        rw [TauCeti.Place.le_inertiaField_iff]
        have hres : (P_G.restrict F ((cyclotomicSubfield F M').restrict hM'G)).restrict F
            (RatFunc F) = TauCeti.Place.adicOfIrreducible hPi := by
          rw [TauCeti.Place.restrict_restrict]; exact hP_G
        have : PerfectField ((P_G.restrict F ((cyclotomicSubfield F M').restrict hM'G)).restrict F
            (RatFunc F)).ResidueField := hres ▸ inferInstance
        refine ⟨?_, inferInstance⟩
        let eM' := (IntermediateField.restrictAlgEquiv hM'G).symm
        let P_M' := (P_G.restrict F ((cyclotomicSubfield F M').restrict hM'G)).map
          (eM'.restrictScalars F)
        rw [← ramificationIdx_map_algEquiv eM' (P_G.restrict F _)]
        exact ramificationIdx_cyclotomicSubfield_eq_one_of_not_dvd hM'0 hPi hndvd P_M'
          (by rw [TauCeti.Place.restrict_map_restrictScalars]; exact hres)
      have hL_le : L.restrict hLG ≤ TauCeti.Place.inertiaField (RatFunc F) P_G := by
        have hmap : ∀ (K₀ : IntermediateField (RatFunc F) (AlgebraicClosure (RatFunc F)))
            (hK₀ : K₀ ≤ G), (K₀.restrict hK₀).map G.val = K₀ := fun K₀ hK₀ ↦ by
          ext y; simp only [IntermediateField.mem_map, IntermediateField.mem_restrict]
          exact ⟨fun ⟨a, ha, hay⟩ ↦ hay ▸ ha, fun hy ↦ ⟨⟨y, hK₀ hy⟩, hy, rfl⟩⟩
        have hsup_eq : L.restrict hLG =
            E.restrict hEG ⊔ (cyclotomicSubfield F M').restrict hM'G := by
          apply IntermediateField.ext; intro x
          rw [IntermediateField.mem_restrict]
          have hx2 : x ∈ E.restrict hEG ⊔ (cyclotomicSubfield F M').restrict hM'G ↔
              (x : AlgebraicClosure (RatFunc F)) ∈
                (E.restrict hEG ⊔ (cyclotomicSubfield F M').restrict hM'G).map G.val := by
            rw [IntermediateField.mem_map]
            exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨a, ha, hax⟩ ↦ (Subtype.ext hax) ▸ ha⟩
          rw [hx2, IntermediateField.map_sup, hmap E hEG, hmap _ hM'G]
        rw [hsup_eq]; exact sup_le hE_le hM'_le
      have hL_unram : TauCeti.Place.ramificationIdx (RatFunc F) (P_G.restrict F (L.restrict hLG)) =
          1 := ((TauCeti.Place.le_inertiaField_iff (RatFunc F) P_G (L.restrict hLG)).mp hL_le).1
      have hA_tot : TauCeti.Place.ramificationIdx (RatFunc F)
            (P_G.restrict F ((cyclotomicSubfield F (P ^ e)).restrict hPeG)) =
          Module.finrank (RatFunc F) ((cyclotomicSubfield F (P ^ e)).restrict hPeG) := by
        let eA := (IntermediateField.restrictAlgEquiv hPeG).symm
        let P_A := (P_G.restrict F ((cyclotomicSubfield F (P ^ e)).restrict hPeG)).map
          (eA.restrictScalars F)
        have htot := (TauCeti.Place.isTotallyRamified_iff (RatFunc F)).mp <|
          isTotallyRamified_cyclotomicSubfield_prime_pow hPm hPi he1 P_A
            (by rw [TauCeti.Place.restrict_map_restrictScalars, TauCeti.Place.restrict_restrict]
                exact hP_G)
        rw [← ramificationIdx_map_algEquiv eA (P_G.restrict F _), htot,
          eA.toLinearEquiv.finrank_eq]
      have hD_bot := inf_eq_bot_of_unramified_of_totallyRamified
        ((cyclotomicSubfield F (P ^ e)).restrict hPeG) (L.restrict hLG) P_G hL_unram hA_tot
      have hinf : cyclotomicSubfield F (P ^ e) ⊓ L = ⊥ := by
        ext x; constructor
        · intro ⟨hxA, hxB⟩
          have hxD : (⟨x, hPeG hxA⟩ : G) ∈
              (cyclotomicSubfield F (P ^ e)).restrict hPeG ⊓ L.restrict hLG :=
            ⟨by simpa [IntermediateField.mem_restrict] using hxA,
             by simpa [IntermediateField.mem_restrict] using hxB⟩
          rw [hD_bot, IntermediateField.mem_bot] at hxD
          obtain ⟨r, hr⟩ := hxD; exact IntermediateField.mem_bot.mpr ⟨r, congrArg Subtype.val hr⟩
        · intro hx; obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp hx
          exact ⟨IntermediateField.algebraMap_mem _ r, IntermediateField.algebraMap_mem _ r⟩
      have := cyclotomicSubfield_finiteDimensional (F := F) (P ^ e)
      have := cyclotomicSubfield_isGalois (F := F) hPe0
      have : FiniteDimensional (RatFunc F) L :=
        FiniteDimensional.of_injective (IntermediateField.inclusion hLG).toLinearMap
          (IntermediateField.inclusion hLG).injective
      have hsup_assoc : E ⊔ cyclotomicSubfield F (P ^ e * M') =
          cyclotomicSubfield F (P ^ e) ⊔ L := by
        rw [cyclotomicSubfield_mul_eq_sup hPe0 hM'0 hcop]; dsimp only [L]; ac_rfl
      rw [hsup_assoc, (IntermediateField.LinearDisjoint.of_inf_eq_bot hinf).finrank_sup,
        finrank_cyclotomicSubfield_prime_pow hPm hPi he1, hL_fin, polyTotient_mul_of_isCoprime hcop]
      ring

/-- **Degree of the $N$-th Carlitz cyclotomic extension**: for every nonzero $N \in F[T]$,
$[K(C[N]) : K] = \varphi(N)$. -/
theorem finrank_cyclotomicSubfield {N : F[X]} (hN : N ≠ 0) :
    Module.finrank (RatFunc F) (cyclotomicSubfield F N) = polyTotient N := by
  have := cyclotomicSubfield_finiteDimensional (F := F) N
  have := cyclotomicSubfield_isGalois (F := F) hN
  have h := finrank_sup_cyclotomicSubfield_of_unramified (cyclotomicSubfield F N) ⊥ bot_le
    (fun {Q} _ P_G _ ↦ by
      let B₀ := (⊥ : IntermediateField (RatFunc F) (AlgebraicClosure (RatFunc F))).restrict
        (bot_le : ⊥ ≤ cyclotomicSubfield F N)
      have h1 : Module.finrank (RatFunc F) B₀ = 1 := by
        rw [← (IntermediateField.restrictAlgEquiv
          (bot_le : ⊥ ≤ cyclotomicSubfield F N)).toLinearEquiv.finrank_eq,
          IntermediateField.finrank_bot]
      have hpos := TauCeti.Place.ramificationIdx_pos (RatFunc F) (P_G.restrict F B₀)
      have hle :=
        (TauCeti.Place.ramificationIdx_le_finrank (RatFunc F) (P_G.restrict F B₀)).trans_eq h1
      exact le_antisymm hle hpos)
    hN le_rfl
  rwa [bot_sup_eq, IntermediateField.finrank_bot, one_mul] at h

/-- **Hayes's Carlitz cyclotomic theorem**: for every nonzero $N \in F[T]$, the Galois
representation $\mathrm{Gal}(K(C[N])/K) \to^* (F[T]/(N))^\times$ is bijective. -/
theorem galToUnitsQuot_bijective {N : F[X]} (hN : N ≠ 0) :
    Function.Bijective (galToUnitsQuot F hN) := by
  have := cyclotomicSubfield_finiteDimensional (F := F) N
  have := cyclotomicSubfield_isGalois (F := F) hN
  have : Finite (F[X] ⧸ Ideal.span {N})ˣ := by
    have : Finite (F[X] ⧸ Ideal.span {N}) := Nat.finite_of_card_ne_zero
      (by rw [natCard_quotient_span_eq_polyNorm hN]; exact (polyNorm_pos_iff.mpr hN).ne')
    exact Finite.of_injective Units.val Units.val_injective
  let _ := Fintype.ofFinite (cyclotomicSubfield F N ≃ₐ[RatFunc F] cyclotomicSubfield F N)
  let _ := Fintype.ofFinite (F[X] ⧸ Ideal.span {N})ˣ
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨galToUnitsQuot_injective hN, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
    finrank_cyclotomicSubfield hN, polyTotient_of_ne_zero hN]

variable (F) in
/-- **Hayes's cyclotomic Galois isomorphism**: for every nonzero $N \in F[T]$,
$\mathrm{Gal}(K(C[N])/K) \simeq^* (F[T]/(N))^\times$. -/
noncomputable def galEquivUnitsQuot {N : F[X]} (hN : N ≠ 0) :
    (cyclotomicSubfield F N ≃ₐ[RatFunc F] cyclotomicSubfield F N) ≃* (F[X] ⧸ Ideal.span {N})ˣ :=
  MulEquiv.ofBijective (galToUnitsQuot F hN) (galToUnitsQuot_bijective hN)

/-- Forward evaluation of `Carlitz.galEquivUnitsQuot`. -/
@[simp] theorem galEquivUnitsQuot_apply {N : F[X]} (hN : N ≠ 0)
    (σ : cyclotomicSubfield F N ≃ₐ[RatFunc F] cyclotomicSubfield F N) :
    galEquivUnitsQuot F hN σ = galToUnitsQuot F hN σ := by
  unfold galEquivUnitsQuot; rfl

/-- **Exactness of the constant field**: for every nonzero $N \in F[T]$, $F$ is algebraically
(equivalently, integrally) closed in $K(C[N])$. -/
theorem isIntegrallyClosedIn_cyclotomicSubfield {N : F[X]} (hN : N ≠ 0) :
    IsIntegrallyClosedIn F (cyclotomicSubfield F N) := by
  have := cyclotomicSubfield_finiteDimensional (F := F) N
  have := cyclotomicSubfield_isGalois (F := F) hN
  refine TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun x hx ↦ ?_
  let Ω := AlgebraicClosure (RatFunc F)
  let E : IntermediateField (RatFunc F) Ω := IntermediateField.adjoin (RatFunc F) {(x : Ω)}
  have hEG : E ≤ cyclotomicSubfield F N :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.2)
  have hfin_sup : Module.finrank (RatFunc F) (E ⊔ cyclotomicSubfield F N : IntermediateField _ _) =
      Module.finrank (RatFunc F) E * polyTotient N := by
    refine finrank_sup_cyclotomicSubfield_of_unramified (cyclotomicSubfield F N) E hEG ?_ hN le_rfl
    intro Q _ P_G _
    let E' := E.restrict hEG
    have hxE : (x : Ω) ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_singleton (x : Ω))
    let x' : E' := ⟨x, ⟨⟨(x : Ω), hxE⟩, rfl⟩⟩
    have hx'_alg : IsAlgebraic F x' := by
      obtain ⟨p, hp0, hp⟩ := hx
      refine ⟨p, hp0, ?_⟩
      apply E'.val.injective
      rw [map_zero]
      have hval := aeval_algHom_apply (E'.val.restrictScalars F) x' p
      exact hval.symm.trans hp
    let k' : IntermediateField F E' := IntermediateField.adjoin F {x'}
    have : Algebra.IsAlgebraic F k' :=
      IntermediateField.isAlgebraic_adjoin_simple hx'_alg.isIntegral
    have : Algebra.IsSeparable F k' := inferInstance
    have hcomp : TauCeti.constantCompositum (RatFunc F) k' E' = ⊤ := by
      rw [eq_top_iff]; intro y _
      have hind : ∀ w (hw : w ∈ E), (⟨⟨w, hEG hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩ : E') ∈
          TauCeti.constantCompositum (RatFunc F) k' E' := by
        intro w hw
        induction hw using IntermediateField.adjoin_induction with
        | mem z hz =>
          obtain rfl := Set.mem_singleton_iff.mp hz
          exact TauCeti.algebraMap_mem_constantCompositum (RatFunc F) k' E'
            ⟨x', IntermediateField.mem_adjoin_simple_self F x'⟩
        | algebraMap r => exact IntermediateField.algebraMap_mem _ r
        | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
        | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
        | inv _ _ h₁ => exact inv_mem h₁
      obtain ⟨⟨w, hw⟩, hyw⟩ := y.2
      have hy_eq : y = ⟨⟨w, hEG hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩ :=
        Subtype.ext (Subtype.ext (congrArg Subtype.val hyw.symm))
      rw [hy_eq]; exact hind w hw
    let P_E' : TauCeti.Place k' E' := TauCeti.Place.constantsEquiv F k' E' (P_G.restrict F E')
    have h1 := TauCeti.Place.ramificationIdx_eq_one_of_constantCompositum_eq_top
      (k := F) hcomp P_E'
    simpa only [P_E', TauCeti.Place.ramificationIdx_def,
      TauCeti.Place.valuation_constantsEquiv] using h1
  rw [sup_eq_right.mpr hEG, finrank_cyclotomicSubfield hN] at hfin_sup
  have htot_pos : 0 < polyTotient N := by
    rw [← finrank_cyclotomicSubfield hN]; exact Module.finrank_pos
  have hEbot : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp (by nlinarith)
  have hx_mem_bot : (x : Ω) ∈ (⊥ : IntermediateField (RatFunc F) Ω) := by
    rw [← hEbot]; exact IntermediateField.subset_adjoin (RatFunc F) {(x : Ω)} (Set.mem_singleton _)
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hx_mem_bot
  have hr_alg : IsAlgebraic F r := by
    obtain ⟨p, hp0, hp⟩ := hx
    refine ⟨p, hp0, ?_⟩
    apply RingHom.injective (algebraMap (RatFunc F) Ω)
    rw [map_zero, ← aeval_algebraMap_apply, hr]
    have hp0' : (aeval x p : cyclotomicSubfield F N) = 0 := hp
    have hval := congrArg (algebraMap (cyclotomicSubfield F N) Ω) hp0'
    rw [map_zero] at hval
    have : algebraMap (cyclotomicSubfield F N) Ω (aeval x p) = aeval (x : Ω) p := by
      have : IsScalarTower F (cyclotomicSubfield F N) Ω :=
        IsScalarTower.of_algebraMap_eq fun c ↦ by
          rw [IsScalarTower.algebraMap_apply F (RatFunc F) (cyclotomicSubfield F N),
            IsScalarTower.algebraMap_apply F (RatFunc F) Ω]; rfl
      exact (aeval_algebraMap_apply Ω x p).symm
    exact this.symm.trans hval
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp
    (show r ∈ (⊥ : IntermediateField F (RatFunc F)) by
      rw [← TauCeti.algebraicClosure_ratFunc F]; exact hr_alg.isIntegral)
  exact ⟨c, Subtype.ext (by
    change (algebraMap F (cyclotomicSubfield F N) c : Ω) = x.1
    rw [← hr, ← IsScalarTower.algebraMap_apply F (RatFunc F) Ω]; rfl)⟩

/-- Concrete witness over $\mathbb{F}_2[T]$: $[K(C[T^2]) : K] = 2$. -/
theorem finrank_cyclotomicSubfield_zmodTwo_X_sq :
    Module.finrank (RatFunc (ZMod 2)) (cyclotomicSubfield (ZMod 2) (X ^ 2)) = 2 := by
  rw [finrank_cyclotomicSubfield_prime_pow (monic_X (R := ZMod 2)) (irreducible_X (R := ZMod 2))
    (by decide), polyTotient_prime_pow (irreducible_X (R := ZMod 2)) (by decide), polyNorm_X,
    Nat.card_zmod 2]
  norm_num

end HayesTheorem

end Carlitz
