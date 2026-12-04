module

public import PaperLib.GroupTheory.FiniteSimpleGroup.LowDimLinearMaximal.Defs
public import PaperLib.NumberTheory.Cyclotomic.Zsigmondy
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Obstructions for Orthogonal and Unitary Similitudes

This module proves Frobenius-orbit characteristic polynomial factorizations and spectral order
divisibility bounds for elements of $\mathrm{SL}_n(F)$ over a finite field $F$ preserving a
nondegenerate quadratic form or a $\sigma$-Hermitian form up to scalar, together with explicit
order exclusions in general dimensions and specializations to $\mathrm{SL}_9(F)$ and
$\mathrm{SL}_{10}(F)$.

## Main results

- `PaperLib.LowDimLinearMaximal.exists_zsigmondy_eigenvalue`: existence of a splitting-field
  eigenvalue $\lambda$ of $g \in \mathrm{SL}_n(F)$ whose order is divisible by a Zsigmondy prime
  $r$ for $(|F|, m)$ and whose $m$ Frobenius conjugates $\lambda^{|F|^j}$ are pairwise distinct
  roots of $\chi_g$.
- `PaperLib.LowDimLinearMaximal.charpoly_factor_of_zsigmondy_orbit`: factorization
  $\chi_g(X) = (X - c) \prod_{j=0}^{m-1} (X - \lambda^{|F|^j})$ in $\mathrm{SL}_{m+1}(F)$
  ($m \ge 2$) with $c^{|F|-1} = 1$.
- `PaperLib.LowDimLinearMaximal.pow_eq_one_of_charpoly_prod_linear`: annihilating exponent bound
  $g^K = 1$ from $K$-th-root-of-unity bounds on a simple linear factorization of $\chi_g$.
- `PaperLib.LowDimLinearMaximal.ringAut_eq_pow_of_card_sq`: identification $\sigma(x) = x^{q_0}$
  for any nontrivial involutive field automorphism $\sigma$ when $|F| = q_0^2$.
- `PaperLib.LowDimLinearMaximal.orderOf_dvd_of_preservesQuadraticForm`,
  `PaperLib.LowDimLinearMaximal.orderOf_dvd_of_subgroup_preservesQuadraticForm`,
  `PaperLib.LowDimLinearMaximal.not_orderOf_eq_pow_sub_one_of_preservesQuadraticForm`,
  `PaperLib.LowDimLinearMaximal.not_orderOf_eq_reduced_eight_of_preservesQuadraticForm`:
  divisibility bound $\mathrm{ord}(g) \mid (q^k + 1)(q - 1)$ in $\mathrm{SL}_{2k+1}(F)$
  ($k \ge 1$) for quadratic similitudes with nondegenerate polar form, general-dimension
  $q^{2k} - 1$ exclusion ($k \ge 2$), and the $\mathrm{SL}_9(F)$ reduced-order corollary.
- `PaperLib.LowDimLinearMaximal.orderOf_dvd_of_preservesHermitianForm`,
  `PaperLib.LowDimLinearMaximal.orderOf_dvd_of_subgroup_preservesHermitianForm`,
  `PaperLib.LowDimLinearMaximal.not_orderOf_eq_pow_sub_one_of_preservesHermitianForm`,
  `PaperLib.LowDimLinearMaximal.not_orderOf_eq_pow_nine_sub_one_of_preservesHermitianForm`:
  divisibility bound $\mathrm{ord}(g) \mid (q_0^m + 1)(q_0 - 1)$ in $\mathrm{SL}_{m+1}(F)$
  (odd $m \ge 3$, $|F| = q_0^2$) for $\sigma$-Hermitian similitudes, general-dimension $q^m - 1$
  exclusion, and the $\mathrm{SL}_{10}(F)$ corollary.

## References

- J. N. Bray, D. F. Holt, and C. M. Roney-Dougal, *The Maximal Subgroups of the Low-Dimensional
  Finite Classical Groups*, London Mathematical Society Lecture Note Series **407**, Cambridge
  University Press, Cambridge, 2013, ISBN 978-0-521-13860-4,
  DOI: `10.1017/CBO9781139192576`.
- L. Di Martino and N. Vavilov, *$(2,3)$-generation of $\mathrm{SL}(n,q)$. II. Cases $n \ge 8$*,
  *Comm. Algebra* **24** (1996), 487–515, DOI: `10.1080/00927879608825582`.
- P. B. Kleidman and M. W. Liebeck, *The Subgroup Structure of the Finite Classical Groups*,
  London Mathematical Society Lecture Note Series **129**, Cambridge University Press, Cambridge,
  1990, ISBN 978-0-521-35949-8, DOI: `10.1017/CBO9780511629235`.
- M. W. Liebeck and A. Shalev, *Classical groups, probabilistic methods, and the
  $(2,3)$-generation problem*, *Ann. of Math.* (2) **144** (1996), 77–125,
  DOI: `10.2307/2118584`.
- K. Zsigmondy, *Zur Theorie der Potenzreste*, *Monatsh. Math. Phys.* **3** (1892), 265–284,
  DOI: `10.1007/BF01692444`.
-/

public section

namespace PaperLib.LowDimLinearMaximal

open Matrix

section ZsigmondyArithmetic

private lemma exists_zsigmondy_pow_eight {q : ℕ} (hq : 2 ≤ q) :
    ∃ r : ℕ, Nat.IsZsigmondyPrime q 8 r :=
  Nat.exists_isZsigmondyPrime_of_not_isZsigmondyException (by omega) (by decide) (by
    rw [Nat.isZsigmondyException_iff]; omega)

private lemma prime_dvd_finset_prod_iff {ι : Type*} {r : ℕ} (hr : r.Prime) (s : Finset ι)
    (f : ι → ℕ) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hr.not_dvd_one]
  | insert a s has ih =>
    rw [Finset.prod_insert has, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private lemma zsigmondy_dvd_reduced_eight {q r : ℕ}
    (hr : Nat.IsZsigmondyPrime q 8 r) :
    r ∣ (if q = 3 ∨ q = 7 then (q ^ 8 - 1) / 2 else q ^ 8 - 1) := by
  split_ifs with h
  · have hr_odd : r ≠ 2 := hr.ne_two_of_two_le (by decide)
    have hcop : Nat.Coprime r 2 := (Nat.coprime_primes hr.prime Nat.prime_two).mpr hr_odd
    have heven : 2 ∣ q ^ 8 - 1 := by rcases h with rfl | rfl <;> decide
    have hmul : r ∣ 2 * ((q ^ 8 - 1) / 2) := by rw [Nat.mul_div_cancel' heven]; exact hr.dvd
    exact hcop.dvd_of_dvd_mul_left hmul
  · exact hr.dvd

private lemma zsigmondy_not_dvd_two {a n r : ℕ} (hn : 2 ≤ n)
    (hr : Nat.IsZsigmondyPrime a n r) : ¬ r ∣ 2 := fun h ↦ by
  rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
  · exact hr.prime.ne_one h1
  · exact hr.ne_two_of_two_le hn h2

private lemma zsigmondy_not_dvd_pow_add_one {a n r k : ℕ}
    (hr : Nat.IsZsigmondyPrime a n r) (hkpos : 0 < k) (hk2 : 2 * k < n) :
    ¬ r ∣ a ^ k + 1 := by
  intro hdvd
  have h1 : 1 ≤ a ^ k := Nat.one_le_pow k a hr.one_le
  have hsq : a ^ (2 * k) - 1 = (a ^ k - 1) * (a ^ k + 1) := by
    zify [h1, Nat.one_le_pow (2 * k) a hr.one_le]
    rw [pow_mul']; ring
  exact hr.not_dvd_of_lt (by omega) hk2 (hsq ▸ dvd_mul_of_dvd_right hdvd _)

private lemma add_one_dvd_pow_add_one_of_odd {a m : ℕ} (hm : Odd m) : a + 1 ∣ a ^ m + 1 := by
  rcases hm with ⟨t, rfl⟩
  rw [← Int.natCast_dvd_natCast]
  push_cast
  induction t with
  | zero => simp
  | succ t ih =>
    have hid : (a : ℤ) ^ (2 * (t + 1) + 1) + 1 =
        (a : ℤ) ^ 2 * ((a : ℤ) ^ (2 * t + 1) + 1) - ((a : ℤ) + 1) * ((a : ℤ) - 1) := by
      ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

end ZsigmondyArithmetic

section SpectralObstructions

open Polynomial

private lemma charpoly_coeff_zero_SL {n : ℕ} {F : Type*} [Field F]
    (g : SpecialLinearGroup (Fin n) F) :
    g.val.charpoly.coeff 0 = (-1 : F) ^ n := by
  have h := Matrix.det_eq_sign_charpoly_coeff g.val
  rw [g.prop, Fintype.card_fin] at h
  have hmul := congr_arg ((-1 : F) ^ n * ·) h
  rw [mul_one, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at hmul
  exact hmul.symm

private lemma eval_map_pow_card {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (p : F[X]) (x : E) :
    (p.map (algebraMap F E)).eval (x ^ Fintype.card F) =
      ((p.map (algebraMap F E)).eval x) ^ Fintype.card F := by
  obtain ⟨k, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP E (ringChar F) := charP_of_injective_algebraMap (algebraMap F E).injective _
  rw [hcard]
  have hhom := Polynomial.hom_eval₂ p (algebraMap F E) (iterateFrobenius E (ringChar F) k) x
  have hcomp : (iterateFrobenius E (ringChar F) k).comp (algebraMap F E) = algebraMap F E := by
    ext a
    simp only [RingHom.comp_apply, iterateFrobenius_def, ← map_pow, ← hcard,
      FiniteField.pow_card]
  rw [hcomp] at hhom
  rw [eval_map, eval_map]
  simpa [iterateFrobenius_def] using hhom.symm

private lemma isRoot_map_pow_card_pow {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (p : F[X]) {x : E} (hx : (p.map (algebraMap F E)).IsRoot x) (k : ℕ) :
    (p.map (algebraMap F E)).IsRoot (x ^ (Fintype.card F ^ k)) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ, pow_mul, Polynomial.IsRoot, eval_map_pow_card, ih.eq_zero,
      zero_pow Fintype.card_ne_zero]

/-- If a Zsigmondy prime $r$ for $(|F|, m)$ divides $\mathrm{ord}(g)$ for
$g \in \mathrm{SL}_n(F)$ and the characteristic polynomial of $g$ splits over an extension $E/F$,
then there exists a nonzero eigenvalue $\lambda \in E$ with $r \mid \mathrm{ord}(\lambda)$ whose
$m$ Frobenius conjugates $\lambda^{|F|^j}$ ($0 \le j < m$) are pairwise distinct roots of the
characteristic polynomial. -/
theorem exists_zsigmondy_eigenvalue {n m r : ℕ} {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E]
    (g : SpecialLinearGroup (Fin n) F) (hr : Nat.IsZsigmondyPrime (Fintype.card F) m r)
    (hsplit : (g.val.charpoly.map (algebraMap F E)).Splits)
    (hr_ord : r ∣ orderOf g) :
    ∃ lam : E, lam ≠ 0 ∧ (g.val.charpoly.map (algebraMap F E)).IsRoot lam ∧ r ∣ orderOf lam ∧
      (∀ j : Fin m,
        (g.val.charpoly.map (algebraMap F E)).IsRoot (lam ^ (Fintype.card F ^ (j : ℕ)))) ∧
      Function.Injective (fun j : Fin m ↦ lam ^ (Fintype.card F ^ (j : ℕ))) := by
  classical
  set ι := algebraMap F E
  set A : Matrix (Fin n) (Fin n) E := g.val.map ι
  set p := g.val.charpoly.map ι
  have hp_monic : p.Monic := g.val.charpoly_monic.map ι
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  have hex : ∃ lam ∈ p.roots, r ∣ orderOf lam := by
    by_contra hno
    push Not at hno
    let N : ℕ := p.roots.toFinset.lcm orderOf
    have hN_not_dvd : ¬ r ∣ N := by
      have hprod : N ∣ ∏ a ∈ p.roots.toFinset, orderOf a :=
        Finset.lcm_dvd fun a ha ↦ Finset.dvd_prod_of_mem _ ha
      intro hrN
      have hdiv := dvd_trans hrN hprod
      rw [prime_dvd_finset_prod_iff hr.prime] at hdiv
      rcases hdiv with ⟨a, ha, hra⟩
      exact hno a (Multiset.mem_toFinset.mp ha) hra
    have ha_powN : ∀ a ∈ p.roots, a ^ N = 1 := fun a ha ↦
      orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_lcm (Multiset.mem_toFinset.mpr ha))
    have hp_dvd : p ∣ (X ^ N - 1 : E[X]) ^ p.roots.card := by
      have hmul : ∀ s : Multiset E, (∀ a ∈ s, a ^ N = 1) →
          (s.map fun a ↦ X - C a).prod ∣ (X ^ N - 1 : E[X]) ^ s.card := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
          have h1 : X - C a ∣ X ^ N - 1 := by
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
              hs a (Multiset.mem_cons_self a s), sub_self]
          exact mul_dvd_mul h1 (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))
      have hsplit_eq : p = (p.roots.map fun a ↦ X - C a).prod :=
        hsplit.eq_prod_roots_of_monic hp_monic
      conv_lhs => rw [hsplit_eq]
      exact hmul p.roots ha_powN
    obtain ⟨k, hp₀, hFcard⟩ := FiniteField.card F (ringChar F)
    have : Fact (ringChar F).Prime := ⟨hp₀⟩
    have : CharP E (ringChar F) := charP_of_injective_algebraMap ι.injective _
    have : CharP (Matrix (Fin n) (Fin n) E) (ringChar F) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · have hord1 : orderOf g = 1 := by
          rw [orderOf_eq_one_iff]
          ext i; exact Fin.elim0 i
        rw [hord1] at hr_ord
        exact absurd (Nat.le_of_dvd (by decide) hr_ord) (by have := hr.prime.two_le; omega)
      · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
        exact charP_of_injective_ringHom (Matrix.scalar (Fin n)).injective _
    have hA_aeval : aeval A p = 0 := by
      rw [show p = A.charpoly from (Matrix.charpoly_map g.val ι).symm]
      exact Matrix.aeval_self_charpoly A
    have hAN_nilp : (A ^ N - 1) ^ p.roots.card = 0 := by
      rcases hp_dvd with ⟨q, hq⟩
      have h := congr_arg (aeval A) hq
      rw [map_mul, hA_aeval, zero_mul] at h
      simpa using h
    have hcard_le : p.roots.card ≤ ringChar F ^ n := by
      have h1 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
      have h2 : p.natDegree = n := by
        rw [show p = A.charpoly from (Matrix.charpoly_map g.val ι).symm,
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have h3 : n ≤ ringChar F ^ n := by
        have h2p : 2 ≤ ringChar F := hp₀.two_le
        calc n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
          _ ≤ ringChar F ^ n := Nat.pow_le_pow_left h2p n
      omega
    have hAN_pow : (A ^ N - 1) ^ (ringChar F ^ n) = 0 := by
      rw [← Nat.add_sub_of_le hcard_le, pow_add, hAN_nilp, zero_mul]
    rw [sub_pow_char_pow_of_commute (ringChar F) n (Commute.one_right _), one_pow,
      sub_eq_zero, ← pow_mul] at hAN_pow
    have hg_pow : g ^ (N * ringChar F ^ n) = 1 := by
      apply Subtype.ext
      apply Matrix.map_injective ι.injective
      change (g ^ (N * ringChar F ^ n)).val.map ι = (1 : SpecialLinearGroup (Fin n) F).val.map ι
      rw [SpecialLinearGroup.coe_pow, SpecialLinearGroup.coe_one,
        Matrix.map_one ι (map_zero _) (map_one _)]
      have hmap_pow : (g.val ^ (N * ringChar F ^ n)).map ι = A ^ (N * ringChar F ^ n) := by
        induction (N * ringChar F ^ n) with
        | zero => simp [Matrix.map_one]
        | succ t iht => rw [pow_succ, pow_succ, Matrix.map_mul, iht]
      rw [hmap_pow]
      exact hAN_pow
    have hr_dvd_prod : r ∣ N * ringChar F ^ n :=
      dvd_trans hr_ord (orderOf_dvd_of_pow_eq_one hg_pow)
    rcases hr.prime.dvd_mul.mp hr_dvd_prod with hrN | hrp
    · exact hN_not_dvd hrN
    · have hrp0 : r ∣ ringChar F := hr.prime.dvd_of_dvd_pow hrp
      exact hr.not_dvd_base (hFcard ▸ dvd_pow hrp0 k.pos.ne')
  rcases hex with ⟨lam, hlam_mem, hlam_ord⟩
  have hlam_root : p.IsRoot lam := (mem_roots hp_ne).mp hlam_mem
  have hlam_ne : lam ≠ 0 := by
    rintro rfl
    have h0 : p.eval 0 = 0 := hlam_root
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, charpoly_coeff_zero_SL] at h0
    simp [map_pow] at h0
  refine ⟨lam, hlam_ne, hlam_root, hlam_ord,
    fun j ↦ isRoot_map_pow_card_pow g.val.charpoly hlam_root j, fun i j hij ↦ ?_⟩
  by_contra hne
  wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this j i hij.symm (Ne.symm hne) (by omega)
  set q := Fintype.card F
  have hij' : lam ^ (q ^ (i : ℕ)) = lam ^ (q ^ (j : ℕ)) := hij
  have hpow_eq : lam ^ (q ^ (j : ℕ) - q ^ (i : ℕ)) = 1 := by
    have hle : q ^ (i : ℕ) ≤ q ^ (j : ℕ) := Nat.pow_le_pow_right Fintype.card_pos hlt.le
    have hmul : lam ^ (q ^ (i : ℕ)) * lam ^ (q ^ (j : ℕ) - q ^ (i : ℕ)) =
        lam ^ (q ^ (i : ℕ)) * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hij']
    exact mul_left_cancel₀ (pow_ne_zero _ hlam_ne) hmul
  have hdvd : r ∣ q ^ (j : ℕ) - q ^ (i : ℕ) :=
    dvd_trans hlam_ord (orderOf_dvd_of_pow_eq_one hpow_eq)
  have hfact : q ^ (j : ℕ) - q ^ (i : ℕ) = q ^ (i : ℕ) * (q ^ ((j : ℕ) - (i : ℕ)) - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hlt.le]
  rw [hfact] at hdvd
  rcases hr.prime.dvd_mul.mp hdvd with hqpow | hsub
  · exact hr.not_dvd_base (hr.prime.dvd_of_dvd_pow hqpow)
  · exact hr.not_dvd_of_lt (by omega) (by omega) hsub

/-- For $m \ge 2$ and $g \in \mathrm{SL}_{m+1}(F)$ admitting an injective $m$-element Frobenius
orbit $\{\lambda^{|F|^j}\}_{0 \le j < m}$ of roots of $\chi_g$ with Zsigmondy prime
$r \mid \mathrm{ord}(\lambda)$, the characteristic polynomial splits over $E$ as
$(X - c) \prod_{j=0}^{m-1} (X - \lambda^{|F|^j})$ for a nonzero $c \in E$ satisfying
$c^{|F| - 1} = 1$ and lying outside the Frobenius orbit. -/
theorem charpoly_factor_of_zsigmondy_orbit {m r : ℕ} (hm : 2 ≤ m)
    {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (g : SpecialLinearGroup (Fin (m + 1)) F)
    (hr : Nat.IsZsigmondyPrime (Fintype.card F) m r)
    {lam : E} (hlam_ne : lam ≠ 0) (hlam_ord : r ∣ orderOf lam)
    (horbit_root : ∀ j : Fin m,
      (g.val.charpoly.map (algebraMap F E)).IsRoot (lam ^ (Fintype.card F ^ (j : ℕ))))
    (horbit_inj : Function.Injective (fun j : Fin m ↦ lam ^ (Fintype.card F ^ (j : ℕ)))) :
    ∃ c : E, c ≠ 0 ∧ (g.val.charpoly.map (algebraMap F E)) =
      (X - C c) * ∏ j : Fin m, (X - C (lam ^ (Fintype.card F ^ (j : ℕ)))) ∧
      c ^ (Fintype.card F - 1) = 1 ∧
      (∀ j : Fin m, c ≠ lam ^ (Fintype.card F ^ (j : ℕ))) := by
  classical
  set ι := algebraMap F E
  set p := g.val.charpoly.map ι
  set q := Fintype.card F
  have hp_monic : p.Monic := g.val.charpoly_monic.map ι
  have hp_deg : p.natDegree = m + 1 := by
    rw [show p = (g.val.map ι).charpoly from (Matrix.charpoly_map g.val ι).symm,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let f : E[X] := ∏ j : Fin m, (X - C (lam ^ (q ^ (j : ℕ))))
  have hf_monic : f.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hf_deg : f.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    have h1 : ∀ j : Fin m, (X - C (lam ^ (q ^ (j : ℕ)))).natDegree = 1 := fun j ↦
      Polynomial.natDegree_X_sub_C _
    simp_rw [h1]
    simp
  have hf_dvd : f ∣ p := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) (fun j _ ↦ ?_)
    · exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr (fun h ↦ hij (horbit_inj h))).isUnit
    · exact Polynomial.dvd_iff_isRoot.mpr (horbit_root j)
  rcases hf_dvd with ⟨h, hp_eq⟩
  have hh_ne : h ≠ 0 := by rintro rfl; rw [mul_zero] at hp_eq; exact hp_monic.ne_zero hp_eq
  have hh_monic : h.Monic := by
    have := hp_eq ▸ hp_monic
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, hf_monic.leadingCoeff, one_mul] at this
    exact this
  have hh_deg : h.natDegree = 1 := by
    have := congr_arg Polynomial.natDegree hp_eq
    rw [Polynomial.natDegree_mul hf_monic.ne_zero hh_ne, hf_deg, hp_deg] at this
    omega
  let c : E := -h.coeff 0
  have hh_eq : h = X - C c := by
    rw [Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hh_deg.le)]
    rw [show h.coeff 1 = 1 from by rw [← hh_deg]; exact hh_monic.leadingCoeff]
    simp [c, sub_eq_add_neg]
  have hp_fact : p = (X - C c) * f := by rw [hp_eq, hh_eq, mul_comm]
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h0 : p.eval 0 = 0 := by rw [hp_fact, hc0]; simp
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, charpoly_coeff_zero_SL] at h0
    simp [map_pow] at h0
  have hlam_root0 : (g.val.charpoly.map ι).IsRoot lam := by
    have := horbit_root ⟨0, by omega⟩
    simpa using this
  have hlam_qm : lam ^ (q ^ m) = lam := by
    have hqm_root : p.IsRoot (lam ^ (q ^ m)) :=
      isRoot_map_pow_card_pow g.val.charpoly hlam_root0 m
    rw [hp_fact, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero] at hqm_root
    have hnot_pos : ∀ k : ℕ, 0 < k → k < m → lam ^ (q ^ m) ≠ lam ^ (q ^ k) := by
      intro k hk0 hkm heq
      have hle : q ^ k ≤ q ^ m := Nat.pow_le_pow_right Fintype.card_pos hkm.le
      have hpow1 : lam ^ (q ^ m - q ^ k) = 1 := by
        have hmul : lam ^ (q ^ k) * lam ^ (q ^ m - q ^ k) = lam ^ (q ^ k) * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, heq]
        exact mul_left_cancel₀ (pow_ne_zero _ hlam_ne) hmul
      have hdvd : r ∣ q ^ m - q ^ k := dvd_trans hlam_ord (orderOf_dvd_of_pow_eq_one hpow1)
      have hfact : q ^ m - q ^ k = q ^ k * (q ^ (m - k) - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hkm.le]
      rw [hfact] at hdvd
      rcases hr.prime.dvd_mul.mp hdvd with hqpow | hsub
      · exact hr.not_dvd_base (hr.prime.dvd_of_dvd_pow hqpow)
      · exact hr.not_dvd_of_lt (by omega) (by omega) hsub
    rcases hqm_root with hqm_c | hqm_f
    · have hqm_eq_c : lam ^ (q ^ m) = c := sub_eq_zero.mp (by simpa using hqm_c)
      have hqm1_root : p.IsRoot (lam ^ (q ^ (m + 1))) :=
        isRoot_map_pow_card_pow g.val.charpoly hlam_root0 (m + 1)
      rw [hp_fact, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero] at hqm1_root
      have hpow_q_inj : ∀ x y : E, x ^ q = y ^ q → x = y := by
        intro x y hxy
        obtain ⟨k, hp₀, hFcard⟩ := FiniteField.card F (ringChar F)
        have : Fact (ringChar F).Prime := ⟨hp₀⟩
        have : CharP E (ringChar F) := charP_of_injective_algebraMap ι.injective _
        rw [show q = ringChar F ^ (k : ℕ) from hFcard] at hxy
        have hsub : (x - y) ^ (ringChar F ^ (k : ℕ)) = 0 := by
          rw [sub_pow_char_pow, hxy, sub_self]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
      rcases hqm1_root with h1 | h2
      · have heq : lam ^ (q ^ (m + 1)) = lam ^ (q ^ m) := by
          rw [hqm_eq_c]; exact sub_eq_zero.mp (by simpa using h1)
        have hpow1 : lam ^ (q ^ m * (q - 1)) = 1 := by
          have h1' : q ^ (m + 1) = q ^ m + q ^ m * (q - 1) := by
            rw [pow_succ, Nat.mul_sub_left_distrib, mul_one,
              Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ Fintype.card_pos)]
          have hmul : lam ^ (q ^ m) * lam ^ (q ^ m * (q - 1)) = lam ^ (q ^ m) * 1 := by
            rw [← pow_add, ← h1', mul_one, heq]
          exact mul_left_cancel₀ (pow_ne_zero _ hlam_ne) hmul
        have hdvd := dvd_trans hlam_ord (orderOf_dvd_of_pow_eq_one hpow1)
        rcases hr.prime.dvd_mul.mp hdvd with hqpow | hqsub
        · exact absurd (hr.prime.dvd_of_dvd_pow hqpow) hr.not_dvd_base
        · exact absurd (by simpa [pow_one] using hqsub)
            (hr.not_dvd_of_lt (k := 1) (by decide) (by omega))
      · rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h2
        rcases h2 with ⟨j, _, hj⟩
        have heq : lam ^ (q ^ (m + 1)) = lam ^ (q ^ (j : ℕ)) :=
          sub_eq_zero.mp (by simpa using hj)
        by_cases hj0 : (j : ℕ) = 0
        · rw [hj0, pow_zero, pow_one] at heq
          have hpow1 : lam ^ (q ^ (m + 1) - 1) = 1 := by
            have h1' : 1 ≤ q ^ (m + 1) := Nat.one_le_pow _ _ Fintype.card_pos
            have hmul : lam * lam ^ (q ^ (m + 1) - 1) = lam * 1 := by
              rw [← pow_succ', Nat.sub_add_cancel h1', mul_one, heq]
            exact mul_left_cancel₀ hlam_ne hmul
          have hdvd : m ∣ m + 1 :=
            hr.dvd_pow_sub_one_iff_dvd.mp (dvd_trans hlam_ord (orderOf_dvd_of_pow_eq_one hpow1))
          have h1 : m ∣ 1 := (Nat.dvd_add_right (dvd_refl m)).mp hdvd
          have : m ≤ 1 := Nat.le_of_dvd (by decide) h1
          omega
        · by_cases hj1 : (j : ℕ) = 1
          · rw [hj1, pow_one, pow_succ, pow_mul] at heq
            exact hpow_q_inj _ _ heq
          · have hlt : (j : ℕ) < m + 1 := by omega
            have hle : q ^ (j : ℕ) ≤ q ^ (m + 1) := Nat.pow_le_pow_right Fintype.card_pos hlt.le
            have hpow1 : lam ^ (q ^ (m + 1) - q ^ (j : ℕ)) = 1 := by
              have hmul : lam ^ (q ^ (j : ℕ)) * lam ^ (q ^ (m + 1) - q ^ (j : ℕ)) =
                  lam ^ (q ^ (j : ℕ)) * 1 := by
                rw [← pow_add, Nat.add_sub_of_le hle, mul_one, heq]
              exact mul_left_cancel₀ (pow_ne_zero _ hlam_ne) hmul
            have hdvd := dvd_trans hlam_ord (orderOf_dvd_of_pow_eq_one hpow1)
            have hfact : q ^ (m + 1) - q ^ (j : ℕ) =
                q ^ (j : ℕ) * (q ^ (m + 1 - (j : ℕ)) - 1) := by
              rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hlt.le]
            rw [hfact] at hdvd
            rcases hr.prime.dvd_mul.mp hdvd with hqpow | hsub
            · exact absurd (hr.prime.dvd_of_dvd_pow hqpow) hr.not_dvd_base
            · exact absurd hsub (hr.not_dvd_of_lt (by omega) (by omega))
    · rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hqm_f
      rcases hqm_f with ⟨j, _, hj⟩
      have heq : lam ^ (q ^ m) = lam ^ (q ^ (j : ℕ)) := sub_eq_zero.mp (by simpa using hj)
      by_cases hj0 : (j : ℕ) = 0
      · simpa [hj0] using heq
      · exact absurd heq (hnot_pos j (by omega) j.isLt)
  have hprod_roots : c * ∏ j : Fin m, lam ^ (q ^ (j : ℕ)) = 1 := by
    have hcoeff0 : p.coeff 0 = (-1 : E) ^ (m + 1) := by
      rw [Polynomial.coeff_map, charpoly_coeff_zero_SL]; simp
    have hf_coeff0 : f.coeff 0 = (-1 : E) ^ m * ∏ j : Fin m, lam ^ (q ^ (j : ℕ)) := by
      have h1 : f.eval 0 = ∏ j : Fin m, (-lam ^ (q ^ (j : ℕ))) := by
        simp [f, Polynomial.eval_prod]
      rw [Polynomial.coeff_zero_eq_eval_zero, h1, Finset.prod_neg, Finset.card_univ,
        Fintype.card_fin]
    have hp_coeff0 : p.coeff 0 = (-c) * f.coeff 0 := by
      rw [hp_fact, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
        ← Polynomial.coeff_zero_eq_eval_zero]
    have heq0 : (-c) * ((-1 : E) ^ m * ∏ j : Fin m, lam ^ (q ^ (j : ℕ))) = (-1 : E) ^ (m + 1) := by
      rw [← hf_coeff0, ← hp_coeff0, hcoeff0]
    have hneg1 : (-1 : E) ^ (m + 1) = (-1 : E) * (-1 : E) ^ m := pow_succ' _ _
    have hmul_eq : (-1 : E) ^ (m + 1) * (c * ∏ j : Fin m, lam ^ (q ^ (j : ℕ))) =
        (-1 : E) ^ (m + 1) * 1 := by
      calc (-1 : E) ^ (m + 1) * (c * ∏ j : Fin m, lam ^ (q ^ (j : ℕ)))
          = (-c) * ((-1 : E) ^ m * ∏ j : Fin m, lam ^ (q ^ (j : ℕ))) := by rw [hneg1]; ring
        _ = (-1 : E) ^ (m + 1) * 1 := by rw [heq0, mul_one]
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hmul_eq
  have hprod_f_fix : (∏ j : Fin m, lam ^ (q ^ (j : ℕ))) ^ q =
      ∏ j : Fin m, lam ^ (q ^ (j : ℕ)) := by
    rw [← Finset.prod_pow]
    have hshift : ∀ j : Fin m, (lam ^ (q ^ (j : ℕ))) ^ q = lam ^ (q ^ ((j : ℕ) + 1)) := fun j ↦ by
      rw [← pow_mul, ← pow_succ]
    simp_rw [hshift]
    let e : Fin m ≃ Fin m :=
      { toFun := fun j ↦ ⟨((j : ℕ) + 1) % m, Nat.mod_lt _ (by omega)⟩
        invFun := fun j ↦ ⟨((j : ℕ) + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩
        left_inv := fun j ↦ Fin.ext (by
          change (((j : ℕ) + 1) % m + (m - 1)) % m = (j : ℕ)
          have hj := j.isLt
          have h1 : (((j : ℕ) + 1) % m + (m - 1)) % m = ((j : ℕ) + m) % m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show (j : ℕ) + 1 + (m - 1) = j + m by omega]
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj])
        right_inv := fun j ↦ Fin.ext (by
          change (((j : ℕ) + (m - 1)) % m + 1) % m = (j : ℕ)
          have hj := j.isLt
          have h1 : (((j : ℕ) + (m - 1)) % m + 1) % m = ((j : ℕ) + m) % m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show (j : ℕ) + (m - 1) + 1 = j + m by omega]
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]) }
    refine Fintype.prod_equiv e _ (fun j ↦ lam ^ (q ^ (j : ℕ))) fun j ↦ ?_
    by_cases hlast : (j : ℕ) + 1 = m
    · have hej : (e j : ℕ) = 0 := by simp [e, hlast]
      rw [hlast, hej, pow_zero, pow_one, hlam_qm]
    · have hlt : (j : ℕ) + 1 < m := by omega
      have hej : (e j : ℕ) = (j : ℕ) + 1 := by simp [e, Nat.mod_eq_of_lt hlt]
      rw [hej]
  have hcq : c ^ q = c := by
    have h1 := congr_arg (· ^ q) hprod_roots
    rw [mul_pow, one_pow, hprod_f_fix] at h1
    have hprod_ne : (∏ j : Fin m, lam ^ (q ^ (j : ℕ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ hlam_ne
    exact mul_right_cancel₀ hprod_ne (h1.trans hprod_roots.symm)
  have hc_pow : c ^ (q - 1) = 1 := by
    have hq1 : 1 ≤ q := Fintype.card_pos
    have hmul : c * c ^ (q - 1) = c * 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hq1, mul_one, hcq]
    exact mul_left_cancel₀ hc_ne hmul
  have hc_ne_orbit : ∀ j : Fin m, c ≠ lam ^ (q ^ (j : ℕ)) := by
    intro j heq
    have hpow1 : (lam ^ (q ^ (j : ℕ))) ^ (q - 1) = 1 := heq ▸ hc_pow
    rw [← pow_mul] at hpow1
    have hdvd : r ∣ q ^ (j : ℕ) * (q - 1) :=
      dvd_trans hlam_ord (orderOf_dvd_of_pow_eq_one hpow1)
    rcases hr.prime.dvd_mul.mp hdvd with hqpow | hsub
    · exact hr.not_dvd_base (hr.prime.dvd_of_dvd_pow hqpow)
    · exact hr.not_dvd_of_lt (k := 1) (by decide) (by omega) (by simpa [pow_one] using hsub)
  exact ⟨c, hc_ne, hp_fact, hc_pow, hc_ne_orbit⟩

/-- If the characteristic polynomial of $g \in \mathrm{SL}_{m+1}(F)$ factors over $E/F$ into
pairwise distinct linear factors $(X - c) \prod_{j=0}^{m-1} (X - r_j)$ whose roots all satisfy
$c^K = 1$ and $r_j^K = 1$, then $g^K = 1$ by Cayley–Hamilton. -/
theorem pow_eq_one_of_charpoly_prod_linear {m : ℕ} {F E : Type*} [Field F] [Field E]
    [Algebra F E] (g : SpecialLinearGroup (Fin (m + 1)) F)
    {c : E} {r : Fin m → E}
    (hp : g.val.charpoly.map (algebraMap F E) = (X - C c) * ∏ j : Fin m, (X - C (r j)))
    (hr_inj : Function.Injective r) (hc_ne : ∀ j : Fin m, c ≠ r j)
    {K : ℕ} (hcK : c ^ K = 1) (hrK : ∀ j : Fin m, (r j) ^ K = 1) :
    g ^ K = 1 := by
  set ι := algebraMap F E
  set A : Matrix (Fin (m + 1)) (Fin (m + 1)) E := g.val.map ι
  have hp_dvd : g.val.charpoly.map ι ∣ (X ^ K - 1 : E[X]) := by
    rw [hp]
    have hprod_dvd : (∏ j : Fin m, (X - C (r j))) ∣ (X ^ K - 1 : E[X]) :=
      Finset.prod_dvd_of_coprime
        (fun i _ j _ hij ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (sub_ne_zero.mpr (fun h ↦ hij (hr_inj h))).isUnit)
        (fun j _ ↦ Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot, hrK j]))
    have hc_dvd : X - C c ∣ (X ^ K - 1 : E[X]) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot, hcK])
    have hcop : IsCoprime (X - C c) (∏ j : Fin m, (X - C (r j))) :=
      IsCoprime.prod_right fun j _ ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr (hc_ne j)).isUnit
    exact hcop.mul_dvd hc_dvd hprod_dvd
  have hA_aeval : aeval A (g.val.charpoly.map ι) = 0 := by
    rw [show g.val.charpoly.map ι = A.charpoly from (Matrix.charpoly_map g.val ι).symm]
    exact Matrix.aeval_self_charpoly A
  have hAK : A ^ K = 1 := by
    rcases hp_dvd with ⟨q, hq⟩
    have h := congr_arg (aeval A) hq
    rw [map_mul, hA_aeval, zero_mul] at h
    exact sub_eq_zero.mp (by simpa using h)
  apply Subtype.ext
  apply Matrix.map_injective ι.injective
  change (g ^ K).val.map ι = (1 : SpecialLinearGroup (Fin (m + 1)) F).val.map ι
  rw [SpecialLinearGroup.coe_pow, SpecialLinearGroup.coe_one,
    Matrix.map_one ι (map_zero _) (map_one _)]
  have hmap_pow : ∀ t : ℕ, (g.val ^ t).map ι = A ^ t := fun t ↦ by
    induction t with
    | zero => simp [Matrix.map_one]
    | succ t iht => rw [pow_succ, pow_succ, Matrix.map_mul, iht]
  rw [hmap_pow K]
  exact hAK

/-- Over a finite field $F$ of square order $|F| = q_0^2$, any nontrivial involutive field
automorphism $\sigma \in \mathrm{Aut}(F)$ equals the Frobenius map $x \mapsto x^{q_0}$. -/
theorem ringAut_eq_pow_of_card_sq {F : Type*} [Field F] [Fintype F] {q₀ : ℕ}
    (hq : Fintype.card F = q₀ ^ 2) {σ : RingAut F} (hσ_ne : σ ≠ 1) (hσ_sq : σ * σ = 1)
    (x : F) : σ x = x ^ q₀ := by
  classical
  have hq0_ge2 : 2 ≤ q₀ := by
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    by_contra hlt; push Not at hlt
    interval_cases q₀ <;> simp_all
  obtain ⟨k, hp₀, hFcard⟩ := FiniteField.card F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp₀⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, q₀ = ringChar F ^ j₀ := by
    have hq_eq : q₀ ^ 2 = ringChar F ^ (k : ℕ) := hq.symm.trans hFcard
    obtain ⟨j₀, _, hj₀⟩ := (Nat.dvd_prime_pow hp₀).mp ⟨q₀, by rw [← sq, hq_eq]⟩
    exact ⟨j₀, hj₀⟩
  let K : Subfield F :=
    { carrier := {y : F | σ y = y}
      mul_mem' := fun {a b} ha hb ↦ by change σ (a * b) = a * b; rw [map_mul, ha, hb]
      one_mem' := map_one σ
      add_mem' := fun {a b} ha hb ↦ by change σ (a + b) = a + b; rw [map_add, ha, hb]
      zero_mem' := map_zero σ
      neg_mem' := fun {a} ha ↦ by change σ (-a) = -a; rw [map_neg, ha]
      inv_mem' := fun {a} ha ↦ by change σ a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
  have hK_card : Fintype.card K = q₀ := by
    have hdim : Module.finrank K F = 2 := by
      have hex : ∃ α : F, σ α ≠ α := by
        by_contra hall; push Not at hall
        exact hσ_ne (RingEquiv.ext hall)
      rcases hex with ⟨α, hα⟩
      have hspan : Submodule.span K ({(1 : F), α} : Set F) = ⊤ := by
        rw [eq_top_iff]
        intro y _
        let c : F := (y - σ y) / (α - σ α)
        have hαsub : α - σ α ≠ 0 := sub_ne_zero.mpr hα.symm
        have hσσ : ∀ z : F, σ (σ z) = z := fun z ↦ by
          simpa using RingEquiv.congr_fun hσ_sq z
        have hcK : c ∈ K := by
          change σ ((y - σ y) / (α - σ α)) = (y - σ y) / (α - σ α)
          rw [map_div₀, map_sub, map_sub, hσσ y, hσσ α,
            ← neg_sub y (σ y), ← neg_sub α (σ α), neg_div_neg_eq]
        let b : F := y - c * α
        have hbK : b ∈ K := by
          change σ (y - c * α) = y - c * α
          rw [map_sub, map_mul, show σ c = c from hcK]
          have hcα : c * (α - σ α) = y - σ y := div_mul_cancel₀ _ hαsub
          linear_combination hcα
        have hy_eq : y = (⟨b, hbK⟩ : K) • (1 : F) + (⟨c, hcK⟩ : K) • α := by
          change y = b * 1 + c * α
          simp [b]
        rw [hy_eq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hind : LinearIndependent K ![(1 : F), α] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc' : (c 0 : F) + (c 1 : F) * α = 0 := by
          have h := hc
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Algebra.smul_def, mul_one] at h
          exact h
        have hσc := congr_arg σ hc'
        rw [map_add, map_mul, map_zero, (c 0).2, (c 1).2] at hσc
        have hdiff : (c 1 : F) * (α - σ α) = 0 := by linear_combination hc' - hσc
        have hc1 : c 1 = 0 := Subtype.ext ((mul_eq_zero.mp hdiff).resolve_right
          (sub_ne_zero.mpr hα.symm))
        have hc0 : c 0 = 0 := Subtype.ext (by simpa [hc1] using hc')
        intro j; fin_cases j <;> assumption
      let b : Module.Basis (Fin 2) K F := Module.Basis.mk hind (by
        rw [show Set.range ![(1 : F), α] = {(1 : F), α} by ext z; simp [or_comm], hspan])
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have hcard_eq : Fintype.card F = Fintype.card K ^ Module.finrank K F :=
      Module.card_eq_pow_finrank (K := K) (V := F)
    rw [hdim] at hcard_eq
    have : Fintype.card K ^ 2 = q₀ ^ 2 := hcard_eq.symm.trans hq
    nlinarith
  have hXne : (X ^ q₀ - X : F[X]) ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun p : F[X] ↦ p.coeff q₀) h0
    have hq0_ne1 : (1 : ℕ) ≠ q₀ := by omega
    simp [Polynomial.coeff_X, hq0_ne1] at h1
  have hK_pow : ∀ y : F, y ∈ K ↔ y ^ q₀ = y := by
    have hfwd : ∀ y : F, y ∈ K → y ^ q₀ = y := fun y hy ↦ by
      have h := FiniteField.pow_card (⟨y, hy⟩ : K)
      rw [hK_card] at h
      exact congr_arg Subtype.val h
    have hroots_card : ((X ^ q₀ - X : F[X]).roots.toFinset).card ≤ q₀ := by
      calc (X ^ q₀ - X : F[X]).roots.toFinset.card
          ≤ (X ^ q₀ - X : F[X]).roots.card := Multiset.toFinset_card_le _
        _ ≤ (X ^ q₀ - X : F[X]).natDegree := Polynomial.card_roots' _
        _ ≤ q₀ := by
          calc (X ^ q₀ - X : F[X]).natDegree
              ≤ max (X ^ q₀ : F[X]).natDegree (X : F[X]).natDegree :=
                Polynomial.natDegree_sub_le _ _
            _ ≤ q₀ := by simp; omega
    let sK : Finset F := Finset.univ.image (Subtype.val : K → F)
    have hsK_card : sK.card = q₀ := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, hK_card]
    have hsK_sub : sK ⊆ (X ^ q₀ - X : F[X]).roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨z, hz⟩, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hXne]
      simp [Polynomial.IsRoot, hfwd z hz]
    have hsK_eq : sK = (X ^ q₀ - X : F[X]).roots.toFinset :=
      Finset.eq_of_subset_of_card_le hsK_sub (by omega)
    intro y
    refine ⟨hfwd y, fun hy ↦ ?_⟩
    have hmem : y ∈ (X ^ q₀ - X : F[X]).roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hXne]
      simp [Polynomial.IsRoot, hy]
    rw [← hsK_eq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨z, hz⟩, _, rfl⟩
    exact hz
  by_cases hxK : x ∈ K
  · exact (hxK : σ x = x).trans ((hK_pow x).mp hxK).symm
  · have htr : x + σ x ∈ K := by
      change σ (x + σ x) = x + σ x
      rw [map_add, show σ (σ x) = x from by simpa using RingEquiv.congr_fun hσ_sq x, add_comm]
    have hnm : x * σ x ∈ K := by
      change σ (x * σ x) = x * σ x
      rw [map_mul, show σ (σ x) = x from by simpa using RingEquiv.congr_fun hσ_sq x, mul_comm]
    have htr_p : (x + σ x) ^ q₀ = x + σ x := (hK_pow _).mp htr
    have hnm_p : (x * σ x) ^ q₀ = x * σ x := (hK_pow _).mp hnm
    have hq₀_pow : (x ^ q₀ - x) * (x ^ q₀ - σ x) = 0 := by
      have hpoly : x ^ 2 - (x + σ x) * x + x * σ x = 0 := by ring
      have h1 := congr_arg (· ^ q₀) hpoly
      rw [zero_pow (by omega), hj₀, add_pow_char_pow, sub_pow_char_pow, ← hj₀, mul_pow,
        htr_p, hnm_p,
        show (x ^ 2) ^ q₀ = (x ^ q₀) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]] at h1
      linear_combination h1
    have hne : x ^ q₀ - x ≠ 0 := sub_ne_zero.mpr (mt (hK_pow x).mpr hxK)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hq₀_pow).resolve_left hne)).symm

private lemma polarMatrix_isUnit_and_similitude {n : ℕ} {F : Type*} [Field F]
    (g : SpecialLinearGroup (Fin n) F) (Q : QuadraticForm F (Fin n → F))
    (hQ : ∀ u, (∀ v, QuadraticMap.polar ⇑Q u v = 0) → u = 0)
    (μ : Fˣ) (hμ : ∀ v, Q (g.val *ᵥ v) = (μ : F) * Q v) :
    ∃ B : Matrix (Fin n) (Fin n) F, B.det ≠ 0 ∧ g.valᵀ * B * g.val = (μ : F) • B := by
  classical
  let B : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun i j ↦ QuadraticMap.polar ⇑Q (Pi.single i 1) (Pi.single j 1)
  have hB_polar : ∀ u v : Fin n → F, dotProduct u (B *ᵥ v) = QuadraticMap.polar ⇑Q u v := by
    intro u v
    let P : LinearMap.BilinForm F (Fin n → F) := QuadraticMap.polarBilin Q
    have hP : ∀ x y, P x y = QuadraticMap.polar ⇑Q x y := fun _ _ ↦ rfl
    have hu : u = ∑ i : Fin n, u i • Pi.single i (1 : F) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : F) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    calc dotProduct u (B *ᵥ v)
        = ∑ i : Fin n, ∑ j : Fin n, u i * (B i j * v j) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ = ∑ j : Fin n, v j * ∑ i : Fin n, u i * P (Pi.single i 1) (Pi.single j 1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [B, Matrix.of_apply, hP]; ring
      _ = P (∑ i : Fin n, u i • Pi.single i (1 : F)) (∑ j : Fin n, v j • Pi.single j (1 : F)) := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = QuadraticMap.polar ⇑Q u v := by rw [← hu, ← hv, hP]
  have hB_det : B.det ≠ 0 := by
    intro hdet0
    obtain ⟨u, hu0, hBu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hrad : ∀ v, QuadraticMap.polar ⇑Q u v = 0 := fun v ↦ by
      rw [← hB_polar]
      have hsym : dotProduct u (B *ᵥ v) = dotProduct v (B *ᵥ u) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hBij : B j i = B i j := by simp [B, QuadraticMap.polar_comm]
        rw [hBij]; ring
      rw [hsym, hBu, dotProduct_zero]
    exact hu0 (hQ u hrad)
  have hsimMat : g.valᵀ * B * g.val = (μ : F) • B := by
    have hpolar_sim : ∀ u v : Fin n → F,
        QuadraticMap.polar ⇑Q (g.val *ᵥ u) (g.val *ᵥ v) =
          (μ : F) * QuadraticMap.polar ⇑Q u v := fun u v ↦ by
      simp only [QuadraticMap.polar, ← Matrix.mulVec_add, hμ]; ring
    ext i j
    have h1 := hpolar_sim (Pi.single i 1) (Pi.single j 1)
    rw [← hB_polar, ← hB_polar] at h1
    have hlhs : dotProduct (g.val *ᵥ Pi.single i 1) (B *ᵥ (g.val *ᵥ Pi.single j 1)) =
        (g.valᵀ * B * g.val) i j := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    have hrhs : (μ : F) * dotProduct (Pi.single i 1) (B *ᵥ Pi.single j 1) = ((μ : F) • B) i j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    exact hlhs.symm.trans (h1.trans hrhs)
  exact ⟨B, hB_det, hsimMat⟩

private lemma isRoot_charpoly_mul_inv_of_similitude {n : ℕ} {E : Type*} [Field E]
    {A Aφ B : Matrix (Fin n) (Fin n) E} (hB : IsUnit B) {μ lam : E} (hlam_ne : lam ≠ 0)
    (hsim : Aφᵀ * B * A = μ • B) (hlam_root : A.charpoly.IsRoot lam) :
    Aφ.charpoly.IsRoot (μ * lam⁻¹) := by
  have heig : Module.End.HasEigenvalue A.toLin' lam :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly A.toLin' lam).mpr
      (by rwa [Matrix.charpoly_toLin'])
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hAv : A *ᵥ v = lam • v := hv.apply_eq_smul
  have hBv_ne : B *ᵥ v ≠ 0 := fun h0 ↦ hv.2 (by
    have h1 := congr_arg (hB.unit⁻¹.val *ᵥ ·) h0
    have hinv : hB.unit⁻¹.val * B = 1 := hB.unit.inv_val
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1)
  have hAφT_eig : Aφᵀ *ᵥ (B *ᵥ v) = (μ * lam⁻¹) • (B *ᵥ v) := by
    have h1 : (Aφᵀ * B * A) *ᵥ v = (μ • B) *ᵥ v := congr_arg (· *ᵥ v) hsim
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAv,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.smul_mulVec] at h1
    have h2 := congr_arg (lam⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul, smul_smul, mul_comm lam⁻¹] at h2
    exact h2
  have hroot_AφT : Aφᵀ.charpoly.IsRoot (μ * lam⁻¹) := by
    have hhas : Module.End.HasEigenvalue Aφᵀ.toLin' (μ * lam⁻¹) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨by
        rw [Module.End.mem_eigenspace_iff]; exact hAφT_eig, hBv_ne⟩
    rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin'] at hhas
  rwa [Matrix.charpoly_transpose] at hroot_AφT

/-- **Orthogonal-Similitude Order Divisibility Bound**: for $k \ge 1$ over a finite field $F$ of
order $q = |F|$, if $g \in \mathrm{SL}_{2k+1}(F)$ acts as a similitude of a quadratic form $Q$
whose polar bilinear form has trivial radical, and if a Zsigmondy prime $r$ for $(q, 2k)$ divides
$\mathrm{ord}(g)$, then $\mathrm{ord}(g) \mid (q^k + 1)(q - 1)$. -/
theorem orderOf_dvd_of_preservesQuadraticForm {k r : ℕ} (hk : 1 ≤ k)
    {F : Type*} [Field F] [Fintype F]
    (g : SpecialLinearGroup (Fin (2 * k + 1)) F)
    (Q : QuadraticForm F (Fin (2 * k + 1) → F))
    (hQ : ∀ u, (∀ v, QuadraticMap.polar ⇑Q u v = 0) → u = 0)
    (μ : Fˣ) (hμ : ∀ v, Q (g.val *ᵥ v) = (μ : F) * Q v)
    (hr : Nat.IsZsigmondyPrime (Fintype.card F) (2 * k) r)
    (hr_ord : r ∣ orderOf g) :
    orderOf g ∣ (Fintype.card F ^ k + 1) * (Fintype.card F - 1) := by
  classical
  set q := Fintype.card F
  obtain ⟨B, hB_det, hsimMat⟩ := polarMatrix_isUnit_and_similitude g Q hQ μ hμ
  let E := g.val.charpoly.SplittingField
  let ι : F →+* E := algebraMap F E
  have hsplit : (g.val.charpoly.map ι).Splits := Polynomial.SplittingField.splits g.val.charpoly
  obtain ⟨lam, hlam_ne, hlam_root, hlam_ord, horbit_root, horbit_inj⟩ :=
    exists_zsigmondy_eigenvalue g hr hsplit hr_ord
  obtain ⟨c, hc_ne, hp_fact, hc_pow, hc_ne_orbit⟩ :=
    charpoly_factor_of_zsigmondy_orbit (by omega) g hr hlam_ne hlam_ord horbit_root horbit_inj
  have hmul_root : (g.val.charpoly.map ι).IsRoot (ι (μ : F) * lam⁻¹) := by
    let A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) E := g.val.map ι
    let BE : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) E := B.map ι
    have hBE_det : BE.det ≠ 0 := by
      rw [show BE.det = ι B.det from (RingHom.map_det ι B).symm]
      exact fun h ↦ hB_det (ι.injective (by simpa using h))
    have hBE_unit : IsUnit BE := Matrix.isUnit_iff_isUnit_det BE |>.mpr hBE_det.isUnit
    have hA_sim : Aᵀ * BE * A = ι (μ : F) • BE := by
      have h := congr_arg (Matrix.map · ι) hsimMat
      have hA_lhs : (g.valᵀ * B * g.val).map ι = Aᵀ * BE * A := by
        rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
      have hA_rhs : ((μ : F) • B).map ι = ι (μ : F) • BE := by
        ext i j; simp [BE]
      exact hA_lhs.symm.trans (h.trans hA_rhs)
    have hcp : A.charpoly = g.val.charpoly.map ι := Matrix.charpoly_map g.val ι
    rw [← hcp]
    exact isRoot_charpoly_mul_inv_of_similitude hBE_unit hlam_ne hA_sim (hcp.symm ▸ hlam_root)
  rw [hp_fact, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero] at hmul_root
  have hlam_pow : lam ^ ((q ^ k + 1) * (q - 1)) = 1 := by
    have hμ_pow : (ι (μ : F)) ^ (q - 1) = 1 := by
      rw [← map_pow, FiniteField.pow_card_sub_one_eq_one (μ : F) μ.ne_zero, map_one]
    rcases hmul_root with hc_eq | hf_eq
    · have heq : ι (μ : F) * lam⁻¹ = c := sub_eq_zero.mp (by simpa using hc_eq)
      have hlam_eq : lam = ι (μ : F) * c⁻¹ := by
        have h1 : ι (μ : F) = c * lam := by
          have := congr_arg (· * lam) heq
          simpa [hlam_ne, mul_assoc] using this
        have h2 := congr_arg (c⁻¹ * ·) h1
        rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul, mul_comm c⁻¹] at h2
        exact h2.symm
      have hlam_q1 : lam ^ (q - 1) = 1 := by
        rw [hlam_eq, mul_pow, inv_pow, hμ_pow, hc_pow, inv_one, mul_one]
      have hdvd : r ∣ q - 1 := dvd_trans hlam_ord (orderOf_dvd_of_pow_eq_one hlam_q1)
      exact absurd (by simpa [pow_one] using hdvd)
        (hr.not_dvd_of_lt (k := 1) (by decide) (by omega))
    · rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hf_eq
      rcases hf_eq with ⟨j, _, hj⟩
      have heq : ι (μ : F) * lam⁻¹ = lam ^ (q ^ (j : ℕ)) := sub_eq_zero.mp (by simpa using hj)
      have hlam_prod : lam ^ (q ^ (j : ℕ) + 1) = ι (μ : F) := by
        rw [pow_succ, ← heq, mul_assoc, inv_mul_cancel₀ hlam_ne, mul_one]
      have hlam_jpow : lam ^ ((q ^ (j : ℕ) + 1) * (q - 1)) = 1 := by
        rw [pow_mul, hlam_prod, hμ_pow]
      have hdvd : r ∣ (q ^ (j : ℕ) + 1) * (q - 1) :=
        dvd_trans hlam_ord (orderOf_dvd_of_pow_eq_one hlam_jpow)
      have hj_dvd : r ∣ q ^ (j : ℕ) + 1 := by
        rcases hr.prime.dvd_mul.mp hdvd with h1 | h2
        · exact h1
        · exact absurd (by simpa [pow_one] using h2)
            (hr.not_dvd_of_lt (k := 1) (by decide) (by omega))
      have hjk : (j : ℕ) = k := by
        have hjlt := j.isLt
        by_cases hj0 : (j : ℕ) = 0
        · rw [hj0, pow_zero] at hj_dvd
          exact absurd hj_dvd (zsigmondy_not_dvd_two (by omega) hr)
        · by_cases hltk : (j : ℕ) < k
          · exact absurd hj_dvd (zsigmondy_not_dvd_pow_add_one hr (by omega) (by omega))
          · by_cases hgtk : k < (j : ℕ)
            · have h2j : r ∣ q ^ (2 * (j : ℕ)) - 1 := by
                have h1 : 1 ≤ q ^ (j : ℕ) := Nat.one_le_pow _ _ Fintype.card_pos
                have hsq : q ^ (2 * (j : ℕ)) - 1 = (q ^ (j : ℕ) - 1) * (q ^ (j : ℕ) + 1) := by
                  zify [h1, Nat.one_le_pow (2 * (j : ℕ)) q Fintype.card_pos]; rw [pow_mul']; ring
                exact hsq ▸ dvd_mul_of_dvd_right hj_dvd _
              have h2k_dvd : 2 * k ∣ 2 * (j : ℕ) := hr.dvd_pow_sub_one_iff_dvd.mp h2j
              have hkj : k ∣ (j : ℕ) := Nat.dvd_of_mul_dvd_mul_left (by decide) h2k_dvd
              rcases hkj with ⟨t, ht⟩
              rcases Nat.lt_trichotomy t 1 with ht0 | rfl | ht2
              · have ht' : t = 0 := by omega
                rw [ht', mul_zero] at ht
                omega
              · rw [mul_one] at ht
                omega
              · have : 2 * k ≤ k * t := by nlinarith
                omega
            · omega
      rwa [hjk] at hlam_jpow
  have hcK : c ^ ((q ^ k + 1) * (q - 1)) = 1 := by
    have hmul : (q ^ k + 1) * (q - 1) = (Fintype.card F - 1) * (q ^ k + 1) := Nat.mul_comm _ _
    rw [hmul, pow_mul, hc_pow, one_pow]
  have hg_pow : g ^ ((q ^ k + 1) * (q - 1)) = 1 :=
    pow_eq_one_of_charpoly_prod_linear g hp_fact horbit_inj hc_ne_orbit hcK
      (fun j ↦ by rw [← pow_mul, mul_comm (q ^ (j : ℕ)), pow_mul, hlam_pow, one_pow])
  exact orderOf_dvd_of_pow_eq_one hg_pow

/-- Subgroup wrapper for `orderOf_dvd_of_preservesQuadraticForm`: if $k \ge 1$ and
$M \le \mathrm{SL}_{2k+1}(F)$ preserves a nondegenerate quadratic form up to scalar, then any
element $g \in M$ whose order is divisible by a Zsigmondy prime $r$ for $(|F|, 2k)$ satisfies
$\mathrm{ord}(g) \mid (|F|^k + 1)(|F| - 1)$. -/
theorem orderOf_dvd_of_subgroup_preservesQuadraticForm {k r : ℕ} (hk : 1 ≤ k)
    {F : Type*} [Field F] [Fintype F]
    {M : Subgroup (SpecialLinearGroup (Fin (2 * k + 1)) F)}
    (hQ : PreservesNondegenerateQuadraticFormUpToScalar M)
    {g : SpecialLinearGroup (Fin (2 * k + 1)) F} (hg : g ∈ M)
    (hr : Nat.IsZsigmondyPrime (Fintype.card F) (2 * k) r)
    (hr_ord : r ∣ orderOf g) :
    orderOf g ∣ (Fintype.card F ^ k + 1) * (Fintype.card F - 1) := by
  rcases hQ with ⟨Q, hQnondeg, hQsim⟩
  rcases hQsim g hg with ⟨μ, hμ⟩
  exact orderOf_dvd_of_preservesQuadraticForm hk g Q hQnondeg μ hμ hr hr_ord

/-- For $k \ge 2$ over a finite field $F$ with $(|F|, k) \ne (2, 3)$, no element
$g \in \mathrm{SL}_{2k+1}(F)$ acting as a similitude of a quadratic form with nondegenerate
polar form has order $|F|^{2k} - 1$. -/
theorem not_orderOf_eq_pow_sub_one_of_preservesQuadraticForm {k : ℕ} (hk : 2 ≤ k)
    {F : Type*} [Field F] [Fintype F]
    (hnot : ¬ (Fintype.card F = 2 ∧ k = 3))
    (g : SpecialLinearGroup (Fin (2 * k + 1)) F)
    (Q : QuadraticForm F (Fin (2 * k + 1) → F))
    (hQ : ∀ u, (∀ v, QuadraticMap.polar ⇑Q u v = 0) → u = 0)
    (μ : Fˣ) (hμ : ∀ v, Q (g.val *ᵥ v) = (μ : F) * Q v) :
    orderOf g ≠ Fintype.card F ^ (2 * k) - 1 := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hex : ¬ Nat.IsZsigmondyException q (2 * k) := by
    rw [Nat.isZsigmondyException_iff]
    omega
  obtain ⟨r, hr⟩ := Nat.exists_isZsigmondyPrime_of_not_isZsigmondyException
    (by omega) (by omega) hex
  intro hord
  have hr_ord : r ∣ orderOf g := hord.symm ▸ hr.dvd
  have hdiv : q ^ (2 * k) - 1 ∣ (q ^ k + 1) * (q - 1) :=
    hord ▸ orderOf_dvd_of_preservesQuadraticForm (by omega) g Q hQ μ hμ hr hr_ord
  have hqk : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
  have hq2k : 1 ≤ q ^ (2 * k) := Nat.one_le_pow (2 * k) q (by omega)
  have hfact : q ^ (2 * k) - 1 = (q ^ k + 1) * (q ^ k - 1) := by
    zify [hqk, hq2k]; rw [pow_mul]; ring
  have hqk_gt : q < q ^ k := by
    calc q = q ^ 1 := (pow_one q).symm
      _ < q ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
  have hlt : (q ^ k + 1) * (q - 1) < q ^ (2 * k) - 1 := by
    rw [hfact]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have hpos : 0 < (q ^ k + 1) * (q - 1) := by
    have : 0 < q - 1 := by omega
    positivity
  exact absurd (Nat.le_of_dvd hpos hdiv) (by omega)

/-- Over a finite field $F$ of odd order $q = |F|$, a subgroup $M \le \mathrm{SL}_9(F)$
preserving a nondegenerate quadratic form up to scalar contains no element of reduced Zsigmondy
order $q^8 - 1$ (or $(q^8 - 1)/2$ when $q \in \{3, 7\}$). -/
theorem not_orderOf_eq_reduced_eight_of_preservesQuadraticForm {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F))
    {M : Subgroup (SpecialLinearGroup (Fin 9) F)}
    (hQ : PreservesNondegenerateQuadraticFormUpToScalar M)
    {g : SpecialLinearGroup (Fin 9) F} (hg : g ∈ M) :
    orderOf g ≠ (if Fintype.card F = 3 ∨ Fintype.card F = 7 then
      (Fintype.card F ^ 8 - 1) / 2 else Fintype.card F ^ 8 - 1) := by
  set q := Fintype.card F
  have hq3 : 3 ≤ q := by
    have h1 : 1 < q := Fintype.one_lt_card
    rcases hodd with ⟨k, hk⟩
    omega
  intro hord
  obtain ⟨r, hr⟩ := exists_zsigmondy_pow_eight (by omega : 2 ≤ q)
  have hr_ord : r ∣ orderOf g := hord.symm ▸ zsigmondy_dvd_reduced_eight hr
  have hdiv :=
    orderOf_dvd_of_subgroup_preservesQuadraticForm (k := 4) (by decide) hQ hg hr hr_ord
  rw [hord] at hdiv
  change (if q = 3 ∨ q = 7 then (q ^ 8 - 1) / 2 else q ^ 8 - 1) ∣ (q ^ 4 + 1) * (q - 1) at hdiv
  split_ifs at hdiv with hq37
  · rcases hq37 with h3 | h7
    · rw [h3] at hdiv; exact absurd hdiv (by decide)
    · rw [h7] at hdiv; exact absurd hdiv (by decide)
  · have hq4 : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
    have hq8 : 1 ≤ q ^ 8 := Nat.one_le_pow 8 q (by omega)
    have hfact : q ^ 8 - 1 = (q ^ 4 + 1) * (q ^ 4 - 1) := by
      zify [hq4, hq8]; ring
    have hq4_gt : q < q ^ 4 := by
      calc q = q ^ 1 := (pow_one q).symm
        _ < q ^ 4 := Nat.pow_lt_pow_right (by omega) (by decide)
    have hlt : (q ^ 4 + 1) * (q - 1) < q ^ 8 - 1 := by
      rw [hfact]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    have hpos : 0 < (q ^ 4 + 1) * (q - 1) := by
      have : 0 < q - 1 := by omega
      positivity
    exact absurd (Nat.le_of_dvd hpos hdiv) (by omega)

/-- **Unitary-Similitude Order Divisibility Bound**: for odd $m \ge 3$ over a finite field $F$ of
square order $|F| = q_0^2$, if $g \in \mathrm{SL}_{m+1}(F)$ satisfies
$(g^\top)^\sigma H g = \mu H$ for a nontrivial involutive $\sigma \in \mathrm{Aut}(F)$, an
invertible matrix $H \in \mathrm{GL}_{m+1}(F)$ (in particular, a nondegenerate $\sigma$-Hermitian
form), and a $\sigma$-fixed scalar $\mu \in F^\times$, and if a Zsigmondy prime $r$ for
$(q_0^2, m)$ divides $\mathrm{ord}(g)$, then $\mathrm{ord}(g) \mid (q_0^m + 1)(q_0 - 1)$. -/
theorem orderOf_dvd_of_preservesHermitianForm {m q₀ r : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m)
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = q₀ ^ 2)
    (g : SpecialLinearGroup (Fin (m + 1)) F)
    (σ : RingAut F) (hσ_ne : σ ≠ 1) (hσ_sq : σ * σ = 1)
    (H : GL (Fin (m + 1)) F) (μ : Fˣ) (hμ_fix : σ (μ : F) = (μ : F))
    (hsim : (g.valᵀ).map σ.toRingHom * H.val * g.val = (μ : F) • H.val)
    (hr : Nat.IsZsigmondyPrime (q₀ ^ 2) m r) (hr_ord : r ∣ orderOf g) :
    orderOf g ∣ (q₀ ^ m + 1) * (q₀ - 1) := by
  classical
  set q := Fintype.card F
  have hq0_ge2 : 2 ≤ q₀ := by
    have h1 : 1 < q := Fintype.one_lt_card
    by_contra hlt; push Not at hlt
    interval_cases q₀ <;> simp_all
  have hr' : Nat.IsZsigmondyPrime q m r := hq ▸ hr
  obtain ⟨k, hp₀, hFcard⟩ := FiniteField.card F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp₀⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, q₀ = ringChar F ^ j₀ := by
    have hq_eq : q₀ ^ 2 = ringChar F ^ (k : ℕ) := hq.symm.trans hFcard
    obtain ⟨j₀, _, hj₀⟩ := (Nat.dvd_prime_pow hp₀).mp ⟨q₀, by rw [← sq, hq_eq]⟩
    exact ⟨j₀, hj₀⟩
  have hσ_eq : ∀ x : F, σ x = x ^ q₀ := fun x ↦ ringAut_eq_pow_of_card_sq hq hσ_ne hσ_sq x
  let E := g.val.charpoly.SplittingField
  let ι : F →+* E := algebraMap F E
  have : CharP E (ringChar F) := charP_of_injective_algebraMap ι.injective _
  have hsplit : (g.val.charpoly.map ι).Splits := Polynomial.SplittingField.splits g.val.charpoly
  obtain ⟨lam, hlam_ne, hlam_root, hlam_ord, horbit_root, horbit_inj⟩ :=
    exists_zsigmondy_eigenvalue g hr' hsplit hr_ord
  obtain ⟨c, hc_ne, hp_fact, hc_pow, hc_ne_orbit⟩ :=
    charpoly_factor_of_zsigmondy_orbit (by omega) g hr' hlam_ne hlam_ord horbit_root horbit_inj
  have hmul_root : (g.val.charpoly.map ι).IsRoot (ι (μ : F) * (lam ^ q₀)⁻¹) := by
    let φ : E →+* E := iterateFrobenius E (ringChar F) j₀
    have hφ_apply : ∀ x : E, φ x = x ^ q₀ := fun x ↦ by rw [hj₀, iterateFrobenius_def]
    have hφ_ι : ∀ a : F, φ (ι a) = ι (σ a) := fun a ↦ by
      rw [hφ_apply, ← map_pow, hσ_eq]
    let A : Matrix (Fin (m + 1)) (Fin (m + 1)) E := g.val.map ι
    let Aφ : Matrix (Fin (m + 1)) (Fin (m + 1)) E := A.map φ
    let HE : Matrix (Fin (m + 1)) (Fin (m + 1)) E := H.val.map ι
    have hHE_unit : IsUnit HE := by
      rw [Matrix.isUnit_iff_isUnit_det,
        show HE.det = ι H.val.det from (RingHom.map_det ι H.val).symm]
      exact isUnit_iff_ne_zero.mpr (fun h ↦
        (Matrix.GeneralLinearGroup.det_ne_zero H) (ι.injective (by simpa using h)))
    have hA_sim : Aφᵀ * HE * A = ι (μ : F) • HE := by
      have h := congr_arg (Matrix.map · ι) hsim
      have hAφT : Aφᵀ = (g.valᵀ.map σ.toRingHom).map ι := by
        ext i j; simp [Aφ, A, hφ_ι]
      have h_lhs : (g.valᵀ.map σ.toRingHom * H.val * g.val).map ι = Aφᵀ * HE * A := by
        rw [Matrix.map_mul, Matrix.map_mul, hAφT]
      have h_rhs : ((μ : F) • H.val).map ι = ι (μ : F) • HE := by
        ext i j; simp [HE]
      exact h_lhs.symm.trans (h.trans h_rhs)
    have hcp : A.charpoly = g.val.charpoly.map ι := Matrix.charpoly_map g.val ι
    have hroot_Aφ : Aφ.charpoly.IsRoot (ι (μ : F) * lam⁻¹) :=
      isRoot_charpoly_mul_inv_of_similitude hHE_unit hlam_ne hA_sim (hcp.symm ▸ hlam_root)
    have hAφ_cp : Aφ.charpoly = (g.val.charpoly.map ι).map φ := by
      rw [← hcp]; exact Matrix.charpoly_map A φ
    rw [hAφ_cp] at hroot_Aφ
    have hφ2_ι : φ.comp (φ.comp ι) = ι := by
      ext a
      simp only [RingHom.comp_apply, hφ_ι]
      exact congr_arg ι (by simpa using RingEquiv.congr_fun hσ_sq a)
    have h0 : φ (((g.val.charpoly.map ι).map φ).eval (ι (μ : F) * lam⁻¹)) = 0 := by
      rw [hroot_Aφ.eq_zero, map_zero]
    rw [Polynomial.IsRoot]
    have heval : φ (((g.val.charpoly.map ι).map φ).eval (ι (μ : F) * lam⁻¹)) =
        (g.val.charpoly.map ι).eval (φ (ι (μ : F) * lam⁻¹)) := by
      rw [Polynomial.map_map, Polynomial.eval_map, Polynomial.hom_eval₂, hφ2_ι,
        ← Polynomial.eval_map]
    rw [heval] at h0
    have harg : φ (ι (μ : F) * lam⁻¹) = ι (μ : F) * (lam ^ q₀)⁻¹ := by
      rw [map_mul, map_inv₀, hφ_ι, hμ_fix, hφ_apply]
    rwa [harg] at h0
  rw [hp_fact, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero] at hmul_root
  have hμ_pow : (ι (μ : F)) ^ (q₀ - 1) = 1 := by
    rw [← map_pow]
    have hμ_fix_pow : (μ : F) ^ q₀ = (μ : F) := (hσ_eq (μ : F)).symm.trans hμ_fix
    have hmul : (μ : F) * (μ : F) ^ (q₀ - 1) = (μ : F) * 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q₀), mul_one, hμ_fix_pow]
    rw [mul_left_cancel₀ μ.ne_zero hmul, map_one]
  have hlam_pow : lam ^ ((q₀ ^ m + 1) * (q₀ - 1)) = 1 := by
    rcases hmul_root with hc_eq | hf_eq
    · have heq : ι (μ : F) * (lam ^ q₀)⁻¹ = c := sub_eq_zero.mp (by simpa using hc_eq)
      have hlam_eq : lam ^ q₀ = ι (μ : F) * c⁻¹ := by
        have h1 : ι (μ : F) = c * lam ^ q₀ := by
          have := congr_arg (· * lam ^ q₀) heq
          simpa [pow_ne_zero q₀ hlam_ne, mul_assoc] using this
        have h2 := congr_arg (c⁻¹ * ·) h1
        rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul, mul_comm c⁻¹] at h2
        exact h2.symm
      have hlam_q1 : lam ^ (q₀ * (q - 1)) = 1 := by
        rw [pow_mul, hlam_eq, mul_pow, inv_pow, hc_pow, inv_one, mul_one,
          show (ι (μ : F)) ^ (q - 1) = 1 from by
            rw [← map_pow, FiniteField.pow_card_sub_one_eq_one (μ : F) μ.ne_zero, map_one]]
      have hdvd : r ∣ q₀ * (q - 1) := dvd_trans hlam_ord (orderOf_dvd_of_pow_eq_one hlam_q1)
      rcases hr'.prime.dvd_mul.mp hdvd with hq0d | hsub
      · exact absurd (hq ▸ dvd_pow hq0d (by decide)) hr'.not_dvd_base
      · exact absurd (by simpa [pow_one] using hsub)
          (hr'.not_dvd_of_lt (k := 1) (by decide) (by omega))
    · rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hf_eq
      rcases hf_eq with ⟨j, _, hj⟩
      have heq : ι (μ : F) * (lam ^ q₀)⁻¹ = lam ^ (q ^ (j : ℕ)) :=
        sub_eq_zero.mp (by simpa using hj)
      have hlam_prod : lam ^ (q ^ (j : ℕ) + q₀) = ι (μ : F) := by
        rw [pow_add, ← heq, mul_assoc, inv_mul_cancel₀ (pow_ne_zero q₀ hlam_ne), mul_one]
      have hlam_jpow : lam ^ ((q ^ (j : ℕ) + q₀) * (q₀ - 1)) = 1 := by
        rw [pow_mul, hlam_prod, hμ_pow]
      have hdvd : r ∣ (q ^ (j : ℕ) + q₀) * (q₀ - 1) :=
        dvd_trans hlam_ord (orderOf_dvd_of_pow_eq_one hlam_jpow)
      have hq0_not_dvd : ¬ r ∣ q₀ := fun h ↦ hr'.not_dvd_base (hq ▸ dvd_pow h (by decide))
      have hq0_sub_not_dvd : ¬ r ∣ q₀ - 1 := fun h ↦ by
        have hsq : q - 1 = (q₀ - 1) * (q₀ + 1) := by
          rw [hq]; zify [show 1 ≤ q₀ by omega, show 1 ≤ q₀ ^ 2 by nlinarith]; ring
        exact hr'.not_dvd_of_lt (k := 1) (by decide) (by omega)
          (by simpa [pow_one] using (hsq ▸ dvd_mul_of_dvd_left h (q₀ + 1)))
      have hj_dvd : r ∣ q ^ (j : ℕ) + q₀ :=
        (hr'.prime.dvd_mul.mp hdvd).resolve_right hq0_sub_not_dvd
      have h2jm : 2 * (j : ℕ) - 1 = m := by
        have hjlt := j.isLt
        by_cases hj0 : (j : ℕ) = 0
        · rw [hj0, pow_zero] at hj_dvd
          have hsq : q - 1 = (q₀ - 1) * (1 + q₀) := by
            rw [hq]; zify [show 1 ≤ q₀ by omega, show 1 ≤ q₀ ^ 2 by nlinarith]; ring
          exact absurd (by simpa [pow_one] using (hsq ▸ dvd_mul_of_dvd_right hj_dvd _))
            (hr'.not_dvd_of_lt (k := 1) (by decide) (by omega))
        · have hfact : q ^ (j : ℕ) + q₀ = q₀ * (q₀ ^ (2 * (j : ℕ) - 1) + 1) := by
            rw [hq, ← pow_mul, mul_add, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
          rw [hfact] at hj_dvd
          have hdvd_add : r ∣ q₀ ^ (2 * (j : ℕ) - 1) + 1 :=
            (hr'.prime.dvd_mul.mp hj_dvd).resolve_left hq0_not_dvd
          have hdvd_sub : r ∣ q ^ (2 * (j : ℕ) - 1) - 1 := by
            rw [hq, ← pow_mul]
            have h1 : 1 ≤ q₀ ^ (2 * (j : ℕ) - 1) := Nat.one_le_pow _ _ (by omega)
            have hsq : q₀ ^ (2 * (2 * (j : ℕ) - 1)) - 1 =
                (q₀ ^ (2 * (j : ℕ) - 1) - 1) * (q₀ ^ (2 * (j : ℕ) - 1) + 1) := by
              zify [h1, Nat.one_le_pow (2 * (2 * (j : ℕ) - 1)) q₀ (by omega)]
              rw [mul_comm 2, pow_mul]; ring
            exact hsq ▸ dvd_mul_of_dvd_right hdvd_add _
          have hm_dvd : m ∣ 2 * (j : ℕ) - 1 := hr'.dvd_pow_sub_one_iff_dvd.mp hdvd_sub
          rcases hm_dvd with ⟨t, ht⟩
          rcases Nat.lt_trichotomy t 1 with ht0 | rfl | ht2
          · have ht' : t = 0 := by omega
            rw [ht', mul_zero] at ht
            omega
          · exact ht.trans (mul_one m)
          · have : 2 * m ≤ m * t := by nlinarith
            omega
      have hqj_eq : (q ^ (j : ℕ) + q₀) * (q₀ - 1) = (q₀ ^ m + 1) * (q₀ - 1) * q₀ := by
        have hjpos : 1 ≤ (j : ℕ) := by omega
        have hfact : q ^ (j : ℕ) + q₀ = q₀ * (q₀ ^ (2 * (j : ℕ) - 1) + 1) := by
          rw [hq, ← pow_mul, mul_add, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hfact, h2jm]
        ring
      rw [hqj_eq, pow_mul] at hlam_jpow
      have hlam_jpow' : (lam ^ ((q₀ ^ m + 1) * (q₀ - 1))) ^ (ringChar F ^ j₀) = 1 := by
        rwa [← hj₀]
      have hsub : (lam ^ ((q₀ ^ m + 1) * (q₀ - 1)) - 1) ^ (ringChar F ^ j₀) = 0 := by
        rw [sub_pow_char_pow, one_pow, hlam_jpow', sub_self]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  have hcK : c ^ ((q₀ ^ m + 1) * (q₀ - 1)) = 1 := by
    have hdiv_odd : q₀ + 1 ∣ q₀ ^ m + 1 := add_one_dvd_pow_add_one_of_odd hm_odd
    have hdiv : q - 1 ∣ (q₀ ^ m + 1) * (q₀ - 1) := by
      have hsq : q - 1 = (q₀ + 1) * (q₀ - 1) := by
        rw [hq]; zify [show 1 ≤ q₀ by omega, show 1 ≤ q₀ ^ 2 by nlinarith]; ring
      rw [hsq]
      exact mul_dvd_mul_right hdiv_odd (q₀ - 1)
    rcases hdiv with ⟨t, ht⟩
    rw [ht, pow_mul, hc_pow, one_pow]
  have hg_pow : g ^ ((q₀ ^ m + 1) * (q₀ - 1)) = 1 :=
    pow_eq_one_of_charpoly_prod_linear g hp_fact horbit_inj hc_ne_orbit hcK
      (fun j ↦ by rw [← pow_mul, mul_comm (q ^ (j : ℕ)), pow_mul, hlam_pow, one_pow])
  exact orderOf_dvd_of_pow_eq_one hg_pow

/-- Subgroup wrapper for `orderOf_dvd_of_preservesHermitianForm`: if $m \ge 3$ is odd,
$|F| = q_0^2$, and $M \le \mathrm{SL}_{m+1}(F)$ preserves a nondegenerate $\sigma$-Hermitian form
up to scalar, then any element $g \in M$ whose order is divisible by a Zsigmondy prime $r$ for
$(q_0^2, m)$ satisfies $\mathrm{ord}(g) \mid (q_0^m + 1)(q_0 - 1)$. -/
theorem orderOf_dvd_of_subgroup_preservesHermitianForm {m q₀ r : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m)
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = q₀ ^ 2)
    {M : Subgroup (SpecialLinearGroup (Fin (m + 1)) F)}
    (hH : PreservesNondegenerateHermitianFormUpToScalar M)
    {g : SpecialLinearGroup (Fin (m + 1)) F} (hg : g ∈ M)
    (hr : Nat.IsZsigmondyPrime (q₀ ^ 2) m r) (hr_ord : r ∣ orderOf g) :
    orderOf g ∣ (q₀ ^ m + 1) * (q₀ - 1) := by
  rcases hH with ⟨σ, H, hσ_ne, hσ_sq, _, hH_sim⟩
  rcases hH_sim g hg with ⟨μ, hμ_fix, hsim⟩
  exact orderOf_dvd_of_preservesHermitianForm hm hm_odd hq g σ hσ_ne hσ_sq H μ hμ_fix hsim
    hr hr_ord

/-- For odd $m \ge 3$ over a finite field $F$ of square order $|F| = q_0^2$, no element
$g \in \mathrm{SL}_{m+1}(F)$ satisfying $(g^\top)^\sigma H g = \mu H$ for a nontrivial
involutive $\sigma \in \mathrm{Aut}(F)$, an invertible matrix $H \in \mathrm{GL}_{m+1}(F)$, and
a $\sigma$-fixed scalar $\mu \in F^\times$ has order $|F|^m - 1$. -/
theorem not_orderOf_eq_pow_sub_one_of_preservesHermitianForm {m q₀ : ℕ} (hm : 3 ≤ m)
    (hm_odd : Odd m) {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = q₀ ^ 2)
    (g : SpecialLinearGroup (Fin (m + 1)) F)
    (σ : RingAut F) (hσ_ne : σ ≠ 1) (hσ_sq : σ * σ = 1)
    (H : GL (Fin (m + 1)) F) (μ : Fˣ) (hμ_fix : σ (μ : F) = (μ : F))
    (hsim : (g.valᵀ).map σ.toRingHom * H.val * g.val = (μ : F) • H.val) :
    orderOf g ≠ Fintype.card F ^ m - 1 := by
  set q := Fintype.card F
  have hq0_ge2 : 2 ≤ q₀ := by
    have h1 : 1 < q := Fintype.one_lt_card
    by_contra hlt; push Not at hlt
    interval_cases q₀ <;> simp_all
  have hq4 : 4 ≤ q₀ ^ 2 := by nlinarith
  obtain ⟨r, hr⟩ := Nat.exists_isZsigmondyPrime_of_three_le (by omega : 3 ≤ q₀ ^ 2) hm
  intro hord
  have hr_ord : r ∣ orderOf g := hord.symm ▸ (hq ▸ hr).dvd
  have hdiv : q ^ m - 1 ∣ (q₀ ^ m + 1) * (q₀ - 1) :=
    hord ▸ orderOf_dvd_of_preservesHermitianForm hm hm_odd hq g σ hσ_ne hσ_sq H μ hμ_fix hsim
      hr hr_ord
  have hlt : (q₀ ^ m + 1) * (q₀ - 1) < q ^ m - 1 := by
    rw [hq]
    have h1 : 1 ≤ q₀ ^ m := Nat.one_le_pow m q₀ (by omega)
    have h2 : 1 ≤ (q₀ ^ 2) ^ m := Nat.one_le_pow m _ (by positivity)
    have hfact : (q₀ ^ 2) ^ m - 1 = (q₀ ^ m + 1) * (q₀ ^ m - 1) := by
      zify [h1, h2]; rw [← pow_mul, mul_comm 2 m, pow_mul]; ring
    rw [hfact]
    refine Nat.mul_lt_mul_of_pos_left ?_ (by positivity)
    have hq0_m : q₀ ^ 2 ≤ q₀ ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have hq0_lt : q₀ < q₀ ^ 2 := by nlinarith
    omega
  have hpos : 0 < (q₀ ^ m + 1) * (q₀ - 1) := by
    have : 0 < q₀ - 1 := by omega
    positivity
  exact absurd (Nat.le_of_dvd hpos hdiv) (by omega)

/-- Over a finite field $F$ of square order $q = |F| = q_0^2$, a subgroup
$M \le \mathrm{SL}_{10}(F)$ preserving a nondegenerate $\sigma$-Hermitian form up to scalar
contains no element of order $q^9 - 1$. -/
theorem not_orderOf_eq_pow_nine_sub_one_of_preservesHermitianForm {F : Type*} [Field F] [Fintype F]
    {q₀ : ℕ} (hq : Fintype.card F = q₀ ^ 2)
    {M : Subgroup (SpecialLinearGroup (Fin 10) F)}
    (hH : PreservesNondegenerateHermitianFormUpToScalar M)
    {g : SpecialLinearGroup (Fin 10) F} (hg : g ∈ M) :
    orderOf g ≠ Fintype.card F ^ 9 - 1 := by
  rcases hH with ⟨σ, H, hσ_ne, hσ_sq, _, hH_sim⟩
  rcases hH_sim g hg with ⟨μ, hμ_fix, hsim⟩
  exact not_orderOf_eq_pow_sub_one_of_preservesHermitianForm (m := 9) (by decide) (by decide) hq g
    σ hσ_ne hσ_sq H μ hμ_fix hsim

end SpectralObstructions

end PaperLib.LowDimLinearMaximal
