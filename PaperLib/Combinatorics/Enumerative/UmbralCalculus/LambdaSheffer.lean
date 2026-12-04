module

public import PaperLib.Combinatorics.Enumerative.UmbralCalculus.DegenerateLog

import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# $\lambda$-Umbral Calculus and $\lambda$-Sheffer Sequences

This module formalizes the $\lambda$-umbral calculus of Kim and Kim over any commutative
$\mathbb{Q}$-algebra $R$ with parameter $\lambda \in R$:

- The $\lambda$-linear functional pairing $\langle f(t) \mid p(X) \rangle_\lambda \in R$ for
  $f \in R\llbracket t \rrbracket$ and $p \in R[X]$, uniquely characterized by
  $\langle f(t) \mid (X)_{k,\lambda} \rangle_\lambda = k!\, [t^k] f(t)$.
- The $\lambda$-differential operator $(t^k)_\lambda \colon R[X] \to R[X]$ satisfying
  $(t^k)_\lambda (X)_{n,\lambda} = (n)_k (X)_{n-k,\lambda}$ (for $k \le n$) and $0$ otherwise,
  together with the adjoint law $\langle f(t)\, t^k \mid p(X) \rangle_\lambda =
  \langle f(t) \mid (t^k)_\lambda p(X) \rangle_\lambda$.
- The $\lambda$-Sheffer predicate `PaperLib.LambdaUmbral.IsLambdaSheffer lam g f s`, its
  generating-function characterization $\frac{1}{g(\bar{f}(t))} e_\lambda^X(\bar{f}(t)) =
  \sum_{n=0}^{\infty} s_n(X) \frac{t^n}{n!}$, unique existence, the $\lambda$-Sheffer polynomial
  expansion theorem, and the umbral transfer (connection constant) formula.

## Main declarations

- `PaperLib.LambdaUmbral.degPochhammerCoord`: canonical basis coordinates of $p \in R[X]$ in the
  degenerate falling factorial basis $\{(X)_{k,\lambda}\}_{k \ge 0}$.
- `PaperLib.LambdaUmbral.lambdaFunctional`: the $R$-linear functional
  $\langle f(t) \mid \cdot \rangle_\lambda \colon R[X] \to_R R$.
- `PaperLib.LambdaUmbral.lambdaDiffOp`: the $R$-linear operator
  $(t^k)_\lambda \colon R[X] \to_R R[X]$.
- `PaperLib.LambdaUmbral.lambdaFunctional_mul_X_pow`: adjoint property
  $\langle f(t)\, t^k \mid p(X) \rangle_\lambda =
  \langle f(t) \mid (t^k)_\lambda p(X) \rangle_\lambda$.
- `PaperLib.LambdaUmbral.IsLambdaSheffer`: the $\lambda$-Sheffer relation
  $s_n(X) \sim (g(t), f(t))_\lambda$.
- `PaperLib.LambdaUmbral.lambdaShefferSeq`: explicit construction of the unique $\lambda$-Sheffer
  sequence for $(g, f)$.
- `PaperLib.LambdaUmbral.existsUnique_isLambdaSheffer`: existence and uniqueness of a
  $\lambda$-Sheffer sequence for $(g, f)$.
- `PaperLib.LambdaUmbral.isLambdaSheffer_iff_genFun`: generating-function characterization in
  $R[X]\llbracket t \rrbracket$.
- `PaperLib.LambdaUmbral.IsLambdaSheffer.poly_eq_sum`: expansion of any $p \in R[X]$ with
  $\deg p \le n$ in terms of a $\lambda$-Sheffer sequence.
- `PaperLib.LambdaUmbral.IsLambdaSheffer.transfer`: umbral transfer formula between two
  $\lambda$-Sheffer sequences.
-/

public section

open Finset Polynomial PaperLib PaperLib.PowerSeries
open scoped PowerSeries

namespace PaperLib.LambdaUmbral

section LambdaBasis

variable {R : Type*} [CommRing R]

/-- Coordinates of a polynomial $p \in R[X]$ in the monic basis $\{(X)_{k, \lambda}\}_{k \ge 0}$,
given explicitly via Stirling numbers of the second kind by
$c_k = \sum_{m=k}^{\deg p} ([X^m] p)\, S_2(m, k)\, \lambda^{m - k}$. -/
def degPochhammerCoord (lam : R) (p : R[X]) (k : ℕ) : R :=
  ∑ m ∈ Finset.Icc k p.natDegree,
    p.coeff m * (Nat.stirlingSecond m k : R) * lam ^ (m - k)

/-- Unfolding identity for `degPochhammerCoord`. -/
theorem degPochhammerCoord_def (lam : R) (p : R[X]) (k : ℕ) :
    degPochhammerCoord lam p k =
      ∑ m ∈ Finset.Icc k p.natDegree,
        p.coeff m * (Nat.stirlingSecond m k : R) * lam ^ (m - k) := by rfl

private lemma X_pow_eq_sum_degPochhammer (lam : R) (m : ℕ) :
    (Polynomial.X : R[X]) ^ m =
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C ((Nat.stirlingSecond m k : R) * lam ^ (m - k)) *
          degenerateDescPochhammer R lam k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : ∀ k ∈ Finset.range (m + 1),
        Polynomial.C ((Nat.stirlingSecond m k : R) * lam ^ (m - k)) *
          (degenerateDescPochhammer R lam k * Polynomial.X) =
        Polynomial.C ((Nat.stirlingSecond m k : R) * lam ^ (m - k)) *
          degenerateDescPochhammer R lam (k + 1) +
        Polynomial.C ((k : R) * (Nat.stirlingSecond m k : R) * lam ^ (m + 1 - k)) *
          degenerateDescPochhammer R lam k := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      have hX : degenerateDescPochhammer R lam k * Polynomial.X =
          degenerateDescPochhammer R lam (k + 1) +
            Polynomial.C ((k : R) * lam) * degenerateDescPochhammer R lam k := by
        rw [degenerateDescPochhammer_succ]
        ring
      rw [hX, mul_add, hsub, pow_succ]
      simp only [map_mul]
      ring
    rw [pow_succ, ih, Finset.sum_mul]
    simp_rw [mul_assoc]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' _ (m + 1)]
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, map_zero, add_zero]
    rw [Finset.sum_range_succ' (fun k ↦ Polynomial.C ((k : R) * (Nat.stirlingSecond m k : R) *
      lam ^ (m + 1 - k)) * degenerateDescPochhammer R lam k) m]
    simp only [Nat.cast_zero, zero_mul, map_zero, add_zero]
    rw [← add_zero (∑ k ∈ Finset.range m,
      Polynomial.C (((k + 1 : ℕ) : R) * (Nat.stirlingSecond m (k + 1) : R) *
        lam ^ (m + 1 - (k + 1))) * degenerateDescPochhammer R lam (k + 1))]
    have hzero_top :
        Polynomial.C (((m + 1 : ℕ) : R) * (Nat.stirlingSecond m (m + 1) : R) *
          lam ^ (m + 1 - (m + 1))) * degenerateDescPochhammer R lam (m + 1) = 0 := by
      rw [Nat.stirlingSecond_eq_zero_of_lt m.lt_succ_self]; simp
    rw [← hzero_top, ← Finset.sum_range_succ (fun k ↦ Polynomial.C (((k + 1 : ℕ) : R) *
      (Nat.stirlingSecond m (k + 1) : R) * lam ^ (m + 1 - (k + 1))) *
      degenerateDescPochhammer R lam (k + 1)) m]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, Nat.stirlingSecond_succ_succ]
    simp only [Nat.cast_add, Nat.cast_mul, map_add, map_mul]
    ring

private lemma degPochhammerCoord_eq_sum_range (lam : R) (p : R[X]) {N : ℕ}
    (hN : p.natDegree ≤ N) (k : ℕ) :
    degPochhammerCoord lam p k =
      ∑ m ∈ Finset.range (N + 1),
        p.coeff m * (Nat.stirlingSecond m k : R) * lam ^ (m - k) := by
  rw [degPochhammerCoord_def]
  refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
  · rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
  · rw [Finset.mem_range] at hm
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hmk | hmp
    · rw [Nat.stirlingSecond_eq_zero_of_lt hmk]; simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hmp]; simp

/-- Any polynomial $p \in R[X]$ expands in the degenerate falling factorial basis
$\{(X)_{k, \lambda}\}$ with coefficients `degPochhammerCoord lam p k`, over any range $\ge \deg p$.
-/
theorem polynomial_eq_sum_degPochhammerCoord_of_le (lam : R) (p : R[X]) {N : ℕ}
    (hN : p.natDegree ≤ N) :
    p = ∑ k ∈ Finset.range (N + 1),
          Polynomial.C (degPochhammerCoord lam p k) * degenerateDescPochhammer R lam k := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hN)]
  simp_rw [X_pow_eq_sum_degPochhammer lam, Finset.mul_sum]
  have hpad : ∀ m ∈ Finset.range (N + 1),
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (p.coeff m) *
          (Polynomial.C ((Nat.stirlingSecond m k : R) * lam ^ (m - k)) *
            degenerateDescPochhammer R lam k) =
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.C (p.coeff m * (Nat.stirlingSecond m k : R) * lam ^ (m - k)) *
          degenerateDescPochhammer R lam k := by
    intro m hm
    rw [Finset.mem_range] at hm
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_).trans
      (Finset.sum_congr rfl fun k _ ↦ by simp only [map_mul, mul_assoc])
    · rw [Finset.mem_range, not_lt] at hnot
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : m < k)]; simp
  rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [degPochhammerCoord_eq_sum_range lam p hN k, ← Finset.sum_mul, map_sum]

/-- Expansion $p(X) = \sum_{k=0}^{\deg p} c_k (X)_{k, \lambda}$. -/
theorem polynomial_eq_sum_degPochhammerCoord (lam : R) (p : R[X]) :
    p = ∑ k ∈ Finset.range (p.natDegree + 1),
          Polynomial.C (degPochhammerCoord lam p k) * degenerateDescPochhammer R lam k :=
  polynomial_eq_sum_degPochhammerCoord_of_le lam p le_rfl

/-- Uniqueness of coordinates in the degenerate falling factorial basis $\{(X)_{k, \lambda}\}$. -/
theorem eq_degPochhammerCoord_of_eq_sum (lam : R) {N : ℕ} {c : ℕ → R} {p : R[X]}
    (hp : p = ∑ k ∈ Finset.range (N + 1),
      Polynomial.C (c k) * degenerateDescPochhammer R lam k) (k : ℕ) (hk : k ≤ N) :
    degPochhammerCoord lam p k = c k := by
  have hsum : ∀ n, degPochhammerCoord lam
      (∑ j ∈ Finset.range (N + 1), Polynomial.C (c j) * degenerateDescPochhammer R lam j) n =
      if n ≤ N then c n else 0 := by
    intro n
    set q := ∑ j ∈ Finset.range (N + 1), Polynomial.C (c j) * degenerateDescPochhammer R lam j
    have hdeg : q.natDegree ≤ N := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le N, fun j hj ↦ ?_⟩
      rw [Finset.mem_range] at hj
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      by_cases hnt : Nontrivial R
      · rw [natDegree_degenerateDescPochhammer]; omega
      · rw [not_nontrivial_iff_subsingleton] at hnt
        simp [Subsingleton.elim (degenerateDescPochhammer R lam j) 0]
    rw [degPochhammerCoord_eq_sum_range lam q hdeg n]
    have hqcoeff : ∀ m, q.coeff m =
        ∑ j ∈ Finset.range (N + 1), c j * degenerateStirlingFirst lam j m := by
      intro m
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        coeff_degenerateDescPochhammer]
    simp_rw [hqcoeff, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range (N + 1),
        ∑ m ∈ Finset.range (N + 1),
          c j * degenerateStirlingFirst lam j m * (Nat.stirlingSecond m n : R) * lam ^ (m - n) =
        if j = n then c j else 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hfactor :
          ∑ m ∈ Finset.range (N + 1),
            c j * degenerateStirlingFirst lam j m * (Nat.stirlingSecond m n : R) * lam ^ (m - n) =
          c j * lam ^ (j - n) *
            ∑ m ∈ Finset.range (j + 1),
              (Nat.signedStirlingFirst j m : R) * (Nat.stirlingSecond m n : R) := by
        rw [Finset.mul_sum]
        symm
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnot ↦ ?_).trans
          (Finset.sum_congr rfl fun m hm ↦ ?_)
        · rw [Finset.mem_range, not_lt] at hnot
          rw [Nat.signedStirlingFirst_eq_zero_of_lt (by omega : j < m)]; simp
        · rw [Finset.mem_range] at hm
          by_cases hmn : m < n
          · rw [Nat.stirlingSecond_eq_zero_of_lt hmn]; simp
          · by_cases hjm : j < m
            · rw [Nat.signedStirlingFirst_eq_zero_of_lt hjm,
                degenerateStirlingFirst_eq_zero_of_lt lam hjm]
              simp
            · rw [degenerateStirlingFirst_def]
              have hpow : lam ^ (j - m) * lam ^ (m - n) = lam ^ (j - n) := by
                rw [← pow_add, show j - m + (m - n) = j - n by omega]
              calc
                c j * lam ^ (j - n) *
                    ((Nat.signedStirlingFirst j m : R) * (Nat.stirlingSecond m n : R))
                    = c j * ((Nat.signedStirlingFirst j m : R) * (lam ^ (j - m) * lam ^ (m - n))) *
                        (Nat.stirlingSecond m n : R) := by rw [hpow]; ring
                _ = c j * ((Nat.signedStirlingFirst j m : R) * lam ^ (j - m)) *
                        (Nat.stirlingSecond m n : R) * lam ^ (m - n) := by ring
      rw [hfactor]
      have horth :
          ∑ m ∈ Finset.range (j + 1),
            (Nat.signedStirlingFirst j m : R) * (Nat.stirlingSecond m n : R) =
          if j = n then (1 : R) else 0 := by
        have hZ := Nat.sum_signedStirlingFirst_mul_stirlingSecond j n
        have hcast := congrArg (Int.cast (R := R)) hZ
        simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, apply_ite Int.cast,
          Int.cast_one, Int.cast_zero] using hcast
      rw [horth]
      split_ifs with hjn
      · subst hjn; simp
      · simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    by_cases hn : n ≤ N
    · rw [ite_eq_left (Finset.mem_range.mpr (by omega)), ite_eq_left hn]
    · rw [ite_eq_right (by rw [Finset.mem_range]; omega), ite_eq_right hn]
  rw [hp, hsum k, ite_eq_left hk]

@[simp, grind =]
theorem degPochhammerCoord_zero (lam : R) (k : ℕ) :
    degPochhammerCoord lam (0 : R[X]) k = 0 := by
  simp [degPochhammerCoord_def]

/-- Additivity of degenerate falling-factorial basis coordinates. -/
theorem degPochhammerCoord_add (lam : R) (p q : R[X]) (k : ℕ) :
    degPochhammerCoord lam (p + q) k =
      degPochhammerCoord lam p k + degPochhammerCoord lam q k := by
  let N : ℕ := max (max p.natDegree q.natDegree) k
  have hp := polynomial_eq_sum_degPochhammerCoord_of_le lam p (N := N) (by omega)
  have hq := polynomial_eq_sum_degPochhammerCoord_of_le lam q (N := N) (by omega)
  have hpq : p + q = ∑ j ∈ Finset.range (N + 1),
      Polynomial.C (degPochhammerCoord lam p j + degPochhammerCoord lam q j) *
        degenerateDescPochhammer R lam j := by
    conv_lhs => rw [hp, hq]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [map_add, add_mul]
  exact eq_degPochhammerCoord_of_eq_sum lam hpq k (le_max_right _ _)

/-- Scalar-multiplication compatibility of degenerate falling-factorial basis coordinates. -/
theorem degPochhammerCoord_smul (lam c : R) (p : R[X]) (k : ℕ) :
    degPochhammerCoord lam (c • p) k = c * degPochhammerCoord lam p k := by
  let N : ℕ := max p.natDegree k
  have hp := polynomial_eq_sum_degPochhammerCoord_of_le lam p (N := N) (by omega)
  have hcp : c • p = ∑ j ∈ Finset.range (N + 1),
      Polynomial.C (c * degPochhammerCoord lam p j) *
        degenerateDescPochhammer R lam j := by
    conv_lhs => rw [hp]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.smul_eq_C_mul, ← mul_assoc, map_mul]
  exact eq_degPochhammerCoord_of_eq_sum lam hcp k (le_max_right _ _)

@[simp, grind =]
theorem degPochhammerCoord_degenerateDescPochhammer (lam : R) (n k : ℕ) :
    degPochhammerCoord lam (degenerateDescPochhammer R lam n) k = if k = n then 1 else 0 := by
  let N := max n k
  have hsum : degenerateDescPochhammer R lam n =
      ∑ j ∈ Finset.range (N + 1),
        Polynomial.C (if j = n then (1 : R) else 0) * degenerateDescPochhammer R lam j := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro j _ hjn; simp [hjn]
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
  exact eq_degPochhammerCoord_of_eq_sum lam hsum k (le_max_right _ _)

/-- Vanishing of degenerate falling-factorial coordinates strictly above polynomial degree. -/
theorem degPochhammerCoord_eq_zero_of_natDegree_lt (lam : R) {p : R[X]} {k : ℕ}
    (hk : p.natDegree < k) : degPochhammerCoord lam p k = 0 := by
  rw [degPochhammerCoord_def, Finset.Icc_eq_empty_of_lt hk, Finset.sum_empty]

end LambdaBasis

/-! ### $\lambda$-Linear Functional Pairing and $\lambda$-Differential Operator -/

section LambdaFunctional

variable {R : Type*} [CommRing R]

/-- The $\lambda$-linear functional $\langle f(t) \mid \cdot \rangle_\lambda \colon R[X] \to_R R$
associated with a formal power series $f \in R\llbracket t \rrbracket$, uniquely characterized by
$\langle f(t) \mid (X)_{k, \lambda} \rangle_\lambda = k!\, [t^k] f(t)$. -/
noncomputable def lambdaFunctional (lam : R) (f : R⟦X⟧) : R[X] →ₗ[R] R where
  toFun p := ∑ k ∈ Finset.range (p.natDegree + 1),
    degPochhammerCoord lam p k * ((k.factorial : R) * PowerSeries.coeff k f)
  map_add' p q := by
    let N := max (p + q).natDegree (max p.natDegree q.natDegree)
    have htrim : ∀ r : R[X], r.natDegree ≤ N →
        (∑ k ∈ Finset.range (r.natDegree + 1),
          degPochhammerCoord lam r k * ((k.factorial : R) * PowerSeries.coeff k f)) =
        ∑ k ∈ Finset.range (N + 1),
          degPochhammerCoord lam r k * ((k.factorial : R) * PowerSeries.coeff k f) := by
      intro r hr
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr)) fun k _ hnot ↦ ?_
      rw [Finset.mem_range, not_lt] at hnot
      rw [degPochhammerCoord_eq_zero_of_natDegree_lt lam (by omega), zero_mul]
    rw [htrim (p + q) (le_max_left _ _),
      htrim p (le_trans (le_max_left _ _) (le_max_right _ _)),
      htrim q (le_trans (le_max_right _ _) (le_max_right _ _)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [degPochhammerCoord_add, add_mul]
  map_smul' c p := by
    let N := max (c • p).natDegree p.natDegree
    have htrim : ∀ r : R[X], r.natDegree ≤ N →
        (∑ k ∈ Finset.range (r.natDegree + 1),
          degPochhammerCoord lam r k * ((k.factorial : R) * PowerSeries.coeff k f)) =
        ∑ k ∈ Finset.range (N + 1),
          degPochhammerCoord lam r k * ((k.factorial : R) * PowerSeries.coeff k f) := by
      intro r hr
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr)) fun k _ hnot ↦ ?_
      rw [Finset.mem_range, not_lt] at hnot
      rw [degPochhammerCoord_eq_zero_of_natDegree_lt lam (by omega), zero_mul]
    rw [htrim (c • p) (le_max_left _ _), htrim p (le_max_right _ _), RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [degPochhammerCoord_smul, mul_assoc]

/-- Evaluation of `lambdaFunctional` over any range $\ge \deg p$. -/
theorem lambdaFunctional_apply_of_le (lam : R) (f : R⟦X⟧) (p : R[X]) {N : ℕ}
    (hN : p.natDegree ≤ N) :
    lambdaFunctional lam f p =
      ∑ k ∈ Finset.range (N + 1),
        degPochhammerCoord lam p k * ((k.factorial : R) * PowerSeries.coeff k f) := by
  change (∑ k ∈ Finset.range (p.natDegree + 1),
    degPochhammerCoord lam p k * ((k.factorial : R) * PowerSeries.coeff k f)) = _
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun k _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  rw [degPochhammerCoord_eq_zero_of_natDegree_lt lam (by omega), zero_mul]

/-- Fundamental defining property: $\langle f(t) \mid (X)_{k, \lambda} \rangle_\lambda =
k!\, [t^k] f(t)$. -/
@[simp, grind =]
theorem lambdaFunctional_degenerateDescPochhammer (lam : R) (f : R⟦X⟧) (k : ℕ) :
    lambdaFunctional lam f (degenerateDescPochhammer R lam k) =
      (k.factorial : R) * PowerSeries.coeff k f := by
  have hdeg : (degenerateDescPochhammer R lam k).natDegree ≤ k := by
    by_cases hnt : Nontrivial R
    · rw [natDegree_degenerateDescPochhammer]
    · rw [not_nontrivial_iff_subsingleton] at hnt
      simp [Subsingleton.elim (degenerateDescPochhammer R lam k) 0]
  rw [lambdaFunctional_apply_of_le lam f _ hdeg]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro hk; exact absurd (Finset.mem_range.mpr k.lt_succ_self) hk

/-- Left additivity: $\langle f + g \mid p \rangle_\lambda =
\langle f \mid p \rangle_\lambda + \langle g \mid p \rangle_\lambda$. -/
@[simp]
theorem lambdaFunctional_add_left (lam : R) (f g : R⟦X⟧) (p : R[X]) :
    lambdaFunctional lam (f + g) p = lambdaFunctional lam f p + lambdaFunctional lam g p := by
  rw [lambdaFunctional_apply_of_le lam (f + g) p le_rfl,
    lambdaFunctional_apply_of_le lam f p le_rfl,
    lambdaFunctional_apply_of_le lam g p le_rfl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_add]; ring

/-- Left subtraction: $\langle f - g \mid p \rangle_\lambda =
\langle f \mid p \rangle_\lambda - \langle g \mid p \rangle_\lambda$. -/
@[simp]
theorem lambdaFunctional_sub_left (lam : R) (f g : R⟦X⟧) (p : R[X]) :
    lambdaFunctional lam (f - g) p = lambdaFunctional lam f p - lambdaFunctional lam g p := by
  rw [lambdaFunctional_apply_of_le lam (f - g) p le_rfl,
    lambdaFunctional_apply_of_le lam f p le_rfl,
    lambdaFunctional_apply_of_le lam g p le_rfl, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sub]; ring

/-- Left scalar linearity: $\langle c \cdot f \mid p \rangle_\lambda =
c \langle f \mid p \rangle_\lambda$. -/
@[simp]
theorem lambdaFunctional_smul_left (lam c : R) (f : R⟦X⟧) (p : R[X]) :
    lambdaFunctional lam (c • f) p = c * lambdaFunctional lam f p := by
  rw [lambdaFunctional_apply_of_le lam (c • f) p le_rfl,
    lambdaFunctional_apply_of_le lam f p le_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_smul, smul_eq_mul]; ring

/-- Left constant multiplication: $\langle C(c) f \mid p \rangle_\lambda =
c \langle f \mid p \rangle_\lambda$. -/
@[simp]
theorem lambdaFunctional_C_mul_left (lam c : R) (f : R⟦X⟧) (p : R[X]) :
    lambdaFunctional lam (PowerSeries.C c * f) p = c * lambdaFunctional lam f p := by
  rw [← PowerSeries.smul_eq_C_mul, lambdaFunctional_smul_left]

@[simp]
theorem lambdaFunctional_zero_left (lam : R) (p : R[X]) :
    lambdaFunctional lam (0 : R⟦X⟧) p = 0 := by
  rw [lambdaFunctional_apply_of_le lam 0 p le_rfl]; simp

/-- Kronecker delta evaluation: $\langle t^k \mid (X)_{n, \lambda} \rangle_\lambda =
n!\, \delta_{n, k}$. -/
theorem lambdaFunctional_X_pow_degenerateDescPochhammer (lam : R) (k n : ℕ) :
    lambdaFunctional lam ((PowerSeries.X : R⟦X⟧) ^ k) (degenerateDescPochhammer R lam n) =
      if n = k then (n.factorial : R) else 0 := by
  rw [lambdaFunctional_degenerateDescPochhammer, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

/-- Evaluation against the degenerate exponential series:
$\langle e_\lambda^y(t) \mid p(X) \rangle_\lambda = p(y)$. -/
theorem lambdaFunctional_degExp [Algebra ℚ R] (lam y : R) (p : R[X]) :
    lambdaFunctional lam (PowerSeries.degExp lam y) p = p.eval y := by
  conv_rhs => rw [polynomial_eq_sum_degPochhammerCoord lam p]
  rw [lambdaFunctional_apply_of_le lam _ p le_rfl, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_degExp, Algebra.smul_def, Polynomial.eval_mul, Polynomial.eval_C,
    eval_degenerateDescPochhammer]
  have hq : (k.factorial : R) * algebraMap ℚ R (k.factorial : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]
  linear_combination
    degPochhammerCoord lam p k * degenerateDescFactorial lam y k * hq

/-- Evaluation of $\langle 1 \mid p(X) \rangle_\lambda = p(0)$. -/
@[simp]
theorem lambdaFunctional_one_left (lam : R) (p : R[X]) :
    lambdaFunctional lam (1 : R⟦X⟧) p = p.eval 0 := by
  have heval0 : ∀ k, (degenerateDescPochhammer R lam k).eval 0 = if k = 0 then 1 else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [degenerateDescPochhammer_succ, Polynomial.eval_mul, ih]
      cases k <;> simp
  conv_lhs => rw [polynomial_eq_sum_degPochhammerCoord lam p]
  conv_rhs => rw [polynomial_eq_sum_degPochhammerCoord lam p]
  rw [map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, heval0, ← Polynomial.smul_eq_C_mul,
    LinearMap.map_smul, smul_eq_mul, ← pow_zero (PowerSeries.X : R⟦X⟧),
    lambdaFunctional_X_pow_degenerateDescPochhammer]
  split_ifs with hk
  · subst hk; simp
  · rfl

/-- The $\lambda$-differential operator $(t^k)_\lambda \colon R[X] \to_R R[X]$ defined on the
basis $\{(X)_{n, \lambda}\}$ by $(t^k)_\lambda (X)_{n, \lambda} =
(n)_k (X)_{n - k, \lambda}$ for $k \le n$ and $0$ otherwise. -/
noncomputable def lambdaDiffOp (lam : R) (k : ℕ) : R[X] →ₗ[R] R[X] where
  toFun p := ∑ n ∈ Finset.range (p.natDegree + 1),
    if k ≤ n then
      Polynomial.C (degPochhammerCoord lam p n * (n.descFactorial k : R)) *
        degenerateDescPochhammer R lam (n - k)
    else 0
  map_add' p q := by
    let N := max (p + q).natDegree (max p.natDegree q.natDegree)
    have htrim : ∀ r : R[X], r.natDegree ≤ N →
        (∑ n ∈ Finset.range (r.natDegree + 1),
          if k ≤ n then
            Polynomial.C (degPochhammerCoord lam r n * (n.descFactorial k : R)) *
              degenerateDescPochhammer R lam (n - k)
          else 0) =
        ∑ n ∈ Finset.range (N + 1),
          if k ≤ n then
            Polynomial.C (degPochhammerCoord lam r n * (n.descFactorial k : R)) *
              degenerateDescPochhammer R lam (n - k)
          else 0 := by
      intro r hr
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr)) fun n _ hnot ↦ ?_
      rw [Finset.mem_range, not_lt] at hnot
      split_ifs
      · rw [degPochhammerCoord_eq_zero_of_natDegree_lt lam (by omega)]; simp
      · rfl
    rw [htrim (p + q) (le_max_left _ _),
      htrim p (le_trans (le_max_left _ _) (le_max_right _ _)),
      htrim q (le_trans (le_max_right _ _) (le_max_right _ _)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs
    · rw [degPochhammerCoord_add, add_mul, map_add, add_mul]
    · simp
  map_smul' c p := by
    let N := max (c • p).natDegree p.natDegree
    have htrim : ∀ r : R[X], r.natDegree ≤ N →
        (∑ n ∈ Finset.range (r.natDegree + 1),
          if k ≤ n then
            Polynomial.C (degPochhammerCoord lam r n * (n.descFactorial k : R)) *
              degenerateDescPochhammer R lam (n - k)
          else 0) =
        ∑ n ∈ Finset.range (N + 1),
          if k ≤ n then
            Polynomial.C (degPochhammerCoord lam r n * (n.descFactorial k : R)) *
              degenerateDescPochhammer R lam (n - k)
          else 0 := by
      intro r hr
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr)) fun n _ hnot ↦ ?_
      rw [Finset.mem_range, not_lt] at hnot
      split_ifs
      · rw [degPochhammerCoord_eq_zero_of_natDegree_lt lam (by omega)]; simp
      · rfl
    rw [htrim (c • p) (le_max_left _ _), htrim p (le_max_right _ _), RingHom.id_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs
    · rw [degPochhammerCoord_smul, Polynomial.smul_eq_C_mul]
      simp only [map_mul]
      ring
    · simp

/-- Unfolding identity for `lambdaDiffOp`. -/
theorem lambdaDiffOp_def (lam : R) (k : ℕ) (p : R[X]) :
    lambdaDiffOp lam k p =
      ∑ n ∈ Finset.range (p.natDegree + 1),
        if k ≤ n then
          Polynomial.C (degPochhammerCoord lam p n * (n.descFactorial k : R)) *
            degenerateDescPochhammer R lam (n - k)
        else 0 := by rfl

/-- Action of $(t^k)_\lambda$ on the basis polynomial $(X)_{n, \lambda}$. -/
@[simp, grind =]
theorem lambdaDiffOp_degenerateDescPochhammer (lam : R) (k n : ℕ) :
    lambdaDiffOp lam k (degenerateDescPochhammer R lam n) =
      if k ≤ n then
        Polynomial.C (n.descFactorial k : R) * degenerateDescPochhammer R lam (n - k)
      else 0 := by
  have hdeg : (degenerateDescPochhammer R lam n).natDegree ≤ n := by
    by_cases hnt : Nontrivial R
    · rw [natDegree_degenerateDescPochhammer]
    · rw [not_nontrivial_iff_subsingleton] at hnt
      simp [Subsingleton.elim (degenerateDescPochhammer R lam n) 0]
  have htrim : lambdaDiffOp lam k (degenerateDescPochhammer R lam n) =
      ∑ j ∈ Finset.range (n + 1),
        if k ≤ j then
          Polynomial.C (degPochhammerCoord lam (degenerateDescPochhammer R lam n) j *
            (j.descFactorial k : R)) * degenerateDescPochhammer R lam (j - k)
        else 0 := by
    change (∑ j ∈ Finset.range ((degenerateDescPochhammer R lam n).natDegree + 1), _) = _
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun j _ hnot ↦ ?_
    rw [Finset.mem_range, not_lt] at hnot
    split_ifs
    · rw [degPochhammerCoord_eq_zero_of_natDegree_lt lam (by omega)]; simp
    · rfl
  rw [htrim, Finset.sum_eq_single n]
  · simp
  · intro j _ hjn; split_ifs <;> simp [hjn]
  · intro hn; exact absurd (Finset.mem_range.mpr n.lt_succ_self) hn

private lemma nat_descFactorial_mul_sub_factorial {n k : ℕ} (hk : k ≤ n) :
    n.descFactorial k * (n - k).factorial = n.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  have h := Nat.choose_mul_factorial_mul_factorial hk
  linarith

/-- Adjoint law $\langle f(t)\, t^k \mid p(X) \rangle_\lambda =
\langle f(t) \mid (t^k)_\lambda p(X) \rangle_\lambda$ for all $f \in R\llbracket t \rrbracket$,
$k \in \mathbb{N}$, and $p \in R[X]$. -/
theorem lambdaFunctional_mul_X_pow (lam : R) (f : R⟦X⟧) (k : ℕ) (p : R[X]) :
    lambdaFunctional lam (f * PowerSeries.X ^ k) p =
      lambdaFunctional lam f (lambdaDiffOp lam k p) := by
  conv_lhs => rw [polynomial_eq_sum_degPochhammerCoord lam p]
  conv_rhs => rw [polynomial_eq_sum_degPochhammerCoord lam p]
  simp only [map_sum, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  rw [lambdaFunctional_degenerateDescPochhammer, mul_comm f, PowerSeries.coeff_X_pow_mul',
    lambdaDiffOp_degenerateDescPochhammer]
  split_ifs with hkn
  · rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul,
      lambdaFunctional_degenerateDescPochhammer, ← mul_assoc, ← Nat.cast_mul,
      nat_descFactorial_mul_sub_factorial hkn]
  · simp

/-- Identity $\langle 1 \mid (t^k)_\lambda (X)_{n, \lambda} \rangle_\lambda =
n!\, \delta_{n, k}$. -/
theorem lambdaFunctional_one_lambdaDiffOp_degenerateDescPochhammer (lam : R) (k n : ℕ) :
    lambdaFunctional lam 1 (lambdaDiffOp lam k (degenerateDescPochhammer R lam n)) =
      if n = k then (n.factorial : R) else 0 := by
  rw [← lambdaFunctional_mul_X_pow, one_mul, lambdaFunctional_X_pow_degenerateDescPochhammer]

/-- Product-functional identity on a single basis element:
$\langle f(t) g(t) \mid (X)_{n, \lambda} \rangle_\lambda =
\sum_{j=0}^{n} \binom{n}{j} \langle f(t) \mid (X)_{j, \lambda} \rangle_\lambda
\langle g(t) \mid (X)_{n - j, \lambda} \rangle_\lambda$. -/
theorem lambdaFunctional_mul_degenerateDescPochhammer (lam : R) (f g : R⟦X⟧) (n : ℕ) :
    lambdaFunctional lam (f * g) (degenerateDescPochhammer R lam n) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) *
          lambdaFunctional lam f (degenerateDescPochhammer R lam j) *
          lambdaFunctional lam g (degenerateDescPochhammer R lam (n - j)) := by
  simp only [lambdaFunctional_degenerateDescPochhammer, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch :
      (n.choose j : R) * (j.factorial : R) * ((n - j).factorial : R) = (n.factorial : R) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hjn
    simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := R)) hnat
  calc
    (n.factorial : R) * (PowerSeries.coeff j f * PowerSeries.coeff (n - j) g)
        = (n.choose j : R) * (j.factorial : R) * ((n - j).factorial : R) *
            (PowerSeries.coeff j f * PowerSeries.coeff (n - j) g) := by rw [hch]
    _ = (n.choose j : R) * ((j.factorial : R) * PowerSeries.coeff j f) *
          (((n - j).factorial : R) * PowerSeries.coeff (n - j) g) := by ring

/-- Pairing with a power series expanded in powers of a series $u$ with $u(0) = 0$:
$\langle F(u) \mid (X)_{n, \lambda} \rangle_\lambda =
\sum_{j=0}^{n} [t^j] F \cdot \langle u^j \mid (X)_{n, \lambda} \rangle_\lambda$. -/
theorem lambdaFunctional_subst_degenerateDescPochhammer (lam : R) (F : R⟦X⟧) {u : R⟦X⟧}
    (hu : PowerSeries.constantCoeff u = 0) (n : ℕ) :
    lambdaFunctional lam (F.subst u) (degenerateDescPochhammer R lam n) =
      ∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff j F *
          lambdaFunctional lam (u ^ j) (degenerateDescPochhammer R lam n) := by
  simp only [lambdaFunctional_degenerateDescPochhammer,
    PowerSeries.coeff_subst_eq_sum_range _ hu, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

end LambdaFunctional

/-! ### $\lambda$-Sheffer Sequences -/

section LambdaSheffer

variable {R : Type*} [CommRing R]

/-- A polynomial sequence `s : ℕ → R[X]` is a *$\lambda$-Sheffer sequence* for `(g, f)`
(written $s_n(X) \sim (g(t), f(t))_\lambda$) if
$\langle g(t)\, f(t)^k \mid s_n(X) \rangle_\lambda = n!\, \delta_{n, k}$ for all
$n, k \in \mathbb{N}$. -/
def IsLambdaSheffer (lam : R) (g f : R⟦X⟧) (s : ℕ → R[X]) : Prop :=
  ∀ n k : ℕ, lambdaFunctional lam (g * f ^ k) (s n) = if n = k then (n.factorial : R) else 0

/-- Unfolding identity for `IsLambdaSheffer`. -/
theorem isLambdaSheffer_def (lam : R) (g f : R⟦X⟧) (s : ℕ → R[X]) :
    IsLambdaSheffer lam g f s ↔
      ∀ n k : ℕ, lambdaFunctional lam (g * f ^ k) (s n) =
        if n = k then (n.factorial : R) else 0 := by exact Iff.rfl

theorem isLambdaSheffer_iff (lam : R) (g f : R⟦X⟧) (s : ℕ → R[X]) :
    IsLambdaSheffer lam g f s ↔
      ∀ n k : ℕ, lambdaFunctional lam (g * f ^ k) (s n) =
        if n = k then (n.factorial : R) else 0 := by exact Iff.rfl

variable [Algebra ℚ R]

/-- The generating series
$\frac{1}{g(\bar{f}(t))}\, e_\lambda^X(\bar{f}(t)) \in R[X]\llbracket t \rrbracket$
for a $\lambda$-Sheffer pair $(g, f)$ with $g(0) \in R^\times$, $f(0) = 0$, and
$[t^1] f \in R^\times$. -/
noncomputable def lambdaShefferGenFun (lam : R) {g f : R⟦X⟧}
    (hg : IsUnit (PowerSeries.constantCoeff g)) (hf1 : IsUnit (PowerSeries.coeff 1 f)) :
    (R[X])⟦X⟧ :=
  let fbar : R⟦X⟧ := f.substInvOfIsUnit hf1
  let invg : R⟦X⟧ := PowerSeries.invOfUnit g hg.unit
  let coeffSeries : R⟦X⟧ := invg.subst fbar
  PowerSeries.map Polynomial.C coeffSeries *
    (PowerSeries.degExp (Polynomial.C lam) Polynomial.X).subst (PowerSeries.map Polynomial.C fbar)

/-- Unfolding identity for `lambdaShefferGenFun`. -/
theorem lambdaShefferGenFun_def (lam : R) {g f : R⟦X⟧}
    (hg : IsUnit (PowerSeries.constantCoeff g)) (hf1 : IsUnit (PowerSeries.coeff 1 f)) :
    lambdaShefferGenFun lam hg hf1 =
      PowerSeries.map Polynomial.C
          ((PowerSeries.invOfUnit g hg.unit).subst (f.substInvOfIsUnit hf1)) *
        (PowerSeries.degExp (Polynomial.C lam) Polynomial.X).subst
          (PowerSeries.map Polynomial.C (f.substInvOfIsUnit hf1)) := by rfl

/-- Explicit construction of the $\lambda$-Sheffer polynomial sequence $s_n(X)$ for $(g, f)$
via the generating function $\frac{1}{g(\bar{f}(t))} e_\lambda^X(\bar{f}(t)) =
\sum_{n=0}^{\infty} s_n(X) \frac{t^n}{n!}$. -/
noncomputable def lambdaShefferSeq (lam : R) {g f : R⟦X⟧}
    (hg : IsUnit (PowerSeries.constantCoeff g)) (hf1 : IsUnit (PowerSeries.coeff 1 f)) (n : ℕ) :
    R[X] :=
  (n.factorial : R) • PowerSeries.coeff n (lambdaShefferGenFun lam hg hf1)

/-- Unfolding identity for `lambdaShefferSeq`. -/
theorem lambdaShefferSeq_def (lam : R) {g f : R⟦X⟧}
    (hg : IsUnit (PowerSeries.constantCoeff g)) (hf1 : IsUnit (PowerSeries.coeff 1 f)) (n : ℕ) :
    lambdaShefferSeq lam hg hf1 n =
      (n.factorial : R) • PowerSeries.coeff n (lambdaShefferGenFun lam hg hf1) := by rfl

omit [Algebra ℚ R] in
private lemma constantCoeff_map_C_eq_zero {u : R⟦X⟧} (hu : PowerSeries.constantCoeff u = 0) :
    PowerSeries.constantCoeff (PowerSeries.map (Polynomial.C (R := R)) u) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, map_zero]

private lemma coeff_lambdaShefferGenFun_eq_sum (lam : R) {g f : R⟦X⟧}
    (hg : IsUnit (PowerSeries.constantCoeff g)) (hf1 : IsUnit (PowerSeries.coeff 1 f)) (n : ℕ) :
    PowerSeries.coeff n (lambdaShefferGenFun lam hg hf1) =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((j.factorial : ℚ)⁻¹ •
          PowerSeries.coeff n (((PowerSeries.invOfUnit g hg.unit).subst (f.substInvOfIsUnit hf1)) *
            (f.substInvOfIsUnit hf1) ^ j)) *
          degenerateDescPochhammer R lam j := by
  let fbar : R⟦X⟧ := f.substInvOfIsUnit hf1
  have hfbar0 : PowerSeries.constantCoeff fbar = 0 :=
    PowerSeries.constantCoeff_substInvOfIsUnit f hf1
  let hseries : R⟦X⟧ := (PowerSeries.invOfUnit g hg.unit).subst fbar
  change PowerSeries.coeff n (PowerSeries.map Polynomial.C hseries *
    (PowerSeries.degExp (Polynomial.C lam) Polynomial.X).subst
      (PowerSeries.map Polynomial.C fbar)) = _
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsubst_coeff : ∀ m,
      PowerSeries.coeff m ((PowerSeries.degExp (Polynomial.C lam) Polynomial.X).subst
        (PowerSeries.map Polynomial.C fbar)) =
      ∑ j ∈ Finset.range (m + 1),
        Polynomial.C ((j.factorial : ℚ)⁻¹ • PowerSeries.coeff m (fbar ^ j)) *
          degenerateDescPochhammer R lam j := by
    intro m
    rw [PowerSeries.coeff_subst_eq_sum_range _ (constantCoeff_map_C_eq_zero hfbar0)]
    simp only [smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_degExp, ← map_pow, PowerSeries.coeff_map, Algebra.smul_def,
      Algebra.smul_def, map_mul, RingHom.map_rat_algebraMap,
      show degenerateDescFactorial (Polynomial.C lam) (Polynomial.X : R[X]) j =
        degenerateDescPochhammer R lam j by
        simp [degenerateDescFactorial_def, degenerateDescPochhammer_def]]
    ring
  simp_rw [PowerSeries.coeff_map, hsubst_coeff, Finset.mul_sum]
  have hpad : ∀ a ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.range (n - a + 1),
        Polynomial.C (PowerSeries.coeff a hseries) *
          (Polynomial.C ((j.factorial : ℚ)⁻¹ • PowerSeries.coeff (n - a) (fbar ^ j)) *
            degenerateDescPochhammer R lam j) =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (PowerSeries.coeff a hseries *
          ((j.factorial : ℚ)⁻¹ • PowerSeries.coeff (n - a) (fbar ^ j))) *
          degenerateDescPochhammer R lam j := by
    intro a ha
    rw [Finset.mem_range] at ha
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot ↦ ?_).trans
      (Finset.sum_congr rfl fun j _ ↦ by simp only [map_mul, mul_assoc])
    · rw [Finset.mem_range, not_lt] at hnot
      have hzero : PowerSeries.coeff (n - a) (fbar ^ j) = 0 := by
        obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.mpr hfbar0
        rw [hu, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
      rw [hzero, smul_zero, map_zero, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum]
  congr 2
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def]; ring

/-- Key pairing formula for `lambdaShefferSeq`: for any $F \in R\llbracket t \rrbracket$,
$\langle F(t) \mid s_n(X) \rangle_\lambda = n!\, [t^n]\bigl(g(\bar{f}(t))^{-1} F(\bar{f}(t))\bigr)$.
-/
theorem lambdaFunctional_lambdaShefferSeq (lam : R) {g f : R⟦X⟧}
    (hg : IsUnit (PowerSeries.constantCoeff g)) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    (F : R⟦X⟧) (n : ℕ) :
    lambdaFunctional lam F (lambdaShefferSeq lam hg hf1 n) =
      (n.factorial : R) *
        PowerSeries.coeff n (((PowerSeries.invOfUnit g hg.unit).subst (f.substInvOfIsUnit hf1)) *
          F.subst (f.substInvOfIsUnit hf1)) := by
  set fbar : R⟦X⟧ := f.substInvOfIsUnit hf1
  have hfbar0 : PowerSeries.constantCoeff fbar = 0 :=
    PowerSeries.constantCoeff_substInvOfIsUnit f hf1
  set hseries : R⟦X⟧ := (PowerSeries.invOfUnit g hg.unit).subst fbar
  rw [lambdaShefferSeq, LinearMap.map_smul, smul_eq_mul, coeff_lambdaShefferGenFun_eq_sum]
  congr 1
  simp only [map_sum, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul,
    lambdaFunctional_degenerateDescPochhammer]
  have h1 : ∀ j ∈ Finset.range (n + 1),
      (j.factorial : ℚ)⁻¹ • PowerSeries.coeff n (hseries * fbar ^ j) *
        ((j.factorial : R) * PowerSeries.coeff j F) =
      PowerSeries.coeff j F * PowerSeries.coeff n (hseries * fbar ^ j) := by
    intro j _
    rw [Algebra.smul_def]
    have hj : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hq : algebraMap ℚ R (j.factorial : ℚ)⁻¹ * (j.factorial : R) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hj, map_one]
    calc
      algebraMap ℚ R (j.factorial : ℚ)⁻¹ * PowerSeries.coeff n (hseries * fbar ^ j) *
          ((j.factorial : R) * PowerSeries.coeff j F)
          = (algebraMap ℚ R (j.factorial : ℚ)⁻¹ * (j.factorial : R)) *
              (PowerSeries.coeff j F * PowerSeries.coeff n (hseries * fbar ^ j)) := by ring
      _ = PowerSeries.coeff j F * PowerSeries.coeff n (hseries * fbar ^ j) := by rw [hq, one_mul]
  rw [Finset.sum_congr rfl h1]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [PowerSeries.coeff_subst_eq_sum_range _ hfbar0, smul_eq_mul, Finset.mul_sum]
  have hpad : ∀ a ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.range (n - a + 1),
        PowerSeries.coeff a hseries *
          (PowerSeries.coeff j F * PowerSeries.coeff (n - a) (fbar ^ j)) =
      ∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff a hseries *
          (PowerSeries.coeff j F * PowerSeries.coeff (n - a) (fbar ^ j)) := by
    intro a ha
    rw [Finset.mem_range] at ha
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot ↦ ?_
    rw [Finset.mem_range, not_lt] at hnot
    have hzero : PowerSeries.coeff (n - a) (fbar ^ j) = 0 := by
      obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.mpr hfbar0
      rw [hu, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
    rw [hzero, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- The explicitly constructed sequence `lambdaShefferSeq lam hg hf1` is a $\lambda$-Sheffer
sequence for `(g, f)`. -/
theorem isLambdaSheffer_lambdaShefferSeq (lam : R) {g f : R⟦X⟧}
    (hg : IsUnit (PowerSeries.constantCoeff g)) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) :
    IsLambdaSheffer lam g f (lambdaShefferSeq lam hg hf1) := by
  intro n k
  rw [lambdaFunctional_lambdaShefferSeq]
  have hfbar := PowerSeries.HasSubst.substInvOfIsUnit f hf1
  have hinv_mul : ((PowerSeries.invOfUnit g hg.unit).subst (f.substInvOfIsUnit hf1)) *
      (g * f ^ k).subst (f.substInvOfIsUnit hf1) = (PowerSeries.X : R⟦X⟧) ^ k := by
    rw [PowerSeries.subst_mul hfbar, PowerSeries.subst_pow hfbar,
      PowerSeries.subst_substInvOfIsUnit_right f hf0 hf1, ← mul_assoc,
      ← PowerSeries.subst_mul hfbar, PowerSeries.invOfUnit_mul g hg.unit hg.unit_spec.symm,
      PowerSeries.subst_one, one_mul]
  rw [hinv_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

/-- Degree bound for `lambdaShefferSeq`: $\deg s_n \le n$. -/
theorem natDegree_lambdaShefferSeq_le (lam : R) {g f : R⟦X⟧}
    (hg : IsUnit (PowerSeries.constantCoeff g)) (hf1 : IsUnit (PowerSeries.coeff 1 f)) (n : ℕ) :
    (lambdaShefferSeq lam hg hf1 n).natDegree ≤ n := by
  rw [lambdaShefferSeq, coeff_lambdaShefferGenFun_eq_sum]
  refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_sum_le _ _).trans ?_)
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le n, fun j hj ↦ ?_⟩
  rw [Finset.mem_range] at hj
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  by_cases hnt : Nontrivial R
  · rw [natDegree_degenerateDescPochhammer]; omega
  · rw [not_nontrivial_iff_subsingleton] at hnt
    simp [Subsingleton.elim (degenerateDescPochhammer R lam j) 0]

/-- Leading coordinate of `lambdaShefferSeq` in the $(X)_{n, \lambda}$ basis is a unit. -/
theorem isUnit_degPochhammerCoord_lambdaShefferSeq (lam : R) {g f : R⟦X⟧}
    (hg : IsUnit (PowerSeries.constantCoeff g)) (hf1 : IsUnit (PowerSeries.coeff 1 f)) (n : ℕ) :
    IsUnit (degPochhammerCoord lam (lambdaShefferSeq lam hg hf1 n) n) := by
  let fbar : R⟦X⟧ := f.substInvOfIsUnit hf1
  have hfbar0 : PowerSeries.constantCoeff fbar = 0 :=
    PowerSeries.constantCoeff_substInvOfIsUnit f hf1
  have hfbar1 : IsUnit (PowerSeries.coeff 1 fbar) := by
    rw [PowerSeries.coeff_one_substInvOfIsUnit f hf1]
    exact Units.isUnit _
  have hsum : lambdaShefferSeq lam hg hf1 n =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((n.factorial : R) * ((j.factorial : ℚ)⁻¹ •
          PowerSeries.coeff n (((PowerSeries.invOfUnit g hg.unit).subst fbar) * fbar ^ j))) *
          degenerateDescPochhammer R lam j := by
    rw [lambdaShefferSeq, coeff_lambdaShefferGenFun_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
  rw [eq_degPochhammerCoord_of_eq_sum lam hsum n le_rfl]
  have hfact : (n.factorial : R) * ((n.factorial : ℚ)⁻¹ •
      PowerSeries.coeff n (((PowerSeries.invOfUnit g hg.unit).subst fbar) * fbar ^ n)) =
      PowerSeries.coeff n (((PowerSeries.invOfUnit g hg.unit).subst fbar) * fbar ^ n) := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]
  rw [hfact]
  obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.mpr hfbar0
  have hu0 : PowerSeries.constantCoeff u = PowerSeries.coeff 1 fbar := by
    rw [hu, PowerSeries.coeff_succ_X_mul 0 u, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hcoeffn : PowerSeries.coeff n (((PowerSeries.invOfUnit g hg.unit).subst fbar) * fbar ^ n) =
      ((hg.unit⁻¹ : Rˣ) : R) * (PowerSeries.coeff 1 fbar) ^ n := by
    rw [hu, mul_pow, ← mul_assoc, mul_comm _ (PowerSeries.X ^ n), mul_assoc,
      PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, hu0, ← hu]
    have hc : PowerSeries.constantCoeff ((PowerSeries.invOfUnit g hg.unit).subst fbar) =
        ((hg.unit⁻¹ : Rˣ) : R) := by
      rw [PowerSeries.constantCoeff_eq,
        PowerSeries.constantCoeff_subst_of_constantCoeff_zero hfbar0,
        PowerSeries.constantCoeff_invOfUnit]
      rfl
    rw [hc]
  rw [hcoeffn]
  exact (Units.isUnit _).mul (hfbar1.pow n)

/-- Any polynomial $p \in R[X]$ with $\deg p \le n$ is a linear combination of
`lambdaShefferSeq lam hg hf1 k` for $0 \le k \le n$. -/
private lemma exists_linear_comb_lambdaShefferSeq (lam : R) {g f : R⟦X⟧}
    (hg : IsUnit (PowerSeries.constantCoeff g)) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    (n : ℕ) (p : R[X]) (hp : p.natDegree ≤ n) :
    ∃ c : ℕ → R, p = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (c k) * lambdaShefferSeq lam hg hf1 k := by
  induction n generalizing p with
  | zero =>
    obtain ⟨u, hu⟩ := isUnit_degPochhammerCoord_lambdaShefferSeq lam hg hf1 0
    have hp0 : p = Polynomial.C (degPochhammerCoord lam p 0) := by
      simpa using polynomial_eq_sum_degPochhammerCoord_of_le lam p hp
    have hs0 : lambdaShefferSeq lam hg hf1 0 = Polynomial.C (u : R) := by
      simpa [hu] using polynomial_eq_sum_degPochhammerCoord_of_le lam
        (lambdaShefferSeq lam hg hf1 0) (natDegree_lambdaShefferSeq_le lam hg hf1 0)
    refine ⟨fun _ ↦ degPochhammerCoord lam p 0 * ((u⁻¹ : Rˣ) : R), ?_⟩
    rw [Finset.sum_range_one, hs0, ← map_mul, mul_assoc, Units.inv_mul, mul_one]
    exact hp0
  | succ n ih =>
    obtain ⟨u, hu⟩ := isUnit_degPochhammerCoord_lambdaShefferSeq lam hg hf1 (n + 1)
    let ctop : R := degPochhammerCoord lam p (n + 1) * ((u⁻¹ : Rˣ) : R)
    let q : R[X] := p - Polynomial.C ctop * lambdaShefferSeq lam hg hf1 (n + 1)
    have hq_deg : q.natDegree ≤ n := by
      have hq_le : q.natDegree ≤ n + 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le hp ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          (natDegree_lambdaShefferSeq_le lam hg hf1 (n + 1))
      have hq_top : degPochhammerCoord lam q (n + 1) = 0 := by
        have hsub : q = p + (-ctop) • lambdaShefferSeq lam hg hf1 (n + 1) := by
          simp [q, sub_eq_add_neg, Polynomial.smul_eq_C_mul]
        rw [hsub, degPochhammerCoord_add, degPochhammerCoord_smul, ← hu]
        dsimp [ctop]
        have hinv : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := Units.inv_mul u
        linear_combination -(degPochhammerCoord lam p (n + 1)) * hinv
      have hq_exp := polynomial_eq_sum_degPochhammerCoord_of_le lam q hq_le
      rw [Finset.sum_range_succ, hq_top, map_zero, zero_mul, add_zero] at hq_exp
      rw [hq_exp]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le n, fun j hj ↦ ?_⟩
      rw [Finset.mem_range] at hj
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      by_cases hnt : Nontrivial R
      · rw [natDegree_degenerateDescPochhammer]; omega
      · rw [not_nontrivial_iff_subsingleton] at hnt
        simp [Subsingleton.elim (degenerateDescPochhammer R lam j) 0]
    obtain ⟨c, hc⟩ := ih q hq_deg
    refine ⟨fun k ↦ if k = n + 1 then ctop else c k, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hcongr : ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (if k = n + 1 then ctop else c k) * lambdaShefferSeq lam hg hf1 k =
        ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * lambdaShefferSeq lam hg hf1 k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [ite_eq_right (by omega)]
    rw [hcongr, ← hc]
    dsimp [q]
    ring

/-- Expansion theorem for the canonical $\lambda$-Sheffer sequence `lambdaShefferSeq`:
every $p \in R[X]$ with $\deg p \le n$ expands as
$p(X) = \sum_{k=0}^{n} \frac{1}{k!} \langle g(t) f(t)^k \mid p(X) \rangle_\lambda\, s_k(X)$. -/
theorem poly_eq_sum_lambdaShefferSeq (lam : R) {g f : R⟦X⟧}
    (hg : IsUnit (PowerSeries.constantCoeff g)) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) {n : ℕ} {p : R[X]} (hp : p.natDegree ≤ n) :
    p = ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((k.factorial : ℚ)⁻¹ • lambdaFunctional lam (g * f ^ k) p) *
            lambdaShefferSeq lam hg hf1 k := by
  obtain ⟨c, hc⟩ := exists_linear_comb_lambdaShefferSeq lam hg hf1 n p hp
  have hshef := isLambdaSheffer_lambdaShefferSeq lam hg hf0 hf1
  have hck : ∀ k ∈ Finset.range (n + 1),
      (k.factorial : ℚ)⁻¹ • lambdaFunctional lam (g * f ^ k) p = c k := by
    intro k hk
    rw [hc, map_sum]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        lambdaFunctional lam (g * f ^ k) (Polynomial.C (c j) * lambdaShefferSeq lam hg hf1 j) =
        if j = k then c j * (j.factorial : R) else 0 := by
      intro j _
      rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul, hshef j k]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hk, Algebra.smul_def]
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hq : algebraMap ℚ R (k.factorial : ℚ)⁻¹ * (k.factorial : R) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hk0, map_one]
    calc
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ * (c k * (k.factorial : R))
          = c k * (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * (k.factorial : R)) := by ring
      _ = c k := by rw [hq, mul_one]
  conv_lhs => rw [hc]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [hck k hk]

/-- Uniqueness of $\lambda$-Sheffer sequences: any sequence `s` satisfying
`IsLambdaSheffer lam g f s` coincides with `lambdaShefferSeq lam hg hf1`. -/
theorem IsLambdaSheffer.eq_lambdaShefferSeq {lam : R} {g f : R⟦X⟧} {s : ℕ → R[X]}
    (hg : IsUnit (PowerSeries.constantCoeff g)) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) (hs : IsLambdaSheffer lam g f s) (n : ℕ) :
    s n = lambdaShefferSeq lam hg hf1 n := by
  let N : ℕ := max (s n).natDegree n
  have hexp := poly_eq_sum_lambdaShefferSeq lam hg hf0 hf1 (n := N) (p := s n) (by omega)
  rw [hexp, Finset.sum_eq_single n]
  · rw [hs n n, ite_eq_left rfl, Algebra.smul_def, ← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, map_one, one_mul]
  · intro k _ hkn
    rw [hs n k, ite_eq_right (Ne.symm hkn), smul_zero, map_zero, zero_mul]
  · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn

/-- Existence and uniqueness of a $\lambda$-Sheffer sequence for $(g, f)$ whenever
$g(0) \in R^\times$, $f(0) = 0$, and $[t^1] f \in R^\times$. -/
theorem existsUnique_isLambdaSheffer (lam : R) {g f : R⟦X⟧}
    (hg : IsUnit (PowerSeries.constantCoeff g)) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) :
    ∃! s : ℕ → R[X], IsLambdaSheffer lam g f s :=
  ⟨lambdaShefferSeq lam hg hf1, isLambdaSheffer_lambdaShefferSeq lam hg hf0 hf1, fun _ hs ↦
    funext (hs.eq_lambdaShefferSeq hg hf0 hf1)⟩

private lemma rat_inv_factorial_smul_nat_factorial_smul (n : ℕ) (p : R[X]) :
    (n.factorial : ℚ)⁻¹ • ((n.factorial : R) • p) = p := by
  have h1 : (n.factorial : R) • p = (n.factorial : ℚ) • p := by
    rw [← map_natCast (algebraMap ℚ R), algebraMap_smul]
  rw [h1, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

private lemma nat_factorial_smul_rat_inv_factorial_smul (n : ℕ) (p : R[X]) :
    (n.factorial : R) • ((n.factorial : ℚ)⁻¹ • p) = p := by
  have h1 : (n.factorial : R) • ((n.factorial : ℚ)⁻¹ • p) =
      (n.factorial : ℚ) • ((n.factorial : ℚ)⁻¹ • p) := by
    rw [← map_natCast (algebraMap ℚ R), algebraMap_smul]
  rw [h1, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

/-- Generating-function characterization of $\lambda$-Sheffer sequences:
$s_n(X) \sim (g(t), f(t))_\lambda$ if and only if
$\frac{1}{g(\bar{f}(t))} e_\lambda^X(\bar{f}(t)) = \sum_{n=0}^{\infty} s_n(X) \frac{t^n}{n!}$
in $R[X]\llbracket t \rrbracket$. -/
theorem isLambdaSheffer_iff_genFun (lam : R) {g f : R⟦X⟧}
    (hg : IsUnit (PowerSeries.constantCoeff g)) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) (s : ℕ → R[X]) :
    IsLambdaSheffer lam g f s ↔
      lambdaShefferGenFun lam hg hf1 =
        PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • s n := by
  constructor
  · intro hs
    ext n : 1
    rw [PowerSeries.coeff_mk, hs.eq_lambdaShefferSeq hg hf0 hf1 n, lambdaShefferSeq,
      rat_inv_factorial_smul_nat_factorial_smul]
  · intro hgen
    have hseq : s = lambdaShefferSeq lam hg hf1 := by
      funext n
      rw [lambdaShefferSeq, hgen, PowerSeries.coeff_mk,
        nat_factorial_smul_rat_inv_factorial_smul]
    rw [hseq]
    exact isLambdaSheffer_lambdaShefferSeq lam hg hf0 hf1

/-- General expansion theorem for any $\lambda$-Sheffer sequence
$s_n(X) \sim (g(t), f(t))_\lambda$: for any $p \in R[X]$ with $\deg p \le n$,
$p(X) = \sum_{k=0}^{n} \frac{1}{k!} \langle g(t) f(t)^k \mid p(X) \rangle_\lambda\, s_k(X)$. -/
theorem IsLambdaSheffer.poly_eq_sum {lam : R} {g f : R⟦X⟧} {s : ℕ → R[X]}
    (hg : IsUnit (PowerSeries.constantCoeff g)) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) (hs : IsLambdaSheffer lam g f s)
    {n : ℕ} {p : R[X]} (hp : p.natDegree ≤ n) :
    p = ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((k.factorial : ℚ)⁻¹ • lambdaFunctional lam (g * f ^ k) p) * s k := by
  have heq : ∀ k, s k = lambdaShefferSeq lam hg hf1 k := hs.eq_lambdaShefferSeq hg hf0 hf1
  simp_rw [heq]
  exact poly_eq_sum_lambdaShefferSeq lam hg hf0 hf1 hp

/-- Umbral transfer (connection constant) formula between two $\lambda$-Sheffer sequences
$s_n \sim (g, f)_\lambda$ and $r_n \sim (h, l)_\lambda$:
$s_n(X) = \sum_{k=0}^{n} c_{n, k}\, r_k(X)$ with
$c_{n, k} = \frac{1}{k!} \left\langle \frac{h(\bar{f}(t))}{g(\bar{f}(t))} (l(\bar{f}(t)))^k
\;\middle|\; (X)_{n, \lambda} \right\rangle_\lambda$. -/
theorem IsLambdaSheffer.transfer {lam : R} {g f h l : R⟦X⟧} {s r : ℕ → R[X]}
    (hg : IsUnit (PowerSeries.constantCoeff g)) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f))
    (hh : IsUnit (PowerSeries.constantCoeff h)) (hl0 : PowerSeries.constantCoeff l = 0)
    (hl1 : IsUnit (PowerSeries.coeff 1 l))
    (hs : IsLambdaSheffer lam g f s) (hr : IsLambdaSheffer lam h l r) (n : ℕ) :
    s n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((k.factorial : ℚ)⁻¹ •
        lambdaFunctional lam
          (((PowerSeries.invOfUnit g hg.unit).subst (f.substInvOfIsUnit hf1)) *
            (h * l ^ k).subst (f.substInvOfIsUnit hf1))
          (degenerateDescPochhammer R lam n)) * r k := by
  have hsn : s n = lambdaShefferSeq lam hg hf1 n := hs.eq_lambdaShefferSeq hg hf0 hf1 n
  have hdeg : (s n).natDegree ≤ n := hsn ▸ natDegree_lambdaShefferSeq_le lam hg hf1 n
  rw [hr.poly_eq_sum hh hl0 hl1 hdeg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsn, lambdaFunctional_lambdaShefferSeq, lambdaFunctional_degenerateDescPochhammer]

/-- Non-vacuity witness on `ℚ`: verifies concrete nontrivial evaluations of `compDegLog`,
`Combinatorics.degenerateStirlingFirstInv`, `degenerateStirlingSecond`, and `lambdaFunctional` at
$\lambda = 1 / 3$. -/
private theorem exists_lambdaUmbral_witness :
    Nontrivial ℚ ∧
      Combinatorics.degenerateStirlingFirstInv (1 / 3 : ℚ) 3 2 = -2 ∧
      degenerateStirlingSecond (1 / 3 : ℚ) 3 2 = 2 ∧
      lambdaFunctional (1 / 3 : ℚ) (compDegLog (1 / 3 : ℚ))
        (degenerateDescPochhammer ℚ (1 / 3 : ℚ) 2) = -2 / 3 := by
  have hc2 : PowerSeries.coeff 2 (compDegLog (1 / 3 : ℚ)) = -1 / 3 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, coeff_compDegLog_succ]
    rw [show Finset.Ico 1 2 = {1} by decide]
    norm_num [Nat.factorial]
  have h1 : Combinatorics.degenerateStirlingFirstInv (1 / 3 : ℚ) 3 2 = -2 := by
    rw [← coeff_compDegLog_pow_mul_factorial, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.reduceSub, coeff_compDegLog_zero, zero_mul, mul_zero,
      coeff_one_compDegLog, hc2, smul_eq_mul, Nat.factorial]
    norm_num
  have h2 : degenerateStirlingSecond (1 / 3 : ℚ) 3 2 = 2 := by
    rw [degenerateStirlingSecond_succ_succ, degenerateStirlingSecond_succ_succ]
    simp [degenerateStirlingSecond_self, degenerateStirlingSecond_succ_zero]
    norm_num
  have h3 : lambdaFunctional (1 / 3 : ℚ) (compDegLog (1 / 3 : ℚ))
      (degenerateDescPochhammer ℚ (1 / 3 : ℚ) 2) = -2 / 3 := by
    rw [lambdaFunctional_degenerateDescPochhammer, hc2]
    norm_num [Nat.factorial]
  exact ⟨inferInstance, h1, h2, h3⟩

end LambdaSheffer

end PaperLib.LambdaUmbral
