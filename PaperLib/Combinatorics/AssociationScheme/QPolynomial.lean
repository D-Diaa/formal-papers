module

public import PaperLib.Combinatorics.AssociationScheme.Krein
public import Mathlib.Data.Nat.Dist

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Q-Polynomial Association Schemes and Delsarte's Triangle Property

This module develops $Q$-polynomial (metric dual / cometric) association schemes and Delsarte's
triangle property for Krein parameters on top of
`PaperLib.Combinatorics.AssociationScheme.Krein`:

1. **Krein associativity**: `sum_kreinParam_mul_kreinParam` and
   `sum_re_kreinParam_mul_re_kreinParam`, expressing associativity of the Hadamard product
   $(E_a \odot E_b) \odot E_c = E_a \odot (E_b \odot E_c)$ on any primitive idempotent basis
   $(E_j)_{j \in J}$.
2. **$Q$-polynomial primitive idempotent bases**:
   `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial`, its `_def` and `_iff`
   characterizations, and the tridiagonal vanishing and positivity accessors
   `kreinParam_one_eq_zero_of_one_lt_dist`, `re_kreinParam_one_succ_pos`, and
   `re_kreinParam_one_pred_pos`.
3. **Delsarte's triangle property**: upper vanishing
   `kreinParam_eq_zero_of_add_lt` ($i + j < k \implies q_{ij}^k = 0$) and upper-diagonal
   positivity `re_kreinParam_add_pos` ($i + j \le d \implies q_{ij}^{i + j} > 0$) for any
   $Q$-polynomial primitive idempotent basis, together with lower vanishing
   `kreinParam_eq_zero_of_lt_dist`, full triangle vanishing `kreinParam_eq_zero_of_not_triangle`,
   and difference-index positivity `re_kreinParam_sub_pos` ($i \le j \implies q_{ij}^{j - i} > 0$)
   for symmetric schemes.
4. **Concrete witnesses**: $Q$-polynomiality of the $1$-class complete scheme
   `completeSchemeIdempotent` and the $2$-class Hamming scheme $H(2, 2)$
   (`cycleFourSchemeIdempotent`), plus non-$Q$-polynomiality when swapping idempotents `1` and `2`
   of `cycleFourSchemeIdempotent`.

## Main declarations

* `IsAssociationScheme.IsPrimitiveIdempotentBasis.sum_kreinParam_mul_kreinParam`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.sum_re_kreinParam_mul_re_kreinParam`:
  Krein parameter associativity identities.
* `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.isQPolynomial_def`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.isQPolynomial_iff`,
  `IsQPolynomial.kreinParam_one_eq_zero_of_one_lt_dist`,
  `IsQPolynomial.re_kreinParam_one_succ_pos`,
  `IsQPolynomial.re_kreinParam_one_pred_pos`:
  $Q$-polynomial primitive idempotent basis predicate and API.
* `IsQPolynomial.kreinParam_eq_zero_of_add_lt`,
  `IsQPolynomial.re_kreinParam_add_pos`,
  `IsQPolynomial.kreinParam_eq_zero_of_lt_dist`,
  `IsQPolynomial.kreinParam_eq_zero_of_not_triangle`,
  `IsQPolynomial.re_kreinParam_sub_pos`:
  Delsarte's triangle property for Krein parameters.
* `AssociationScheme.isQPolynomial_completeSchemeIdempotent`,
  `AssociationScheme.isQPolynomial_cycleFourSchemeIdempotent`,
  `AssociationScheme.not_isQPolynomial_cycleFourSchemeIdempotent_swap`:
  concrete $Q$-polynomial and non-$Q$-polynomial scheme witnesses.
-/

public section

open scoped Matrix
open AssociationScheme

section KreinAssociativity

variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J] [DecidableEq J]
  {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A} {j₀ : J}
  {E : J → Matrix X X ℂ}

namespace IsAssociationScheme.IsPrimitiveIdempotentBasis

/-- **Krein associativity**: associativity of the Hadamard product
$(E_a \odot E_b) \odot E_c = E_a \odot (E_b \odot E_c)$ yields
$\sum_{u \in J} q_{a, b}^u q_{u, c}^k = \sum_{s \in J} q_{b, c}^s q_{a, s}^k$. -/
theorem sum_kreinParam_mul_kreinParam (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (a b c k : J) :
    ∑ u : J, kreinParam E a b u * kreinParam E u c k =
      ∑ s : J, kreinParam E b c s * kreinParam E a s k := by
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  have hinv_sq_ne : (((Fintype.card X : ℂ) ^ 2)⁻¹) ≠ 0 :=
    inv_ne_zero (pow_ne_zero 2 hcard_ne)
  have hinv_eq : (Fintype.card X : ℂ)⁻¹ * (Fintype.card X : ℂ)⁻¹ =
      ((Fintype.card X : ℂ) ^ 2)⁻¹ := by ring
  have hlhs : (E a ⊙ E b) ⊙ E c = (((Fintype.card X : ℂ) ^ 2)⁻¹) •
      ∑ l : J, (∑ u : J, kreinParam E a b u * kreinParam E u c l) • E l := by
    calc (E a ⊙ E b) ⊙ E c
        = (((Fintype.card X : ℂ)⁻¹) • ∑ u : J, kreinParam E a b u • E u) ⊙ E c := by
          rw [hE.hadamard_eq_smul_sum_kreinParam a b]
      _ = ((Fintype.card X : ℂ)⁻¹) • ∑ u : J, kreinParam E a b u • (E u ⊙ E c) := by
          rw [Matrix.smul_hadamard]; congr 1
          ext x y
          simp only [Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun u _ ↦ by ring
      _ = ((Fintype.card X : ℂ)⁻¹) • ∑ u : J, kreinParam E a b u •
            (((Fintype.card X : ℂ)⁻¹) • ∑ l : J, kreinParam E u c l • E l) := by
          congr 1; exact Finset.sum_congr rfl fun u _ ↦ by
            rw [hE.hadamard_eq_smul_sum_kreinParam u c]
      _ = (((Fintype.card X : ℂ) ^ 2)⁻¹) •
            ∑ l : J, (∑ u : J, kreinParam E a b u * kreinParam E u c l) • E l := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          congr 1; rw [← hinv_eq]; ring
  have hrhs : E a ⊙ (E b ⊙ E c) = (((Fintype.card X : ℂ) ^ 2)⁻¹) •
      ∑ l : J, (∑ s : J, kreinParam E b c s * kreinParam E a s l) • E l := by
    calc E a ⊙ (E b ⊙ E c)
        = E a ⊙ (((Fintype.card X : ℂ)⁻¹) • ∑ s : J, kreinParam E b c s • E s) := by
          rw [hE.hadamard_eq_smul_sum_kreinParam b c]
      _ = ((Fintype.card X : ℂ)⁻¹) • ∑ s : J, kreinParam E b c s • (E a ⊙ E s) := by
          rw [Matrix.hadamard_smul]; congr 1
          ext x y
          simp only [Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ((Fintype.card X : ℂ)⁻¹) • ∑ s : J, kreinParam E b c s •
            (((Fintype.card X : ℂ)⁻¹) • ∑ l : J, kreinParam E a s l • E l) := by
          congr 1; exact Finset.sum_congr rfl fun s _ ↦ by
            rw [hE.hadamard_eq_smul_sum_kreinParam a s]
      _ = (((Fintype.card X : ℂ) ^ 2)⁻¹) •
            ∑ l : J, (∑ s : J, kreinParam E b c s * kreinParam E a s l) • E l := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          congr 1; rw [← hinv_eq]; ring
  have hassoc : (E a ⊙ E b) ⊙ E c = E a ⊙ (E b ⊙ E c) :=
    Matrix.ext fun x y ↦ mul_assoc _ _ _
  have hsum :
      ∑ l : J, (∑ u : J, kreinParam E a b u * kreinParam E u c l) • E l =
        ∑ l : J, (∑ s : J, kreinParam E b c s * kreinParam E a s l) • E l :=
    smul_right_injective (Matrix X X ℂ) hinv_sq_ne (hlhs.symm.trans (hassoc.trans hrhs))
  have hdiff :
      ∑ l : J, ((∑ u : J, kreinParam E a b u * kreinParam E u c l) -
        (∑ s : J, kreinParam E b c s * kreinParam E a s l)) • E l = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact hsum
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hE.linearIndependent _ hdiff k)

/-- Real-part form of Krein associativity:
$\sum_{u \in J} \mathrm{Re}(q_{a, b}^u)\,\mathrm{Re}(q_{u, c}^k) =
\sum_{s \in J} \mathrm{Re}(q_{b, c}^s)\,\mathrm{Re}(q_{a, s}^k)$. -/
theorem sum_re_kreinParam_mul_re_kreinParam (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (a b c k : J) :
    ∑ u : J, (kreinParam E a b u).re * (kreinParam E u c k).re =
      ∑ s : J, (kreinParam E b c s).re * (kreinParam E a s k).re := by
  have h := congr_arg Complex.re (hE.sum_kreinParam_mul_kreinParam a b c k)
  simpa [Complex.re_sum, Complex.mul_re, hE.im_kreinParam_eq_zero] using h

end IsAssociationScheme.IsPrimitiveIdempotentBasis

end KreinAssociativity

section QPolynomialAndTriangle

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
  {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A} {d : ℕ}
  {E : Fin (d + 1) → Matrix X X ℂ}

namespace IsAssociationScheme.IsPrimitiveIdempotentBasis

/-- A primitive idempotent basis $(E_j)_{j = 0}^d$ (with $E_0 = |X|^{-1} J_X$) is
*$Q$-polynomial* (cometric with respect to this ordering) if whenever $d > 0$, multiplication by
$E_1$ under the Hadamard product is tridiagonal ($q_{1, j}^k = 0$ for $|j - k| > 1$) with
strictly positive superdiagonal and subdiagonal Krein parameters $q_{1, j}^{j + 1} > 0$
($j + 1 \le d$) and $q_{1, j}^{j - 1} > 0$ ($1 \le j \le d$). -/
def IsQPolynomial (_hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E) : Prop :=
  ∀ (hd : 0 < d),
    (∀ j k : Fin (d + 1), 1 < Nat.dist j.val k.val →
      kreinParam E ⟨1, Nat.succ_lt_succ hd⟩ j k = 0) ∧
    (∀ (j : ℕ) (hj : j + 1 ≤ d),
      0 < (kreinParam E ⟨1, Nat.succ_lt_succ hd⟩ ⟨j, by omega⟩ ⟨j + 1, by omega⟩).re) ∧
    (∀ (j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d),
      0 < (kreinParam E ⟨1, Nat.succ_lt_succ hd⟩ ⟨j, by omega⟩ ⟨j - 1, by omega⟩).re)

/-- Definitional unfolding of `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial`. -/
lemma isQPolynomial_def (hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E) :
    hE.IsQPolynomial = (∀ (hd : 0 < d),
      (∀ j k : Fin (d + 1), 1 < Nat.dist j.val k.val →
        kreinParam E ⟨1, Nat.succ_lt_succ hd⟩ j k = 0) ∧
      (∀ (j : ℕ) (hj : j + 1 ≤ d),
        0 < (kreinParam E ⟨1, Nat.succ_lt_succ hd⟩ ⟨j, by omega⟩ ⟨j + 1, by omega⟩).re) ∧
      (∀ (j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d),
        0 < (kreinParam E ⟨1, Nat.succ_lt_succ hd⟩ ⟨j, by omega⟩ ⟨j - 1, by omega⟩).re)) := by
  rw [IsQPolynomial]

/-- Characterization of `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial`. -/
lemma isQPolynomial_iff (hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E) :
    hE.IsQPolynomial ↔ ∀ (hd : 0 < d),
      (∀ j k : Fin (d + 1), 1 < Nat.dist j.val k.val →
        kreinParam E ⟨1, Nat.succ_lt_succ hd⟩ j k = 0) ∧
      (∀ (j : ℕ) (hj : j + 1 ≤ d),
        0 < (kreinParam E ⟨1, Nat.succ_lt_succ hd⟩ ⟨j, by omega⟩ ⟨j + 1, by omega⟩).re) ∧
      (∀ (j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d),
        0 < (kreinParam E ⟨1, Nat.succ_lt_succ hd⟩ ⟨j, by omega⟩ ⟨j - 1, by omega⟩).re) := by
  rw [isQPolynomial_def]

namespace IsQPolynomial

/-- Tridiagonal vanishing for a $Q$-polynomial ordering:
$q_{1, j}^k = 0$ whenever $|j - k| > 1$. -/
lemma kreinParam_one_eq_zero_of_one_lt_dist
    {hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    (hd : 0 < d) {j k : Fin (d + 1)} (hdist : 1 < Nat.dist j.val k.val) :
    kreinParam E ⟨1, Nat.succ_lt_succ hd⟩ j k = 0 :=
  ((isQPolynomial_iff hE).mp hQ hd).1 j k hdist

/-- Positive superdiagonal Krein parameters $b_j^* = q_{1, j}^{j + 1} > 0$ for $j + 1 \le d$. -/
lemma re_kreinParam_one_succ_pos
    {hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    (hd : 0 < d) (j : ℕ) (hj : j + 1 ≤ d) :
    0 < (kreinParam E ⟨1, Nat.succ_lt_succ hd⟩ ⟨j, by omega⟩ ⟨j + 1, by omega⟩).re :=
  ((isQPolynomial_iff hE).mp hQ hd).2.1 j hj

/-- Positive subdiagonal Krein parameters $c_j^* = q_{1, j}^{j - 1} > 0$ for $1 \le j \le d$. -/
lemma re_kreinParam_one_pred_pos
    {hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    (hd : 0 < d) (j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d) :
    0 < (kreinParam E ⟨1, Nat.succ_lt_succ hd⟩ ⟨j, by omega⟩ ⟨j - 1, by omega⟩).re :=
  ((isQPolynomial_iff hE).mp hQ hd).2.2 j hj1 hjd

/-- **Delsarte's triangle property (upper vanishing)**: in any $Q$-polynomial
primitive idempotent basis $(E_j)_{j = 0}^d$, $q_{ij}^k = 0$ whenever $i + j < k$. -/
theorem kreinParam_eq_zero_of_add_lt
    {hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {i j k : Fin (d + 1)} (hlt : i.val + j.val < k.val) :
    kreinParam E i j k = 0 := by
  have hmain : ∀ n : ℕ, ∀ i j k : Fin (d + 1),
      i.val = n → i.val + j.val < k.val → kreinParam E i j k = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i j k hi hlt'
      rcases lt_trichotomy n 1 with hn0 | rfl | hn1
      · have hi0 : n = 0 := by omega
        subst hi0
        have hi_eq : i = 0 := Fin.ext hi
        have hjk : j ≠ k := fun h ↦ by omega
        rw [hi_eq, hE.kreinParam_j₀_left, ite_eq_right_iff.mpr fun heq ↦ absurd heq hjk]
      · have hd : 0 < d := by omega
        have hi_eq : i = ⟨1, Nat.succ_lt_succ hd⟩ := Fin.ext hi
        have hdist : 1 < Nat.dist j.val k.val := by
          rw [Nat.dist_eq_max_sub_min]; omega
        rw [hi_eq]
        exact hQ.kreinParam_one_eq_zero_of_one_lt_dist hd hdist
      · have hd : 0 < d := by omega
        let m : Fin (d + 1) := ⟨n - 1, by omega⟩
        have hm_val : m.val = n - 1 := rfl
        let one : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
        have hassoc := hE.sum_re_kreinParam_mul_re_kreinParam one m j k
        have hlhs_eq : ∑ u : Fin (d + 1),
            (kreinParam E one m u).re * (kreinParam E u j k).re =
            (kreinParam E one m i).re * (kreinParam E i j k).re := by
          refine Finset.sum_eq_single i (fun u _ hui ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)
          by_cases hu : u.val < i.val
          · have hzero : kreinParam E u j k = 0 :=
              ih u.val (hi ▸ hu) u j k rfl (by omega)
            simp [hzero]
          · have hdist : 1 < Nat.dist m.val u.val := by
              have hne : u.val ≠ i.val := fun heq ↦ hui (Fin.ext heq)
              rw [Nat.dist_eq_max_sub_min, hm_val]; omega
            have hzero : kreinParam E one m u = 0 :=
              hQ.kreinParam_one_eq_zero_of_one_lt_dist hd hdist
            simp [hzero]
        have hrhs_zero : ∑ s : Fin (d + 1),
            (kreinParam E m j s).re * (kreinParam E one s k).re = 0 := by
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          by_cases hs : m.val + j.val < s.val
          · have hzero : kreinParam E m j s = 0 := ih m.val (by omega) m j s rfl hs
            simp [hzero]
          · have hdist : 1 < Nat.dist s.val k.val := by
              rw [Nat.dist_eq_max_sub_min]; rw [hm_val] at hs; omega
            have hzero : kreinParam E one s k = 0 :=
              hQ.kreinParam_one_eq_zero_of_one_lt_dist hd hdist
            simp [hzero]
        have hmul_zero : (kreinParam E one m i).re * (kreinParam E i j k).re = 0 := by
          linarith
        have hpos_step : 0 < (kreinParam E one m i).re := by
          have hpos := hQ.re_kreinParam_one_succ_pos hd (n - 1) (by omega)
          have hm_eq : (⟨n - 1, by omega⟩ : Fin (d + 1)) = m := rfl
          have hi_eq : (⟨(n - 1) + 1, by omega⟩ : Fin (d + 1)) = i := Fin.ext (by simp; omega)
          rwa [hm_eq, hi_eq] at hpos
        have hre_zero : (kreinParam E i j k).re = 0 :=
          (_root_.mul_eq_zero.mp hmul_zero).resolve_left hpos_step.ne'
        rw [hE.kreinParam_eq_ofReal_re i j k, hre_zero, Complex.ofReal_zero]
  exact hmain i.val i j k rfl hlt

/-- **Delsarte's triangle property (upper-diagonal positivity)**: in any
$Q$-polynomial primitive idempotent basis $(E_j)_{j = 0}^d$, $\mathrm{Re}(q_{ij}^{i + j}) > 0$
whenever $i + j \le d$. -/
theorem re_kreinParam_add_pos
    {hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {i j : Fin (d + 1)} (h : i.val + j.val ≤ d) :
    0 < (kreinParam E i j ⟨i.val + j.val, Nat.lt_succ_of_le h⟩).re := by
  have hmain : ∀ n : ℕ, ∀ (i j : Fin (d + 1)) (h : i.val + j.val ≤ d),
      i.val = n → 0 < (kreinParam E i j ⟨i.val + j.val, Nat.lt_succ_of_le h⟩).re := by
    intro n
    induction n with
    | zero =>
      intro i j h hi
      have hi0 : i = 0 := Fin.ext hi
      rw [show (⟨i.val + j.val, Nat.lt_succ_of_le h⟩ : Fin (d + 1)) = j from
        Fin.ext (by simp [hi])]
      rw [hi0, hE.kreinParam_j₀_left]
      simp
    | succ m ih =>
      intro i j h hi
      have hd : 0 < d := by omega
      let one : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
      let m' : Fin (d + 1) := ⟨m, by omega⟩
      have hm'_val : m'.val = m := rfl
      let k : Fin (d + 1) := ⟨i.val + j.val, Nat.lt_succ_of_le h⟩
      have hk_val : k.val = i.val + j.val := rfl
      have hassoc := hE.sum_re_kreinParam_mul_re_kreinParam one m' j k
      have hlhs_eq : ∑ u : Fin (d + 1),
          (kreinParam E one m' u).re * (kreinParam E u j k).re =
          (kreinParam E one m' i).re * (kreinParam E i j k).re := by
        refine Finset.sum_eq_single i (fun u _ hui ↦ ?_)
          (fun hmem ↦ absurd (Finset.mem_univ i) hmem)
        by_cases hu : u.val < i.val
        · have hzero : kreinParam E u j k = 0 :=
            hQ.kreinParam_eq_zero_of_add_lt (by rw [hk_val]; omega)
          simp [hzero]
        · have hdist : 1 < Nat.dist m'.val u.val := by
            have hne : u.val ≠ i.val := fun heq ↦ hui (Fin.ext heq)
            rw [Nat.dist_eq_max_sub_min, hm'_val]; omega
          have hzero : kreinParam E one m' u = 0 :=
            hQ.kreinParam_one_eq_zero_of_one_lt_dist hd hdist
          simp [hzero]
      let s₀ : Fin (d + 1) := ⟨m + j.val, by omega⟩
      have hs₀_pos : 0 < (kreinParam E m' j s₀).re * (kreinParam E one s₀ k).re := by
        have h1 : 0 < (kreinParam E m' j s₀).re := by
          have hsub := ih m' j (by rw [hm'_val]; omega) hm'_val
          have hs₀_eq : (⟨m'.val + j.val, Nat.lt_succ_of_le (by rw [hm'_val]; omega)⟩ :
              Fin (d + 1)) = s₀ := Fin.ext (by simp [hm'_val, s₀])
          rwa [hs₀_eq] at hsub
        have h2 : 0 < (kreinParam E one s₀ k).re := by
          have hpos := hQ.re_kreinParam_one_succ_pos hd (m + j.val) (by omega)
          have hs₀_eq : (⟨m + j.val, by omega⟩ : Fin (d + 1)) = s₀ := rfl
          have hk_eq : (⟨(m + j.val) + 1, by omega⟩ : Fin (d + 1)) = k :=
            Fin.ext (by simp [hk_val]; omega)
          rwa [hs₀_eq, hk_eq] at hpos
        exact mul_pos h1 h2
      have hrhs_pos : 0 < ∑ s : Fin (d + 1),
          (kreinParam E m' j s).re * (kreinParam E one s k).re := by
        have hnonneg : ∀ s ∈ (Finset.univ : Finset (Fin (d + 1))),
            0 ≤ (kreinParam E m' j s).re * (kreinParam E one s k).re := fun s _ ↦
          mul_nonneg (hE.re_kreinParam_nonneg m' j s) (hE.re_kreinParam_nonneg one s k)
        exact lt_of_lt_of_le hs₀_pos (Finset.single_le_sum hnonneg (Finset.mem_univ s₀))
      have hpos_step : 0 < (kreinParam E one m' i).re := by
        have hpos := hQ.re_kreinParam_one_succ_pos hd m (by omega)
        have hm'_eq : (⟨m, by omega⟩ : Fin (d + 1)) = m' := rfl
        have hi_eq : (⟨m + 1, by omega⟩ : Fin (d + 1)) = i := Fin.ext (by simp; omega)
        rwa [hm'_eq, hi_eq] at hpos
      have hmul_pos : 0 < (kreinParam E one m' i).re * (kreinParam E i j k).re := by
        linarith
      exact pos_of_mul_pos_right hmul_pos hpos_step.le
  exact hmain i.val i j h rfl

/-- **Delsarte's triangle property (lower vanishing)**: in a symmetric
$Q$-polynomial scheme, $q_{ij}^k = 0$ whenever $k < |i - j|$. -/
theorem kreinParam_eq_zero_of_lt_dist (hsym : IsSymmAssociationScheme i₀ A)
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {i j k : Fin (d + 1)} (hlt : k.val < Nat.dist i.val j.val) :
    kreinParam E i j k = 0 := by
  have hm_ne : (AssociationScheme.multiplicity (E k) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hE.multiplicity_pos k).ne'
  rw [Nat.dist_eq_max_sub_min] at hlt
  by_cases hij : i.val ≤ j.val
  · have hrec := hE.multiplicity_mul_kreinParam_of_isSymm hsym i j k
    have hzero : kreinParam E i k j = 0 := hQ.kreinParam_eq_zero_of_add_lt (by omega)
    rw [hzero, mul_zero] at hrec
    exact (_root_.mul_eq_zero.mp hrec).resolve_left hm_ne
  · have hrec := hE.multiplicity_mul_kreinParam_of_isSymm hsym j i k
    have hzero : kreinParam E j k i = 0 := hQ.kreinParam_eq_zero_of_add_lt (by omega)
    rw [hzero, mul_zero] at hrec
    rw [kreinParam_comm]
    exact (_root_.mul_eq_zero.mp hrec).resolve_left hm_ne

/-- **Delsarte's triangle property (full triangle condition)**: in a symmetric
$Q$-polynomial scheme, $q_{ij}^k = 0$ unless $|i - j| \le k \le i + j$. -/
theorem kreinParam_eq_zero_of_not_triangle (hsym : IsSymmAssociationScheme i₀ A)
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {i j k : Fin (d + 1)} (hnot : ¬ (Nat.dist i.val j.val ≤ k.val ∧ k.val ≤ i.val + j.val)) :
    kreinParam E i j k = 0 := by
  rw [not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt | hlt
  · exact hQ.kreinParam_eq_zero_of_lt_dist hsym hlt
  · exact hQ.kreinParam_eq_zero_of_add_lt hlt

/-- **Delsarte's triangle property (lower-diagonal positivity)**: in a symmetric
$Q$-polynomial scheme, $\mathrm{Re}(q_{ij}^{j - i}) > 0$ whenever $i \le j$. -/
theorem re_kreinParam_sub_pos (hsym : IsSymmAssociationScheme i₀ A)
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {i j : Fin (d + 1)} (hij : i.val ≤ j.val) :
    0 < (kreinParam E i j ⟨j.val - i.val, by omega⟩).re := by
  let k : Fin (d + 1) := ⟨j.val - i.val, by omega⟩
  have hk_val : k.val = j.val - i.val := rfl
  have hrec := congr_arg Complex.re (hE.multiplicity_mul_kreinParam_of_isSymm hsym i j k)
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at hrec
  have hpos_add : 0 < (kreinParam E i k j).re := by
    have h := hQ.re_kreinParam_add_pos (i := i) (j := k) (by rw [hk_val]; omega)
    have hj_eq : (⟨i.val + k.val, Nat.lt_succ_of_le (by rw [hk_val]; omega)⟩ : Fin (d + 1)) = j :=
      Fin.ext (by simp [hk_val]; omega)
    rwa [hj_eq] at h
  have hmk_pos : (0 : ℝ) < (AssociationScheme.multiplicity (E k) : ℝ) :=
    Nat.cast_pos.mpr (hE.multiplicity_pos k)
  have hmj_pos : (0 : ℝ) < (AssociationScheme.multiplicity (E j) : ℝ) :=
    Nat.cast_pos.mpr (hE.multiplicity_pos j)
  have hrhs_pos : 0 < (AssociationScheme.multiplicity (E j) : ℝ) * (kreinParam E i k j).re :=
    mul_pos hmj_pos hpos_add
  have hlhs_pos : 0 < (AssociationScheme.multiplicity (E k) : ℝ) * (kreinParam E i j k).re :=
    hrec.symm ▸ hrhs_pos
  exact pos_of_mul_pos_right hlhs_pos hmk_pos.le

end IsQPolynomial

end IsAssociationScheme.IsPrimitiveIdempotentBasis

end QPolynomialAndTriangle

section ConcreteWitnesses

namespace AssociationScheme

/-- The $1$-class complete scheme `completeSchemeIdempotent X` is $Q$-polynomial on any finite
nontrivial vertex type `X`. -/
theorem isQPolynomial_completeSchemeIdempotent (X : Type*) [Fintype X] [DecidableEq X]
    [Nontrivial X] :
    (isPrimitiveIdempotentBasis_completeSchemeIdempotent X).IsQPolynomial := by
  have hE := isPrimitiveIdempotentBasis_completeSchemeIdempotent X
  have hsym := isSymmAssociationScheme_completeSchemeAdj X
  rw [hE.isQPolynomial_iff]
  intro hd
  refine ⟨fun j k hdist ↦ ?_, fun j hj ↦ ?_, fun j hj1 hjd ↦ ?_⟩
  · exfalso; revert j k hdist; decide
  · obtain rfl : j = 0 := by omega
    have hq : kreinParam (completeSchemeIdempotent X) 1 0 1 = 1 := by
      simpa using hE.kreinParam_j₀_right 1 1
    simp [hq]
  · obtain rfl : j = 1 := by omega
    have hq : kreinParam (completeSchemeIdempotent X) 1 1 0 =
        (AssociationScheme.multiplicity (completeSchemeIdempotent X 1) : ℂ) := by
      simpa using hE.kreinParam_j₀_upper_of_isSymm hsym 1 1
    rw [show (⟨1, Nat.succ_lt_succ hd⟩ : Fin 2) = 1 from rfl,
      show (⟨1 - 1, by omega⟩ : Fin 2) = 0 from rfl, hq, Complex.natCast_re]
    exact Nat.cast_pos.mpr (hE.multiplicity_pos 1)

private lemma hadamard_cycleFourSchemeIdempotent_eq :
    (cycleFourSchemeIdempotent 1 ⊙ cycleFourSchemeIdempotent 1 =
      ((Fintype.card (Bool × Bool) : ℂ)⁻¹) •
        ∑ k : Fin 3, (![2, 0, 2] : Fin 3 → ℂ) k • cycleFourSchemeIdempotent k) ∧
    (cycleFourSchemeIdempotent 1 ⊙ cycleFourSchemeIdempotent 2 =
      ((Fintype.card (Bool × Bool) : ℂ)⁻¹) •
        ∑ k : Fin 3, (![0, 1, 0] : Fin 3 → ℂ) k • cycleFourSchemeIdempotent k) ∧
    (cycleFourSchemeIdempotent 2 ⊙ cycleFourSchemeIdempotent 2 =
      ((Fintype.card (Bool × Bool) : ℂ)⁻¹) •
        ∑ k : Fin 3, (![1, 0, 0] : Fin 3 → ℂ) k • cycleFourSchemeIdempotent k) := by
  have hA := isSymmAssociationScheme_cycleFourSchemeAdj.1
  have hcard : (Fintype.card (Bool × Bool) : ℂ) = 4 := by norm_num
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext x y
    obtain ⟨r, hr, _⟩ := hA.existsUnique_apply_eq_one x y
    have hz : ∀ s ≠ r, cycleFourSchemeAdj s x y = 0 := fun s hs ↦
      apply_eq_zero_of_ne_of_sum_allOnes hA.isZeroOneMatrix hA.sum_eq_allOnes hr hs
    simp only [Matrix.hadamard_apply, Matrix.smul_apply, Fin.sum_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      cycleFourSchemeIdempotent_zero, cycleFourSchemeIdempotent_one,
      cycleFourSchemeIdempotent_two, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, hcard]
    rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · have h0 : cycleFourSchemeAdj 0 x y = 1 := hr
      have h1 : cycleFourSchemeAdj 1 x y = 0 := hz 1 (by decide)
      have h2 : cycleFourSchemeAdj 2 x y = 0 := hz 2 (by decide)
      rw [h0, h1, h2]; norm_num
    · have h0 : cycleFourSchemeAdj 0 x y = 0 := hz 0 (by decide)
      have h1 : cycleFourSchemeAdj 1 x y = 1 := hr
      have h2 : cycleFourSchemeAdj 2 x y = 0 := hz 2 (by decide)
      rw [h0, h1, h2]; norm_num
    · have h0 : cycleFourSchemeAdj 0 x y = 0 := hz 0 (by decide)
      have h1 : cycleFourSchemeAdj 1 x y = 0 := hz 1 (by decide)
      have h2 : cycleFourSchemeAdj 2 x y = 1 := hr
      rw [h0, h1, h2]; norm_num

private lemma kreinParam_cycleFourScheme_one_one (k : Fin 3) :
    kreinParam cycleFourSchemeIdempotent 1 1 k = (![2, 0, 2] : Fin 3 → ℂ) k :=
  (isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent.eq_kreinParam_of_hadamard_eq
    hadamard_cycleFourSchemeIdempotent_eq.1 k).symm

private lemma kreinParam_cycleFourScheme_one_two (k : Fin 3) :
    kreinParam cycleFourSchemeIdempotent 1 2 k = (![0, 1, 0] : Fin 3 → ℂ) k :=
  (isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent.eq_kreinParam_of_hadamard_eq
    hadamard_cycleFourSchemeIdempotent_eq.2.1 k).symm

private lemma kreinParam_cycleFourScheme_two_two (k : Fin 3) :
    kreinParam cycleFourSchemeIdempotent 2 2 k = (![1, 0, 0] : Fin 3 → ℂ) k :=
  (isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent.eq_kreinParam_of_hadamard_eq
    hadamard_cycleFourSchemeIdempotent_eq.2.2 k).symm

/-- The $2$-class Hamming scheme $H(2, 2)$ (`cycleFourSchemeIdempotent`) is $Q$-polynomial. -/
theorem isQPolynomial_cycleFourSchemeIdempotent :
    isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent.IsQPolynomial := by
  have hE := isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent
  rw [hE.isQPolynomial_iff]
  intro hd
  refine ⟨fun j k hdist ↦ ?_, fun j hj ↦ ?_, fun j hj1 hjd ↦ ?_⟩
  · fin_cases j <;> fin_cases k
    · exfalso; revert hdist; decide
    · exfalso; revert hdist; decide
    · simpa [Fin.mk_one] using hE.kreinParam_j₀_right 1 2
    · exfalso; revert hdist; decide
    · exfalso; revert hdist; decide
    · exfalso; revert hdist; decide
    · simpa [Fin.mk_one] using kreinParam_cycleFourScheme_one_two 0
    · exfalso; revert hdist; decide
    · exfalso; revert hdist; decide
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · have hq : kreinParam cycleFourSchemeIdempotent 1 0 1 = 1 := by
        simpa using hE.kreinParam_j₀_right 1 1
      simp [hq]
    · have hq : kreinParam cycleFourSchemeIdempotent 1 1 2 = 2 := by
        simpa using kreinParam_cycleFourScheme_one_one 2
      simp [hq]
  · rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · have hq : kreinParam cycleFourSchemeIdempotent 1 1 0 = 2 := by
        simpa using kreinParam_cycleFourScheme_one_one 0
      simp [hq]
    · have hq : kreinParam cycleFourSchemeIdempotent 1 2 1 = 1 := by
        simpa using kreinParam_cycleFourScheme_one_two 1
      simp [hq]

/-- Ordering sensitivity witness: swapping the two nontrivial primitive idempotents `1` and `2` of
the $2$-class Hamming scheme $H(2, 2)$ breaks $Q$-polynomiality, since
$q'_{1, 1}{}^2 = q_{2, 2}^1 = 0$. -/
theorem not_isQPolynomial_cycleFourSchemeIdempotent_swap :
    ¬ (isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent.reindex (k₀ := 0)
        (Equiv.swap (1 : Fin 3) 2) (by decide)).IsQPolynomial := by
  intro hQ
  have hpos := hQ.re_kreinParam_one_succ_pos (by decide : 0 < 2) 1 (by decide : 1 + 1 ≤ 2)
  have hre : kreinParam (cycleFourSchemeIdempotent ∘ Equiv.swap (1 : Fin 3) 2) 1 1 2 = 0 := by
    rw [kreinParam_reindex]
    simpa using kreinParam_cycleFourScheme_two_two 1
  simp [hre] at hpos

end AssociationScheme

end ConcreteWitnesses
