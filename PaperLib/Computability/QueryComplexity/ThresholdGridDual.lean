module

public import CslibFrontier.Foundations.Data.BitString.Threshold
public import PaperLib.Computability.QueryComplexity.ApproximateDegreeDual
public import PaperLib.Computability.QueryComplexity.LagrangeGridDual

import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Threshold-$r$ Lagrange Grid Dual Polynomials and Scaled Symmetric Lifting

This module constructs:
1. The threshold-$r$ univariate Lagrange grid dual `familyBDual` on the quadratic grid
   $S(r, c, d) = \{0, 1, \dots, r\} \cup \{c j^2 : 1 \le j \le d\}$ for $r \ge 2$,
   $c \ge 100 r^2$, and $d \ge 1$, proving $\ell_1$-normalization, degree-$(d+r-1)$ orthogonality,
   positive-side threshold error $O_r(c^{-r})$, negative-side hit probability $\ge 2^{-r}$, and
   exponential MGF bounds $\mathbb{E}_{\lambda_\pm}[e^{\mu t}] \le \exp(\frac{6}{5} r \mu)$.
2. The general Minsky–Papert $K$-scaled symmetric lifting `scaledSymmetricLift` of any univariate
   weight function $\omega : \mathbb{N} \to \mathbb{R}$ to `BitString M` on Hamming layers
   $\{K t\}$, preserving $\ell_1$ norm and polynomial orthogonality (pure high degree) and giving
   exact $\mathrm{OR}_M$ correlation $2 \omega(0)$ when balanced, together with its concrete
   instantiation `scaledOuterDual`.

## Main definitions

* `PaperLib.QueryComplexity.familyBSupport`: the support set
  $\{0, \dots, r\} \cup \{c j^2 : 1 \le j \le d\}$.
* `PaperLib.QueryComplexity.familyBDual`: the $\ell_1$-normalized threshold-$r$ Lagrange dual on
  $\mathbb{N}$.
* `PaperLib.QueryComplexity.scaledSymmetricLift`: Minsky–Papert $K$-scaled symmetric lift of an
  arbitrary univariate weight function $\omega : \mathbb{N} \to \mathbb{R}$ to `BitString M`.
* `PaperLib.QueryComplexity.scaledOuterDual`: specialization of `scaledSymmetricLift` to the
  univariate Lagrange grid dual `familyADual 100 10000 d_out`.

## Main results

* `PaperLib.QueryComplexity.familyBDual_orthogonal`, `PaperLib.QueryComplexity.familyBDual_l1Norm`,
  `PaperLib.QueryComplexity.familyBDual_pos_tail_le`,
  `PaperLib.QueryComplexity.familyBDual_neg_hit_ge`,
  `PaperLib.QueryComplexity.familyBDual_mgf_pos`, `PaperLib.QueryComplexity.familyBDual_mgf_neg`,
  and `PaperLib.QueryComplexity.familyBDual_spec`: individual and bundled specifications for the
  threshold-$r$ Lagrange grid dual.
* `PaperLib.QueryComplexity.scaledSymmetricLift_sum_mul`,
  `PaperLib.QueryComplexity.l1Norm_scaledSymmetricLift`,
  `PaperLib.QueryComplexity.pureHighDegree_scaledSymmetricLift`,
  `PaperLib.QueryComplexity.scaledSymmetricLift_support`,
  `PaperLib.QueryComplexity.innerSum_scaledSymmetricLift_threshold_one`: general Minsky–Papert
  scaled symmetric lifting theorems.
* `PaperLib.QueryComplexity.scaledOuterDual_spec`: support, pure high degree, normalization, and
  correlation of the specialized scaled symmetric outer dual.

## References

* [M. Bun, R. Kothari, J. Thaler, *The polynomial method strikes back: tight quantum query bounds
  via dual polynomials*, Theory of Computing 16 (2020), pp. 1–71;
  DOI: 10.4086/toc.2020.v016a010]
* [N. S. Mande, J. Thaler, S. Zhu, *Improved approximate degree bounds for $k$-distinctness*,
  TQC 2020, LIPIcs 158, pp. 2:1–2:22; DOI: 10.4230/LIPIcs.TQC.2020.2]
* [A. A. Sherstov, *The approximate degree of DNF and CNF formulas*, SIAM J. Comput. 54(3) (2025),
  pp. 702–774; DOI: 10.1137/23M1614536]
-/

public section

open scoped BigOperators
open Finset Polynomial Cslib Cslib.BitString

namespace PaperLib.QueryComplexity

/-- Support set `{0, ..., r} ∪ {c * j^2 | 1 ≤ j ≤ d}` for the threshold-$r$ Lagrange grid dual. -/
def familyBSupport (r c d : ℕ) : Finset ℕ :=
  Finset.range (r + 1) ∪ sqGrid c d

@[simp]
lemma zero_mem_familyBSupport (r c d : ℕ) : 0 ∈ familyBSupport r c d :=
  Finset.mem_union_left _ (by simp)

private lemma familyB_disj {r c d : ℕ} (hc : r < c) :
    Disjoint (Finset.range (r + 1)) (sqGrid c d) := by
  rw [Finset.disjoint_left]
  intro a ha hq
  obtain ⟨j, hj, rfl⟩ := mem_sqGrid_iff.mp hq
  have hj_pos : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
  have hge : c ≤ c * j ^ 2 := Nat.le_mul_of_pos_right c (by positivity)
  rw [Finset.mem_range] at ha; omega

lemma familyBSupport_card {r c d : ℕ} (hc : r < c) :
    (familyBSupport r c d).card = d + r + 1 := by
  rw [familyBSupport, Finset.card_union_of_disjoint (familyB_disj hc), Finset.card_range,
    card_sqGrid (by omega)]
  omega

lemma familyBSupport_subset_range {r c d : ℕ} (hc : r < c) (hd : 1 ≤ d) :
    familyBSupport r c d ⊆ Finset.range (c * d ^ 2 + 1) := by
  have hd_pos : 0 < d := by omega
  intro t ht
  rw [Finset.mem_range]
  rcases Finset.mem_union.mp ht with ha | hq
  · rw [Finset.mem_range] at ha
    have h1 : c ≤ c * d ^ 2 := Nat.le_mul_of_pos_right c (by positivity)
    omega
  · obtain ⟨j, hj, rfl⟩ := mem_sqGrid_iff.mp hq
    have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
    have hmul : c * j ^ 2 ≤ c * d ^ 2 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hjd 2)
    omega

/-- Unnormalized threshold-$r$ Lagrange grid weights rescaled so `familyBRaw r c d r ≈ -1` and
`|familyBRaw r c d m| ≈ C(r, m)` for `m ≤ r`. -/
private noncomputable def familyBRaw (r c d : ℕ) (t : ℕ) : ℝ :=
  ((-1 : ℝ) ^ (d + 1) * (r.factorial : ℝ) * ∏ u ∈ sqGrid c d, (u : ℝ)) *
    lagrangeDualOn (familyBSupport r c d) t

/-- Normalized threshold-$r$ Lagrange grid dual polynomial on `ℕ`, supported on
`familyBSupport r c d`, with $\ell_1$ norm `1` and `familyBDual r c d r < 0` when `r < c`. -/
noncomputable def familyBDual (r c d : ℕ) (t : ℕ) : ℝ :=
  (∑ u ∈ familyBSupport r c d, |familyBRaw r c d u|)⁻¹ * familyBRaw r c d t

@[simp]
lemma familyBDual_eq_zero_of_not_mem (r c d t : ℕ) (ht : t ∉ familyBSupport r c d) :
    familyBDual r c d t = 0 := by
  simp [familyBDual, familyBRaw, lagrangeDualOn_of_not_mem ht]

/-- The threshold-$r$ Lagrange grid dual `familyBDual r c d` is orthogonal to all univariate
polynomials of degree at most `d + r - 1` whenever `r < c` and `1 ≤ d + r`. -/
theorem familyBDual_orthogonal {r c d : ℕ} (hc : r < c) (hdr : 1 ≤ d + r)
    (u : ℝ[X]) (hu : u.natDegree ≤ d + r - 1) :
    ∑ t ∈ familyBSupport r c d, familyBDual r c d t * u.eval (t : ℝ) = 0 := by
  have hcard : (d + r - 1) + 2 ≤ (familyBSupport r c d).card := by
    rw [familyBSupport_card hc]; omega
  have h := lagrangeDualOn_sum_eval_eq_zero hcard u hu
  set L : ℝ := ∑ v ∈ familyBSupport r c d, |familyBRaw r c d v|
  have hrew : ∑ t ∈ familyBSupport r c d, familyBDual r c d t * u.eval (t : ℝ) =
      (L⁻¹ * ((-1 : ℝ) ^ (d + 1) * (r.factorial : ℝ) * ∏ v ∈ sqGrid c d, (v : ℝ))) *
        ∑ t ∈ familyBSupport r c d,
          lagrangeDualOn (familyBSupport r c d) t * u.eval (t : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    change L⁻¹ * familyBRaw r c d t * u.eval (t : ℝ) = _
    simp only [familyBRaw]; ring
  rw [hrew, h, mul_zero]

private lemma prod_range_erase_eq {r m : ℕ} (hm : m ≤ r) :
    ∏ a ∈ (Finset.range (r + 1)).erase m, ((m : ℝ) - (a : ℝ)) =
      (-1 : ℝ) ^ (r - m) * (m.factorial : ℝ) * ((r - m).factorial : ℝ) := by
  have hpart : (Finset.range (r + 1)).erase m = Finset.range m ∪ Finset.Icc (m + 1) r := by
    ext a; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  rw [hpart, Finset.prod_union (Finset.disjoint_iff_ne.mpr fun a ha b hb => by
    simp only [Finset.mem_range, Finset.mem_Icc] at ha hb; omega)]
  have hlow : ∏ a ∈ Finset.range m, ((m : ℝ) - (a : ℝ)) = (m.factorial : ℝ) := by
    have hbij : ∏ a ∈ Finset.range m, ((m : ℝ) - (a : ℝ)) =
        ∏ s ∈ Finset.Icc 1 m, (s : ℝ) := by
      refine Finset.prod_bij (fun a _ => m - a)
        (fun a ha => by simp only [Finset.mem_range, Finset.mem_Icc] at ha ⊢; omega)
        (fun a ha b hb hab => by simp only [Finset.mem_range] at ha hb; omega)
        (fun s hs => ⟨m - s, by simp only [Finset.mem_range, Finset.mem_Icc] at hs ⊢; omega,
          by simp only [Finset.mem_Icc] at hs; omega⟩)
        (fun a ha => by rw [Nat.cast_sub (Finset.mem_range.mp ha).le])
    rw [hbij, prod_Icc_eq_factorial]
  have hhigh : ∏ a ∈ Finset.Icc (m + 1) r, ((m : ℝ) - (a : ℝ)) =
      (-1 : ℝ) ^ (r - m) * ((r - m).factorial : ℝ) := by
    have h1 : ∀ a ∈ Finset.Icc (m + 1) r, ((m : ℝ) - (a : ℝ)) = (-1 : ℝ) * ((a - m : ℕ) : ℝ) := by
      intro a ha
      have hma : m ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
      rw [Nat.cast_sub hma]; ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      show r + 1 - (m + 1) = r - m by omega]
    congr 1
    have hbij : ∏ a ∈ Finset.Icc (m + 1) r, ((a - m : ℕ) : ℝ) =
        ∏ s ∈ Finset.Icc 1 (r - m), (s : ℝ) := by
      refine Finset.prod_bij (fun a _ => a - m)
        (fun a ha => by simp only [Finset.mem_Icc] at ha ⊢; omega)
        (fun a ha b hb hab => by simp only [Finset.mem_Icc] at ha hb; omega)
        (fun s hs => ⟨m + s, by simp only [Finset.mem_Icc] at hs ⊢; omega, by omega⟩)
        (fun _ _ => rfl)
    rw [hbij, prod_Icc_eq_factorial]
  rw [hlow, hhigh]; ring

private lemma familyBRaw_small {r c d m : ℕ} (hr : 2 ≤ r) (hc : 100 * r ^ 2 ≤ c)
    (hm : m ∈ Finset.range (r + 1)) :
    (Nat.choose r m : ℝ) ≤ |familyBRaw r c d m| ∧
    |familyBRaw r c d m| ≤ (100 / 99 : ℝ) * (Nat.choose r m : ℝ) ∧
    (m = r → familyBRaw r c d m < 0) := by
  have hrc : r < c := by have : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r; omega
  have hc_pos : 0 < c := by omega
  have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hdisj := familyB_disj (d := d) hrc
  have hmS : m ∈ familyBSupport r c d := Finset.mem_union_left _ hm
  set P : ℝ := ∏ u ∈ sqGrid c d, (u : ℝ)
  have hP_pos : 0 < P := Finset.prod_pos fun u hu => by
    obtain ⟨j, hj, rfl⟩ := mem_sqGrid_iff.mp hu
    have hj_pos : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
    positivity
  rw [familyBRaw, lagrangeDualOn_of_mem hmS]
  have herase : (familyBSupport r c d).erase m = (Finset.range (r + 1)).erase m ∪ sqGrid c d := by
    ext u; simp only [familyBSupport, Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hne, ha | hq⟩
      · exact Or.inl ⟨hne, ha⟩
      · exact Or.inr hq
    · rintro (⟨hne, ha⟩ | hq)
      · exact ⟨hne, Or.inl ha⟩
      · exact ⟨fun h => Finset.disjoint_left.mp hdisj hm (h ▸ hq), Or.inr hq⟩
  have hdisj1 : Disjoint ((Finset.range (r + 1)).erase m) (sqGrid c d) :=
    Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj
  rw [herase, Finset.prod_union hdisj1, prod_range_erase_eq hmr]
  have hq_prod : ∏ u ∈ sqGrid c d, ((m : ℝ) - (u : ℝ)) =
      (-1 : ℝ) ^ d * ∏ u ∈ sqGrid c d, ((u : ℝ) - (m : ℝ)) := by
    have h1 : ∀ u ∈ sqGrid c d, ((m : ℝ) - (u : ℝ)) = (-1 : ℝ) * ((u : ℝ) - (m : ℝ)) :=
      fun _ _ => by ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
      card_sqGrid (by omega)]
  rw [hq_prod]
  have hratio := prod_sqGrid_sub_ratio (d := d) (by omega : 1 ≤ c) (by omega : m < c)
  have hratio_ge : (99 / 100 : ℝ) ≤ ∏ u ∈ sqGrid c d, (((u : ℝ) - (m : ℝ)) / (u : ℝ)) := by
    have hmc : 2 * (m : ℝ) / (c : ℝ) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 100 * (r : ℝ) ^ 2 ≤ (c : ℝ) := by exact_mod_cast hc
      have hmr_r : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmr
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    linarith [hratio.1]
  have hratio_eq : (∏ u ∈ sqGrid c d, ((u : ℝ) - (m : ℝ))) / P =
      ∏ u ∈ sqGrid c d, (((u : ℝ) - (m : ℝ)) / (u : ℝ)) := by
    simp only [P, Finset.prod_div_distrib]
  have hprod_pos : 0 < ∏ u ∈ sqGrid c d, ((u : ℝ) - (m : ℝ)) :=
    (div_pos_iff_of_pos_right hP_pos).mp (by rw [hratio_eq]; linarith)
  have hchoose : (r.factorial : ℝ) / ((m.factorial : ℝ) * ((r - m).factorial : ℝ)) =
      (Nat.choose r m : ℝ) := by
    have hcast : (Nat.choose r m : ℝ) * (m.factorial : ℝ) * ((r - m).factorial : ℝ) =
        (r.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmr
    have hne1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((r - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_eq_iff (mul_ne_zero hne1 hne2)]; linarith
  have hval : ((-1 : ℝ) ^ (d + 1) * (r.factorial : ℝ) * P) *
      ((-1 : ℝ) ^ (r - m) * (m.factorial : ℝ) * ((r - m).factorial : ℝ) *
        ((-1 : ℝ) ^ d * ∏ u ∈ sqGrid c d, ((u : ℝ) - (m : ℝ))))⁻¹ =
      (-1 : ℝ) ^ (r - m + 1) * (Nat.choose r m : ℝ) *
        (∏ u ∈ sqGrid c d, (((u : ℝ) - (m : ℝ)) / (u : ℝ)))⁻¹ := by
    have hne1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((r - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hneg1d : (-1 : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
    have hneg1rm : (-1 : ℝ) ^ (r - m) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsq : (-1 : ℝ) ^ (r - m) * (-1 : ℝ) ^ (r - m) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [← hratio_eq, ← hchoose]
    field_simp [hne1, hne2, hneg1d, hneg1rm, hP_pos.ne', hprod_pos.ne']
    rw [pow_succ, pow_succ]
    calc (-1 : ℝ) ^ d * (-1)
        = ((-1 : ℝ) ^ (r - m) * (-1 : ℝ) ^ (r - m)) * ((-1 : ℝ) ^ d * (-1)) := by rw [hsq, one_mul]
      _ = (-1 : ℝ) ^ (r - m) * (-1 : ℝ) ^ d * ((-1 : ℝ) ^ (r - m) * (-1)) := by ring
  rw [hval]
  set R := ∏ u ∈ sqGrid c d, (((u : ℝ) - (m : ℝ)) / (u : ℝ))
  have hR_pos : 0 < R := by linarith
  have habs : |(-1 : ℝ) ^ (r - m + 1) * (Nat.choose r m : ℝ) * R⁻¹| =
      (Nat.choose r m : ℝ) * R⁻¹ := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (inv_pos.mpr hR_pos)]
  rw [habs]
  refine ⟨?_, ?_, ?_⟩
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _) ((one_le_inv₀ hR_pos).mpr hratio.2)
  · have h1 : R⁻¹ ≤ 100 / 99 := by
      rw [inv_le_comm₀ hR_pos (by norm_num)]; norm_num; exact hratio_ge
    calc (Nat.choose r m : ℝ) * R⁻¹ ≤ (Nat.choose r m : ℝ) * (100 / 99) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = (100 / 99 : ℝ) * (Nat.choose r m : ℝ) := mul_comm _ _
  · intro hmeq; subst hmeq
    simp only [Nat.sub_self, zero_add, pow_one, Nat.choose_self, Nat.cast_one, mul_one, neg_one_mul]
    exact neg_lt_zero.mpr (inv_pos.mpr hR_pos)

private lemma familyBRaw_grid_bound {r c d j : ℕ} (hr : 2 ≤ r) (hc : 100 * r ^ 2 ≤ c)
    (hd : 1 ≤ d) (hj : j ∈ Finset.Icc 1 d) :
    |familyBRaw r c d (c * j ^ 2)| ≤
      3 * (r.factorial : ℝ) / ((c : ℝ) ^ r * (j : ℝ) ^ (2 * r)) *
        Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ)))) := by
  have hrc : r < c := by have : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r; omega
  have hc_pos : 0 < c := by omega
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
  have hj_pos : 0 < j := by omega
  have hdisj := familyB_disj (d := d) hrc
  have hqS : c * j ^ 2 ∈ familyBSupport r c d :=
    Finset.mem_union_right _ (mem_sqGrid_iff.mpr ⟨j, hj, rfl⟩)
  set P : ℝ := ∏ u ∈ sqGrid c d, (u : ℝ)
  have hP_pos : 0 < P := Finset.prod_pos fun u hu => by
    obtain ⟨i, hi, rfl⟩ := mem_sqGrid_iff.mp hu
    have hi_pos : 0 < i := by have := (Finset.mem_Icc.mp hi).1; omega
    positivity
  rw [familyBRaw, lagrangeDualOn_of_mem hqS, abs_mul, abs_mul, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hP_pos,
    abs_inv, Finset.abs_prod]
  have herase : (familyBSupport r c d).erase (c * j ^ 2) =
      Finset.range (r + 1) ∪ (sqGrid c d).erase (c * j ^ 2) := by
    ext u; simp only [familyBSupport, Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hne, ha | hq⟩
      · exact Or.inl ha
      · exact Or.inr ⟨hne, hq⟩
    · rintro (ha | ⟨hne, hq⟩)
      · exact ⟨fun heq => Finset.disjoint_left.mp hdisj ha
          (heq ▸ mem_sqGrid_iff.mpr ⟨j, hj, rfl⟩), Or.inl ha⟩
      · exact ⟨hne, Or.inr hq⟩
  have hdisj1 : Disjoint (Finset.range (r + 1)) ((sqGrid c d).erase (c * j ^ 2)) :=
    Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdisj
  rw [herase, Finset.prod_union hdisj1]
  have hrange_split : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
    ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange_split, Finset.prod_insert (by simp [Finset.mem_Icc])]
  have h0abs : |((c * j ^ 2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)| = ((c * j ^ 2 : ℕ) : ℝ) := by
    simp [abs_of_nonneg]
  rw [h0abs]
  have hcj_pos : (0 : ℝ) < ((c * j ^ 2 : ℕ) : ℝ) := by positivity
  have hIcc_ge : (99 / 100 : ℝ) * (((c * j ^ 2 : ℕ) : ℝ) ^ r) ≤
      ∏ a ∈ Finset.Icc 1 r, |((c * j ^ 2 : ℕ) : ℝ) - (a : ℝ)| := by
    have hfactor : ∏ a ∈ Finset.Icc 1 r, |((c * j ^ 2 : ℕ) : ℝ) - (a : ℝ)| =
        (((c * j ^ 2 : ℕ) : ℝ) ^ r) *
          ∏ a ∈ Finset.Icc 1 r, (1 - (a : ℝ) / ((c * j ^ 2 : ℕ) : ℝ)) := by
      have hrew : ∀ a ∈ Finset.Icc 1 r,
          |((c * j ^ 2 : ℕ) : ℝ) - (a : ℝ)| =
            ((c * j ^ 2 : ℕ) : ℝ) * (1 - (a : ℝ) / ((c * j ^ 2 : ℕ) : ℝ)) := by
        intro a ha
        have har : a ≤ r := (Finset.mem_Icc.mp ha).2
        have hacj : a ≤ c * j ^ 2 := by
          have : c ≤ c * j ^ 2 := Nat.le_mul_of_pos_right c (by positivity); omega
        have hacj_r : (a : ℝ) ≤ ((c * j ^ 2 : ℕ) : ℝ) := by exact_mod_cast hacj
        rw [abs_of_nonneg (by linarith)]; field_simp [hcj_pos.ne']
      rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
        show r + 1 - 1 = r by omega]
    rw [hfactor]
    have hbern := prod_one_sub_ge_one_sub_sum (Finset.Icc 1 r)
      (fun a => (a : ℝ) / ((c * j ^ 2 : ℕ) : ℝ))
      (fun _ _ => by positivity)
      (fun a ha => by
        have har : a ≤ r := (Finset.mem_Icc.mp ha).2
        have hacj : a ≤ c * j ^ 2 := by
          have : c ≤ c * j ^ 2 := Nat.le_mul_of_pos_right c (by positivity); omega
        rw [div_le_one hcj_pos]; exact_mod_cast hacj)
    have hsum_le : ∑ a ∈ Finset.Icc 1 r, (a : ℝ) / ((c * j ^ 2 : ℕ) : ℝ) ≤ 1 / 100 := by
      have hle1 : ∑ a ∈ Finset.Icc 1 r, (a : ℝ) ≤ (r : ℝ) ^ 2 := by
        calc ∑ a ∈ Finset.Icc 1 r, (a : ℝ)
            ≤ ∑ _a ∈ Finset.Icc 1 r, (r : ℝ) :=
              Finset.sum_le_sum fun a ha => by exact_mod_cast (Finset.mem_Icc.mp ha).2
          _ = (r : ℝ) ^ 2 := by
              rw [Finset.sum_const, Nat.card_Icc, show r + 1 - 1 = r by omega, nsmul_eq_mul, sq]
      rw [← Finset.sum_div, div_le_div_iff₀ hcj_pos (by norm_num)]
      have h1 : 100 * (r : ℝ) ^ 2 ≤ (c : ℝ) := by exact_mod_cast hc
      have h2 : (c : ℝ) ≤ ((c * j ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right c (show 0 < j ^ 2 by positivity)
      nlinarith
    calc (99 / 100 : ℝ) * ((c * j ^ 2 : ℕ) : ℝ) ^ r
        = ((c * j ^ 2 : ℕ) : ℝ) ^ r * (99 / 100 : ℝ) := mul_comm _ _
      _ ≤ ((c * j ^ 2 : ℕ) : ℝ) ^ r *
            ∏ a ∈ Finset.Icc 1 r, (1 - (a : ℝ) / ((c * j ^ 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hIcc_pos : 0 < ∏ a ∈ Finset.Icc 1 r, |((c * j ^ 2 : ℕ) : ℝ) - (a : ℝ)| :=
    lt_of_lt_of_le (by positivity) hIcc_ge
  have hprod_ne : ∏ u ∈ (sqGrid c d).erase (c * j ^ 2),
      |((c * j ^ 2 : ℕ) : ℝ) - (u : ℝ)| ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu =>
      abs_ne_zero.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne (Finset.mem_erase.mp hu).1.symm))
  have hrew : (r.factorial : ℝ) * P *
      (((c * j ^ 2 : ℕ) : ℝ) *
        (∏ a ∈ Finset.Icc 1 r, |((c * j ^ 2 : ℕ) : ℝ) - (a : ℝ)|) *
        ∏ u ∈ (sqGrid c d).erase (c * j ^ 2), |((c * j ^ 2 : ℕ) : ℝ) - (u : ℝ)|)⁻¹ =
      ((r.factorial : ℝ) / ∏ a ∈ Finset.Icc 1 r, |((c * j ^ 2 : ℕ) : ℝ) - (a : ℝ)|) *
        (P / (((c * j ^ 2 : ℕ) : ℝ) *
          ∏ u ∈ (sqGrid c d).erase (c * j ^ 2), |((c * j ^ 2 : ℕ) : ℝ) - (u : ℝ)|)) := by
    field_simp [hcj_pos.ne', hIcc_pos.ne', hprod_ne]
  rw [hrew, prod_sqGrid_over_erase (c := c) (d := d) (j := j) (by omega) hj1 hjd]
  have hpow_cj : ((c * j ^ 2 : ℕ) : ℝ) ^ r = (c : ℝ) ^ r * (j : ℝ) ^ (2 * r) := by
    push_cast; rw [mul_pow, ← pow_mul]
  have hpart1 : (r.factorial : ℝ) /
      ∏ a ∈ Finset.Icc 1 r, |((c * j ^ 2 : ℕ) : ℝ) - (a : ℝ)| ≤
      (3 / 2 : ℝ) * (r.factorial : ℝ) / ((c : ℝ) ^ r * (j : ℝ) ^ (2 * r)) := by
    rw [div_le_div_iff₀ hIcc_pos (by positivity)]
    rw [hpow_cj] at hIcc_ge
    nlinarith [mul_le_mul_of_nonneg_left hIcc_ge
      (show 0 ≤ (3 / 2 : ℝ) * (r.factorial : ℝ) by positivity)]
  have hpart2 : 2 * ((d.factorial : ℝ) ^ 2) /
      (((d - j).factorial : ℝ) * ((d + j).factorial : ℝ)) ≤
      2 * Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ)))) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (factorial_sq_div_le_exp hd hjd) (by norm_num)
  calc ((r.factorial : ℝ) / ∏ a ∈ Finset.Icc 1 r, |((c * j ^ 2 : ℕ) : ℝ) - (a : ℝ)|) *
        (2 * ((d.factorial : ℝ) ^ 2) / (((d - j).factorial : ℝ) * ((d + j).factorial : ℝ)))
      ≤ ((3 / 2 : ℝ) * (r.factorial : ℝ) / ((c : ℝ) ^ r * (j : ℝ) ^ (2 * r))) *
          (2 * Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ))))) :=
        mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
    _ = 3 * (r.factorial : ℝ) / ((c : ℝ) ^ r * (j : ℝ) ^ (2 * r)) *
          Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ)))) := by ring

private lemma familyBRaw_fac_div_c {r c : ℕ} (hr : 2 ≤ r) (hc : 100 * r ^ 2 ≤ c) :
    (r.factorial : ℝ) / (c : ℝ) ^ (r - 1) ≤ 1 / 100 := by
  have hc_pos : 0 < c := by
    have : 1 ≤ r ^ 2 := by nlinarith
    omega
  have hfac_le : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have hcr_ge : (100 : ℝ) * (r : ℝ) ^ r ≤ (c : ℝ) ^ (r - 1) := by
    have hc1 : 100 * (r : ℝ) ^ 2 ≤ (c : ℝ) := by exact_mod_cast hc
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have hpow1 : (100 * (r : ℝ) ^ 2) ^ (r - 1) ≤ (c : ℝ) ^ (r - 1) :=
      pow_le_pow_left₀ (by positivity) hc1 (r - 1)
    rw [mul_pow, ← pow_mul] at hpow1
    have h100 : (100 : ℝ) ≤ (100 : ℝ) ^ (r - 1) := le_self_pow₀ (by norm_num) (by omega)
    have hrpow : (r : ℝ) ^ r ≤ (r : ℝ) ^ (2 * (r - 1)) := pow_le_pow_right₀ hr1 (by omega)
    have hmul := mul_le_mul h100 hrpow (by positivity) (by positivity)
    linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma familyBRaw_grid_sums {r c d : ℕ} (hr : 2 ≤ r) (hc : 100 * r ^ 2 ≤ c) (hd : 1 ≤ d) :
    let mu : ℝ := 1 / (4 * (c : ℝ) * (d : ℝ))
    (∑ u ∈ sqGrid c d, |familyBRaw r c d u| ≤ 6 * (r.factorial : ℝ) / (c : ℝ) ^ r) ∧
    (∑ u ∈ sqGrid c d, |familyBRaw r c d u| * (Real.exp (mu * (u : ℝ)) - 1) ≤
      (6 / 100 : ℝ) * mu) := by
  intro mu
  have hc_pos : 0 < c := by
    have : 1 ≤ r ^ 2 := by nlinarith
    omega
  have hd_pos : 0 < d := by omega
  constructor
  · rw [sum_sqGrid (by omega)]
    calc ∑ j ∈ Finset.Icc 1 d, |familyBRaw r c d (c * j ^ 2)|
        ≤ ∑ j ∈ Finset.Icc 1 d, 3 * (r.factorial : ℝ) / (c : ℝ) ^ r * ((j : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hq := familyBRaw_grid_bound hr hc hd hj
          have hexp1 : Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ)))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
          have hj_pos : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
          have hpow_le : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ (2 * r) := pow_le_pow_right₀ hj1 (by omega)
          have hinv : ((j : ℝ) ^ (2 * r))⁻¹ ≤ ((j : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) hpow_le
          have hrew : 3 * (r.factorial : ℝ) / ((c : ℝ) ^ r * (j : ℝ) ^ (2 * r)) =
              3 * (r.factorial : ℝ) / (c : ℝ) ^ r * ((j : ℝ) ^ (2 * r))⁻¹ := by ring
          calc |familyBRaw r c d (c * j ^ 2)|
              ≤ 3 * (r.factorial : ℝ) / ((c : ℝ) ^ r * (j : ℝ) ^ (2 * r)) * 1 :=
                hq.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
            _ = 3 * (r.factorial : ℝ) / (c : ℝ) ^ r * ((j : ℝ) ^ (2 * r))⁻¹ := by rw [mul_one, hrew]
            _ ≤ 3 * (r.factorial : ℝ) / (c : ℝ) ^ r * ((j : ℝ) ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 3 * (r.factorial : ℝ) / (c : ℝ) ^ r * ∑ j ∈ Finset.Icc 1 d, ((j : ℝ) ^ 2)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * (r.factorial : ℝ) / (c : ℝ) ^ r * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two d) (by positivity)
      _ = 6 * (r.factorial : ℝ) / (c : ℝ) ^ r := by ring
  · rw [sum_sqGrid (by omega)]
    have hterm : ∀ j ∈ Finset.Icc 1 d,
        |familyBRaw r c d (c * j ^ 2)| * (Real.exp (mu * ((c * j ^ 2 : ℕ) : ℝ)) - 1) ≤
          (3 * (r.factorial : ℝ) / (c : ℝ) ^ (r - 1)) * mu * ((j : ℝ) ^ 2)⁻¹ := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_pos : 0 < j := by omega
      have hq := familyBRaw_grid_bound hr hc hd hj
      have harg : mu * ((c * j ^ 2 : ℕ) : ℝ) = (j : ℝ) ^ 2 / (4 * (d : ℝ)) := by
        have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [mu]; push_cast; field_simp [hc_ne]
      have hexp_mul : Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ)))) *
          (Real.exp (mu * ((c * j ^ 2 : ℕ) : ℝ)) - 1) ≤ (j : ℝ) ^ 2 / (4 * (d : ℝ)) := by
        rw [harg]
        have h1 := exp_sub_one_le_mul_exp (x := (j : ℝ) ^ 2 / (4 * (d : ℝ)))
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-((j : ℝ) ^ 2 / (2 * (d : ℝ)))))
        have h3 : Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ)))) *
            ((j : ℝ) ^ 2 / (4 * (d : ℝ)) * Real.exp ((j : ℝ) ^ 2 / (4 * (d : ℝ)))) =
            ((j : ℝ) ^ 2 / (4 * (d : ℝ))) * Real.exp (-((j : ℝ) ^ 2 / (4 * (d : ℝ)))) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        have h4 : Real.exp (-((j : ℝ) ^ 2 / (4 * (d : ℝ)))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        have h5 := mul_le_mul_of_nonneg_left h4
          (show 0 ≤ (j : ℝ) ^ 2 / (4 * (d : ℝ)) by positivity)
        linarith
      have hnn_e : 0 ≤ Real.exp (mu * ((c * j ^ 2 : ℕ) : ℝ)) - 1 := by
        linarith [Real.one_le_exp (show 0 ≤ mu * ((c * j ^ 2 : ℕ) : ℝ) by positivity)]
      have hj1_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have hpow_j : (j : ℝ) ^ 2 * (j : ℝ) ^ 2 ≤ (j : ℝ) ^ (2 * r) := by
        rw [← pow_add]; exact pow_le_pow_right₀ hj1_r (by omega)
      have hcpow : (c : ℝ) ^ r = (c : ℝ) * (c : ℝ) ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
      calc |familyBRaw r c d (c * j ^ 2)| * (Real.exp (mu * ((c * j ^ 2 : ℕ) : ℝ)) - 1)
          ≤ (3 * (r.factorial : ℝ) / ((c : ℝ) ^ r * (j : ℝ) ^ (2 * r)) *
              Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ))))) *
              (Real.exp (mu * ((c * j ^ 2 : ℕ) : ℝ)) - 1) :=
            mul_le_mul_of_nonneg_right hq hnn_e
        _ = 3 * (r.factorial : ℝ) / ((c : ℝ) ^ r * (j : ℝ) ^ (2 * r)) *
              (Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ)))) *
                (Real.exp (mu * ((c * j ^ 2 : ℕ) : ℝ)) - 1)) := by ring
        _ ≤ 3 * (r.factorial : ℝ) / ((c : ℝ) ^ r * (j : ℝ) ^ (2 * r)) *
              ((j : ℝ) ^ 2 / (4 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_mul (by positivity)
        _ ≤ 3 * (r.factorial : ℝ) / ((c : ℝ) ^ r * ((j : ℝ) ^ 2 * (j : ℝ) ^ 2)) *
              ((j : ℝ) ^ 2 / (4 * (d : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hpow_j (by positivity))
        _ = (3 * (r.factorial : ℝ) / (c : ℝ) ^ (r - 1)) * mu * ((j : ℝ) ^ 2)⁻¹ := by
            have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hcr_ne : (c : ℝ) ^ (r - 1) ≠ 0 := pow_ne_zero _ hc_ne
            simp only [mu]; rw [hcpow]; field_simp [hj_ne, hc_ne, hd_ne, hcr_ne]
    calc ∑ j ∈ Finset.Icc 1 d,
          |familyBRaw r c d (c * j ^ 2)| * (Real.exp (mu * ((c * j ^ 2 : ℕ) : ℝ)) - 1)
        ≤ ∑ j ∈ Finset.Icc 1 d,
            (3 * (r.factorial : ℝ) / (c : ℝ) ^ (r - 1)) * mu * ((j : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum hterm
      _ = (3 * (r.factorial : ℝ) / (c : ℝ) ^ (r - 1)) * mu *
            ∑ j ∈ Finset.Icc 1 d, ((j : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (3 * (r.factorial : ℝ) / (c : ℝ) ^ (r - 1)) * mu * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two d) (by positivity)
      _ = 6 * ((r.factorial : ℝ) / (c : ℝ) ^ (r - 1)) * mu := by ring
      _ ≤ 6 * (1 / 100 : ℝ) * mu :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (familyBRaw_fac_div_c hr hc) (by norm_num)) (by positivity)
      _ = (6 / 100 : ℝ) * mu := by ring

/-- Bundled specification of the threshold-$r$ Lagrange grid dual (`r ≥ 2`, `c ≥ 100 * r^2`,
`d ≥ 1`):
1. `∑ t ∈ familyBSupport r c d, |familyBDual r c d t| = 1`,
2. orthogonal to all univariate polynomials of degree `≤ d + r - 1`,
3. positive-side error `2 * ∑_{t ≥ r, λ(t) > 0} λ(t) ≤ (12 * r! / 2^r) / c^r`,
4. negative-side hit probability `2 * ∑_{t ≥ r, λ(t) < 0} |λ(t)| ≥ 1 / 2^r`,
5. MGF bounds `2 * ∑_{λ > 0} λ(t) * exp(μ t) ≤ exp((6/5) * r * μ)` and
   `2 * ∑_{λ < 0} |λ(t)| * exp(μ t) ≤ exp((6/5) * r * μ)` at `μ = 1 / (4 * c * d)`. -/
theorem familyBDual_spec {r c d : ℕ} (hr : 2 ≤ r) (hc : 100 * r ^ 2 ≤ c) (hd : 1 ≤ d) :
    let S := familyBSupport r c d
    let lam := familyBDual r c d
    let mu : ℝ := 1 / (4 * (c : ℝ) * (d : ℝ))
    (∑ t ∈ S, |lam t| = 1) ∧
    (∀ u : ℝ[X], u.natDegree ≤ d + r - 1 → ∑ t ∈ S, lam t * u.eval (t : ℝ) = 0) ∧
    (2 * ∑ t ∈ S with r ≤ t ∧ 0 < lam t, lam t ≤
      (12 * (r.factorial : ℝ) / (2 : ℝ) ^ r) / (c : ℝ) ^ r) ∧
    (1 / (2 : ℝ) ^ r ≤ 2 * ∑ t ∈ S with r ≤ t ∧ lam t < 0, |lam t|) ∧
    (2 * ∑ t ∈ S with 0 < lam t, lam t * Real.exp (mu * (t : ℝ)) ≤
      Real.exp ((6 / 5 : ℝ) * (r : ℝ) * mu)) ∧
    (2 * ∑ t ∈ S with lam t < 0, |lam t| * Real.exp (mu * (t : ℝ)) ≤
      Real.exp ((6 / 5 : ℝ) * (r : ℝ) * mu)) := by
  intro S lam mu
  have hrc : r < c := by have : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r; omega
  have hc_pos : 0 < c := by omega
  have hd_pos : 0 < d := by omega
  have hdisj := familyB_disj (d := d) hrc
  obtain ⟨hgrid_abs_sum, hgrid_mgf⟩ := familyBRaw_grid_sums hr hc hd
  set L : ℝ := ∑ u ∈ S, |familyBRaw r c d u|
  have hsum_choose : ∑ m ∈ Finset.range (r + 1), (Nat.choose r m : ℝ) = (2 : ℝ) ^ r := by
    exact_mod_cast Nat.sum_range_choose r
  have hL_ge : (2 : ℝ) ^ r ≤ L := by
    rw [show L = (∑ m ∈ Finset.range (r + 1), |familyBRaw r c d m|) +
        (∑ u ∈ sqGrid c d, |familyBRaw r c d u|) from Finset.sum_union hdisj]
    have h1 : (2 : ℝ) ^ r ≤ ∑ m ∈ Finset.range (r + 1), |familyBRaw r c d m| := by
      rw [← hsum_choose]
      exact Finset.sum_le_sum fun m hm => (familyBRaw_small hr hc hm).1
    have h2 : 0 ≤ ∑ u ∈ sqGrid c d, |familyBRaw r c d u| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  have hL_le : L ≤ (11 / 10 : ℝ) * (2 : ℝ) ^ r := by
    rw [show L = (∑ m ∈ Finset.range (r + 1), |familyBRaw r c d m|) +
        (∑ u ∈ sqGrid c d, |familyBRaw r c d u|) from Finset.sum_union hdisj]
    have h1 : ∑ m ∈ Finset.range (r + 1), |familyBRaw r c d m| ≤ (100 / 99 : ℝ) * (2 : ℝ) ^ r := by
      calc ∑ m ∈ Finset.range (r + 1), |familyBRaw r c d m|
          ≤ ∑ m ∈ Finset.range (r + 1), (100 / 99 : ℝ) * (Nat.choose r m : ℝ) :=
            Finset.sum_le_sum fun m hm => (familyBRaw_small hr hc hm).2.1
        _ = (100 / 99 : ℝ) * ∑ m ∈ Finset.range (r + 1), (Nat.choose r m : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ = (100 / 99 : ℝ) * (2 : ℝ) ^ r := by rw [hsum_choose]
    have h2 : 6 * (r.factorial : ℝ) / (c : ℝ) ^ r ≤ (3 / 200 : ℝ) * (2 : ℝ) ^ r := by
      have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
      have hcpow : (c : ℝ) ^ (r - 1) ≤ (c : ℝ) ^ r := pow_le_pow_right₀ hc1 (by omega)
      have hfac_r : (r.factorial : ℝ) / (c : ℝ) ^ r ≤ 1 / 100 :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hcpow).trans
          (familyBRaw_fac_div_c hr hc)
      have h2r : (4 : ℝ) ≤ (2 : ℝ) ^ r := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
      have : 6 * (r.factorial : ℝ) / (c : ℝ) ^ r = 6 * ((r.factorial : ℝ) / (c : ℝ) ^ r) := by ring
      linarith
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    linarith [hgrid_abs_sum]
  have hlam_eq : ∀ t, lam t = L⁻¹ * familyBRaw r c d t := fun _ => rfl
  have hlam_l1 : ∑ t ∈ S, |lam t| = 1 := by
    have hrew : ∑ t ∈ S, |lam t| = L⁻¹ * ∑ t ∈ S, |familyBRaw r c d t| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by
        rw [hlam_eq t, abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
    rw [hrew, inv_mul_cancel₀ hL_pos.ne']
  have hlam_orth : ∀ u : ℝ[X], u.natDegree ≤ d + r - 1 → ∑ t ∈ S, lam t * u.eval (t : ℝ) = 0 :=
    familyBDual_orthogonal hrc (by omega)
  have hlam_bal : ∑ t ∈ S, lam t = 0 := by simpa using hlam_orth 1 (by simp)
  have hlam_split := sum_abs_split_half S hlam_bal
  rw [hlam_l1] at hlam_split
  have hlam_r_neg : lam r < 0 := by
    rw [hlam_eq r]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hL_pos)
      ((familyBRaw_small hr hc (Finset.mem_range.mpr (by omega))).2.2 rfl)
  have h2L : 2 / L ≤ 2 / (2 : ℝ) ^ r :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hL_ge
  -- Clause 3: positive-side error
  have hlam_err : 2 * ∑ t ∈ S with r ≤ t ∧ 0 < lam t, lam t ≤
      (12 * (r.factorial : ℝ) / (2 : ℝ) ^ r) / (c : ℝ) ^ r := by
    have hsub : (S.filter fun t => r ≤ t ∧ 0 < lam t) ⊆ sqGrid c d := by
      intro t ht
      have htS := (Finset.mem_filter.mp ht).1
      have ⟨htr, htpos⟩ := (Finset.mem_filter.mp ht).2
      rcases Finset.mem_union.mp htS with ha | hq
      · have htr' : t = r := by rw [Finset.mem_range] at ha; omega
        exfalso; rw [htr'] at htpos; linarith
      · exact hq
    have hrew : 2 * ∑ t ∈ S with r ≤ t ∧ 0 < lam t, lam t =
        (2 / L) * ∑ t ∈ S with r ≤ t ∧ 0 < lam t, |familyBRaw r c d t| := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htpos : 0 < lam t := (Finset.mem_filter.mp ht).2.2
      rw [hlam_eq t] at htpos ⊢
      have hraw_pos : 0 < familyBRaw r c d t :=
        (pos_iff_pos_of_mul_pos htpos).mp (inv_pos.mpr hL_pos)
      rw [abs_of_pos hraw_pos]; ring
    rw [hrew]
    have hsum_le : ∑ t ∈ S with r ≤ t ∧ 0 < lam t, |familyBRaw r c d t| ≤
        6 * (r.factorial : ℝ) / (c : ℝ) ^ r :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans hgrid_abs_sum
    calc (2 / L) * ∑ t ∈ S with r ≤ t ∧ 0 < lam t, |familyBRaw r c d t|
        ≤ (2 / (2 : ℝ) ^ r) * (6 * (r.factorial : ℝ) / (c : ℝ) ^ r) :=
          mul_le_mul h2L hsum_le (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = (12 * (r.factorial : ℝ) / (2 : ℝ) ^ r) / (c : ℝ) ^ r := by ring
  -- Clause 4: negative-side hit probability `≥ 1 / 2^r`
  have hlam_hit : 1 / (2 : ℝ) ^ r ≤ 2 * ∑ t ∈ S with r ≤ t ∧ lam t < 0, |lam t| := by
    have hr_mem : r ∈ S.filter (fun t => r ≤ t ∧ lam t < 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)), le_rfl,
        hlam_r_neg⟩
    have hge_r : |lam r| ≤ ∑ t ∈ S with r ≤ t ∧ lam t < 0, |lam t| :=
      Finset.single_le_sum (f := fun t => |lam t|) (fun _ _ => abs_nonneg _) hr_mem
    have hrawr : 1 ≤ |familyBRaw r c d r| := by
      simpa using (familyBRaw_small hr hc (m := r) (Finset.mem_range.mpr (by omega))).1
    have hlamr : 1 / L ≤ |lam r| := by
      rw [hlam_eq r, abs_mul, abs_of_pos (inv_pos.mpr hL_pos), one_div]
      exact le_mul_of_one_le_right (inv_nonneg.mpr hL_pos.le) hrawr
    have hdiv : 1 / (2 : ℝ) ^ r ≤ 2 / L := by
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      linarith [hL_le]
    linarith [show 2 * (1 / L) = 2 / L by ring]
  -- Shared MGF bound helper for both `+` and `-` sides
  have hmu_nn : 0 ≤ mu := by positivity
  have hmgf_side : ∀ (F : Finset ℕ), F ⊆ S → (2 * ∑ t ∈ F, |lam t| = 1) →
      2 * ∑ t ∈ F, |lam t| * Real.exp (mu * (t : ℝ)) ≤ Real.exp ((6 / 5 : ℝ) * (r : ℝ) * mu) := by
    intro F hFS hF1
    have hdiff : 2 * ∑ t ∈ F, |lam t| * Real.exp (mu * (t : ℝ)) - 1 =
        2 * ∑ t ∈ F with t ≤ r, |lam t| * (Real.exp (mu * (t : ℝ)) - 1) +
        2 * ∑ t ∈ F with ¬ t ≤ r, |lam t| * (Real.exp (mu * (t : ℝ)) - 1) := by
      calc 2 * ∑ t ∈ F, |lam t| * Real.exp (mu * (t : ℝ)) - 1
          = 2 * ∑ t ∈ F, |lam t| * Real.exp (mu * (t : ℝ)) - 2 * ∑ t ∈ F, |lam t| := by rw [hF1]
        _ = 2 * ∑ t ∈ F, |lam t| * (Real.exp (mu * (t : ℝ)) - 1) := by
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; refine Finset.sum_congr rfl fun t _ => by ring
        _ = _ := by
            rw [← Finset.sum_filter_add_sum_filter_not F (fun t => t ≤ r), mul_add]
    have hmu_r_small : mu * (r : ℝ) ≤ 1 / 20 := by
      have h1 : 100 * (r : ℝ) ^ 2 ≤ (c : ℝ) := by exact_mod_cast hc
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      simp only [mu]
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hpart_small : 2 * ∑ t ∈ F with t ≤ r, |lam t| * (Real.exp (mu * (t : ℝ)) - 1) ≤
        (20 / 19 : ℝ) * (r : ℝ) * mu := by
      have hexp_r : Real.exp (mu * (r : ℝ)) - 1 ≤ (20 / 19 : ℝ) * (mu * (r : ℝ)) := by
        have h1 := exp_sub_one_le_div (x := mu * (r : ℝ)) (by linarith)
        have h2 : mu * (r : ℝ) / (1 - mu * (r : ℝ)) ≤ (20 / 19 : ℝ) * (mu * (r : ℝ)) := by
          rw [div_le_iff₀ (by linarith)]; nlinarith [show 0 ≤ mu * (r : ℝ) by positivity]
        linarith
      have hle_mass : 2 * ∑ t ∈ F with t ≤ r, |lam t| ≤ 1 := by
        have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun t => t ≤ r) F)
          (f := fun t => |lam t|) fun _ _ _ => abs_nonneg _
        linarith
      calc 2 * ∑ t ∈ F with t ≤ r, |lam t| * (Real.exp (mu * (t : ℝ)) - 1)
          ≤ 2 * ∑ t ∈ F with t ≤ r, |lam t| * ((20 / 19 : ℝ) * (mu * (r : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_) zero_le_two
            have htr : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_filter.mp ht).2
            have h1 : Real.exp (mu * (t : ℝ)) - 1 ≤ Real.exp (mu * (r : ℝ)) - 1 := by
              have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htr hmu_nn)
              linarith
            exact mul_le_mul_of_nonneg_left (h1.trans hexp_r) (abs_nonneg _)
        _ = (2 * ∑ t ∈ F with t ≤ r, |lam t|) * ((20 / 19 : ℝ) * (mu * (r : ℝ))) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ 1 * ((20 / 19 : ℝ) * (mu * (r : ℝ))) :=
            mul_le_mul_of_nonneg_right hle_mass (by positivity)
        _ = (20 / 19 : ℝ) * (r : ℝ) * mu := by ring
    have hpart_grid : 2 * ∑ t ∈ F with ¬ t ≤ r, |lam t| * (Real.exp (mu * (t : ℝ)) - 1) ≤
        (6 / 100 : ℝ) * mu := by
      have hsub : (F.filter fun t => ¬ t ≤ r) ⊆ sqGrid c d := by
        intro t ht
        have htS := hFS (Finset.mem_filter.mp ht).1
        have htgt := (Finset.mem_filter.mp ht).2
        rcases Finset.mem_union.mp htS with ha | hq
        · rw [Finset.mem_range] at ha; omega
        · exact hq
      have hrew : 2 * ∑ t ∈ F with ¬ t ≤ r, |lam t| * (Real.exp (mu * (t : ℝ)) - 1) =
          (2 / L) * ∑ t ∈ F with ¬ t ≤ r,
            |familyBRaw r c d t| * (Real.exp (mu * (t : ℝ)) - 1) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hlam_eq t, abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]; ring
      rw [hrew]
      have h2L_le1 : 2 / L ≤ 1 := by
        have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
            _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [div_le_one hL_pos]; linarith
      have hsum_le := (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun t => |familyBRaw r c d t| * (Real.exp (mu * (t : ℝ)) - 1))
        fun t _ _ => mul_nonneg (abs_nonneg _)
          (by linarith [Real.one_le_exp (show 0 ≤ mu * (t : ℝ) by positivity)])).trans hgrid_mgf
      calc (2 / L) * ∑ t ∈ F with ¬ t ≤ r,
              |familyBRaw r c d t| * (Real.exp (mu * (t : ℝ)) - 1)
          ≤ 1 * ((6 / 100 : ℝ) * mu) :=
            mul_le_mul h2L_le1 hsum_le (Finset.sum_nonneg fun t _ => mul_nonneg (abs_nonneg _)
              (by linarith [Real.one_le_exp (show 0 ≤ mu * (t : ℝ) by positivity)])) zero_le_one
        _ = (6 / 100 : ℝ) * mu := one_mul _
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have htot : 2 * ∑ t ∈ F, |lam t| * Real.exp (mu * (t : ℝ)) - 1 ≤
        (6 / 5 : ℝ) * (r : ℝ) * mu := by nlinarith
    linarith [Real.add_one_le_exp ((6 / 5 : ℝ) * (r : ℝ) * mu)]
  have hmgf_pos : 2 * ∑ t ∈ S with 0 < lam t, lam t * Real.exp (mu * (t : ℝ)) ≤
      Real.exp ((6 / 5 : ℝ) * (r : ℝ) * mu) := by
    have h1 := hmgf_side (S.filter fun t => 0 < lam t) (Finset.filter_subset _ S) (by
      have hcongr : ∑ t ∈ S with 0 < lam t, |lam t| = ∑ t ∈ S with 0 < lam t, lam t :=
        Finset.sum_congr rfl fun t ht => abs_of_pos (Finset.mem_filter.mp ht).2
      rw [hcongr]; linarith [hlam_split.1])
    have hcongr : ∑ t ∈ S with 0 < lam t, |lam t| * Real.exp (mu * (t : ℝ)) =
        ∑ t ∈ S with 0 < lam t, lam t * Real.exp (mu * (t : ℝ)) :=
      Finset.sum_congr rfl fun t ht => by rw [abs_of_pos (Finset.mem_filter.mp ht).2]
    rwa [hcongr] at h1
  have hmgf_neg : 2 * ∑ t ∈ S with lam t < 0, |lam t| * Real.exp (mu * (t : ℝ)) ≤
      Real.exp ((6 / 5 : ℝ) * (r : ℝ) * mu) :=
    hmgf_side (S.filter fun t => lam t < 0) (Finset.filter_subset _ S) (by linarith [hlam_split.2])
  exact ⟨hlam_l1, hlam_orth, hlam_err, hlam_hit, hmgf_pos, hmgf_neg⟩

/-- The threshold-$r$ Lagrange grid dual `familyBDual r c d` has `ℓ₁` norm `1`. -/
theorem familyBDual_l1Norm {r c d : ℕ} (hr : 2 ≤ r) (hc : 100 * r ^ 2 ≤ c) (hd : 1 ≤ d) :
    ∑ t ∈ familyBSupport r c d, |familyBDual r c d t| = 1 :=
  (familyBDual_spec hr hc hd).1

/-- Positive-side threshold error bound for `familyBDual r c d`. -/
theorem familyBDual_pos_tail_le {r c d : ℕ} (hr : 2 ≤ r) (hc : 100 * r ^ 2 ≤ c) (hd : 1 ≤ d) :
    2 * ∑ t ∈ familyBSupport r c d with r ≤ t ∧ 0 < familyBDual r c d t,
        familyBDual r c d t ≤
      (12 * (r.factorial : ℝ) / (2 : ℝ) ^ r) / (c : ℝ) ^ r :=
  (familyBDual_spec hr hc hd).2.2.1

/-- Negative-side hit probability lower bound for `familyBDual r c d`. -/
theorem familyBDual_neg_hit_ge {r c d : ℕ} (hr : 2 ≤ r) (hc : 100 * r ^ 2 ≤ c) (hd : 1 ≤ d) :
    1 / (2 : ℝ) ^ r ≤
      2 * ∑ t ∈ familyBSupport r c d with r ≤ t ∧ familyBDual r c d t < 0,
        |familyBDual r c d t| :=
  (familyBDual_spec hr hc hd).2.2.2.1

/-- Exponential moment generating function bound for the positive part of `familyBDual r c d` at
`μ = 1 / (4 * c * d)`. -/
theorem familyBDual_mgf_pos {r c d : ℕ} (hr : 2 ≤ r) (hc : 100 * r ^ 2 ≤ c) (hd : 1 ≤ d) :
    2 * ∑ t ∈ familyBSupport r c d with 0 < familyBDual r c d t,
        familyBDual r c d t * Real.exp ((1 / (4 * (c : ℝ) * (d : ℝ))) * (t : ℝ)) ≤
      Real.exp ((6 / 5 : ℝ) * (r : ℝ) * (1 / (4 * (c : ℝ) * (d : ℝ)))) :=
  (familyBDual_spec hr hc hd).2.2.2.2.1

/-- Exponential moment generating function bound for the negative part of `familyBDual r c d` at
`μ = 1 / (4 * c * d)`. -/
theorem familyBDual_mgf_neg {r c d : ℕ} (hr : 2 ≤ r) (hc : 100 * r ^ 2 ≤ c) (hd : 1 ≤ d) :
    2 * ∑ t ∈ familyBSupport r c d with familyBDual r c d t < 0,
        |familyBDual r c d t| * Real.exp ((1 / (4 * (c : ℝ) * (d : ℝ))) * (t : ℝ)) ≤
      Real.exp ((6 / 5 : ℝ) * (r : ℝ) * (1 / (4 * (c : ℝ) * (d : ℝ)))) :=
  (familyBDual_spec hr hc hd).2.2.2.2.2

/-! ### Minsky–Papert scaled symmetric lifting on the Boolean cube -/

/-- Minsky–Papert `K`-scaled symmetric lift of a univariate weight function `ω : ℕ → ℝ` to
`BitString M`, distributing `ω t` uniformly across the Hamming layer of weight `K * t`. -/
noncomputable def scaledSymmetricLift (ω : ℕ → ℝ) (K M : ℕ) (y : BitString M) : ℝ :=
  if K ∣ weight y then
    ω (weight y / K) / (Nat.choose M (weight y) : ℝ)
  else 0

private lemma sum_range_filter_dvd_eq_sum_support {S : Finset ℕ} {K M : ℕ}
    (hK : 1 ≤ K) (hS_le : ∀ t ∈ S, K * t ≤ M)
    {φ : ℕ → ℝ} (hφ_zero : ∀ t, t ∉ S → φ t = 0) (g : ℕ → ℝ) :
    ∑ h ∈ (Finset.range (M + 1)).filter (fun h => K ∣ h), φ (h / K) * g h =
      ∑ t ∈ S, φ t * g (K * t) := by
  symm
  refine Finset.sum_bij_ne_zero (fun t _ _ => K * t) ?_ ?_ ?_ ?_
  · intro t ht _
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hS_le t ht)), dvd_mul_right K t⟩
  · intro a _ _ b _ _ hab
    exact Nat.eq_of_mul_eq_mul_left (by omega) hab
  · intro h hh hne
    obtain ⟨_, ⟨t, rfl⟩⟩ := Finset.mem_filter.mp hh
    have ht_eq : K * t / K = t := Nat.mul_div_cancel_left t (by omega)
    have htS : t ∈ S := by
      by_contra hnot
      apply hne
      rw [ht_eq, hφ_zero t hnot, zero_mul]
    exact ⟨t, htS, by simpa [ht_eq] using hne, rfl⟩
  · intro t _ _
    rw [Nat.mul_div_cancel_left t (by omega)]

/-- Integrating a radial function `g ∘ weight` against `scaledSymmetricLift ω K M` reduces to
summing `ω t * g (K * t)` over the support `S` of `ω`. -/
theorem scaledSymmetricLift_sum_mul {ω : ℕ → ℝ} {S : Finset ℕ} {K M : ℕ}
    (hK : 1 ≤ K) (hS_le : ∀ t ∈ S, K * t ≤ M) (hω_zero : ∀ t, t ∉ S → ω t = 0)
    (g : ℕ → ℝ) :
    ∑ y : BitString M, scaledSymmetricLift ω K M y * g (weight y) =
      ∑ t ∈ S, ω t * g (K * t) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := weight)
    (t := Finset.range (M + 1))
    (fun y _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      simpa [Fintype.card_fin] using weight_le (x := y))))]
  have hgroup : ∀ h ∈ Finset.range (M + 1),
      ∑ y ∈ Finset.univ.filter (fun y : BitString M => weight y = h),
          scaledSymmetricLift ω K M y * g (weight y) =
        if K ∣ h then ω (h / K) * g h else 0 := by
    intro h hh
    have hhM : h ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    have hcard : #{y : BitString M | weight y = h} = Nat.choose M h := by
      simpa [Fintype.card_fin] using card_filter_weight_eq (ι := Fin M) h
    have hcongr : ∑ y ∈ Finset.univ.filter (fun y : BitString M => weight y = h),
          scaledSymmetricLift ω K M y * g (weight y) =
        ∑ _y ∈ Finset.univ.filter (fun y : BitString M => weight y = h),
          (if K ∣ h then ω (h / K) / (Nat.choose M h : ℝ) else 0) * g h :=
      Finset.sum_congr rfl fun y hy => by
        have hw := (Finset.mem_filter.mp hy).2
        simp only [scaledSymmetricLift, hw]
    rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
    split_ifs
    · have hne : (Nat.choose M h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hhM).ne'
      field_simp [hne]
    · simp
  rw [Finset.sum_congr rfl hgroup, ← Finset.sum_filter]
  exact sum_range_filter_dvd_eq_sum_support hK hS_le hω_zero g

/-- The `ℓ₁` norm of `scaledSymmetricLift ω K M` equals the `ℓ₁` norm of `ω` on its support `S`. -/
theorem l1Norm_scaledSymmetricLift {ω : ℕ → ℝ} {S : Finset ℕ} {K M : ℕ}
    (hK : 1 ≤ K) (hS_le : ∀ t ∈ S, K * t ≤ M) (hω_zero : ∀ t, t ∉ S → ω t = 0) :
    l1Norm (scaledSymmetricLift ω K M) = ∑ t ∈ S, |ω t| := by
  rw [l1Norm_eq_sum]
  have habs : ∀ y : BitString M,
      |scaledSymmetricLift ω K M y| = scaledSymmetricLift (fun t => |ω t|) K M y * 1 := by
    intro y
    rw [mul_one]
    simp only [scaledSymmetricLift]
    split_ifs
    · have hwy : weight y ≤ M := by simpa [Fintype.card_fin] using weight_le (x := y)
      have hpos : (0 : ℝ) < (Nat.choose M (weight y) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hwy)
      rw [abs_div, abs_of_pos hpos]
    · simp
  have hcongr : ∑ y : BitString M, |scaledSymmetricLift ω K M y| =
      ∑ y : BitString M, scaledSymmetricLift (fun t => |ω t|) K M y * 1 :=
    Finset.sum_congr rfl fun y _ => habs y
  have hsum := scaledSymmetricLift_sum_mul (ω := fun t => |ω t|) hK hS_le
    (fun t ht => by simp [hω_zero t ht]) (fun _ => 1)
  rw [hcongr, hsum]
  simp only [mul_one]

/-- Minsky–Papert symmetrization: if `ω` is orthogonal to all univariate polynomials of degree at
most `d`, then `scaledSymmetricLift ω K M` has pure high degree `d`. -/
theorem pureHighDegree_scaledSymmetricLift {ω : ℕ → ℝ} {S : Finset ℕ} {K M d : ℕ}
    (hK : 1 ≤ K) (hS_le : ∀ t ∈ S, K * t ≤ M) (hω_zero : ∀ t, t ∉ S → ω t = 0)
    (hω_orth : ∀ u : ℝ[X], u.natDegree ≤ d → ∑ t ∈ S, ω t * u.eval (t : ℝ) = 0) :
    PureHighDegree (scaledSymmetricLift ω K M) d := by
  rw [pureHighDegree_iff_fourierCoeff]
  intro T hT
  have hinner0 : innerSum (scaledSymmetricLift ω K M) (chi ℝ T) = 0 := by
    have hp : chi ℝ T ∈ lowDegree ℝ (Fin M) d := lowDegree_mono hT (chi_mem_lowDegree T)
    obtain ⟨q, hq_deg, hq_avg⟩ := exists_natDegree_le_eval_eq_layerAverage hp
    rw [innerSum_eq_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := weight)
      (t := Finset.range (M + 1))
      (fun y _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa [Fintype.card_fin] using weight_le (x := y))))]
    have hgroup : ∀ h ∈ Finset.range (M + 1),
        ∑ y ∈ Finset.univ.filter (fun y : BitString M => weight y = h),
            scaledSymmetricLift ω K M y * chi ℝ T y =
          if K ∣ h then ω (h / K) * q.eval (h : ℝ) else 0 := by
      intro h hh
      have hhM : h ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      have hcard : #{y : BitString M | weight y = h} = Nat.choose M h := by
        simpa [Fintype.card_fin] using card_filter_weight_eq (ι := Fin M) h
      have havg : ∑ y ∈ Finset.univ.filter (fun y : BitString M => weight y = h), chi ℝ T y =
          (Nat.choose M h : ℝ) * q.eval (h : ℝ) := by
        have h1 := hq_avg h (by simpa [Fintype.card_fin] using hhM)
        rw [layerAverage, expect_eq_sum_div_card, hcard] at h1
        have hne : (Nat.choose M h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hhM).ne'
        rw [eq_div_iff hne] at h1
        linarith
      have hcongr : ∑ y ∈ Finset.univ.filter (fun y : BitString M => weight y = h),
            scaledSymmetricLift ω K M y * chi ℝ T y =
          (if K ∣ h then ω (h / K) / (Nat.choose M h : ℝ) else 0) *
            ∑ y ∈ Finset.univ.filter (fun y : BitString M => weight y = h), chi ℝ T y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hw := (Finset.mem_filter.mp hy).2
        simp only [scaledSymmetricLift, hw]
      rw [hcongr, havg]
      split_ifs
      · have hne : (Nat.choose M h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hhM).ne'
        field_simp [hne]
      · simp
    rw [Finset.sum_congr rfl hgroup, ← Finset.sum_filter,
      sum_range_filter_dvd_eq_sum_support hK hS_le hω_zero (fun h => q.eval (h : ℝ))]
    have hcomp : ∑ t ∈ S, ω t * q.eval ((K * t : ℕ) : ℝ) =
        ∑ t ∈ S, ω t * (q.comp (C (K : ℝ) * X)).eval (t : ℝ) :=
      Finset.sum_congr rfl fun t _ => by
        rw [eval_comp, eval_mul, eval_C, eval_X, Nat.cast_mul]
    rw [hcomp]
    refine hω_orth (q.comp (C (K : ℝ) * X)) ?_
    have hdeg1 : (C (K : ℝ) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
    calc (q.comp (C (K : ℝ) * X)).natDegree
        ≤ q.natDegree * (C (K : ℝ) * X).natDegree := natDegree_comp_le
      _ ≤ q.natDegree * 1 := Nat.mul_le_mul_left _ hdeg1
      _ = q.natDegree := mul_one _
      _ ≤ d := hq_deg
  rw [innerSum_chi_eq_two_pow_mul_fourierCoeff] at hinner0
  exact (mul_eq_zero.mp hinner0).resolve_left (by positivity)

/-- Any nonzero point in the support of `scaledSymmetricLift ω K M` has Hamming weight `0` or at
least `K`. -/
theorem scaledSymmetricLift_support (ω : ℕ → ℝ) (K M : ℕ) (y : BitString M)
    (hy : scaledSymmetricLift ω K M y ≠ 0) :
    weight y = 0 ∨ K ≤ weight y := by
  by_cases hdvd : K ∣ weight y
  · obtain ⟨t, ht⟩ := hdvd
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · left; omega
    · right; rw [ht]; exact Nat.le_mul_of_pos_right K htpos
  · exfalso; exact hy (by simp [scaledSymmetricLift, hdvd])

/-- Evaluating `scaledSymmetricLift ω K M` at the all-zero bitstring recovers `ω 0`. -/
@[simp]
lemma scaledSymmetricLift_zero (ω : ℕ → ℝ) (K M : ℕ) :
    scaledSymmetricLift ω K M (fun _ => false) = ω 0 := by
  have hw0 : weight (fun _ : Fin M => false) = 0 := by simp [weight]
  simp only [scaledSymmetricLift, hw0, dvd_zero, ↓reduceIte, Nat.zero_div, Nat.choose_zero_right,
    Nat.cast_one, div_one]

/-- The correlation of a balanced `K`-scaled symmetric lift with `OR_M` (`threshold M 1`) equals
`2 * ω 0`. -/
theorem innerSum_scaledSymmetricLift_threshold_one {ω : ℕ → ℝ} {S : Finset ℕ} {K M : ℕ}
    (hK : 1 ≤ K) (hS_le : ∀ t ∈ S, K * t ≤ M) (hω_zero : ∀ t, t ∉ S → ω t = 0)
    (h0S : 0 ∈ S) (hω_bal : ∑ t ∈ S, ω t = 0) :
    innerSum (scaledSymmetricLift ω K M) (fun y => signVal (threshold M 1 y)) = 2 * ω 0 := by
  let g : ℕ → ℝ := fun w => if w = 0 then (1 : ℝ) else -1
  have hfn : ∀ y : BitString M, signVal (threshold M 1 y) = g (weight y) := by
    intro y; simp only [threshold_apply, g]
    by_cases h0 : weight y = 0
    · simp [h0]
    · have h1 : 1 ≤ weight y := by omega
      simp [h0, h1]
  rw [innerSum_eq_sum]
  have hrew : ∑ y : BitString M, scaledSymmetricLift ω K M y * signVal (threshold M 1 y) =
      ∑ y : BitString M, scaledSymmetricLift ω K M y * g (weight y) :=
    Finset.sum_congr rfl fun y _ => by rw [hfn y]
  rw [hrew, scaledSymmetricLift_sum_mul hK hS_le hω_zero g]
  rw [← Finset.add_sum_erase S _ h0S]
  simp only [g, mul_zero, ↓reduceIte, mul_one]
  have hrest : ∑ t ∈ S.erase 0, ω t * (if K * t = 0 then (1 : ℝ) else -1) =
      -(∑ t ∈ S.erase 0, ω t) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have hKt : K * t ≠ 0 := Nat.mul_ne_zero (by omega) ht0
    simp [hKt]
  rw [hrest]
  have hsum0 : ω 0 + ∑ t ∈ S.erase 0, ω t = 0 := by
    rw [Finset.add_sum_erase S ω h0S]; exact hω_bal
  linarith

/-! ### Specialized scaled symmetric outer dual -/

/-- Symmetric Boolean outer dual `scaledOuterDual K d_out M : BitString M → ℝ` obtained as the
`K`-scaled symmetric lift of the univariate Lagrange grid dual `familyADual 100 10000 d_out`. -/
noncomputable def scaledOuterDual (K d_out M : ℕ) (y : BitString M) : ℝ :=
  scaledSymmetricLift (familyADual 100 10000 d_out) K M y

/-- Complete specification of `scaledOuterDual K d_out M` (`K ≥ 1`, `d_out ≥ 1`,
`10000 * K * d_out^2 ≤ M`):
1. `l1Norm ψ = 1`,
2. `PureHighDegree ψ d_out`,
3. support strictly inside `{0} ∪ {h ≥ K}`,
4. `49 / 100 ≤ ψ (fun _ => false)`,
5. `98 / 100 ≤ innerSum ψ (fun y => signVal (threshold M 1 y))`. -/
theorem scaledOuterDual_spec {K d_out M : ℕ} (hK : 1 ≤ K) (hd : 1 ≤ d_out)
    (hM : 10000 * K * d_out ^ 2 ≤ M) :
    let ψ := scaledOuterDual K d_out M
    (l1Norm ψ = 1) ∧
    (PureHighDegree ψ d_out) ∧
    (∀ y, ψ y ≠ 0 → weight y = 0 ∨ K ≤ weight y) ∧
    (49 / 100 ≤ ψ (fun _ => false)) ∧
    (98 / 100 ≤ innerSum ψ (fun y => signVal (threshold M 1 y))) := by
  intro ψ
  set S := familyASupport 100 10000 d_out
  set ω := familyADual 100 10000 d_out
  have hψ_eq : ψ = scaledSymmetricLift ω K M := rfl
  obtain ⟨hω_l1, hω_orth, hω0, _, hω_err, _, _⟩ :=
    familyADual_spec (B := 100) (c := 10000) (d := d_out) (by omega) (by omega) hd
  have hS_le : ∀ t ∈ S, K * t ≤ M := fun t ht => by
    have hlt := Finset.mem_range.mp (familyASupport_subset_range (by omega) (by omega) hd ht)
    calc K * t ≤ K * (10000 * d_out ^ 2) := Nat.mul_le_mul_left K (by omega)
      _ = 10000 * K * d_out ^ 2 := by ring
      _ ≤ M := hM
  have hω_zero : ∀ t, t ∉ S → ω t = 0 := fun t ht =>
    familyADual_eq_zero_of_not_mem 100 10000 d_out t ht
  have hω_bal : ∑ t ∈ S, ω t = 0 := by simpa using hω_orth 1 (by simp)
  have hω_split := sum_abs_split_half S hω_bal
  rw [hω_l1] at hω_split
  have hω0_ge : 49 / 100 ≤ ω 0 := by
    have h0_mem : 0 ∈ S.filter (fun t => 0 < ω t) :=
      Finset.mem_filter.mpr ⟨zero_mem_familyASupport 100 10000 d_out, hω0⟩
    have herase : (S.filter fun t => 0 < ω t).erase 0 = S.filter (fun t => 1 ≤ t ∧ 0 < ω t) := by
      ext t
      simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hne, htS, htpos⟩; exact ⟨htS, by omega, htpos⟩
      · rintro ⟨htS, ht1, htpos⟩; exact ⟨by omega, htS, htpos⟩
    have hsum := Finset.add_sum_erase (S.filter fun t => 0 < ω t) ω h0_mem
    rw [herase] at hsum
    have herr : ∑ t ∈ S with 1 ≤ t ∧ 0 < ω t, ω t ≤ 1 / 100 := by norm_num at hω_err; linarith
    linarith [hω_split.1]
  rw [hψ_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [l1Norm_scaledSymmetricLift hK hS_le hω_zero, hω_l1]
  · exact pureHighDegree_scaledSymmetricLift hK hS_le hω_zero
      (fun u hu => hω_orth u (hu.trans (Nat.le_succ d_out)))
  · exact scaledSymmetricLift_support ω K M
  · rw [scaledSymmetricLift_zero]; exact hω0_ge
  · rw [innerSum_scaledSymmetricLift_threshold_one hK hS_le hω_zero
      (zero_mem_familyASupport 100 10000 d_out) hω_bal]
    linarith

end PaperLib.QueryComplexity
