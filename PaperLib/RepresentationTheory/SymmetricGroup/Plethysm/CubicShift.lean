module

public import PaperLib.AlgebraicGeometry.Enumerative.OliveiraCatalan
public import PaperLib.RepresentationTheory.SymmetricGroup.Plethysm.Basic
public import Mathlib.Algebra.MvPolynomial.Monad

import Mathlib.Data.Sym.Card
import TauCeti.Data.Fin.StrictAnti
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri

/-!
# Cubic Plethysm Power-Sum Expansion and Three-Row Determinant Shift

Totalized three-row Young diagrams, the characteristic-free power-sum expansion of the cubic
plethysm $h_3[h_k]$, and the three-row determinant shift invariance theorem
$p_{(a + 2, b + 2, c + 2)}^{3, k + 2} = p_{(a, b, c)}^{3, k}$ for all $c \le b \le a$ and
$k \in \mathbb{N}$ (unconditionally without requiring $a + b + c = 3k$).

Over any commutative semiring `R`, generating-function induction gives $2 h_2 = p_1^2 + p_2$ and
$6 h_3 = p_1^3 + 3 p_1 p_2 + 2 p_3$, specializing to
$6\, h_3[h_k] = h_k^3 + 3\, h_k\, h_k^{(2)} + 2\, h_k^{(3)}$. Multiplying by the three-variable
Vandermonde alternant $a_{(2, 1, 0)}$ over $\mathbb{Z}$, each summand is shift-invariant:
$h_k^3 a_\delta$ under shift by $1$ (hence $2$) via Pieri's rule on alternants;
$h_k h_k^{(2)} a_\delta$ under shift by $2$ via $3$-simplex box inclusion-exclusion and
$\mathfrak{S}_3$ cancellation; and $h_k^{(3)} a_\delta$ under shift by $2$ via mod-$3$ divisibility
and an even $3$-cycle. Cancelling $6$ in $\mathbb{Z}$ gives the shift-by-$2$ theorem, its iterated
and two-row forms, the parity formula $p_{(k, k, k)}^{3, k} = \mathbf{1}_{2 \mid k}$, and witnesses
proving that period $2$ is sharp.

## Main declarations

- `PaperLib.YoungDiagram.threeRowDiagram` (`threeRowDiagram_def`, `mem_threeRowDiagram_iff`,
  `rowLen_threeRowDiagram`, `colLen_threeRowDiagram`, `colLen_zero_threeRowDiagram_le`,
  `card_threeRowDiagram_eq`, `card_threeRowDiagram`, `threeRowDiagram_zero_right`,
  `threeRowDiagram_zero_left`, `threeRowDiagram_self`, `betaNumber_threeRowDiagram`,
  `threeRowDiagram_zero_zero`).
- `PaperLib.RepresentationTheory.SymmetricGroup.two_mul_hsymm_two`,
  `PaperLib.RepresentationTheory.SymmetricGroup.six_mul_hsymm_three`,
  `PaperLib.RepresentationTheory.SymmetricGroup.bind₁_X_pow_hsymm_eq_sum`,
  `PaperLib.RepresentationTheory.SymmetricGroup.six_mul_hsymmPlethysm_three`.
- `PaperLib.RepresentationTheory.SymmetricGroup.coeff_hsymm_pow_three_mul_alternant_eq_card`,
  `PaperLib.RepresentationTheory.SymmetricGroup.coeff_hsymm_pow_three_mul_alternant_shift_one`,
  `PaperLib.RepresentationTheory.SymmetricGroup.coeff_hsymm_pow_three_mul_alternant_shift_two`.
- `PaperLib.RepresentationTheory.SymmetricGroup.card_filter_piAntidiag_fin_three_le`,
  `PaperLib.RepresentationTheory.SymmetricGroup.coeff_hsymm_mul_bind₁_sq_mul_alternant_shift_two`,
  `PaperLib.RepresentationTheory.SymmetricGroup.coeff_bind₁_cube_mul_alternant_shift_two`.
- `PaperLib.RepresentationTheory.SymmetricGroup.plethysmCoeff_three_shift_two`,
  `PaperLib.RepresentationTheory.SymmetricGroup.plethysmCoeff_three_shift_two_diagram`,
  `PaperLib.RepresentationTheory.SymmetricGroup.plethysmCoeff_three_shift_two_mul`,
  `PaperLib.RepresentationTheory.SymmetricGroup.plethysmCoeff_three_shift_two_of_twoRow`.
- `PaperLib.RepresentationTheory.SymmetricGroup.plethysmCoeff_three_rectangle`,
  `PaperLib.RepresentationTheory.SymmetricGroup.plethysmCoeff_three_two_two_two_two`,
  `PaperLib.RepresentationTheory.SymmetricGroup.plethysmCoeff_three_three_five_two_two`,
  `PaperLib.RepresentationTheory.SymmetricGroup.plethysmCoeff_three_one_one_one_one`,
  `PaperLib.RepresentationTheory.SymmetricGroup.plethysmCoeff_three_shift_one_ne`.

## References

- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Univ. Press, 1995
  (DOI `10.1093/oso/9780198534891.001.0001`).
- D. E. Littlewood, *The Theory of Group Characters and Matrix Representations of Groups*, AMS
  Chelsea, 2006 (DOI `10.1090/chel/357`).
- R. M. Thrall, *On Symmetrized Kronecker Powers and the Structure of the Free Lie Ring*, Amer.
  J. Math. 64 (1942), 371–388 (DOI `10.2307/2371691`).
- H. O. Foulkes, *Plethysm of S-Functions*, Philos. Trans. R. Soc. Lond. Ser. A 246 (1954),
  555–591 (DOI `10.1098/rsta.1954.0008`).
-/

public section

/-! ### Three-Row Young Diagrams -/

namespace PaperLib.YoungDiagram

open _root_.YoungDiagram

private theorem nat_eq_of_lt_iff {m n : ℕ} (h : ∀ k, k < m ↔ k < n) : m = n := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_irrefl _ ((h _).mpr hlt)
  · exact lt_irrefl _ ((h _).mp hgt)

/-- The three-row Young diagram with row lengths `a`, `min a b`, and `min (min a b) c`
(totalized so that for `c ≤ b ≤ a` its row lengths are `(a, b, c)`). -/
def threeRowDiagram (a b c : ℕ) : YoungDiagram :=
  ofRowLens [a, min a b, min (min a b) c]
    (List.sortedGE_iff_pairwise.mpr <| List.pairwise_cons.mpr
      ⟨by simp, List.pairwise_cons.mpr ⟨by simp, List.pairwise_singleton _ _⟩⟩)

/-- Unfolds `PaperLib.YoungDiagram.threeRowDiagram`. -/
theorem threeRowDiagram_def (a b c : ℕ) :
    threeRowDiagram a b c = ofRowLens [a, min a b, min (min a b) c]
      (List.sortedGE_iff_pairwise.mpr <| List.pairwise_cons.mpr
        ⟨by simp, List.pairwise_cons.mpr ⟨by simp, List.pairwise_singleton _ _⟩⟩) := (rfl)

/-- Membership characterization for `PaperLib.YoungDiagram.threeRowDiagram`. -/
@[simp, grind =]
theorem mem_threeRowDiagram_iff {a b c i j : ℕ} :
    (i, j) ∈ threeRowDiagram a b c ↔
      (i = 0 ∧ j < a) ∨ (i = 1 ∧ j < min a b) ∨ (i = 2 ∧ j < min (min a b) c) := by
  rw [threeRowDiagram_def, mem_ofRowLens]
  refine ⟨fun ⟨hi, hj⟩ ↦ ?_, fun h ↦ by rcases h with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
    exact ⟨by simp, by simpa using hj⟩⟩
  simp only [List.length_cons, List.length_nil] at hi
  match i with
  | 0 => exact Or.inl ⟨rfl, by simpa using hj⟩
  | 1 => exact Or.inr (Or.inl ⟨rfl, by simpa using hj⟩)
  | 2 => exact Or.inr (Or.inr ⟨rfl, by simpa using hj⟩)
  | _ + 3 => omega

/-- The `i`-th row length of `threeRowDiagram a b c`. -/
@[simp, grind =]
theorem rowLen_threeRowDiagram (a b c i : ℕ) :
    (threeRowDiagram a b c).rowLen i =
      if i = 0 then a else if i = 1 then min a b else if i = 2 then min (min a b) c else 0 :=
  nat_eq_of_lt_iff fun _ ↦ by
    rw [← mem_iff_lt_rowLen, mem_threeRowDiagram_iff]; split_ifs <;> simp_all

/-- The `j`-th column length of `threeRowDiagram a b c`. -/
@[simp, grind =]
theorem colLen_threeRowDiagram (a b c j : ℕ) :
    (threeRowDiagram a b c).colLen j =
      if j < min (min a b) c then 3 else if j < min a b then 2 else if j < a then 1 else 0 :=
  nat_eq_of_lt_iff fun _ ↦ by rw [← mem_iff_lt_colLen, mem_threeRowDiagram_iff]; split_ifs <;> omega

/-- Every three-row Young diagram has at most `3` rows. -/
theorem colLen_zero_threeRowDiagram_le (a b c : ℕ) : (threeRowDiagram a b c).colLen 0 ≤ 3 := by
  rw [colLen_threeRowDiagram]; split_ifs <;> omega

/-- The cardinality of `threeRowDiagram a b c` is `a + min a b + min (min a b) c`. -/
@[simp, grind =]
theorem card_threeRowDiagram_eq (a b c : ℕ) :
    (threeRowDiagram a b c).card = a + min a b + min (min a b) c := by
  rw [card_eq_sum_range_rowLen _ (colLen_zero_threeRowDiagram_le a b c), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; simp

/-- When `c ≤ b ≤ a`, the cardinality of `threeRowDiagram a b c` is `a + b + c`. -/
theorem card_threeRowDiagram {a b c : ℕ} (hb : b ≤ a) (hc : c ≤ b) :
    (threeRowDiagram a b c).card = a + b + c := by
  rw [card_threeRowDiagram_eq, min_eq_right hb, min_eq_right hc]

/-- Setting the third row length to `0` recovers `YoungDiagram.twoRowDiagram`. -/
@[simp, grind =]
theorem threeRowDiagram_zero_right (a b : ℕ) : threeRowDiagram a b 0 = twoRowDiagram a b :=
  rowLen_injective <| funext fun _ ↦ by
    rw [rowLen_threeRowDiagram, rowLen_twoRowDiagram]; split_ifs <;> simp

/-- Whenever the first row length is `0`, `threeRowDiagram 0 b c` is the empty diagram `⊥`. -/
@[simp, grind =]
theorem threeRowDiagram_zero_left (b c : ℕ) : threeRowDiagram 0 b c = ⊥ :=
  rowLen_injective <| funext fun _ ↦ by rw [rowLen_threeRowDiagram, rowLen_bot]; split_ifs <;> simp

/-- Every Young diagram with at most `3` rows is reconstructed as
`threeRowDiagram (μ.rowLen 0) (μ.rowLen 1) (μ.rowLen 2)`. -/
theorem threeRowDiagram_self {μ : YoungDiagram} (hcol : μ.colLen 0 ≤ 3) :
    threeRowDiagram (μ.rowLen 0) (μ.rowLen 1) (μ.rowLen 2) = μ :=
  rowLen_injective <| funext fun i ↦ by
    rw [rowLen_threeRowDiagram]
    match i with
    | 0 => simp
    | 1 => simp [min_eq_right (μ.rowLen_anti 0 1 (Nat.zero_le 1))]
    | 2 => simp [min_eq_right (μ.rowLen_anti 0 1 (Nat.zero_le 1)),
        min_eq_right (μ.rowLen_anti 1 2 (Nat.le_succ 1))]
    | _ + 3 => rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        rowLen_eq_zero_of_colLen_le (hcol.trans (by omega))]

/-- The `3`-row beta-numbers of `threeRowDiagram a b c` for `c ≤ b ≤ a` are `![a + 2, b + 1, c]`. -/
theorem betaNumber_threeRowDiagram {a b c : ℕ} (hb : b ≤ a) (hc : c ≤ b) :
    (fun j : Fin 3 ↦ (threeRowDiagram a b c).betaNumber 3 j) = ![a + 2, b + 1, c] :=
  funext fun j ↦ by fin_cases j <;> simp [betaNumber_def, min_eq_right hb, min_eq_right hc]

/-- The single-row diagram `threeRowDiagram a 0 0` equals
`ofPartition (Nat.Partition.indiscrete a)`. -/
theorem threeRowDiagram_zero_zero (a : ℕ) :
    threeRowDiagram a 0 0 = ofPartition (Nat.Partition.indiscrete a) := by
  refine rowLen_injective <| funext fun i ↦ ?_
  have hcol1 := colLen_ofPartition_indiscrete_le_one a
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · have hsum := card_eq_sum_range_rowLen (ofPartition (Nat.Partition.indiscrete a)) hcol1
    rw [card_ofPartition, Finset.sum_range_one] at hsum
    rw [rowLen_threeRowDiagram, ite_eq_left rfl]; exact hsum
  · rw [rowLen_eq_zero_of_colLen_le (hcol1.trans hipos), rowLen_threeRowDiagram,
      ite_eq_right hipos.ne']; split_ifs <;> simp

end PaperLib.YoungDiagram

/-! ### Universal Cubic Power-Sum and Plethysm Identities -/

namespace PaperLib.RepresentationTheory.SymmetricGroup

open Finset MvPolynomial TauCeti PaperLib.YoungDiagram
open _root_.YoungDiagram

section PowerSum

private theorem prod_mk_pow_coeffs {τ R : Type*} [CommSemiring R] (s : Finset τ) :
    let F := ∏ i ∈ s, PowerSeries.mk fun n ↦ (X i : MvPolynomial τ R) ^ n
    PowerSeries.coeff 0 F = 1 ∧ PowerSeries.coeff 1 F = ∑ i ∈ s, (X i : MvPolynomial τ R) ∧
      2 * PowerSeries.coeff 2 F = (∑ i ∈ s, X i) ^ 2 + ∑ i ∈ s, X i ^ 2 ∧
      6 * PowerSeries.coeff 3 F = (∑ i ∈ s, X i) ^ 3 +
        3 * (∑ i ∈ s, X i) * (∑ i ∈ s, X i ^ 2) + 2 * ∑ i ∈ s, X i ^ 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PowerSeries.coeff_one]
  | insert a s ha ih =>
    intro F; set G := ∏ i ∈ s, PowerSeries.mk fun n ↦ (X i : MvPolynomial τ R) ^ n
    set x : MvPolynomial τ R := X a; set p1 : MvPolynomial τ R := ∑ i ∈ s, X i
    set p2 : MvPolynomial τ R := ∑ i ∈ s, X i ^ 2; set p3 : MvPolynomial τ R := ∑ i ∈ s, X i ^ 3
    obtain ⟨hc0, hc1, hc2, hc3⟩ := ih
    have hcoeff (m : ℕ) : PowerSeries.coeff m F =
        ∑ k ∈ range (m + 1), x ^ k * PowerSeries.coeff (m - k) G := by
      rw [show F = PowerSeries.mk (fun n ↦ x ^ n) * G from prod_insert ha,
        PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      exact sum_congr rfl fun _ _ ↦ by simp
    have hf2 : PowerSeries.coeff 2 F = PowerSeries.coeff 2 G + x * p1 + x ^ 2 := by
      rw [hcoeff 2, sum_range_succ, sum_range_succ, sum_range_one]; simp [hc0, hc1]
    have hf3 : PowerSeries.coeff 3 F =
        PowerSeries.coeff 3 G + x * PowerSeries.coeff 2 G + x ^ 2 * p1 + x ^ 3 := by
      rw [hcoeff 3, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
      simp [hc0, hc1, add_assoc]
    rw [sum_insert ha, sum_insert ha, sum_insert ha]
    refine ⟨by simp [hcoeff 0, hc0], ?_, ?_, ?_⟩
    · rw [hcoeff 1, sum_range_succ, sum_range_one]; simp [hc0, hc1, x, p1, add_comm]
    · calc 2 * PowerSeries.coeff 2 F
          = 2 * PowerSeries.coeff 2 G + 2 * x * p1 + 2 * x ^ 2 := by rw [hf2]; ring
        _ = (x + p1) ^ 2 + (x ^ 2 + p2) := by rw [hc2]; ring
    · calc 6 * PowerSeries.coeff 3 F
          = 6 * PowerSeries.coeff 3 G + 3 * x * (2 * PowerSeries.coeff 2 G) +
              6 * x ^ 2 * p1 + 6 * x ^ 3 := by rw [hf3]; ring
        _ = (x + p1) ^ 3 + 3 * (x + p1) * (x ^ 2 + p2) + 2 * (x ^ 3 + p3) := by rw [hc3, hc2]; ring

/-- Characteristic-free quadratic power-sum expansion $2 h_2 = p_1^2 + p_2$ over any commutative
semiring `R`. -/
theorem two_mul_hsymm_two {τ R : Type*} [Fintype τ] [DecidableEq τ] [CommSemiring R] :
    2 * hsymm τ R 2 = (∑ i : τ, (X i : MvPolynomial τ R)) ^ 2 + ∑ i : τ, X i ^ 2 := by
  have h := (prod_mk_pow_coeffs (R := R) (univ : Finset τ)).2.2.1
  rwa [← mk_hsymm_eq_prod_mk_pow R, PowerSeries.coeff_mk] at h

/-- Characteristic-free cubic power-sum expansion $6 h_3 = p_1^3 + 3 p_1 p_2 + 2 p_3$ over any
commutative semiring `R`. -/
theorem six_mul_hsymm_three {τ R : Type*} [Fintype τ] [DecidableEq τ] [CommSemiring R] :
    6 * hsymm τ R 3 = (∑ i : τ, (X i : MvPolynomial τ R)) ^ 3 +
      3 * (∑ i : τ, X i) * (∑ i : τ, X i ^ 2) + 2 * ∑ i : τ, X i ^ 3 := by
  have h := (prod_mk_pow_coeffs (R := R) (univ : Finset τ)).2.2.2
  rwa [← mk_hsymm_eq_prod_mk_pow R, PowerSeries.coeff_mk] at h

/-- Raising variables to the `r`-th power inside `hsymm σ R k` equals summing the `r`-th powers of
the degree-`k` monomials indexed by `Sym σ k`. -/
theorem bind₁_X_pow_hsymm_eq_sum {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    (r k : ℕ) :
    bind₁ (fun i : σ ↦ (X i : MvPolynomial σ R) ^ r) (hsymm σ R k) =
      ∑ s : Sym σ k, ((s : Multiset σ).map (X (R := R))).prod ^ r := by
  rw [hsymm_eq_sum_piAntidiag, map_sum, ← Finset.map_sym_eq_piAntidiag, Finset.sum_map, sym_univ]
  refine sum_congr rfl fun s _ ↦ ?_; rw [map_prod]
  trans ∏ i : σ, ((X i : MvPolynomial σ R) ^ Multiset.count i (s : Multiset σ)) ^ r
  · exact prod_congr rfl fun _ _ ↦ by rw [map_pow, bind₁_X_right]; exact pow_right_comm _ _ _
  · rw [prod_pow]; congr 1; rw [prod_multiset_map_count]
    exact (prod_subset (subset_univ _) fun i _ hi ↦ by
      rw [Multiset.count_eq_zero_of_notMem (by simpa using hi), pow_zero]).symm

/-- Universal characteristic-free cubic plethysm identity:
$6\, h_3[h_k] = h_k^3 + 3\, h_k\, h_k^{(2)} + 2\, h_k^{(3)}$ over any commutative semiring `R`. -/
theorem six_mul_hsymmPlethysm_three (σ : Type*) [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommSemiring R] (k : ℕ) :
    6 * hsymmPlethysm σ R 3 k = (hsymm σ R k) ^ 3 +
      3 * hsymm σ R k * (bind₁ (fun i ↦ X i ^ 2) (hsymm σ R k)) +
      2 * bind₁ (fun i ↦ X i ^ 3) (hsymm σ R k) := by
  let φ : Sym σ k → MvPolynomial σ R := fun s ↦ ((s : Multiset σ).map (X (R := R))).prod
  have h := congrArg (aeval (R := R) φ) (six_mul_hsymm_three (τ := Sym σ k) (R := R))
  have h1 : ∑ s : Sym σ k, φ s = hsymm σ R k := by
    simpa only [pow_one, bind₁_X_left, AlgHom.id_apply] using
      (bind₁_X_pow_hsymm_eq_sum (σ := σ) (R := R) 1 k).symm
  simp only [map_mul, map_add, map_pow, map_sum, map_ofNat, aeval_X] at h
  rwa [← hsymmPlethysm_def, h1, ← bind₁_X_pow_hsymm_eq_sum 2 k,
    ← bind₁_X_pow_hsymm_eq_sum 3 k] at h

end PowerSum

/-! ### Three-Variable Determinant Shift Identities -/

section ShiftHelpers

private noncomputable abbrev alt3 : MvPolynomial (Fin 3) ℤ :=
  alternant (Fin 3) ℤ (fun j : Fin 3 ↦ 3 - 1 - (j : ℕ))

private noncomputable abbrev emb3 (v : Fin 3 → ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm v

private theorem bind₁_X_pow_hsymm_eq_sum_monomial {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] (r k : ℕ) :
    bind₁ (fun i : σ ↦ (X i : MvPolynomial σ R) ^ r) (hsymm σ R k) =
      ∑ γ ∈ piAntidiag (univ : Finset σ) k,
        monomial (Finsupp.equivFunOnFinite.symm fun i ↦ r * γ i) (1 : R) := by
  rw [hsymm_eq_sum_piAntidiag, map_sum]; refine sum_congr rfl fun γ _ ↦ ?_
  rw [map_prod, monomial_eq, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (subset_univ _) _ fun _ _ ↦ pow_zero _]
  exact prod_congr rfl fun _ _ ↦ by simp only [map_pow, bind₁_X_right, ← pow_mul]; rfl

private theorem isHomogeneous_bind₁_X_pow_hsymm {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] (r k : ℕ) :
    (bind₁ (fun i : σ ↦ (X i : MvPolynomial σ R) ^ r) (hsymm σ R k)).IsHomogeneous (r * k) := by
  rw [bind₁_X_pow_hsymm_eq_sum_monomial]
  refine IsHomogeneous.sum _ _ _ fun γ hγ ↦ isHomogeneous_monomial (1 : R) ?_
  rw [Finsupp.degree_eq_sum]; change ∑ i : σ, r * γ i = r * k
  rw [← mul_sum, (mem_piAntidiag.mp hγ).1]

private theorem coeff_mul_monomial_one {σ R : Type*} [Fintype σ] [CommSemiring R]
    (p : MvPolynomial σ R) (u d : σ →₀ ℕ) :
    (p * monomial u (1 : R)).coeff d = if ∀ i, u i ≤ d i then p.coeff (d - u) else 0 := by
  classical
  split_ifs with hle
  · have := coeff_mul_monomial (d - u) u (1 : R) p
    rwa [show (d - u) + u = d from Finsupp.ext fun i ↦ Nat.sub_add_cancel (hle i), mul_one] at this
  · rw [coeff_mul]; refine sum_eq_zero fun x hx ↦ ?_
    rw [coeff_monomial]; split_ifs with hxu
    · exfalso; apply hle; intro i
      have hadd := congrArg (fun f : σ →₀ ℕ ↦ f i) (Finset.mem_antidiagonal.mp hx)
      rw [Finsupp.add_apply, ← hxu] at hadd; omega
    · rw [mul_zero]

private theorem coeff_bind₁_X_pow_hsymm_fin_three {r : ℕ} (hr : 0 < r) (k : ℕ) (d : Fin 3 → ℕ) :
    (bind₁ (fun i ↦ X i ^ r) (hsymm (Fin 3) ℤ k)).coeff (emb3 d) =
      if (∀ i : Fin 3, r ∣ d i) ∧ d 0 + d 1 + d 2 = r * k then 1 else 0 := by
  classical
  rw [bind₁_X_pow_hsymm_eq_sum_monomial (r := r), coeff_sum]
  by_cases h : (∀ i : Fin 3, r ∣ d i) ∧ d 0 + d 1 + d 2 = r * k
  · obtain ⟨hdvd, hsum⟩ := h
    rw [ite_eq_left ⟨hdvd, hsum⟩]
    let γ₀ : Fin 3 → ℕ := fun i ↦ d i / r
    have hmul (i : Fin 3) : r * γ₀ i = d i := Nat.mul_div_cancel' (hdvd i)
    have hγ₀ : γ₀ ∈ piAntidiag (univ : Finset (Fin 3)) k :=
      mem_piAntidiag.mpr ⟨Nat.eq_of_mul_eq_mul_left hr <| by
        rw [mul_sum, Fin.sum_univ_three, hmul 0, hmul 1, hmul 2, hsum], fun _ _ ↦ mem_univ _⟩
    rw [sum_eq_single γ₀]
    · rw [coeff_monomial, ite_eq_left (congrArg emb3 (funext hmul))]
    · exact fun _ _ hne ↦ by
        rw [coeff_monomial, ite_eq_right fun heq ↦ hne <| funext fun i ↦
          Nat.eq_of_mul_eq_mul_left hr <|
            (congrFun (Finsupp.equivFunOnFinite.symm.injective heq) i).trans (hmul i).symm]
    · exact fun hnot ↦ absurd hγ₀ hnot
  · rw [ite_eq_right h]; exact sum_eq_zero fun γ hγ ↦ by
      rw [coeff_monomial, ite_eq_right fun heq ↦ h ?_]
      have hf := Finsupp.equivFunOnFinite.symm.injective heq
      have hs := (mem_piAntidiag.mp hγ).1; rw [Fin.sum_univ_three] at hs
      refine ⟨fun i ↦ ⟨γ i, (congrFun hf i).symm⟩, ?_⟩
      rw [← congrFun hf 0, ← congrFun hf 1, ← congrFun hf 2, ← hs]; ring

private theorem coeff_mul_alternant_fin_three (p : MvPolynomial (Fin 3) ℤ) (v : Fin 3 → ℕ) :
    (p * alt3).coeff (emb3 v) = ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) *
      if ∀ i : Fin 3, 2 - (σ i : ℕ) ≤ v i then
        p.coeff (emb3 fun i ↦ v i - (2 - (σ i : ℕ)))
      else 0 := by
  have halt : alt3 = ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) •
      monomial (emb3 fun i : Fin 3 ↦ 2 - (σ i : ℕ)) (1 : ℤ) := by
    change alternant (Fin 3) ℤ (fun j : Fin 3 ↦ 3 - 1 - (j : ℕ)) = _
    rw [alternant_eq_sum, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin 3)))]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [Equiv.inv_apply, Units.smul_def, show (Equiv.Perm.sign σ⁻¹ : ℤ) = Equiv.Perm.sign σ by simp]
    congr 1; rw [monomial_eq, map_one, one_mul,
      Finsupp.prod_of_support_subset _ (subset_univ _) _ fun _ _ ↦ pow_zero _,
      ← Equiv.prod_comp σ fun j : Fin 3 ↦ (X (σ⁻¹ j) : MvPolynomial (Fin 3) ℤ) ^ (3 - 1 - (j : ℕ))]
    exact prod_congr rfl fun i _ ↦ by
      change (X (σ⁻¹ (σ i)) : MvPolynomial (Fin 3) ℤ) ^ (2 - (σ i : ℕ)) = X i ^ (2 - (σ i : ℕ))
      simp
  rw [halt, mul_sum, coeff_sum]; refine sum_congr rfl fun σ _ ↦ ?_
  rw [mul_smul_comm, coeff_smul, smul_eq_mul, coeff_mul_monomial_one]; congr 1
  split_ifs with h1 h2 h3
  · congr 1; ext i; rfl
  · exact absurd h1 h2
  · exact absurd h3 h1
  · rfl

private theorem coeff_alternant_betaNumber_fin_three {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ 3) (hν : ν.colLen 0 ≤ 3) :
    (alternant (Fin 3) ℤ (fun j : Fin 3 ↦ ν.betaNumber 3 j)).coeff
        (emb3 fun j : Fin 3 ↦ μ.betaNumber 3 j) = if ν = μ then 1 else 0 := by
  classical
  have honly (τ : Equiv.Perm (Fin 3))
      (hτ : ⇑(emb3 fun j : Fin 3 ↦ μ.betaNumber 3 j) ∘ ⇑τ = fun j : Fin 3 ↦ ν.betaNumber 3 j) :
      τ = 1 ∧ ν = μ := by
    have hτ' : (fun j : Fin 3 ↦ μ.betaNumber 3 j) ∘ ⇑τ = fun j : Fin 3 ↦ ν.betaNumber 3 j := hτ
    have h1 : τ = 1 := (by rw [hτ']; exact ν.strictAnti_betaNumber 3 :
      StrictAnti ((fun j : Fin 3 ↦ μ.betaNumber 3 j) ∘ ⇑τ)).perm_eq (μ.strictAnti_betaNumber 3)
    subst h1; exact ⟨rfl, eq_of_betaNumber_eq hν hμ fun i hi ↦ (congrFun hτ' ⟨i, hi⟩).symm⟩
  rw [coeff_alternant]
  by_cases heq : ν = μ
  · rw [ite_eq_left heq, sum_eq_single 1]
    · simp
    · exact fun τ hτ hne ↦ absurd (honly τ (mem_filter.mp hτ).2).1 hne
    · exact fun h ↦ absurd (mem_filter.mpr ⟨mem_univ _, by funext j; simp [heq]⟩) h
  · rw [ite_eq_right heq]
    exact sum_eq_zero fun τ hτ ↦ absurd (honly τ (mem_filter.mp hτ).2).2 heq

private theorem sum_sign_perm_eq_zero_of_swap_inv {j l : Fin 3} (hjl : j ≠ l)
    (f : Equiv.Perm (Fin 3) → ℤ) (hf : ∀ σ, f (σ * Equiv.swap j l) = f σ) :
    ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) * f σ = 0 := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap j l
  have hsign : (Equiv.Perm.sign τ : ℤ) = -1 := by simp [τ, Equiv.Perm.sign_swap hjl]
  have hS : ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) * f σ =
      -(∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) * f σ) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight τ)]
    rw [← sum_neg_distrib]; refine sum_congr rfl fun σ _ ↦ ?_
    change (Equiv.Perm.sign (σ * τ) : ℤ) * f (σ * τ) = _
    rw [map_mul, Units.val_mul, hsign, mul_neg_one, hf σ, neg_mul]
  omega

private theorem sum_sign_perm_apply (i : Fin 3) (g : Fin 3 → ℤ) :
    ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) * g (σ i) = 0 := by
  fin_cases i
  · exact sum_sign_perm_eq_zero_of_swap_inv (by decide : (1 : Fin 3) ≠ 2) _ fun σ ↦ by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  · exact sum_sign_perm_eq_zero_of_swap_inv (by decide : (0 : Fin 3) ≠ 2) _ fun σ ↦ by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  · exact sum_sign_perm_eq_zero_of_swap_inv (by decide : (0 : Fin 3) ≠ 1) _ fun σ ↦ by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]

private theorem coeff_mul_alternant_eq_zero_of_ne {m : ℕ} {P : MvPolynomial (Fin 3) ℤ}
    (hP : P.IsHomogeneous m) {v : Fin 3 → ℕ} (hne : v 0 + v 1 + v 2 ≠ m + 3) :
    (P * alt3).coeff (emb3 v) = 0 := by
  have ha : alt3.IsHomogeneous 3 := by
    simpa [Fin.sum_univ_three] using
      isHomogeneous_alternant (σ := Fin 3) (R := ℤ) (fun j : Fin 3 ↦ 3 - 1 - (j : ℕ))
  refine (hP.mul ha).coeff_eq_zero ?_
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]; exact hne

private theorem sum_staircase3_perm (σ : Equiv.Perm (Fin 3)) :
    (2 - (σ 0 : ℕ)) + (2 - (σ 1 : ℕ)) + (2 - (σ 2 : ℕ)) = 3 := by
  have h := Equiv.sum_comp σ (fun j : Fin 3 ↦ 2 - (j : ℕ))
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h; simpa [add_assoc] using h

end ShiftHelpers

/-! #### Piece 1: The Cubic Term $h_k^3 \cdot a_\delta$ (Pieri Rule, Shift by 1) -/

section PieceOne

private theorem hsymm_mul_alternant_betaNumber_congr {ν : YoungDiagram} (hν : ν.colLen 0 ≤ 3)
    (k : ℕ) :
    hsymm (Fin 3) ℤ k * alternant (Fin 3) ℤ (fun j ↦ ν.betaNumber 3 j) =
      ∑ μ : (ν.card + k).Partition with
          (ofPartition μ).InterlacedBy ν ∧ (ofPartition μ).colLen 0 ≤ 3,
        alternant (Fin 3) ℤ (fun j ↦ (ofPartition μ).betaNumber 3 j) := by
  rw [hsymm_mul_alternant_betaNumber ν hν k]
  exact sum_congr (filter_congr_decidable _ _ _) fun _ _ ↦ rfl

private theorem hsymm_sq_mul_alternant_staircase3 (k : ℕ) :
    (hsymm (Fin 3) ℤ k) ^ 2 * alt3 = ∑ j ∈ range (k + 1),
      alternant (Fin 3) ℤ (fun i : Fin 3 ↦ (threeRowDiagram (2 * k - j) j 0).betaNumber 3 i) := by
  have h1 : hsymm (Fin 3) ℤ k * alt3 =
      alternant (Fin 3) ℤ (fun j : Fin 3 ↦ (threeRowDiagram k 0 0).betaNumber 3 j) := by
    have hs : diagramSchurPoly 3 ℤ (threeRowDiagram k 0 0) = hsymm (Fin 3) ℤ k := by
      rw [threeRowDiagram_zero_zero,
        ← rename_diagramSchurPoly (e := (Fintype.equivFin (Fin 3)).symm),
        ← schurPoly_eq_rename, schurPoly_indiscrete]
    rw [← hs, diagramSchurPoly_mul_alternant 3 _ (colLen_zero_threeRowDiagram_le k 0 0)]
  rw [pow_two, mul_assoc, h1,
    hsymm_mul_alternant_betaNumber_congr (colLen_zero_threeRowDiagram_le k 0 0) k]
  have hcardj (j : ℕ) (hj : j ∈ range (k + 1)) :
      (threeRowDiagram (2 * k - j) j 0).card = (threeRowDiagram k 0 0).card + k := by
    have := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [card_threeRowDiagram (by omega) (Nat.zero_le j),
      card_threeRowDiagram (Nat.zero_le k) (le_refl 0)]; omega
  refine (sum_bij (fun j hj ↦ (threeRowDiagram (2 * k - j) j 0).toPartition (hcardj j hj))
    ?_ ?_ ?_ ?_).symm
  · intro j hj; have := Nat.lt_succ_iff.mp (mem_range.mp hj)
    refine mem_filter.mpr ⟨mem_univ _, ?_,
      by rw [ofPartition_toPartition]; exact colLen_zero_threeRowDiagram_le _ _ _⟩
    rw [ofPartition_toPartition, interlacedBy_iff]; intro i
    have hmj : min (2 * k - j) j = j := min_eq_right (by omega)
    match i with | 0 => simp [hmj]; omega | 1 => simp [hmj] | _ + 2 => simp
  · intro j₁ hj₁ j₂ hj₂ heq
    have := Nat.lt_succ_iff.mp (mem_range.mp hj₁); have := Nat.lt_succ_iff.mp (mem_range.mp hj₂)
    have hrow := congrArg (fun p ↦ (ofPartition p).rowLen 1) heq
    rw [ofPartition_toPartition, ofPartition_toPartition] at hrow
    simpa [min_eq_right (by omega : j₁ ≤ 2 * k - j₁),
      min_eq_right (by omega : j₂ ≤ 2 * k - j₂)] using hrow
  · intro μ hμ; obtain ⟨-, hint, hcol⟩ := mem_filter.mp hμ
    have hi0 := (interlacedBy_iff.mp hint) 0; have hi1 := (interlacedBy_iff.mp hint) 1
    simp only [rowLen_threeRowDiagram, ite_true, one_ne_zero, ite_false, Nat.min_zero] at hi0 hi1
    have h2 : (ofPartition μ).rowLen 2 = 0 := Nat.eq_zero_of_le_zero hi1.1
    have hsum := card_eq_sum_range_rowLen (ofPartition μ) hcol
    have hkcard : (threeRowDiagram k 0 0).card = k := by
      rw [card_threeRowDiagram (Nat.zero_le k) (le_refl 0)]; omega
    rw [card_ofPartition, sum_range_succ, sum_range_succ, sum_range_one, h2] at hsum
    have hrow0 : (ofPartition μ).rowLen 0 = 2 * k - (ofPartition μ).rowLen 1 := by omega
    refine ⟨(ofPartition μ).rowLen 1, mem_range.mpr (by omega), ofPartition_injective ?_⟩
    rw [ofPartition_toPartition]; conv_rhs => rw [← threeRowDiagram_self hcol, h2, hrow0]
  · intro _ _; exact congrArg (alternant (Fin 3) ℤ) (funext fun _ ↦ by rw [ofPartition_toPartition])

/-- **Exact Pieri count for the cubic term $h_k^3 a_\delta$**: for `c ≤ b ≤ a` with
`a + b + c = 3 * k`, the coefficient of $x^{\beta(a, b, c)}$ in $h_k^3 a_\delta$ equals the
number of $j \in \{0, \dots, k\}$ such that $(2k - j, j, 0)$ interlaces $(a, b, c)$. -/
theorem coeff_hsymm_pow_three_mul_alternant_eq_card {k a b c : ℕ}
    (hb : b ≤ a) (hc : c ≤ b) (hsum : a + b + c = 3 * k) :
    ((hsymm (Fin 3) ℤ k) ^ 3 * alternant (Fin 3) ℤ (fun j : Fin 3 ↦ 3 - 1 - (j : ℕ))).coeff
        (Finsupp.equivFunOnFinite.symm
          fun j : Fin 3 ↦ (threeRowDiagram a b c).betaNumber 3 j) =
      (#{j ∈ range (k + 1) | c ≤ j ∧ j ≤ b ∧ b + j ≤ 2 * k ∧ 2 * k ≤ a + j} : ℤ) := by
  set μ := threeRowDiagram a b c; have hcolμ : μ.colLen 0 ≤ 3 := colLen_zero_threeRowDiagram_le ..
  have hpow : (hsymm (Fin 3) ℤ k) ^ 3 * alt3 = ∑ j ∈ range (k + 1), hsymm (Fin 3) ℤ k *
      alternant (Fin 3) ℤ (fun i : Fin 3 ↦ (threeRowDiagram (2 * k - j) j 0).betaNumber 3 i) := by
    rw [show (hsymm (Fin 3) ℤ k) ^ 3 = hsymm (Fin 3) ℤ k * (hsymm (Fin 3) ℤ k) ^ 2 by ring,
      mul_assoc, hsymm_sq_mul_alternant_staircase3, mul_sum]
  change ((hsymm (Fin 3) ℤ k) ^ 3 * alt3).coeff (emb3 fun j : Fin 3 ↦ μ.betaNumber 3 j) = _
  rw [hpow, coeff_sum]
  have hterm (j : ℕ) (hj : j ∈ range (k + 1)) :
      (hsymm (Fin 3) ℤ k * alternant (Fin 3) ℤ
          (fun i : Fin 3 ↦ (threeRowDiagram (2 * k - j) j 0).betaNumber 3 i)).coeff
          (emb3 fun i : Fin 3 ↦ μ.betaNumber 3 i) =
        if c ≤ j ∧ j ≤ b ∧ b + j ≤ 2 * k ∧ 2 * k ≤ a + j then (1 : ℤ) else 0 := by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    set ν := threeRowDiagram (2 * k - j) j 0
    have hcardμ : μ.card = ν.card + k := by
      rw [card_threeRowDiagram hb hc, card_threeRowDiagram (by omega) (Nat.zero_le j)]; omega
    let pμ : (ν.card + k).Partition := μ.toPartition hcardμ
    have hpμ : ofPartition pμ = μ := ofPartition_toPartition hcardμ
    rw [hsymm_mul_alternant_betaNumber_congr (colLen_zero_threeRowDiagram_le _ _ _) k, coeff_sum]
    have hmb : min a b = b := min_eq_right hb; have hmc : min b c = c := min_eq_right hc
    have hmj : min (2 * k - j) j = j := min_eq_right (by omega)
    have hinter : μ.InterlacedBy ν ↔ c ≤ j ∧ j ≤ b ∧ b + j ≤ 2 * k ∧ 2 * k ≤ a + j := by
      rw [interlacedBy_iff]; refine ⟨fun h ↦ ?_, fun ⟨_h1, _h2, _h3, _h4⟩ i ↦ ?_⟩
      · have h0 := h 0; have h1 := h 1; simp [μ, ν, hmb, hmc, hmj] at h0 h1; omega
      · match i with
        | 0 => simp [μ, ν, hmb]; omega
        | 1 => simp [μ, ν, hmb, hmc, hmj]; omega
        | 2 => simp [μ, ν, hmb, hmc]
        | _ + 3 => simp [μ, ν]
    rw [sum_congr rfl fun p hp ↦ coeff_alternant_betaNumber_fin_three hcolμ (mem_filter.mp hp).2.2]
    by_cases hcond : μ.InterlacedBy ν
    · rw [ite_eq_left (hinter.mp hcond), sum_eq_single pμ]
      · simp [hpμ]
      · exact fun _ _ hpne ↦ ite_eq_right fun heq ↦
          hpne (ofPartition_injective (heq.trans hpμ.symm))
      · exact fun hnot ↦ absurd
          (mem_filter.mpr ⟨mem_univ _, hpμ.symm ▸ hcond, hpμ.symm ▸ hcolμ⟩) hnot
    · rw [ite_eq_right (mt hinter.mpr hcond)]
      exact sum_eq_zero fun p hp ↦ ite_eq_right fun heq ↦ by
        rw [← heq] at hcond; exact hcond (mem_filter.mp hp).2.1
  rw [sum_congr rfl hterm, sum_boole]

/-- **Shift-by-1 invariance for the cubic term $h_k^3 a_\delta$**: for all `c ≤ b ≤ a` and `k`,
shifting `(a, b, c, k)` by `(1, 1, 1, 1)` preserves the $\beta(a, b, c)$-coefficient of
$h_k^3 a_\delta$. -/
theorem coeff_hsymm_pow_three_mul_alternant_shift_one {k a b c : ℕ}
    (hb : b ≤ a) (hc : c ≤ b) :
    ((hsymm (Fin 3) ℤ (k + 1)) ^ 3 * alternant (Fin 3) ℤ (fun j : Fin 3 ↦ 3 - 1 - (j : ℕ))).coeff
        (Finsupp.equivFunOnFinite.symm
          fun j : Fin 3 ↦ (threeRowDiagram (a + 1) (b + 1) (c + 1)).betaNumber 3 j) =
      ((hsymm (Fin 3) ℤ k) ^ 3 * alternant (Fin 3) ℤ (fun j : Fin 3 ↦ 3 - 1 - (j : ℕ))).coeff
        (Finsupp.equivFunOnFinite.symm
          fun j : Fin 3 ↦ (threeRowDiagram a b c).betaNumber 3 j) := by
  by_cases hsum : a + b + c = 3 * k
  · rw [coeff_hsymm_pow_three_mul_alternant_eq_card (Nat.add_le_add_right hb 1)
        (Nat.add_le_add_right hc 1) (by omega),
      coeff_hsymm_pow_three_mul_alternant_eq_card hb hc hsum]
    congr 1; refine (Finset.card_bij (fun j _ ↦ j + 1) ?_ ?_ ?_).symm
    · intro j hj; simp only [mem_filter, mem_range] at hj ⊢; omega
    · intro _ _ _ _ h; omega
    · intro j' hj'; simp only [mem_filter, mem_range] at hj'
      exact ⟨j' - 1, by simp only [mem_filter, mem_range]; omega, by omega⟩
  · have hdeg (m x y z : ℕ) (hy : y ≤ x) (hz : z ≤ y) (hne : x + y + z ≠ 3 * m) :
        ((hsymm (Fin 3) ℤ m) ^ 3 * alt3).coeff
          (emb3 fun j : Fin 3 ↦ (threeRowDiagram x y z).betaNumber 3 j) = 0 :=
      coeff_mul_alternant_eq_zero_of_ne
        (by simpa [mul_comm] using (isHomogeneous_hsymm (σ := Fin 3) (R := ℤ) m).pow 3) <| by
        have hβ := betaNumber_threeRowDiagram hy hz
        have h0 := congrFun hβ 0; have h1 := congrFun hβ 1; have h2 := congrFun hβ 2
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2; omega
    rw [hdeg (k + 1) (a + 1) (b + 1) (c + 1) (by omega) (by omega) (by omega),
      hdeg k a b c hb hc hsum]

/-- **Shift-by-2 invariance for the cubic term $h_k^3 a_\delta$**. -/
theorem coeff_hsymm_pow_three_mul_alternant_shift_two {k a b c : ℕ}
    (hb : b ≤ a) (hc : c ≤ b) :
    ((hsymm (Fin 3) ℤ (k + 2)) ^ 3 * alternant (Fin 3) ℤ (fun j : Fin 3 ↦ 3 - 1 - (j : ℕ))).coeff
        (Finsupp.equivFunOnFinite.symm
          fun j : Fin 3 ↦ (threeRowDiagram (a + 2) (b + 2) (c + 2)).betaNumber 3 j) =
      ((hsymm (Fin 3) ℤ k) ^ 3 * alternant (Fin 3) ℤ (fun j : Fin 3 ↦ 3 - 1 - (j : ℕ))).coeff
        (Finsupp.equivFunOnFinite.symm
          fun j : Fin 3 ↦ (threeRowDiagram a b c).betaNumber 3 j) :=
  (coeff_hsymm_pow_three_mul_alternant_shift_one (Nat.add_le_add_right hb 1)
    (Nat.add_le_add_right hc 1)).trans (coeff_hsymm_pow_three_mul_alternant_shift_one hb hc)

end PieceOne

/-! #### Piece 2: The Mixed Term $h_k h_k^{(2)} \cdot a_\delta$ (Inclusion-Exclusion, Shift by 2) -/

section PieceTwo

private def triInt (n : ℤ) : ℤ := if 0 ≤ n then (n + 1) * (n + 2) / 2 else 0

private def ieExpr (a b c k : ℤ) : ℤ :=
  triInt k - triInt (k - a - 1) - triInt (k - b - 1) - triInt (k - c - 1) +
    triInt (k - a - b - 2) + triInt (k - a - c - 2) + triInt (k - b - c - 2) -
    triInt (k - a - b - c - 3)

private def halfShift (v : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) : ℤ :=
  ((v i : ℤ) - (2 - (σ i : ℕ))) / 2

private theorem ieExpr_eq_zero_of_neg_one {a b c k : ℤ} (h : a = -1 ∨ b = -1 ∨ c = -1) :
    ieExpr a b c k = 0 := by
  rcases h with rfl | rfl | rfl <;> (simp only [ieExpr]; rw [show k - -1 - 1 = k by ring])
  · rw [show k - -1 - b - 2 = k - b - 1 by ring, show k - -1 - c - 2 = k - c - 1 by ring,
      show k - -1 - b - c - 3 = k - b - c - 2 by ring]; ring
  · rw [show k - a - -1 - 2 = k - a - 1 by ring, show k - -1 - c - 2 = k - c - 1 by ring,
      show k - a - -1 - c - 3 = k - a - c - 2 by ring]; ring
  · rw [show k - a - -1 - 2 = k - a - 1 by ring, show k - b - -1 - 2 = k - b - 1 by ring,
      show k - a - b - -1 - 3 = k - a - b - 2 by ring]; ring

private theorem card_filter_piAntidiag_fin_three_ge (k : ℕ) (b : Fin 3 → ℕ) :
    (#{γ ∈ piAntidiag (univ : Finset (Fin 3)) k | ∀ i, b i ≤ γ i} : ℤ) =
      triInt ((k : ℤ) - b 0 - b 1 - b 2) := by
  by_cases hle : b 0 + b 1 + b 2 ≤ k
  · have hbij : #{γ ∈ piAntidiag (univ : Finset (Fin 3)) k | ∀ i, b i ≤ γ i} =
        (piAntidiag (univ : Finset (Fin 3)) (k - (b 0 + b 1 + b 2))).card := by
      refine Finset.card_bij (fun γ _ i ↦ γ i - b i) ?_ ?_ ?_
      · intro γ hγ; obtain ⟨hm, hb⟩ := mem_filter.mp hγ; have hs := (mem_piAntidiag.mp hm).1
        rw [Fin.sum_univ_three] at hs; have := hb 0; have := hb 1; have := hb 2
        exact mem_piAntidiag.mpr ⟨by rw [Fin.sum_univ_three]; omega, fun _ _ ↦ mem_univ _⟩
      · intro γ₁ h₁ γ₂ h₂ heq; funext i
        have := (mem_filter.mp h₁).2 i; have := (mem_filter.mp h₂).2 i; have := congrFun heq i
        omega
      · intro δ hδ; have hs := (mem_piAntidiag.mp hδ).1; rw [Fin.sum_univ_three] at hs
        exact ⟨fun i ↦ δ i + b i, mem_filter.mpr ⟨mem_piAntidiag.mpr
          ⟨by rw [Fin.sum_univ_three]; omega, fun _ _ ↦ mem_univ _⟩, fun _ ↦ Nat.le_add_left _ _⟩,
          funext fun _ ↦ Nat.add_sub_cancel _ _⟩
    have hcard (m : ℕ) : (piAntidiag (univ : Finset (Fin 3)) m).card = (m + 1) * (m + 2) / 2 := by
      rw [← Finset.map_sym_eq_piAntidiag, card_map, sym_univ, card_univ,
        Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq,
        show 3 + m - 1 = m + 2 by omega, Nat.choose_symm_add (a := m) (b := 2),
        Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega, mul_comm]
    rw [hbij, hcard, triInt, ite_eq_left (by omega)]
    set m : ℕ := k - (b 0 + b 1 + b 2); rw [show (k : ℤ) - b 0 - b 1 - b 2 = (m : ℤ) by omega]
    exact_mod_cast (rfl : ((m + 1) * (m + 2) / 2 : ℕ) = (m + 1) * (m + 2) / 2)
  · have hempty : {γ ∈ piAntidiag (univ : Finset (Fin 3)) k | ∀ i, b i ≤ γ i} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun γ hγ ↦ by
        obtain ⟨hm, hb⟩ := mem_filter.mp hγ; have hs := (mem_piAntidiag.mp hm).1
        rw [Fin.sum_univ_three] at hs; have := hb 0; have := hb 1; have := hb 2; omega
    rw [hempty, card_empty, Nat.cast_zero, triInt, ite_eq_right (by omega)]

/-- **Inclusion-exclusion for bounded weak $3$-compositions**: the number of exponent vectors
$\gamma : \mathrm{Fin}\, 3 \to \mathbb{N}$ summing to $k$ with $\gamma_0 \le a$, $\gamma_1 \le b$,
and $\gamma_2 \le c$ equals the $8$-term alternating sum of triangular numbers
$T(n) = \mathbf{1}_{n \ge 0}\,(n + 1)(n + 2) / 2$. -/
theorem card_filter_piAntidiag_fin_three_le (k a b c : ℕ) :
    (#{γ ∈ piAntidiag (univ : Finset (Fin 3)) k | γ 0 ≤ a ∧ γ 1 ≤ b ∧ γ 2 ≤ c} : ℤ) =
      let T : ℤ → ℤ := fun n ↦ if 0 ≤ n then (n + 1) * (n + 2) / 2 else 0
      T k - T (k - a - 1) - T (k - b - 1) - T (k - c - 1) +
        T (k - a - b - 2) + T (k - a - c - 2) + T (k - b - c - 2) -
        T (k - a - b - c - 3) := by
  classical
  change _ = ieExpr a b c k; set S := piAntidiag (univ : Finset (Fin 3)) k
  let χ (u v w : ℕ) (γ : Fin 3 → ℕ) : ℤ := if u ≤ γ 0 ∧ v ≤ γ 1 ∧ w ≤ γ 2 then 1 else 0
  have hind (γ : Fin 3 → ℕ) : (if γ 0 ≤ a ∧ γ 1 ≤ b ∧ γ 2 ≤ c then (1 : ℤ) else 0) =
      χ 0 0 0 γ - χ (a + 1) 0 0 γ - χ 0 (b + 1) 0 γ - χ 0 0 (c + 1) γ +
        χ (a + 1) (b + 1) 0 γ + χ (a + 1) 0 (c + 1) γ + χ 0 (b + 1) (c + 1) γ -
        χ (a + 1) (b + 1) (c + 1) γ := by
    by_cases h0 : γ 0 ≤ a <;> by_cases h1 : γ 1 ≤ b <;> by_cases h2 : γ 2 ≤ c <;>
      simp [χ, Nat.not_le.symm, h0, h1, h2]
  have hsum (u v w : ℕ) : ∑ γ ∈ S, χ u v w γ = triInt ((k : ℤ) - u - v - w) := by
    have hiff (γ : Fin 3 → ℕ) : (u ≤ γ 0 ∧ v ≤ γ 1 ∧ w ≤ γ 2) ↔ ∀ i : Fin 3, ![u, v, w] i ≤ γ i :=
      ⟨fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> simpa, fun h ↦ ⟨h 0, h 1, h 2⟩⟩
    have := card_filter_piAntidiag_fin_three_ge k ![u, v, w]; rw [← sum_boole] at this
    simpa only [χ, hiff, S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using this
  rw [← sum_boole (p := fun γ : Fin 3 → ℕ ↦ γ 0 ≤ a ∧ γ 1 ≤ b ∧ γ 2 ≤ c),
    sum_congr rfl fun γ _ ↦ hind γ]
  simp only [sum_sub_distrib, sum_add_distrib, hsum, ieExpr, Nat.cast_zero, Nat.cast_add,
    Nat.cast_one, sub_zero]
  rw [show (k : ℤ) - (a + 1) - (b + 1) - (c + 1) = k - a - b - c - 3 by ring,
    show (k : ℤ) - (a + 1) - (b + 1) = k - a - b - 2 by ring,
    show (k : ℤ) - (a + 1) - (c + 1) = k - a - c - 2 by ring,
    show (k : ℤ) - (b + 1) - (c + 1) = k - b - c - 2 by ring,
    show (k : ℤ) - (a + 1) = k - a - 1 by ring, show (k : ℤ) - (b + 1) = k - b - 1 by ring,
    show (k : ℤ) - (c + 1) = k - c - 1 by ring]

private theorem coeff_hsymm_mul_bind₁_sq (k : ℕ) (d : Fin 3 → ℕ) (hd : d 0 + d 1 + d 2 = 3 * k) :
    (hsymm (Fin 3) ℤ k * bind₁ (fun i ↦ X i ^ 2) (hsymm (Fin 3) ℤ k)).coeff (emb3 d) =
      (#{γ ∈ piAntidiag (univ : Finset (Fin 3)) k |
        γ 0 ≤ d 0 / 2 ∧ γ 1 ≤ d 1 / 2 ∧ γ 2 ≤ d 2 / 2} : ℤ) := by
  classical
  rw [bind₁_X_pow_hsymm_eq_sum_monomial (r := 2), mul_sum, coeff_sum]
  refine (sum_congr rfl fun γ hγ ↦ ?_).trans (sum_boole ..)
  rw [coeff_mul_monomial_one]
  have hγs := (mem_piAntidiag.mp hγ).1; rw [Fin.sum_univ_three] at hγs
  have hiff : (∀ i : Fin 3, (emb3 fun i ↦ 2 * γ i) i ≤ (emb3 d) i) ↔
      γ 0 ≤ d 0 / 2 ∧ γ 1 ≤ d 1 / 2 ∧ γ 2 ≤ d 2 / 2 :=
    ⟨fun h ↦ ⟨by have := h 0; dsimp at this; omega, by have := h 1; dsimp at this; omega,
        by have := h 2; dsimp at this; omega⟩,
     fun ⟨_h0, _h1, _h2⟩ i ↦ by match i with | 0 | 1 | 2 => dsimp; omega⟩
  by_cases hle : ∀ i : Fin 3, (emb3 fun i ↦ 2 * γ i) i ≤ (emb3 d) i
  · have h1 := coeff_bind₁_X_pow_hsymm_fin_three (by decide : 0 < 1) k (fun i ↦ d i - 2 * γ i)
    simp only [pow_one, bind₁_X_left, AlgHom.id_apply, one_dvd, implies_true, true_and,
      one_mul] at h1
    rw [ite_eq_left hle, ite_eq_left (hiff.mp hle),
      show emb3 d - emb3 (fun i ↦ 2 * γ i) = emb3 (fun i ↦ d i - 2 * γ i) from
        Finsupp.ext fun _ ↦ rfl, h1, ite_eq_left]
    have := hle 0; have := hle 1; have := hle 2; dsimp at *; omega
  · rw [ite_eq_right hle, ite_eq_right (mt hiff.mpr hle)]

private theorem coeff_hsymm_mul_bind₁_sq_mul_alternant_eq_three_terms (k : ℕ) (v : Fin 3 → ℕ)
    (hv : v 0 + v 1 + v 2 = 3 * k + 3) :
    (hsymm (Fin 3) ℤ k * bind₁ (fun i ↦ X i ^ 2) (hsymm (Fin 3) ℤ k) * alt3).coeff (emb3 v) =
      ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) *
        (triInt (k - halfShift v σ 0 - halfShift v σ 1 - 2) +
          triInt (k - halfShift v σ 0 - halfShift v σ 2 - 2) +
          triInt (k - halfShift v σ 1 - halfShift v σ 2 - 2)) := by
  rw [coeff_mul_alternant_fin_three]
  have hstep (σ : Equiv.Perm (Fin 3)) :
      (if ∀ i : Fin 3, 2 - (σ i : ℕ) ≤ v i then
          (hsymm (Fin 3) ℤ k * bind₁ (fun i ↦ X i ^ 2) (hsymm (Fin 3) ℤ k)).coeff
            (emb3 fun i : Fin 3 ↦ v i - (2 - (σ i : ℕ)))
        else 0) = ieExpr (halfShift v σ 0) (halfShift v σ 1) (halfShift v σ 2) k := by
    have := (σ 0).isLt; have := (σ 1).isLt; have := (σ 2).isLt
    split_ifs with hle
    · have := hle 0; have := hle 1; have := hle 2; have := sum_staircase3_perm σ
      rw [coeff_hsymm_mul_bind₁_sq k _ (by omega), card_filter_piAntidiag_fin_three_le]
      have hc (i : Fin 3) (hi : 2 - (σ i : ℕ) ≤ v i) :
          (((v i - (2 - (σ i : ℕ))) / 2 : ℕ) : ℤ) = halfShift v σ i := by
        have := (σ i).isLt; simp only [halfShift]; omega
      change ieExpr (((v 0 - (2 - (σ 0 : ℕ))) / 2 : ℕ) : ℤ)
        (((v 1 - (2 - (σ 1 : ℕ))) / 2 : ℕ) : ℤ) (((v 2 - (2 - (σ 2 : ℕ))) / 2 : ℕ) : ℤ) k = _
      rw [hc 0 (hle 0), hc 1 (hle 1), hc 2 (hle 2)]
    · push Not at hle; obtain ⟨i, hi⟩ := hle; symm; refine ieExpr_eq_zero_of_neg_one ?_
      match i with
      | 0 => exact Or.inl (by simp only [halfShift]; omega)
      | 1 => exact Or.inr (Or.inl (by simp only [halfShift]; omega))
      | 2 => exact Or.inr (Or.inr (by simp only [halfShift]; omega))
  have htail (σ : Equiv.Perm (Fin 3)) :
      triInt ((k : ℤ) - halfShift v σ 0 - halfShift v σ 1 - halfShift v σ 2 - 3) = 0 := by
    have := (σ 0).isLt; have := (σ 1).isLt; have := (σ 2).isLt
    have := sum_staircase3_perm σ; rw [triInt, ite_eq_right]; simp only [halfShift]; omega
  rw [sum_congr rfl fun σ _ ↦ congrArg ((Equiv.Perm.sign σ : ℤ) * ·) (hstep σ)]
  have hsplit (σ : Equiv.Perm (Fin 3)) :
      (Equiv.Perm.sign σ : ℤ) * ieExpr (halfShift v σ 0) (halfShift v σ 1) (halfShift v σ 2) k =
        (Equiv.Perm.sign σ : ℤ) * triInt k -
          (Equiv.Perm.sign σ : ℤ) * triInt (k - halfShift v σ 0 - 1) -
          (Equiv.Perm.sign σ : ℤ) * triInt (k - halfShift v σ 1 - 1) -
          (Equiv.Perm.sign σ : ℤ) * triInt (k - halfShift v σ 2 - 1) +
          (Equiv.Perm.sign σ : ℤ) * (triInt (k - halfShift v σ 0 - halfShift v σ 1 - 2) +
            triInt (k - halfShift v σ 0 - halfShift v σ 2 - 2) +
            triInt (k - halfShift v σ 1 - halfShift v σ 2 - 2)) := by
    rw [ieExpr, htail σ]; ring
  rw [sum_congr rfl fun σ _ ↦ hsplit σ]; simp only [sum_add_distrib, sum_sub_distrib]
  have hz (i : Fin 3) : ∑ σ : Equiv.Perm (Fin 3),
      (Equiv.Perm.sign σ : ℤ) * triInt (k - halfShift v σ i - 1) = 0 :=
    sum_sign_perm_apply i fun j ↦ triInt (k - ((v i : ℤ) - (2 - (j : ℕ))) / 2 - 1)
  rw [sum_sign_perm_eq_zero_of_swap_inv (by decide : (0 : Fin 3) ≠ 1)
    (fun _ ↦ triInt k) (fun _ ↦ rfl), hz 0, hz 1, hz 2]; ring

/-- **Shift-by-2 invariance for the mixed term $h_k h_k^{(2)} a_\delta$**: for all `k : ℕ` and
`v : Fin 3 → ℕ`, shifting `(v, k)` by `2` preserves the coefficient of $x^v$ in
$h_k h_k^{(2)} a_\delta$. -/
theorem coeff_hsymm_mul_bind₁_sq_mul_alternant_shift_two (k : ℕ) (v : Fin 3 → ℕ) :
    (hsymm (Fin 3) ℤ (k + 2) * bind₁ (fun i ↦ X i ^ 2) (hsymm (Fin 3) ℤ (k + 2)) *
        alternant (Fin 3) ℤ (fun j : Fin 3 ↦ 3 - 1 - (j : ℕ))).coeff
        (Finsupp.equivFunOnFinite.symm fun j : Fin 3 ↦ v j + 2) =
      (hsymm (Fin 3) ℤ k * bind₁ (fun i ↦ X i ^ 2) (hsymm (Fin 3) ℤ k) *
        alternant (Fin 3) ℤ (fun j : Fin 3 ↦ 3 - 1 - (j : ℕ))).coeff
        (Finsupp.equivFunOnFinite.symm v) := by
  by_cases hv : v 0 + v 1 + v 2 = 3 * k + 3
  · rw [coeff_hsymm_mul_bind₁_sq_mul_alternant_eq_three_terms (k + 2) (fun j ↦ v j + 2) (by omega),
      coeff_hsymm_mul_bind₁_sq_mul_alternant_eq_three_terms k v hv]
    refine sum_congr rfl fun σ _ ↦ congrArg ((Equiv.Perm.sign σ : ℤ) * ·) ?_
    have hd (i : Fin 3) : halfShift (fun j ↦ v j + 2) σ i = halfShift v σ i + 1 := by
      simp only [halfShift]; omega
    have e (i j : Fin 3) : ((k + 2 : ℕ) : ℤ) - halfShift (fun l ↦ v l + 2) σ i -
        halfShift (fun l ↦ v l + 2) σ j - 2 = k - halfShift v σ i - halfShift v σ j - 2 := by
      rw [hd i, hd j]; push_cast; ring
    rw [e 0 1, e 0 2, e 1 2]
  · have hhom (m : ℕ) : (hsymm (Fin 3) ℤ m * bind₁ (fun i ↦ X i ^ 2) (hsymm (Fin 3) ℤ m))
        |>.IsHomogeneous (3 * m) := by
      simpa [show m + 2 * m = 3 * m by omega] using
        (isHomogeneous_hsymm (σ := Fin 3) (R := ℤ) m).mul (isHomogeneous_bind₁_X_pow_hsymm 2 m)
    rw [coeff_mul_alternant_eq_zero_of_ne (hhom (k + 2)) (by omega),
      coeff_mul_alternant_eq_zero_of_ne (hhom k) hv]

end PieceTwo

/-! #### Piece 3: The Power Term $h_k^{(3)} \cdot a_\delta$ (Mod-3 Congruence, Shift by 2) -/

section PieceThree

private theorem coeff_bind₁_cube_mul_alternant_eq_sum_mod (k : ℕ) (v : Fin 3 → ℕ)
    (hv : v 0 + v 1 + v 2 = 3 * k + 3) :
    (bind₁ (fun i ↦ X i ^ 3) (hsymm (Fin 3) ℤ k) * alt3).coeff (emb3 v) =
      ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) *
        if ∀ i : Fin 3, v i % 3 = 2 - (σ i : ℕ) then (1 : ℤ) else 0 := by
  rw [coeff_mul_alternant_fin_three]
  refine sum_congr rfl fun σ _ ↦ congrArg ((Equiv.Perm.sign σ : ℤ) * ·) ?_
  have := sum_staircase3_perm σ; have hσlt (i : Fin 3) : 2 - (σ i : ℕ) < 3 := by omega
  by_cases hle : ∀ i : Fin 3, 2 - (σ i : ℕ) ≤ v i
  · rw [ite_eq_left hle, coeff_bind₁_X_pow_hsymm_fin_three (by decide : 0 < 3) k]
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
    have hsum : (v 0 - (2 - (σ 0 : ℕ))) + (v 1 - (2 - (σ 1 : ℕ))) +
        (v 2 - (2 - (σ 2 : ℕ))) = 3 * k := by omega
    have hiff : ((∀ i : Fin 3, 3 ∣ v i - (2 - (σ i : ℕ))) ∧
        (v 0 - (2 - (σ 0 : ℕ))) + (v 1 - (2 - (σ 1 : ℕ))) +
        (v 2 - (2 - (σ 2 : ℕ))) = 3 * k) ↔ ∀ i : Fin 3, v i % 3 = 2 - (σ i : ℕ) := by
      rw [and_iff_left hsum]
      exact forall_congr' fun i ↦ by have := hle i; have := hσlt i; omega
    simp [hiff]
  · rw [ite_eq_right hle, ite_eq_right]; intro hall; apply hle; intro i; have := hall i; omega

/-- **Shift-by-2 invariance for the power term $h_k^{(3)} a_\delta$**: for all `k : ℕ` and
`v : Fin 3 → ℕ`, shifting `(v, k)` by `2` preserves the coefficient of $x^v$ in
$h_k^{(3)} a_\delta$. -/
theorem coeff_bind₁_cube_mul_alternant_shift_two (k : ℕ) (v : Fin 3 → ℕ) :
    (bind₁ (fun i ↦ X i ^ 3) (hsymm (Fin 3) ℤ (k + 2)) *
        alternant (Fin 3) ℤ (fun j : Fin 3 ↦ 3 - 1 - (j : ℕ))).coeff
        (Finsupp.equivFunOnFinite.symm fun j : Fin 3 ↦ v j + 2) =
      (bind₁ (fun i ↦ X i ^ 3) (hsymm (Fin 3) ℤ k) *
        alternant (Fin 3) ℤ (fun j : Fin 3 ↦ 3 - 1 - (j : ℕ))).coeff
        (Finsupp.equivFunOnFinite.symm v) := by
  by_cases hv : v 0 + v 1 + v 2 = 3 * k + 3
  · rw [coeff_bind₁_cube_mul_alternant_eq_sum_mod (k + 2) (fun j ↦ v j + 2) (by omega),
      coeff_bind₁_cube_mul_alternant_eq_sum_mod k v hv]
    let cyc : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1
    have hsign : (Equiv.Perm.sign cyc : ℤ) = 1 := by
      simp [cyc, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    have hcyc (j : Fin 3) : 2 - ((cyc j : Fin 3) : ℕ) = (2 - (j : ℕ) + 2) % 3 := by
      fin_cases j <;> decide
    rw [← Equiv.sum_comp (Equiv.mulLeft cyc)]; refine sum_congr rfl fun σ _ ↦ ?_
    change (Equiv.Perm.sign (cyc * σ) : ℤ) * _ = _
    simp only [map_mul, Units.val_mul, hsign, one_mul]; congr 1
    have hiff : (∀ i : Fin 3, (v i + 2) % 3 = 2 - ((cyc (σ i) : Fin 3) : ℕ)) ↔
        (∀ i : Fin 3, v i % 3 = 2 - (σ i : ℕ)) :=
      forall_congr' fun i ↦ by rw [hcyc]; omega
    simp [hiff]
  · rw [coeff_mul_alternant_eq_zero_of_ne
        (isHomogeneous_bind₁_X_pow_hsymm (σ := Fin 3) (R := ℤ) 3 (k + 2)) (by omega),
      coeff_mul_alternant_eq_zero_of_ne
        (isHomogeneous_bind₁_X_pow_hsymm (σ := Fin 3) (R := ℤ) 3 k) hv]

end PieceThree

/-! ### Main Three-Row Cubic Plethysm Shift Theorems and Sharp Witnesses -/

section MainTheorems

private theorem six_mul_plethysmCoeff_three_eq (m a b c : ℕ) :
    let d := emb3 fun j : Fin 3 ↦ (threeRowDiagram a b c).betaNumber 3 j
    6 * (plethysmCoeff 3 m (threeRowDiagram a b c) : ℤ) =
      ((hsymm (Fin 3) ℤ m) ^ 3 * alt3).coeff d +
        3 * (hsymm (Fin 3) ℤ m * bind₁ (fun i ↦ X i ^ 2) (hsymm (Fin 3) ℤ m) * alt3).coeff d +
        2 * (bind₁ (fun i ↦ X i ^ 3) (hsymm (Fin 3) ℤ m) * alt3).coeff d := by
  intro d
  have hcoeff : (hsymmPlethysm (Fin 3) ℤ 3 m * alt3).coeff d = _ :=
    coeff_hsymmPlethysm_mul_alternant (R := ℤ) 3 3 m (colLen_zero_threeRowDiagram_le a b c)
  have hpoly : (6 : ℤ) • (hsymmPlethysm (Fin 3) ℤ 3 m * alt3) =
      (hsymm (Fin 3) ℤ m) ^ 3 * alt3 +
        (3 : ℤ) • (hsymm (Fin 3) ℤ m * bind₁ (fun i ↦ X i ^ 2) (hsymm (Fin 3) ℤ m) * alt3) +
        (2 : ℤ) • (bind₁ (fun i ↦ X i ^ 3) (hsymm (Fin 3) ℤ m) * alt3) := by
    have h := congrArg (· * alt3) (six_mul_hsymmPlethysm_three (Fin 3) ℤ m)
    simp only [zsmul_eq_mul, Int.cast_ofNat]; linear_combination h
  simpa only [map_add, map_smul, lcoeff_apply, smul_eq_mul, hcoeff] using
    congrArg (lcoeff ℤ d) hpoly

/-- **Three-row determinant shift invariance for cubic plethysm**: for every `k : ℕ` and
`c ≤ b ≤ a`, $p_{(a + 2, b + 2, c + 2)}^{3, k + 2} = p_{(a, b, c)}^{3, k}$. No size constraint
$a + b + c = 3k$ is required, as both sides vanish otherwise. -/
theorem plethysmCoeff_three_shift_two {k a b c : ℕ} (hb : b ≤ a) (hc : c ≤ b) :
    plethysmCoeff 3 (k + 2) (threeRowDiagram (a + 2) (b + 2) (c + 2)) =
      plethysmCoeff 3 k (threeRowDiagram a b c) := by
  have hβ : (fun j : Fin 3 ↦ (threeRowDiagram (a + 2) (b + 2) (c + 2)).betaNumber 3 j) =
      fun j : Fin 3 ↦ (threeRowDiagram a b c).betaNumber 3 j + 2 := by
    have h1 := betaNumber_threeRowDiagram (Nat.add_le_add_right hb 2) (Nat.add_le_add_right hc 2)
    have h2 := betaNumber_threeRowDiagram hb hc
    funext j; have e1 := congrFun h1 j; have e2 := congrFun h2 j
    match j with | 0 | 1 | 2 => simp at e1 e2 ⊢; omega
  have hL := six_mul_plethysmCoeff_three_eq (k + 2) (a + 2) (b + 2) (c + 2)
  have hR := six_mul_plethysmCoeff_three_eq k a b c; dsimp only [alt3, emb3] at hL hR
  rw [coeff_hsymm_pow_three_mul_alternant_shift_two hb hc, hβ,
    coeff_hsymm_mul_bind₁_sq_mul_alternant_shift_two,
    coeff_bind₁_cube_mul_alternant_shift_two] at hL; omega

/-- Diagram form of three-row determinant shift invariance: for any Young diagram `μ` with at most
`3` rows, adding two full columns of height `3` preserves the cubic plethysm coefficient. -/
theorem plethysmCoeff_three_shift_two_diagram {k : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 3) :
    plethysmCoeff 3 (k + 2)
        (threeRowDiagram (μ.rowLen 0 + 2) (μ.rowLen 1 + 2) (μ.rowLen 2 + 2)) =
      plethysmCoeff 3 k μ := by
  conv_rhs => rw [← threeRowDiagram_self hμ]
  exact plethysmCoeff_three_shift_two (μ.rowLen_anti 0 1 (Nat.zero_le 1))
    (μ.rowLen_anti 1 2 (Nat.le_succ 1))

/-- **Iterated three-row determinant shift invariance**: shifting `(a, b, c, k)` by `2 * t`
preserves the cubic plethysm coefficient for all `c ≤ b ≤ a` and `t : ℕ`. -/
theorem plethysmCoeff_three_shift_two_mul {k a b c : ℕ} (hb : b ≤ a) (hc : c ≤ b) (t : ℕ) :
    plethysmCoeff 3 (k + 2 * t)
        (threeRowDiagram (a + 2 * t) (b + 2 * t) (c + 2 * t)) =
      plethysmCoeff 3 k (threeRowDiagram a b c) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 2 by omega, ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc,
      plethysmCoeff_three_shift_two (Nat.add_le_add_right hb (2 * t))
        (Nat.add_le_add_right hc (2 * t)), ih]

/-- **Reduction from three-row shapes to two-row shapes**: for all `b ≤ a` and `t : ℕ`,
$p_{(a + 2t, b + 2t, 2t)}^{3, k + 2t} = p_{(a, b)}^{3, k}$. -/
theorem plethysmCoeff_three_shift_two_of_twoRow {k a b : ℕ} (hb : b ≤ a) (t : ℕ) :
    plethysmCoeff 3 (k + 2 * t) (threeRowDiagram (a + 2 * t) (b + 2 * t) (2 * t)) =
      plethysmCoeff 3 k (twoRowDiagram a b) := by
  simpa only [zero_add, threeRowDiagram_zero_right] using
    plethysmCoeff_three_shift_two_mul (k := k) hb (Nat.zero_le b) t

/-- Concrete negative witness (sharpness at `k = 1`): `(1, 1, 1)` does not occur in $h_3[h_1]$. -/
theorem plethysmCoeff_three_one_one_one_one :
    plethysmCoeff 3 1 (threeRowDiagram 1 1 1) = 0 := by
  refine plethysmCoeff_one_right_of_ne 3 fun heq ↦ ?_
  have h := congrArg (fun μ : YoungDiagram ↦ μ.rowLen 0) heq
  rw [← threeRowDiagram_zero_zero 3] at h; simp at h

/-- **Exact parity formula for rectangular three-row shapes**: the determinant rectangle
`(k, k, k)` occurs in $h_3[h_k]$ with multiplicity `1` when `k` is even and `0` when `k` is odd. -/
theorem plethysmCoeff_three_rectangle (k : ℕ) :
    plethysmCoeff 3 k (threeRowDiagram k k k) = if Even k then 1 else 0 := by
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [ite_eq_left ⟨t, rfl⟩, show t + t = 2 * t by omega]
    simpa only [zero_add, threeRowDiagram_zero_left, plethysmCoeff_zero_right_bot] using
      plethysmCoeff_three_shift_two_mul (k := 0) (le_refl 0) (le_refl 0) t
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨t, rfl⟩), show 2 * t + 1 = 1 + 2 * t by omega]
    simpa only [plethysmCoeff_three_one_one_one_one] using
      plethysmCoeff_three_shift_two_mul (k := 1) (le_refl 1) (le_refl 1) t

/-- Concrete positive witness of shift-by-2: `(2, 2, 2)` occurs with multiplicity `1` in
$h_3[h_2]$. -/
theorem plethysmCoeff_three_two_two_two_two :
    plethysmCoeff 3 2 (threeRowDiagram 2 2 2) = 1 := by
  simpa using plethysmCoeff_three_rectangle 2

/-- Concrete positive witness of shift-by-2 from a nonempty shape: `(5, 2, 2)` occurs with
multiplicity `1` in $h_3[h_3]$, shifted from `(3, 0, 0)` in $h_3[h_1]$. -/
theorem plethysmCoeff_three_three_five_two_two :
    plethysmCoeff 3 3 (threeRowDiagram 5 2 2) = 1 := by
  simpa only [threeRowDiagram_zero_zero, plethysmCoeff_one_right_indiscrete] using
    plethysmCoeff_three_shift_two (k := 1) (a := 3) (b := 0) (c := 0) (Nat.zero_le 3) (le_refl 0)

/-- Concrete sharpness witness: shift-by-1 fails for cubic plethysm, as
$p_{(1, 1, 1)}^{3, 1} = 0 \ne 1 = p_{(0, 0, 0)}^{3, 0}$. -/
theorem plethysmCoeff_three_shift_one_ne :
    plethysmCoeff 3 1 (threeRowDiagram 1 1 1) ≠
      plethysmCoeff 3 0 (threeRowDiagram 0 0 0) := by
  rw [plethysmCoeff_three_one_one_one_one, threeRowDiagram_zero_left, plethysmCoeff_zero_right_bot]
  decide

end MainTheorems

end PaperLib.RepresentationTheory.SymmetricGroup
