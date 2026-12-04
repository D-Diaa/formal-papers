module

public import PaperLib.FieldTheory.Finite.PlanarFunction.DicksonMatrix
public import PaperLib.RingTheory.Invariant.MooreDeterminant

/-!
# Dickson Matrices, Moore Intertwining, and Cubic Shift Separation

Let $F$ be a finite field of cardinality $q := \lvert F \rvert$ and let $E / F$ be a finite field
extension of degree $n := [E : F]$. Associated to a coefficient tuple
$c = (c_0, \dots, c_{n-1}) \in E^n$ is the $q$-linearized polynomial operator
$L_c(x) = \sum_{j=0}^{n-1} c_j x^{q^j}$ and the $n \times n$ (right-shifted) Dickson matrix
`PaperLib.FiniteField.dicksonMatrix q c` from
`PaperLib.FieldTheory.Finite.PlanarFunction.DicksonMatrix`:
$$D_{q, n}(c) = \bigl(c_{j - i}^{q^i}\bigr)_{0 \le i, j < n}.$$

Building on `PaperLib.FiniteField.dicksonMatrix`, `Matrix.frobeniusMooreMatrix`,
`Matrix.frobeniusMooreDet`, and `MvPolynomial.mooreDetPoly`, this module establishes:
1. Initial-row and semiring-homomorphism functoriality lemmas for
   `PaperLib.FiniteField.dicksonMatrix`.
2. The fundamental matrix factorization
   $D_{q, n}(c) \cdot \mathrm{M}_{q, n}(v) = \mathrm{M}_{q, n}(L_c(v_0), \dots, L_c(v_{n-1}))$
   for `Matrix.frobeniusMooreMatrix` and determinant multiplicativity for
   `Matrix.frobeniusMooreDet` over any degree-$n$ field extension $E / F$.
3. Evaluation of the universal Moore determinant polynomial `MvPolynomial.mooreDetPoly` at a tuple
   in any commutative $F$-algebra (complementing the linear-independence criterion
   `PaperLib.FiniteField.linearIndependent_iff_frobeniusMooreDet_ne_zero` in
   `PaperLib.FieldTheory.Finite.SumFree.Carlitz`).
4. Explicit summation-form formulations of Dickson's linearized bijectivity criterion via
   `PaperLib.FiniteField.isPermutation_qLinearizedFin_iff_det_dicksonMatrix_ne_zero`.
5. Concrete shift-direction separation examples over degree-$3$ extensions of $\mathbb{F}_2$ with
   $\alpha^3 + \alpha + 1 = 0$, exhibiting both failure modes of the left-shifted matrix
   $\bigl(c_{(i + j) \bmod 3}^{2^i}\bigr)_{0 \le i, j < 3}$ on $c_1 = (1, \alpha, \alpha^2)$ and
   $c_2 = (1, \alpha, \alpha^2 + \alpha)$.

## Main declarations

* `PaperLib.FiniteField.dicksonMatrix_zero_row`, `PaperLib.FiniteField.map_dicksonMatrix`:
  initial-row and semiring-homomorphism functoriality for
  `PaperLib.FiniteField.dicksonMatrix`.
* `PaperLib.Matrix.dicksonMatrix_mul_frobeniusMooreMatrix`,
  `PaperLib.Matrix.frobeniusMooreDet_sum_pow_card`: fundamental factorization of
  $D_{|F|, n}(c) \cdot \mathrm{M}_{|F|, n}(v)$ and determinant multiplicativity for
  `Matrix.frobeniusMooreDet` over degree-$n$ field extensions.
* `PaperLib.MvPolynomial.aeval_mooreDetPoly`: evaluation of `MvPolynomial.mooreDetPoly` to
  `Matrix.frobeniusMooreDet`.
* `PaperLib.FiniteField.bijective_sum_pow_card_iff_det_dicksonMatrix_ne_zero`,
  `PaperLib.FiniteField.bijective_sum_pow_card_finrank_iff_det_dicksonMatrix_ne_zero`: Dickson's
  linearized bijectivity criterion in explicit summation form.
* `PaperLib.FiniteField.exists_root_cubic_of_finrank_zmod_two_eq_three`,
  `PaperLib.FiniteField.exists_galoisField_two_three_root_cubic`,
  `PaperLib.FiniteField.dicksonMatrix_leftShift_separation`: cubic root inhabitation over
  degree-$3$ extensions of $\mathbb{F}_2$ and two-way separation between
  `PaperLib.FiniteField.dicksonMatrix` and the left-shifted Frobenius matrix.

## References

* L. E. Dickson, *The Analytic Representation of Substitutions on a Power of a Prime Number of
  Letters with a Discussion of the Linear Group*, Annals of Mathematics **11** (1896), 65–120,
  doi:10.2307/1967217.
* E. H. Moore, *A two-fold generalization of Fermat's theorem*,
  Bulletin of the American Mathematical Society **2** (1896), 189–199,
  doi:10.1090/s0002-9904-1896-00337-2.
* B. Wu and Z. Liu, *Linearized polynomials over finite fields revisited*,
  Finite Fields and Their Applications (2013),
  doi:10.1016/j.ffa.2013.03.003.
* B. Csajbók, G. Marino, O. Polverino, and F. Zullo, *A characterization of linearized
  polynomials with maximum kernel*, Finite Fields and Their Applications (2018),
  doi:10.1016/j.ffa.2018.11.009.
* R. Lidl and H. Niederreiter, *Introduction to Finite Fields and their Applications*,
  Cambridge University Press, 1994,
  doi:10.1017/cbo9781139172769.
-/

public section

open Polynomial

/-! ### 1. Initial-Row and Functoriality Lemmas for Dickson Matrices -/

namespace PaperLib.FiniteField

/-- For positive `n`, the `0`-th row of `PaperLib.FiniteField.dicksonMatrix q c` equals `c`. -/
theorem dicksonMatrix_zero_row (q : ℕ) {n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    (c : Fin n → R) :
    PaperLib.FiniteField.dicksonMatrix q c 0 = c := by
  ext j
  simp

/-- Entrywise application of a semiring homomorphism commutes with
`PaperLib.FiniteField.dicksonMatrix`. -/
theorem map_dicksonMatrix {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (q : ℕ)
    {n : ℕ} (c : Fin n → R) :
    (PaperLib.FiniteField.dicksonMatrix q c).map f =
      PaperLib.FiniteField.dicksonMatrix q (f ∘ c) := by
  ext i j
  simp

end PaperLib.FiniteField

/-! ### 2. Frobenius Moore Intertwining and Universal Moore Polynomial Evaluation -/

namespace PaperLib.Matrix

open _root_.Matrix

section Factorization

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

/-- **Fundamental factorization of the Dickson matrix**: over a field extension $E / F$ of
degree $[E : F] = n$ over a finite field $F$ with $q = \lvert F \rvert$, multiplying
`PaperLib.FiniteField.dicksonMatrix q c` on the right by `Matrix.frobeniusMooreMatrix q v`
applies the linearized operator $x \mapsto \sum_{j=0}^{n-1} c_j x^{q^j}$ to each column generator
$v_m$. -/
theorem dicksonMatrix_mul_frobeniusMooreMatrix {n : ℕ} (hn : Module.finrank F E = n)
    (c v : Fin n → E) :
    PaperLib.FiniteField.dicksonMatrix (Fintype.card F) c *
        frobeniusMooreMatrix (Fintype.card F) v =
      frobeniusMooreMatrix (Fintype.card F)
        (fun m ↦ ∑ j : Fin n, c j * v m ^ (Fintype.card F ^ (j : ℕ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact Subsingleton.elim _ _
  · have hfin_mod : Module.Finite F E := Module.finite_of_finrank_pos (hn ▸ hn_pos)
    have hfin_E : Finite E := Module.finite_of_finite F
    simpa only [_root_.FiniteField.mooreMatrix_def, _root_.Matrix.frobeniusMooreMatrix_def,
        Nat.card_eq_fintype_card, PaperLib.Polynomial.eval_qLinearizedFin] using
      PaperLib.FiniteField.dicksonMatrix_mul_mooreMatrix hn c v

/-- Determinant multiplicativity for `Matrix.frobeniusMooreDet` under a $q$-linearized map over a
degree-$n$ field extension $E / F$ of a finite field $F$. -/
theorem frobeniusMooreDet_sum_pow_card {n : ℕ} (hn : Module.finrank F E = n) (c v : Fin n → E) :
    _root_.Matrix.frobeniusMooreDet (Fintype.card F)
        (fun m ↦ ∑ j : Fin n, c j * v m ^ (Fintype.card F ^ (j : ℕ))) =
      (PaperLib.FiniteField.dicksonMatrix (Fintype.card F) c).det *
        _root_.Matrix.frobeniusMooreDet (Fintype.card F) v := by
  rw [_root_.Matrix.frobeniusMooreDet_def, ← dicksonMatrix_mul_frobeniusMooreMatrix hn c v,
    _root_.Matrix.det_mul, ← _root_.Matrix.frobeniusMooreDet_def]

end Factorization
end PaperLib.Matrix

namespace PaperLib.MvPolynomial

/-- Evaluating `MvPolynomial.mooreDetPoly F k` at a tuple `v : Fin k → R` in any commutative
$F$-algebra $R$ recovers `Matrix.frobeniusMooreDet (Fintype.card F) v`. -/
theorem aeval_mooreDetPoly {F R : Type*} [Field F] [Fintype F] [CommRing R] [Algebra F R]
    {k : ℕ} (v : Fin k → R) :
    _root_.MvPolynomial.aeval v (_root_.MvPolynomial.mooreDetPoly F k) =
      _root_.Matrix.frobeniusMooreDet (Fintype.card F) v := by
  rw [_root_.MvPolynomial.mooreDetPoly_def, _root_.Matrix.frobeniusMooreDet_def,
    _root_.Matrix.frobeniusMooreDet_def]
  refine (_root_.RingHom.map_det (_root_.MvPolynomial.aeval (R := F) v).toRingHom _).trans ?_
  congr 1
  ext i j
  simp [_root_.Matrix.frobeniusMooreMatrix_apply]

end PaperLib.MvPolynomial

/-! ### 3. Dickson's Linearized Bijectivity Criterion -/

namespace PaperLib.FiniteField

section BijectivityCriterion
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

/-- **Dickson's Linearized Bijectivity Criterion**: over a degree-$n$ finite field extension
$E / F$ with $q = \lvert F \rvert$, the linearized polynomial map
$x \mapsto \sum_{j=0}^{n-1} c_j x^{q^j}$ is bijective on $E$ if and only if
`PaperLib.FiniteField.dicksonMatrix (Fintype.card F) c` has nonzero determinant. -/
theorem bijective_sum_pow_card_iff_det_dicksonMatrix_ne_zero {n : ℕ}
    (hn : Module.finrank F E = n) (c : Fin n → E) :
    Function.Bijective (fun x : E ↦ ∑ j : Fin n, c j * x ^ (Fintype.card F ^ (j : ℕ))) ↔
      (PaperLib.FiniteField.dicksonMatrix (Fintype.card F) c).det ≠ 0 := by
  simpa only [Polynomial.isPermutation_iff, PaperLib.Polynomial.eval_qLinearizedFin,
      Nat.card_eq_fintype_card] using
    PaperLib.FiniteField.isPermutation_qLinearizedFin_iff_det_dicksonMatrix_ne_zero hn c

/-- Dimension-unbundled form of
`PaperLib.FiniteField.bijective_sum_pow_card_iff_det_dicksonMatrix_ne_zero` indexed directly by
`Fin (Module.finrank F E)`. -/
theorem bijective_sum_pow_card_finrank_iff_det_dicksonMatrix_ne_zero
    (c : Fin (Module.finrank F E) → E) :
    Function.Bijective
        (fun x : E ↦ ∑ j : Fin (Module.finrank F E), c j * x ^ (Fintype.card F ^ (j : ℕ))) ↔
      (PaperLib.FiniteField.dicksonMatrix (Fintype.card F) c).det ≠ 0 :=
  bijective_sum_pow_card_iff_det_dicksonMatrix_ne_zero rfl c

end BijectivityCriterion

/-! ### 4. Cubic Extensions of $\mathbb{F}_2$ and Shift-Direction Separation -/

private lemma two_eq_zero_of_algebra_zmod_two {R : Type*} [Semiring R] [Algebra (ZMod 2) R] :
    (2 : R) = 0 := by
  have h := map_natCast (algebraMap (ZMod 2) R) 2
  have hz : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [hz, map_zero] at h
  exact_mod_cast h.symm

/-- Every degree-$3$ field extension $E$ of $\mathbb{F}_2$ contains a root $\alpha \in E$ of
$X^3 + X + 1 = 0$. -/
theorem exists_root_cubic_of_finrank_zmod_two_eq_three
    {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (hn : Module.finrank (ZMod 2) E = 3) :
    ∃ α : E, α ^ 3 + α + 1 = 0 := by
  classical
  have hfin_mod : Module.Finite (ZMod 2) E := Module.finite_of_finrank_pos (by omega)
  have hfin_E : Finite E := Module.finite_of_finite (ZMod 2)
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = 8 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := E), ZMod.card 2, hn]
    norm_num
  have h2 : (2 : E) = 0 := two_eq_zero_of_algebra_zmod_two
  by_contra hall
  push Not at hall
  have hquot : ∀ x : E, x ^ 5 + x ^ 3 + x ^ 2 + x = 0 := fun x ↦ by
    have hx8 : x ^ 8 = x := by rw [← hcard, _root_.FiniteField.pow_card]
    have hprod : (x ^ 3 + x + 1) * (x ^ 5 + x ^ 3 + x ^ 2 + x) = 0 := by
      linear_combination hx8 + (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x) * h2
    exact (mul_eq_zero.mp hprod).resolve_left (hall x)
  let g : E[X] := X ^ 5 + X ^ 3 + X ^ 2 + X
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hc5 : g.coeff 5 = 0 := by rw [hg0, coeff_zero]
    have hc5_eq : g.coeff 5 = 1 := by
      simp [g, coeff_X_pow, coeff_X]
    exact one_ne_zero (hc5_eq.symm.trans hc5)
  have hg_deg : g.natDegree ≤ 5 := by
    dsimp [g]
    compute_degree!
  have hsub : (Finset.univ : Finset E).val ≤ g.roots := by
    rw [Multiset.le_iff_subset (Finset.univ.nodup)]
    intro x _
    rw [mem_roots hg_ne, IsRoot.def]
    simpa [g] using hquot x
  have hle : Fintype.card E ≤ 5 :=
    (Multiset.card_le_card hsub).trans ((card_roots' g).trans hg_deg)
  omega

/-- `GaloisField 2 3` has $\mathbb{F}_2$-dimension $3$ and contains an element $\alpha$
satisfying $\alpha^3 + \alpha + 1 = 0$. -/
theorem exists_galoisField_two_three_root_cubic :
    Module.finrank (ZMod 2) (GaloisField 2 3) = 3 ∧
      ∃ α : GaloisField 2 3, α ^ 3 + α + 1 = 0 := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
    GaloisField.finrank 2 (by decide)
  exact ⟨hfin, exists_root_cubic_of_finrank_zmod_two_eq_three hfin⟩

end PaperLib.FiniteField

namespace PaperLib.Matrix

open _root_.Matrix

section CubicShiftDeterminants
variable {E : Type*} [CommRing E] [Algebra (ZMod 2) E] {α : E}

private lemma cubic_pow_rels (hα : α ^ 3 + α + 1 = 0) :
    α ^ 3 = α + 1 ∧ α ^ 4 = α ^ 2 + α ∧ α ^ 5 = α ^ 2 + α + 1 ∧
      α ^ 6 = α ^ 2 + 1 ∧ α ^ 7 = 1 ∧ α ^ 8 = α ∧ α ^ 16 = α ^ 2 := by
  have h2 : (2 : E) = 0 := PaperLib.FiniteField.two_eq_zero_of_algebra_zmod_two
  have h3 : α ^ 3 = α + 1 := by linear_combination hα - (α + 1) * h2
  have h4 : α ^ 4 = α ^ 2 + α := by linear_combination α * h3
  have h5 : α ^ 5 = α ^ 2 + α + 1 := by linear_combination α * h4 + h3
  have h6 : α ^ 6 = α ^ 2 + 1 := by linear_combination α * h5 + h3 + α * h2
  have h7 : α ^ 7 = 1 := by linear_combination α * h6 + h3 + α * h2
  have h8 : α ^ 8 = α := by linear_combination α * h7
  have h16 : α ^ 16 = α ^ 2 := by linear_combination (α ^ 9 + α ^ 2) * h7
  exact ⟨h3, h4, h5, h6, h7, h8, h16⟩

/-- On $c_1 = (1, \alpha, \alpha^2)$ with $\alpha^3 + \alpha + 1 = 0$ in characteristic $2$, the
Dickson matrix `PaperLib.FiniteField.dicksonMatrix 2 ![1, α, α ^ 2]` is singular. -/
private lemma det_dicksonMatrix_two_one_sq (hα : α ^ 3 + α + 1 = 0) :
    (PaperLib.FiniteField.dicksonMatrix 2 (![1, α, α ^ 2] : Fin 3 → E)).det = 0 := by
  have h2 : (2 : E) = 0 := PaperLib.FiniteField.two_eq_zero_of_algebra_zmod_two
  obtain ⟨h3, _, h5, h6, h7, h8, _⟩ := cubic_pow_rels hα
  rw [PaperLib.FiniteField.dicksonMatrix_fin_three, det_fin_three]
  simp only [of_apply, Fin.isValue, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
    _root_.Matrix.cons_val_two, _root_.Matrix.tail_cons, _root_.Matrix.head_cons]
  norm_num only [Nat.reducePow]
  linear_combination α ^ 2 * h8 + (α ^ 7 + 2) * h7 - h6 - h5 - h3 +
    (-α ^ 10 + α ^ 3 - α ^ 2 - α) * h2

/-- On $c_1 = (1, \alpha, \alpha^2)$ with $\alpha^3 + \alpha + 1 = 0$ in characteristic $2$, the
left-shifted Frobenius matrix $\bigl(c_{1, (i + j) \bmod 3}^{2^i}\bigr)$ has determinant $1$. -/
private lemma det_leftShift_two_one_sq (hα : α ^ 3 + α + 1 = 0) :
    (_root_.Matrix.of fun i j : Fin 3 ↦
      (![1, α, α ^ 2] : Fin 3 → E) ⟨((i : ℕ) + (j : ℕ)) % 3, by omega⟩ ^ (2 ^ (i : ℕ))).det =
      1 := by
  have h2 : (2 : E) = 0 := PaperLib.FiniteField.two_eq_zero_of_algebra_zmod_two
  obtain ⟨_, h4, _, _, h7, h8, _⟩ := cubic_pow_rels hα
  rw [det_fin_three]
  simp only [of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num only [Nat.reduceAdd, Nat.reduceMod, Nat.reducePow, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  simp only [_root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one, _root_.Matrix.cons_val_two,
    _root_.Matrix.tail_cons, _root_.Matrix.head_cons]
  linear_combination (1 + α - α ^ 6) * h8 - 2 * h7 + h4 + (α ^ 2 + α - 2) * h2

/-- On $c_2 = (1, \alpha, \alpha^2 + \alpha)$ with $\alpha^3 + \alpha + 1 = 0$ in characteristic
$2$, the Dickson matrix `PaperLib.FiniteField.dicksonMatrix 2 ![1, α, α ^ 2 + α]` has
determinant $1$. -/
private lemma det_dicksonMatrix_two_one_sq_add (hα : α ^ 3 + α + 1 = 0) :
    (PaperLib.FiniteField.dicksonMatrix 2 (![1, α, α ^ 2 + α] : Fin 3 → E)).det = 1 := by
  have h2 : (2 : E) = 0 := PaperLib.FiniteField.two_eq_zero_of_algebra_zmod_two
  obtain ⟨_, h4, _, _, h7, h8, h16⟩ := cubic_pow_rels hα
  rw [h4.symm, PaperLib.FiniteField.dicksonMatrix_fin_three, det_fin_three]
  simp only [of_apply, Fin.isValue, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
    _root_.Matrix.cons_val_two, _root_.Matrix.tail_cons, _root_.Matrix.head_cons]
  norm_num only [Nat.reducePow]
  linear_combination (-α ^ 2 + α ^ 5) * h16 + (-α + α ^ 7 - 1) * h8 +
    (α ^ 21 - α ^ 8 + 2) * h7 - h4 - (α ^ 2 + α - 1) * h2

/-- On $c_2 = (1, \alpha, \alpha^2 + \alpha)$ with $\alpha^3 + \alpha + 1 = 0$ in characteristic
$2$, the left-shifted Frobenius matrix $\bigl(c_{2, (i + j) \bmod 3}^{2^i}\bigr)$ is singular. -/
private lemma det_leftShift_two_one_sq_add (hα : α ^ 3 + α + 1 = 0) :
    (_root_.Matrix.of fun i j : Fin 3 ↦
      (![1, α, α ^ 2 + α] : Fin 3 → E)
        ⟨((i : ℕ) + (j : ℕ)) % 3, by omega⟩ ^ (2 ^ (i : ℕ))).det = 0 := by
  have h2 : (2 : E) = 0 := PaperLib.FiniteField.two_eq_zero_of_algebra_zmod_two
  obtain ⟨h3, h4, h5, h6, h7, h8, h16⟩ := cubic_pow_rels hα
  rw [h4.symm, det_fin_three]
  simp only [of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num only [Nat.reduceAdd, Nat.reduceMod, Nat.reducePow, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  simp only [_root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one, _root_.Matrix.cons_val_two,
    _root_.Matrix.tail_cons, _root_.Matrix.head_cons]
  linear_combination (α + α ^ 4 - α ^ 12) * h16 + (α ^ 4 - α ^ 9) * h8 + h6 + h5 + h3 +
    (-α ^ 13 + α ^ 10 - α ^ 7 - α ^ 6 - 2) * h7 + (α ^ 2 + α) * h2

end CubicShiftDeterminants
end PaperLib.Matrix

namespace PaperLib.FiniteField

section CubicSeparation
variable {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E}

/-- For $\alpha \in E$ satisfying $\alpha^3 + \alpha + 1 = 0$ over $\mathbb{F}_2$, the linearized
polynomial associated to $c_1 = (1, \alpha, \alpha^2)$ vanishes at the nonzero element
$\alpha^2 \neq 0$. -/
private lemma sum_pow_two_one_sq_eval_sq_eq_zero (hα : α ^ 3 + α + 1 = 0) :
    (∑ j : Fin 3, (![1, α, α ^ 2] : Fin 3 → E) j * (α ^ 2) ^ (2 ^ (j : ℕ))) = 0 ∧
      α ^ 2 ≠ 0 := by
  have h2 : (2 : E) = 0 := two_eq_zero_of_algebra_zmod_two
  obtain ⟨h3, _, h5, _, _, h8, _⟩ := PaperLib.Matrix.cubic_pow_rels hα
  refine ⟨?_, pow_ne_zero 2 fun h0 ↦ by simp [h0] at hα⟩
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, _root_.Matrix.cons_val_zero,
    _root_.Matrix.cons_val_one, _root_.Matrix.cons_val_two, _root_.Matrix.tail_cons,
    _root_.Matrix.head_cons]
  linear_combination α ^ 2 * h8 + h5 + h3 + (α ^ 2 + α + 1) * h2

/-- For $\alpha \in E$ satisfying $\alpha^3 + \alpha + 1 = 0$ over $\mathbb{F}_2$, the linearized
map $x \mapsto \sum_{j=0}^2 c_{1, j} x^{2^j}$ for $c_1 = (1, \alpha, \alpha^2)$ is not bijective. -/
private lemma not_bijective_sum_pow_two_one_sq (hα : α ^ 3 + α + 1 = 0) :
    ¬ Function.Bijective
      (fun x : E ↦ ∑ j : Fin 3, (![1, α, α ^ 2] : Fin 3 → E) j * x ^ (2 ^ (j : ℕ))) := by
  intro hbij
  obtain ⟨hev, hne⟩ := sum_pow_two_one_sq_eval_sq_eq_zero hα
  have h0 : (∑ j : Fin 3, (![1, α, α ^ 2] : Fin 3 → E) j * (0 : E) ^ (2 ^ (j : ℕ))) = 0 := by
    rw [Fin.sum_univ_three]
    simp
  exact hne (hbij.1 (hev.trans h0.symm))

/-- Over any degree-$3$ field extension $E / \mathbb{F}_2$ and root $\alpha \in E$ of
$\alpha^3 + \alpha + 1 = 0$, the linearized map $x \mapsto \sum_{j=0}^2 c_{2, j} x^{2^j}$ for
$c_2 = (1, \alpha, \alpha^2 + \alpha)$ is bijective. -/
private lemma bijective_sum_pow_two_one_sq_add (hn : Module.finrank (ZMod 2) E = 3)
    (hα : α ^ 3 + α + 1 = 0) :
    Function.Bijective
      (fun x : E ↦ ∑ j : Fin 3, (![1, α, α ^ 2 + α] : Fin 3 → E) j * x ^ (2 ^ (j : ℕ))) := by
  have hfin_mod : Module.Finite (ZMod 2) E := Module.finite_of_finrank_pos (by omega)
  have hfin_E : Finite E := Module.finite_of_finite (ZMod 2)
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  simpa only [hcard] using
    (bijective_sum_pow_card_iff_det_dicksonMatrix_ne_zero hn
      (![1, α, α ^ 2 + α] : Fin 3 → E)).mpr
      (by rw [hcard, PaperLib.Matrix.det_dicksonMatrix_two_one_sq_add hα]; exact one_ne_zero)

/-- **Two-way separation between `PaperLib.FiniteField.dicksonMatrix` and the left-shifted
Frobenius matrix**: over any degree-$3$ field extension $E / \mathbb{F}_2$ and $\alpha \in E$
satisfying $\alpha^3 + \alpha + 1 = 0$:
1. On $c_1 = (1, \alpha, \alpha^2)$, $L_{c_1}$ is not bijective and
   $\det D_{2, 3}(c_1) = 0$, whereas the left-shifted matrix has determinant $1 \neq 0$.
2. On $c_2 = (1, \alpha, \alpha^2 + \alpha)$, $L_{c_2}$ is bijective and
   $\det D_{2, 3}(c_2) = 1 \neq 0$, whereas the left-shifted matrix has determinant $0$. -/
theorem dicksonMatrix_leftShift_separation (hn : Module.finrank (ZMod 2) E = 3)
    (hα : α ^ 3 + α + 1 = 0) :
    (¬ Function.Bijective
        (fun x : E ↦ ∑ j : Fin 3, (![1, α, α ^ 2] : Fin 3 → E) j * x ^ (2 ^ (j : ℕ))) ∧
      (PaperLib.FiniteField.dicksonMatrix 2 (![1, α, α ^ 2] : Fin 3 → E)).det = 0 ∧
      (_root_.Matrix.of fun i j : Fin 3 ↦
        (![1, α, α ^ 2] : Fin 3 → E)
          ⟨((i : ℕ) + (j : ℕ)) % 3, by omega⟩ ^ (2 ^ (i : ℕ))).det = 1) ∧
    (Function.Bijective
        (fun x : E ↦ ∑ j : Fin 3, (![1, α, α ^ 2 + α] : Fin 3 → E) j * x ^ (2 ^ (j : ℕ))) ∧
      (PaperLib.FiniteField.dicksonMatrix 2 (![1, α, α ^ 2 + α] : Fin 3 → E)).det = 1 ∧
      (_root_.Matrix.of fun i j : Fin 3 ↦
        (![1, α, α ^ 2 + α] : Fin 3 → E)
          ⟨((i : ℕ) + (j : ℕ)) % 3, by omega⟩ ^ (2 ^ (i : ℕ))).det = 0) :=
  ⟨⟨not_bijective_sum_pow_two_one_sq hα, PaperLib.Matrix.det_dicksonMatrix_two_one_sq hα,
      PaperLib.Matrix.det_leftShift_two_one_sq hα⟩,
   ⟨bijective_sum_pow_two_one_sq_add hn hα, PaperLib.Matrix.det_dicksonMatrix_two_one_sq_add hα,
      PaperLib.Matrix.det_leftShift_two_one_sq_add hα⟩⟩

end CubicSeparation
end PaperLib.FiniteField
end
