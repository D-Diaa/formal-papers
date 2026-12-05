module

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevKinds

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Berezanskii Matrix Orthogonal Polynomials and Operator Intertwining

Develops the algebraic and analytic theory of the Berezanskii orthogonal-similarity transform
embedding pairs of scalar or matrix sequences into block-symmetric `2 × 2` and `2N × 2N` matrix
algebras, together with polynomial lifts, Chebyshev third- and fourth-kind benchmark identities,
and second-order matrix differential operator intertwining.

All results are proved under standard Lean axioms.

## Main definitions

* `2 × 2` scalar-pair Berezanskii transform (`Fin 2`):
  `PaperLib.Matrix.berezanskiiTransform`, `PaperLib.Matrix.berezanskiiPair`,
  `PaperLib.Matrix.berezanskiiPairAlgHom`, `PaperLib.Matrix.berezanskiiPolyPair`.
* General `2N × 2N` block Berezanskii transform (`ι ⊕ ι`):
  `PaperLib.Matrix.berezanskiiBlockTransform`, `PaperLib.Matrix.berezanskiiBlock`,
  `PaperLib.Matrix.berezanskiiBlockAlgHom`, `PaperLib.Matrix.berezanskiiPolyBlock`.

## Main results

* `2 × 2` scalar-pair orthogonality, algebra embedding, determinant, and inverse:
  `PaperLib.Matrix.berezanskiiTransform_def`,
  `PaperLib.Matrix.berezanskiiTransform_mul_transpose`,
  `PaperLib.Matrix.transpose_mul_berezanskiiTransform`,
  `PaperLib.Matrix.det_berezanskiiTransform`, `PaperLib.Matrix.isUnit_berezanskiiTransform`,
  `PaperLib.Matrix.inv_berezanskiiTransform`, `PaperLib.Matrix.berezanskiiPair_def`,
  `PaperLib.Matrix.conj_berezanskiiTransform_diagonal`,
  `PaperLib.Matrix.deconstruct_berezanskiiPair`, `PaperLib.Matrix.det_berezanskiiPair`,
  `PaperLib.Matrix.isUnit_berezanskiiPair_iff`, `PaperLib.Matrix.inv_berezanskiiPair`.
* Polynomial lift and Chebyshev `U_n, V_n, W_n` Berezanskii identities:
  `PaperLib.Matrix.berezanskiiPolyPair_def`, `PaperLib.Matrix.coeff_berezanskiiPolyPair`,
  `PaperLib.Matrix.derivative_berezanskiiPolyPair`,
  `PaperLib.Matrix.natDegree_berezanskiiPolyPair`, `PaperLib.Matrix.monic_berezanskiiPolyPair`,
  `PaperLib.Matrix.eval_berezanskiiPolyPair`, `PaperLib.Matrix.eval_berezanskiiPolyPair_scalar`,
  `PaperLib.Matrix.berezanskiiPair_eval_monicChebyshevV_zero`,
  `PaperLib.Matrix.berezanskiiPair_eval_monicChebyshevW_zero`,
  `PaperLib.Matrix.berezanskiiPair_eval_monicChebyshevV_monicChebyshevW_succ`,
  `PaperLib.Matrix.berezanskiiPair_eval_monicChebyshevW_monicChebyshevV_succ`.
* Entrywise differentiation and second-order matrix ODE intertwining:
  `PaperLib.Matrix.hasDerivAt_berezanskiiPair_apply`, `PaperLib.Matrix.deriv_berezanskiiPair_apply`,
  `PaperLib.Matrix.iteratedDeriv_two_berezanskiiPair_apply_of_isOpen`,
  `PaperLib.Matrix.iteratedDeriv_two_berezanskiiPair_apply_of_contDiffOn`,
  `PaperLib.Matrix.iteratedDeriv_two_berezanskiiPair_apply`,
  `PaperLib.Matrix.berezanskiiPair_ode_add`, `PaperLib.Matrix.berezanskiiPair_ode_sub`,
  `PaperLib.Matrix.berezanskiiPair_iteratedDeriv_ode_add`,
  `PaperLib.Matrix.berezanskiiPair_iteratedDeriv_ode_sub`.
* General `2N × 2N` block identities and non-commutativity benchmark:
  `PaperLib.Matrix.berezanskiiBlockTransform_def`,
  `PaperLib.Matrix.berezanskiiBlockTransform_mul_transpose`,
  `PaperLib.Matrix.transpose_mul_berezanskiiBlockTransform`,
  `PaperLib.Matrix.det_berezanskiiBlockTransform`,
  `PaperLib.Matrix.isUnit_berezanskiiBlockTransform`,
  `PaperLib.Matrix.inv_berezanskiiBlockTransform`, `PaperLib.Matrix.berezanskiiBlock_def`,
  `PaperLib.Matrix.conj_berezanskiiBlockTransform_fromBlocks`,
  `PaperLib.Matrix.deconstruct_berezanskiiBlock`, `PaperLib.Matrix.det_berezanskiiBlock`,
  `PaperLib.Matrix.isUnit_berezanskiiBlock_iff`, `PaperLib.Matrix.inv_berezanskiiBlock`,
  `PaperLib.Matrix.berezanskiiPolyBlock_def`,
  `PaperLib.Matrix.commute_berezanskiiBlock_swap_iff`,
  `PaperLib.Matrix.berezanskiiBlock_fin2_rat_mul_ne_comm`,
  `PaperLib.Matrix.exists_berezanskiiBlock_mul_ne_comm`.

## References

* L. Miranian, *Matrix-valued orthogonal polynomials on the real line: some extensions of the
  classical theory*, J. Phys. A: Math. Gen. **38** (2005), no. 25, 5731–5749,
  doi:10.1088/0305-4470/38/25/009.
* A. J. Durán and F. A. Grünbaum, *Orthogonal matrix polynomials, scalar-type Rodrigues' formulas
  and Pearson equations*, J. Approx. Theory **134** (2005), no. 2, 267–280,
  doi:10.1016/j.jat.2005.02.009.
* A. Sinap and W. Van Assche, *Orthogonal matrix polynomials and applications*, J. Comput. Appl.
  Math. **66** (1996), no. 1–2, 27–52, doi:10.1016/0377-0427(95)00193-x.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, doi:10.1017/cbo9781107325982.
-/

public section
noncomputable section
open scoped Polynomial
open Matrix

namespace PaperLib.Matrix

section Helpers
private def polyProd {R : Type*} [Semiring R] (p q : R[X]) : (R × R)[X] :=
  p.sum (fun k a ↦ Polynomial.monomial k (a, 0)) + q.sum (fun k b ↦ Polynomial.monomial k (0, b))

private lemma coeff_sum_monomial {R S : Type*} [Semiring R] [Semiring S]
    (g : R → S) (hg : g 0 = 0) (p : R[X]) (n : ℕ) :
    (p.sum fun k a ↦ Polynomial.monomial k (g a)).coeff n = g (p.coeff n) := by
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hn, hg]

private lemma coeff_polyProd {R : Type*} [Semiring R] (p q : R[X]) (n : ℕ) :
    (polyProd p q).coeff n = (p.coeff n, q.coeff n) := by
  rw [polyProd, Polynomial.coeff_add, coeff_sum_monomial (·, (0 : R)) rfl,
    coeff_sum_monomial ((0 : R), ·) rfl]; simp

private def polyProdRingHom (R : Type*) [Semiring R] : R[X] × R[X] →+* (R × R)[X] where
  toFun pq := polyProd pq.1 pq.2
  map_one' := by
    ext n : 2
    rw [Prod.fst_one, Prod.snd_one, coeff_polyProd, Polynomial.coeff_one, Polynomial.coeff_one]
    split_ifs <;> rfl
  map_mul' x y := by
    ext n : 2
    rw [Prod.fst_mul, Prod.snd_mul, coeff_polyProd, Polynomial.coeff_mul,
      Polynomial.coeff_mul, Polynomial.coeff_mul]
    ext <;> simp [coeff_polyProd, Prod.fst_sum, Prod.snd_sum]
  map_zero' := by ext n : 2; simp [coeff_polyProd]
  map_add' x y := by ext n : 2; simp [coeff_polyProd]

private def polyLiftRingHom {R S : Type*} [Semiring R] [Semiring S]
    (f : R × R →+* S) : R[X] × R[X] →+* S[X] :=
  (Polynomial.mapRingHom f).comp (polyProdRingHom R)

private lemma derivative_polyProd {R : Type*} [Semiring R] (p q : R[X]) :
    Polynomial.derivative (polyProd p q) =
      polyProd (Polynomial.derivative p) (Polynomial.derivative q) := by
  ext n : 2; simp only [Polynomial.coeff_derivative, coeff_polyProd]; rfl

private lemma map_fst_polyProd {R : Type*} [Semiring R] (p q : R[X]) :
    (polyProd p q).map (RingHom.fst R R) = p := by ext n; simp [coeff_polyProd]

private lemma map_snd_polyProd {R : Type*} [Semiring R] (p q : R[X]) :
    (polyProd p q).map (RingHom.snd R R) = q := by ext n; simp [coeff_polyProd]

private lemma eval_map_polyProd {R S : Type*} [Semiring R] [Semiring S]
    (f : R × R →+* S) (p q : R[X]) (a b : R) :
    ((polyProd p q).map f).eval (f (a, b)) = f (p.eval a, q.eval b) := by
  have he : (polyProd p q).eval (a, b) = (p.eval a, q.eval b) := Prod.ext
    (by
      change (RingHom.fst R R) ((polyProd p q).eval (a, b)) = p.eval a
      rw [← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map, map_fst_polyProd]; rfl)
    (by
      change (RingHom.snd R R) ((polyProd p q).eval (a, b)) = q.eval b
      rw [← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map, map_snd_polyProd]; rfl)
  change ((polyProd p q).map f).eval₂ (RingHom.id _) (f (a, b)) = f (p.eval a, q.eval b)
  rw [Polynomial.eval₂_map, RingHom.id_comp, Polynomial.eval₂_at_apply, he]

private lemma natDegree_polyProd {R : Type*} [Semiring R] (p q : R[X]) :
    (polyProd p q).natDegree = max p.natDegree q.natDegree := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
    (max_le (by simpa [map_fst_polyProd] using (polyProd p q).natDegree_map_le (f := .fst R R))
      (by simpa [map_snd_polyProd] using (polyProd p q).natDegree_map_le (f := .snd R R)))
  rw [coeff_polyProd,
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hk),
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_right _ _) hk)]; rfl

private lemma monic_polyProd {R : Type*} [Semiring R] {p q : R[X]}
    (hp : p.Monic) (hq : q.Monic) (hdeg : p.natDegree = q.natDegree) : (polyProd p q).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_polyProd, hdeg, max_self, coeff_polyProd]
  have hp1 : p.coeff q.natDegree = 1 := hdeg ▸ hp
  have hq1 : q.coeff q.natDegree = 1 := hq
  rw [hp1, hq1]; rfl

private lemma deconstruct_aux {K M : Type*} [Field K] [CharZero K] [Ring M] [Algebra K M]
    {u u' d : M} (h : u' * u = (2 : K) • 1) :
    (2⁻¹ : K) • (u' * ((2⁻¹ : K) • (u * d * u')) * u) = d := by
  have hm : u' * (u * d * u') * u = (u' * u) * d * (u' * u) := by simp only [mul_assoc]
  rw [mul_smul_comm, smul_mul_assoc, smul_smul, hm, h, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, smul_smul, smul_smul]
  have h1 : (2⁻¹ * 2⁻¹ * 2 * 2 : K) = 1 := by field_simp
  rw [h1, one_smul]

private lemma eq_of_half_add_sub {K : Type*} [Field K] [CharZero K] {a₁ b₁ a₂ b₂ : K}
    (h₁ : 2⁻¹ * (a₁ + b₁) = 2⁻¹ * (a₂ + b₂)) (h₂ : 2⁻¹ * (a₁ - b₁) = 2⁻¹ * (a₂ - b₂)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : 2⁻¹ * (2 : K) * a₁ = 2⁻¹ * 2 * a₂ := by linear_combination h₁ + h₂
  have hb : 2⁻¹ * (2 : K) * b₁ = 2⁻¹ * 2 * b₂ := by linear_combination h₁ - h₂
  rw [inv_mul_cancel₀ two_ne_zero, one_mul, one_mul] at ha hb
  exact ⟨ha, hb⟩
end Helpers

/-! ### Section 1: `2 × 2` Scalar-Pair Berezanskii Transform (`Fin 2`) -/

section TransformFin2
/-- The `2 × 2` Berezanskii transform matrix `[[1, -1], [1, 1]]` over a ring `R`. -/
def berezanskiiTransform (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, -1], ![1, 1]]

/-- Definitional unfolding of `PaperLib.Matrix.berezanskiiTransform`. -/
theorem berezanskiiTransform_def (R : Type*) [Ring R] :
    berezanskiiTransform R = Matrix.of ![![1, -1], ![1, 1]] := by rfl

@[simp, grind =] theorem berezanskiiTransform_zero_zero (R : Type*) [Ring R] :
    berezanskiiTransform R 0 0 = 1 := by rfl

@[simp, grind =] theorem berezanskiiTransform_zero_one (R : Type*) [Ring R] :
    berezanskiiTransform R 0 1 = -1 := by rfl

@[simp, grind =] theorem berezanskiiTransform_one_zero (R : Type*) [Ring R] :
    berezanskiiTransform R 1 0 = 1 := by rfl

@[simp, grind =] theorem berezanskiiTransform_one_one (R : Type*) [Ring R] :
    berezanskiiTransform R 1 1 = 1 := by rfl

/-- Right scaled-orthogonality: `berezanskiiTransform R * (berezanskiiTransform R)ᵀ = 2 • 1`. -/
theorem berezanskiiTransform_mul_transpose (R : Type*) [Ring R] :
    berezanskiiTransform R * (berezanskiiTransform R)ᵀ = (2 : R) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]

/-- Left scaled-orthogonality: `(berezanskiiTransform R)ᵀ * berezanskiiTransform R = 2 • 1`. -/
theorem transpose_mul_berezanskiiTransform (R : Type*) [Ring R] :
    (berezanskiiTransform R)ᵀ * berezanskiiTransform R = (2 : R) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]

/-- Determinant of the `2 × 2` Berezanskii transform matrix over a commutative ring. -/
@[simp, grind =] theorem det_berezanskiiTransform (R : Type*) [CommRing R] :
    (berezanskiiTransform R).det = 2 := by
  rw [berezanskiiTransform_def, Matrix.det_fin_two]; norm_num

/-- Over a characteristic-zero field `K`, `berezanskiiTransform K` is a unit. -/
theorem isUnit_berezanskiiTransform (K : Type*) [Field K] [CharZero K] :
    IsUnit (berezanskiiTransform K) := (Matrix.isUnit_iff_isUnit_det _).mpr (by simp)

/-- Inverse of `berezanskiiTransform K`:
`(berezanskiiTransform K)⁻¹ = 2⁻¹ • (berezanskiiTransform K)ᵀ`. -/
theorem inv_berezanskiiTransform (K : Type*) [Field K] [CharZero K] :
    (berezanskiiTransform K)⁻¹ = (2⁻¹ : K) • (berezanskiiTransform K)ᵀ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, berezanskiiTransform_mul_transpose, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]
end TransformFin2

section ScalarPairField
variable {K : Type*} [Field K]
/-- The `2 × 2` Berezanskii matrix associated with scalars `a, b ∈ K`:
`2⁻¹ • [[a + b, a - b], [a - b, a + b]]`. -/
def berezanskiiPair (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  (2⁻¹ : K) • Matrix.of ![![a + b, a - b], ![a - b, a + b]]

/-- Definitional unfolding of `PaperLib.Matrix.berezanskiiPair`. -/
theorem berezanskiiPair_def (a b : K) :
    berezanskiiPair a b = (2⁻¹ : K) • Matrix.of ![![a + b, a - b], ![a - b, a + b]] := by rfl

@[simp, grind =] theorem berezanskiiPair_zero_zero (a b : K) :
    berezanskiiPair a b 0 0 = 2⁻¹ * (a + b) := by rfl

@[simp, grind =] theorem berezanskiiPair_zero_one (a b : K) :
    berezanskiiPair a b 0 1 = 2⁻¹ * (a - b) := by rfl

@[simp, grind =] theorem berezanskiiPair_one_zero (a b : K) :
    berezanskiiPair a b 1 0 = 2⁻¹ * (a - b) := by rfl

@[simp, grind =] theorem berezanskiiPair_one_one (a b : K) :
    berezanskiiPair a b 1 1 = 2⁻¹ * (a + b) := by rfl

@[grind =] theorem berezanskiiPair_zero : berezanskiiPair (0 : K) 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem berezanskiiPair_add (a₁ b₁ a₂ b₂ : K) :
    berezanskiiPair a₁ b₁ + berezanskiiPair a₂ b₂ = berezanskiiPair (a₁ + a₂) (b₁ + b₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp, grind =] theorem berezanskiiPair_sub (a₁ b₁ a₂ b₂ : K) :
    berezanskiiPair a₁ b₁ - berezanskiiPair a₂ b₂ = berezanskiiPair (a₁ - a₂) (b₁ - b₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp, grind =] theorem berezanskiiPair_neg (a b : K) :
    -berezanskiiPair a b = berezanskiiPair (-a) (-b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp, grind =] theorem berezanskiiPair_smul (c a b : K) :
    c • berezanskiiPair a b = berezanskiiPair (c * a) (c * b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp, grind =] theorem transpose_berezanskiiPair (a b : K) :
    (berezanskiiPair a b)ᵀ = berezanskiiPair a b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

section CharZero
variable [CharZero K]
@[simp, grind =] theorem berezanskiiPair_self (a : K) : berezanskiiPair a a = a • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [← two_mul]

@[grind =] theorem berezanskiiPair_one : berezanskiiPair (1 : K) 1 = 1 := by simp

@[simp, grind =] theorem berezanskiiPair_mul (a₁ b₁ a₂ b₂ : K) :
    berezanskiiPair a₁ b₁ * berezanskiiPair a₂ b₂ = berezanskiiPair (a₁ * a₂) (b₁ * b₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
      berezanskiiPair_zero_zero, berezanskiiPair_zero_one, berezanskiiPair_one_zero,
      berezanskiiPair_one_one] <;> field_simp <;> ring

@[simp, grind =] theorem berezanskiiPair_pow (a b : K) (n : ℕ) :
    berezanskiiPair a b ^ n = berezanskiiPair (a ^ n) (b ^ n) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, berezanskiiPair_mul]

variable (K) in
/-- Bundled `K`-algebra homomorphism `K × K →ₐ[K] Matrix (Fin 2) (Fin 2) K` given by
`PaperLib.Matrix.berezanskiiPair`. -/
def berezanskiiPairAlgHom : K × K →ₐ[K] Matrix (Fin 2) (Fin 2) K where
  toFun x := berezanskiiPair x.1 x.2
  map_one' := berezanskiiPair_one
  map_mul' x y := (berezanskiiPair_mul x.1 x.2 y.1 y.2).symm
  map_zero' := berezanskiiPair_zero
  map_add' x y := (berezanskiiPair_add x.1 x.2 y.1 y.2).symm
  commutes' c := by
    change berezanskiiPair c c = algebraMap K (Matrix (Fin 2) (Fin 2) K) c
    rw [berezanskiiPair_self, Algebra.algebraMap_eq_smul_one]

@[simp, grind =] theorem berezanskiiPairAlgHom_apply (x : K × K) :
    berezanskiiPairAlgHom K x = berezanskiiPair x.1 x.2 := by rfl

/-- Orthogonal-similarity construction of `berezanskiiPair a b` from `Matrix.diagonal ![a, b]`. -/
theorem conj_berezanskiiTransform_diagonal (a b : K) :
    (2⁻¹ : K) • (berezanskiiTransform K * Matrix.diagonal ![a, b] *
      (berezanskiiTransform K)ᵀ) = berezanskiiPair a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] <;> ring

/-- Deconstruction of `berezanskiiPair a b` back to `Matrix.diagonal ![a, b]`. -/
theorem deconstruct_berezanskiiPair (a b : K) :
    (2⁻¹ : K) • ((berezanskiiTransform K)ᵀ * berezanskiiPair a b *
      berezanskiiTransform K) = Matrix.diagonal ![a, b] := by
  rw [← conj_berezanskiiTransform_diagonal]
  exact deconstruct_aux (transpose_mul_berezanskiiTransform K)

@[simp, grind =] theorem berezanskiiPair_inj {a₁ b₁ a₂ b₂ : K} :
    berezanskiiPair a₁ b₁ = berezanskiiPair a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ eq_of_half_add_sub (congrFun (congrFun h 0) 0) (congrFun (congrFun h 0) 1),
    fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩

@[simp, grind =] theorem berezanskiiPair_eq_zero_iff {a b : K} :
    berezanskiiPair a b = 0 ↔ a = 0 ∧ b = 0 := by rw [← berezanskiiPair_zero, berezanskiiPair_inj]

/-- Determinant of `berezanskiiPair a b`: `(berezanskiiPair a b).det = a * b`. -/
@[simp, grind =] theorem det_berezanskiiPair (a b : K) : (berezanskiiPair a b).det = a * b := by
  rw [berezanskiiPair_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one]; field_simp; ring

/-- Invertibility characterization for `berezanskiiPair a b`. -/
@[simp, grind =] theorem isUnit_berezanskiiPair_iff {a b : K} :
    IsUnit (berezanskiiPair a b) ↔ a ≠ 0 ∧ b ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_berezanskiiPair, IsUnit.mul_iff, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero]

/-- Inverse of `berezanskiiPair a b` when `a ≠ 0` and `b ≠ 0`. -/
theorem inv_berezanskiiPair {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (berezanskiiPair a b)⁻¹ = berezanskiiPair a⁻¹ b⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [berezanskiiPair_mul, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, berezanskiiPair_one]

/-- Lift of scalar polynomials `p, q ∈ K[X]` to `(Matrix (Fin 2) (Fin 2) K)[X]` with `k`-th
coefficient `berezanskiiPair (p.coeff k) (q.coeff k)`. -/
def berezanskiiPolyPair (p q : K[X]) : (Matrix (Fin 2) (Fin 2) K)[X] :=
  (polyProd p q).map (berezanskiiPairAlgHom K).toRingHom

/-- Definitional characterization of `berezanskiiPolyPair`. -/
theorem berezanskiiPolyPair_def (p q : K[X]) :
    berezanskiiPolyPair p q = (p.sum (fun k a ↦ Polynomial.monomial k (a, (0 : K))) +
      q.sum (fun k b ↦ Polynomial.monomial k ((0 : K), b))).map
      (berezanskiiPairAlgHom K).toRingHom := by rfl

/-- Coefficient evaluation of `berezanskiiPolyPair p q`. -/
@[simp, grind =] theorem coeff_berezanskiiPolyPair (p q : K[X]) (k : ℕ) :
    (berezanskiiPolyPair p q).coeff k = berezanskiiPair (p.coeff k) (q.coeff k) := by
  rw [berezanskiiPolyPair, Polynomial.coeff_map, coeff_polyProd]; rfl

@[simp, grind =] theorem berezanskiiPolyPair_zero : berezanskiiPolyPair (0 : K[X]) 0 = 0 :=
  (polyLiftRingHom (berezanskiiPairAlgHom K).toRingHom).map_zero

@[simp, grind =] theorem berezanskiiPolyPair_one : berezanskiiPolyPair (1 : K[X]) 1 = 1 :=
  (polyLiftRingHom (berezanskiiPairAlgHom K).toRingHom).map_one

@[simp, grind =] theorem berezanskiiPolyPair_add (p₁ q₁ p₂ q₂ : K[X]) :
    berezanskiiPolyPair p₁ q₁ + berezanskiiPolyPair p₂ q₂ =
      berezanskiiPolyPair (p₁ + p₂) (q₁ + q₂) :=
  ((polyLiftRingHom (berezanskiiPairAlgHom K).toRingHom).map_add (p₁, q₁) (p₂, q₂)).symm

@[simp, grind =] theorem berezanskiiPolyPair_sub (p₁ q₁ p₂ q₂ : K[X]) :
    berezanskiiPolyPair p₁ q₁ - berezanskiiPolyPair p₂ q₂ =
      berezanskiiPolyPair (p₁ - p₂) (q₁ - q₂) :=
  ((polyLiftRingHom (berezanskiiPairAlgHom K).toRingHom).map_sub (p₁, q₁) (p₂, q₂)).symm

@[simp, grind =] theorem berezanskiiPolyPair_neg (p q : K[X]) :
    -berezanskiiPolyPair p q = berezanskiiPolyPair (-p) (-q) :=
  ((polyLiftRingHom (berezanskiiPairAlgHom K).toRingHom).map_neg (p, q)).symm

@[simp, grind =] theorem berezanskiiPolyPair_mul (p₁ q₁ p₂ q₂ : K[X]) :
    berezanskiiPolyPair p₁ q₁ * berezanskiiPolyPair p₂ q₂ =
      berezanskiiPolyPair (p₁ * p₂) (q₁ * q₂) :=
  ((polyLiftRingHom (berezanskiiPairAlgHom K).toRingHom).map_mul (p₁, q₁) (p₂, q₂)).symm

/-- Formal derivative of `berezanskiiPolyPair p q`. -/
@[simp, grind =] theorem derivative_berezanskiiPolyPair (p q : K[X]) :
    Polynomial.derivative (berezanskiiPolyPair p q) =
      berezanskiiPolyPair (Polynomial.derivative p) (Polynomial.derivative q) := by
  rw [berezanskiiPolyPair, Polynomial.derivative_map, derivative_polyProd, berezanskiiPolyPair]

/-- Exact `natDegree` of `berezanskiiPolyPair p q` for arbitrary `p, q ∈ K[X]`. -/
theorem natDegree_berezanskiiPolyPair_eq_max (p q : K[X]) :
    (berezanskiiPolyPair p q).natDegree = max p.natDegree q.natDegree := by
  have hinj : Function.Injective (berezanskiiPairAlgHom K).toRingHom := fun x y h ↦
    Prod.ext (berezanskiiPair_inj.mp h).1 (berezanskiiPair_inj.mp h).2
  rw [berezanskiiPolyPair, Polynomial.natDegree_map_eq_of_injective hinj, natDegree_polyProd]

/-- When `p` and `q` both have degree `n`, `berezanskiiPolyPair p q` has degree `n`. -/
theorem natDegree_berezanskiiPolyPair {p q : K[X]} {n : ℕ}
    (hpn : p.natDegree = n) (hqn : q.natDegree = n) : (berezanskiiPolyPair p q).natDegree = n := by
  rw [natDegree_berezanskiiPolyPair_eq_max, hpn, hqn, max_self]

/-- Monicity of `berezanskiiPolyPair p q` when `p` and `q` are monic of equal degree. -/
theorem monic_berezanskiiPolyPair {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (hdeg : p.natDegree = q.natDegree) : (berezanskiiPolyPair p q).Monic :=
  (monic_polyProd hp hq hdeg).map (berezanskiiPairAlgHom K).toRingHom

/-- Evaluation of `berezanskiiPolyPair p q` at `berezanskiiPair a b`. -/
@[simp, grind =] theorem eval_berezanskiiPolyPair (p q : K[X]) (a b : K) :
    (berezanskiiPolyPair p q).eval (berezanskiiPair a b) = berezanskiiPair (p.eval a) (q.eval b) :=
  eval_map_polyProd (berezanskiiPairAlgHom K).toRingHom p q a b

@[simp, grind =] theorem eval_berezanskiiPolyPair_smul_one (p q : K[X]) (z : K) :
    (berezanskiiPolyPair p q).eval (z • 1) = berezanskiiPair (p.eval z) (q.eval z) := by
  rw [← berezanskiiPair_self z, eval_berezanskiiPolyPair]

/-- Evaluation of `berezanskiiPolyPair p q` at the scalar matrix `Matrix.scalar (Fin 2) z`. -/
theorem eval_berezanskiiPolyPair_scalar (p q : K[X]) (z : K) :
    (berezanskiiPolyPair p q).eval (Matrix.scalar (Fin 2) z) =
      berezanskiiPair (p.eval z) (q.eval z) := by
  have hsc : Matrix.scalar (Fin 2) z = z • 1 := by rw [← Algebra.algebraMap_eq_smul_one]; rfl
  rw [hsc, eval_berezanskiiPolyPair_smul_one]

/-- Degree-zero Chebyshev Berezanskii identity for `(V_0, W_0)`. -/
theorem berezanskiiPair_eval_monicChebyshevV_zero (x : K) :
    berezanskiiPair ((Polynomial.Chebyshev.monicChebyshevV K 0).eval x)
      ((Polynomial.Chebyshev.monicChebyshevW K 0).eval x) = 1 := by simp

/-- Degree-zero Chebyshev Berezanskii identity for `(W_0, V_0)`. -/
theorem berezanskiiPair_eval_monicChebyshevW_zero (x : K) :
    berezanskiiPair ((Polynomial.Chebyshev.monicChebyshevW K 0).eval x)
      ((Polynomial.Chebyshev.monicChebyshevV K 0).eval x) = 1 := by simp

private lemma berezanskiiPair_mul_add_sub (c u v : K) :
    berezanskiiPair (c * (u + v)) (c * (u - v)) = c • Matrix.of ![![u, v], ![v, u]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- Chebyshev Berezanskii identity for `(monicChebyshevV K (n + 1), monicChebyshevW K (n + 1))`
in terms of second-kind Chebyshev polynomials `U_{n + 1}` and `-U_n`. -/
theorem berezanskiiPair_eval_monicChebyshevV_monicChebyshevW_succ (n : ℕ) (x : K) :
    berezanskiiPair ((Polynomial.Chebyshev.monicChebyshevV K (n + 1)).eval x)
      ((Polynomial.Chebyshev.monicChebyshevW K (n + 1)).eval x) =
      (2⁻¹ : K) ^ (n + 1) • Matrix.of
        ![![(Polynomial.Chebyshev.U K (n + 1)).eval x, -(Polynomial.Chebyshev.U K n).eval x],
          ![-(Polynomial.Chebyshev.U K n).eval x, (Polynomial.Chebyshev.U K (n + 1)).eval x]] := by
  rw [Polynomial.Chebyshev.monicChebyshevV_def, Polynomial.Chebyshev.monicChebyshevW_def,
    Polynomial.Chebyshev.V_eq_U_sub, Polynomial.Chebyshev.W_eq_U_add]
  simpa [sub_eq_add_neg, inv_pow] using berezanskiiPair_mul_add_sub ((2⁻¹ : K) ^ (n + 1))
    ((Polynomial.Chebyshev.U K (n + 1)).eval x) (-(Polynomial.Chebyshev.U K n).eval x)

/-- Chebyshev Berezanskii identity for the swapped pair
`(monicChebyshevW K (n + 1), monicChebyshevV K (n + 1))`, giving `+U_n(x)` off the diagonal. -/
theorem berezanskiiPair_eval_monicChebyshevW_monicChebyshevV_succ (n : ℕ) (x : K) :
    berezanskiiPair ((Polynomial.Chebyshev.monicChebyshevW K (n + 1)).eval x)
      ((Polynomial.Chebyshev.monicChebyshevV K (n + 1)).eval x) =
      (2⁻¹ : K) ^ (n + 1) • Matrix.of
        ![![(Polynomial.Chebyshev.U K (n + 1)).eval x, (Polynomial.Chebyshev.U K n).eval x],
          ![(Polynomial.Chebyshev.U K n).eval x, (Polynomial.Chebyshev.U K (n + 1)).eval x]] := by
  rw [Polynomial.Chebyshev.monicChebyshevV_def, Polynomial.Chebyshev.monicChebyshevW_def,
    Polynomial.Chebyshev.V_eq_U_sub, Polynomial.Chebyshev.W_eq_U_add]
  simpa [inv_pow] using berezanskiiPair_mul_add_sub ((2⁻¹ : K) ^ (n + 1))
    ((Polynomial.Chebyshev.U K (n + 1)).eval x) ((Polynomial.Chebyshev.U K n).eval x)

/-- General second-order matrix ODE intertwining (additive form). -/
theorem berezanskiiPair_ode_add {φ a₁ a₂ lam f₀ f₁ f₂ g₀ g₁ g₂ : K}
    (hf : φ * f₂ + a₁ * f₁ + lam * f₀ = 0) (hg : φ * g₂ + a₂ * g₁ + lam * g₀ = 0) :
    φ • berezanskiiPair f₂ g₂ + berezanskiiPair f₁ g₁ * berezanskiiPair a₁ a₂ +
      lam • berezanskiiPair f₀ g₀ = 0 := by
  simp only [berezanskiiPair_smul, berezanskiiPair_mul, berezanskiiPair_add]
  rw [mul_comm f₁ a₁, mul_comm g₁ a₂, hf, hg, berezanskiiPair_zero]

/-- General second-order matrix ODE intertwining (subtracted form). -/
theorem berezanskiiPair_ode_sub {φ a₁ a₂ lam f₀ f₁ f₂ g₀ g₁ g₂ : K}
    (hf : φ * f₂ - a₁ * f₁ = -lam * f₀) (hg : φ * g₂ - a₂ * g₁ = -lam * g₀) :
    φ • berezanskiiPair f₂ g₂ - berezanskiiPair f₁ g₁ * berezanskiiPair a₁ a₂ =
      (-lam) • berezanskiiPair f₀ g₀ := by
  simp only [berezanskiiPair_smul, berezanskiiPair_mul, berezanskiiPair_sub]
  rw [mul_comm f₁ a₁, mul_comm g₁ a₂, hf, hg]
end CharZero
end ScalarPairField

/-! ### Section 2: Analytic Differentiation and ODE Intertwining (`[RCLike 𝕜]`) -/

section Analytic
variable {𝕜 : Type*} [RCLike 𝕜]
/-- Entrywise `HasDerivAt` for `z ↦ berezanskiiPair (f z) (g z) i j`. -/
theorem hasDerivAt_berezanskiiPair_apply {f g : 𝕜 → 𝕜} {f' g' z : 𝕜}
    (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (i j : Fin 2) :
    HasDerivAt (fun w ↦ berezanskiiPair (f w) (g w) i j) (berezanskiiPair f' g' i j) z := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, berezanskiiPair_zero_zero,
      berezanskiiPair_zero_one, berezanskiiPair_one_zero, berezanskiiPair_one_one]
  · exact (hf.add hg).const_mul (2⁻¹ : 𝕜)
  · exact (hf.sub hg).const_mul (2⁻¹ : 𝕜)
  · exact (hf.sub hg).const_mul (2⁻¹ : 𝕜)
  · exact (hf.add hg).const_mul (2⁻¹ : 𝕜)

/-- Entrywise first derivative `deriv` for `z ↦ berezanskiiPair (f z) (g z) i j`. -/
theorem deriv_berezanskiiPair_apply {f g : 𝕜 → 𝕜} {z : 𝕜}
    (hf : DifferentiableAt 𝕜 f z) (hg : DifferentiableAt 𝕜 g z) (i j : Fin 2) :
    deriv (fun w ↦ berezanskiiPair (f w) (g w) i j) z =
      berezanskiiPair (deriv f z) (deriv g z) i j :=
  (hasDerivAt_berezanskiiPair_apply hf.hasDerivAt hg.hasDerivAt i j).deriv

private lemma iteratedDeriv_two_eq (h : 𝕜 → 𝕜) : iteratedDeriv 2 h = deriv (deriv h) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- Entrywise second derivative `iteratedDeriv 2` for `z ↦ berezanskiiPair (f z) (g z) i j` on an
open set `U : Set 𝕜`. -/
theorem iteratedDeriv_two_berezanskiiPair_apply_of_isOpen {f g : 𝕜 → 𝕜} {U : Set 𝕜} {z : 𝕜}
    (hU : IsOpen U) (hz : z ∈ U)
    (hf : DifferentiableOn 𝕜 f U) (hf' : DifferentiableAt 𝕜 (deriv f) z)
    (hg : DifferentiableOn 𝕜 g U) (hg' : DifferentiableAt 𝕜 (deriv g) z) (i j : Fin 2) :
    iteratedDeriv 2 (fun w ↦ berezanskiiPair (f w) (g w) i j) z =
      berezanskiiPair (iteratedDeriv 2 f z) (iteratedDeriv 2 g z) i j := by
  rw [iteratedDeriv_two_eq, iteratedDeriv_two_eq f, iteratedDeriv_two_eq g]
  have heq : (fun w ↦ deriv (fun u ↦ berezanskiiPair (f u) (g u) i j) w) =ᶠ[nhds z]
      fun w ↦ berezanskiiPair (deriv f w) (deriv g w) i j := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact deriv_berezanskiiPair_apply (hf.differentiableAt (hU.mem_nhds hw))
      (hg.differentiableAt (hU.mem_nhds hw)) i j
  rw [heq.deriv_eq, deriv_berezanskiiPair_apply hf' hg' i j]

/-- Entrywise second derivative `iteratedDeriv 2` for `C^2` functions on an open set `U : Set 𝕜`. -/
theorem iteratedDeriv_two_berezanskiiPair_apply_of_contDiffOn {f g : 𝕜 → 𝕜} {U : Set 𝕜} {z : 𝕜}
    (hU : IsOpen U) (hz : z ∈ U)
    (hf : ContDiffOn 𝕜 2 f U) (hg : ContDiffOn 𝕜 2 g U) (i j : Fin 2) :
    iteratedDeriv 2 (fun w ↦ berezanskiiPair (f w) (g w) i j) z =
      berezanskiiPair (iteratedDeriv 2 f z) (iteratedDeriv 2 g z) i j := by
  have hdf : DifferentiableOn 𝕜 (deriv f) U :=
    (hf.differentiableOn_iteratedDerivWithin (m := 1) (by decide) hU.uniqueDiffOn).congr
      fun w hw ↦ by rw [iteratedDerivWithin_of_isOpen hU hw, iteratedDeriv_one]
  have hdg : DifferentiableOn 𝕜 (deriv g) U :=
    (hg.differentiableOn_iteratedDerivWithin (m := 1) (by decide) hU.uniqueDiffOn).congr
      fun w hw ↦ by rw [iteratedDerivWithin_of_isOpen hU hw, iteratedDeriv_one]
  exact iteratedDeriv_two_berezanskiiPair_apply_of_isOpen hU hz
    (hf.differentiableOn (by decide)) (hdf.differentiableAt (hU.mem_nhds hz))
    (hg.differentiableOn (by decide)) (hdg.differentiableAt (hU.mem_nhds hz)) i j

/-- Entrywise second derivative `iteratedDeriv 2` for globally `C^2` functions `f, g : 𝕜 → 𝕜`. -/
theorem iteratedDeriv_two_berezanskiiPair_apply {f g : 𝕜 → 𝕜}
    (hf : ContDiff 𝕜 2 f) (hg : ContDiff 𝕜 2 g) (z : 𝕜) (i j : Fin 2) :
    iteratedDeriv 2 (fun w ↦ berezanskiiPair (f w) (g w) i j) z =
      berezanskiiPair (iteratedDeriv 2 f z) (iteratedDeriv 2 g z) i j :=
  iteratedDeriv_two_berezanskiiPair_apply_of_contDiffOn isOpen_univ (Set.mem_univ z)
    hf.contDiffOn hg.contDiffOn i j

private lemma matrix_deriv_of_contDiffOn {f g : 𝕜 → 𝕜} {U : Set 𝕜} {z : 𝕜}
    (hU : IsOpen U) (hz : z ∈ U) (hf : ContDiffOn 𝕜 2 f U) (hg : ContDiffOn 𝕜 2 g U) :
    Matrix.of (fun i j ↦ deriv (fun w ↦ berezanskiiPair (f w) (g w) i j) z) =
      berezanskiiPair (deriv f z) (deriv g z) ∧
    Matrix.of (fun i j ↦ iteratedDeriv 2 (fun w ↦ berezanskiiPair (f w) (g w) i j) z) =
      berezanskiiPair (iteratedDeriv 2 f z) (iteratedDeriv 2 g z) :=
  ⟨Matrix.ext fun i j ↦ deriv_berezanskiiPair_apply
      ((hf.differentiableOn (by decide)).differentiableAt (hU.mem_nhds hz))
      ((hg.differentiableOn (by decide)).differentiableAt (hU.mem_nhds hz)) i j,
    Matrix.ext fun i j ↦ iteratedDeriv_two_berezanskiiPair_apply_of_contDiffOn hU hz hf hg i j⟩

/-- Analytic second-order matrix ODE intertwining (additive form) on an open set `U : Set 𝕜`. -/
theorem berezanskiiPair_iteratedDeriv_ode_add {φ a₁ a₂ f g : 𝕜 → 𝕜} {lam z : 𝕜} {U : Set 𝕜}
    (hU : IsOpen U) (hz : z ∈ U) (hf : ContDiffOn 𝕜 2 f U) (hg : ContDiffOn 𝕜 2 g U)
    (hode_f : φ z * iteratedDeriv 2 f z + a₁ z * deriv f z + lam * f z = 0)
    (hode_g : φ z * iteratedDeriv 2 g z + a₂ z * deriv g z + lam * g z = 0) :
    φ z • Matrix.of (fun i j ↦ iteratedDeriv 2 (fun w ↦ berezanskiiPair (f w) (g w) i j) z) +
      Matrix.of (fun i j ↦ deriv (fun w ↦ berezanskiiPair (f w) (g w) i j) z) *
        berezanskiiPair (a₁ z) (a₂ z) + lam • berezanskiiPair (f z) (g z) = 0 := by
  obtain ⟨hd, hd2⟩ := matrix_deriv_of_contDiffOn hU hz hf hg
  rw [hd, hd2]; exact berezanskiiPair_ode_add hode_f hode_g

/-- Analytic second-order matrix ODE intertwining (subtracted form) on an open set `U : Set 𝕜`. -/
theorem berezanskiiPair_iteratedDeriv_ode_sub {φ a₁ a₂ f g : 𝕜 → 𝕜} {lam z : 𝕜} {U : Set 𝕜}
    (hU : IsOpen U) (hz : z ∈ U) (hf : ContDiffOn 𝕜 2 f U) (hg : ContDiffOn 𝕜 2 g U)
    (hode_f : φ z * iteratedDeriv 2 f z - a₁ z * deriv f z = -lam * f z)
    (hode_g : φ z * iteratedDeriv 2 g z - a₂ z * deriv g z = -lam * g z) :
    φ z • Matrix.of (fun i j ↦ iteratedDeriv 2 (fun w ↦ berezanskiiPair (f w) (g w) i j) z) -
      Matrix.of (fun i j ↦ deriv (fun w ↦ berezanskiiPair (f w) (g w) i j) z) *
        berezanskiiPair (a₁ z) (a₂ z) = (-lam) • berezanskiiPair (f z) (g z) := by
  obtain ⟨hd, hd2⟩ := matrix_deriv_of_contDiffOn hU hz hf hg
  rw [hd, hd2]; exact berezanskiiPair_ode_sub hode_f hode_g
end Analytic

/-! ### Section 3: General `2N × 2N` Block Berezanskii Transform (`ι ⊕ ι`) -/

section BlockTransform
/-- The `2N × 2N` block Berezanskii transform matrix `fromBlocks 1 (-1) 1 1` on `ι ⊕ ι`. -/
def berezanskiiBlockTransform (ι R : Type*) [DecidableEq ι] [Ring R] :
    Matrix (ι ⊕ ι) (ι ⊕ ι) R := Matrix.fromBlocks 1 (-1) 1 1

/-- Definitional unfolding of `PaperLib.Matrix.berezanskiiBlockTransform`. -/
theorem berezanskiiBlockTransform_def (ι R : Type*) [DecidableEq ι] [Ring R] :
    berezanskiiBlockTransform ι R = Matrix.fromBlocks 1 (-1) 1 1 := by rfl

@[simp, grind =] theorem berezanskiiBlockTransform_inl_inl (ι R : Type*) [DecidableEq ι] [Ring R]
    (i j : ι) :
    berezanskiiBlockTransform ι R (Sum.inl i) (Sum.inl j) = (1 : Matrix ι ι R) i j := by rfl

@[simp, grind =] theorem berezanskiiBlockTransform_inl_inr (ι R : Type*) [DecidableEq ι] [Ring R]
    (i j : ι) :
    berezanskiiBlockTransform ι R (Sum.inl i) (Sum.inr j) = -(1 : Matrix ι ι R) i j := by rfl

@[simp, grind =] theorem berezanskiiBlockTransform_inr_inl (ι R : Type*) [DecidableEq ι] [Ring R]
    (i j : ι) :
    berezanskiiBlockTransform ι R (Sum.inr i) (Sum.inl j) = (1 : Matrix ι ι R) i j := by rfl

@[simp, grind =] theorem berezanskiiBlockTransform_inr_inr (ι R : Type*) [DecidableEq ι] [Ring R]
    (i j : ι) :
    berezanskiiBlockTransform ι R (Sum.inr i) (Sum.inr j) = (1 : Matrix ι ι R) i j := by rfl

/-- Right scaled-orthogonality of `berezanskiiBlockTransform`. -/
theorem berezanskiiBlockTransform_mul_transpose (ι R : Type*) [Fintype ι] [DecidableEq ι] [Ring R] :
    berezanskiiBlockTransform ι R * (berezanskiiBlockTransform ι R)ᵀ = (2 : R) • 1 := by
  rw [berezanskiiBlockTransform_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_neg, Matrix.mul_one, Matrix.mul_neg, neg_neg,
    add_neg_cancel, ← two_smul R (1 : Matrix ι ι R)]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]

/-- Left scaled-orthogonality of `berezanskiiBlockTransform`. -/
theorem transpose_mul_berezanskiiBlockTransform (ι R : Type*) [Fintype ι] [DecidableEq ι] [Ring R] :
    (berezanskiiBlockTransform ι R)ᵀ * berezanskiiBlockTransform ι R = (2 : R) • 1 := by
  rw [berezanskiiBlockTransform_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_neg, Matrix.mul_one, Matrix.mul_neg, neg_neg,
    neg_add_cancel, ← two_smul R (1 : Matrix ι ι R)]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]

/-- Determinant of `berezanskiiBlockTransform ι R`: `2 ^ Fintype.card ι`. -/
@[simp, grind =] theorem det_berezanskiiBlockTransform (ι R : Type*) [Fintype ι] [DecidableEq ι]
    [CommRing R] : (berezanskiiBlockTransform ι R).det = 2 ^ Fintype.card ι := by
  rw [berezanskiiBlockTransform_def, Matrix.det_fromBlocks_one₁₁]
  simp only [Matrix.one_mul, sub_neg_eq_add, ← two_smul R (1 : Matrix ι ι R), Matrix.det_smul,
    Matrix.det_one, mul_one]

/-- Over a characteristic-zero field `K`, `berezanskiiBlockTransform ι K` is a unit. -/
theorem isUnit_berezanskiiBlockTransform (ι K : Type*) [Fintype ι] [DecidableEq ι]
    [Field K] [CharZero K] : IsUnit (berezanskiiBlockTransform ι K) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by simp)

/-- Inverse of `berezanskiiBlockTransform ι K`. -/
theorem inv_berezanskiiBlockTransform (ι K : Type*) [Fintype ι] [DecidableEq ι]
    [Field K] [CharZero K] :
    (berezanskiiBlockTransform ι K)⁻¹ = (2⁻¹ : K) • (berezanskiiBlockTransform ι K)ᵀ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, berezanskiiBlockTransform_mul_transpose, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]
end BlockTransform

section BlockPairField
variable {ι K : Type*} [Field K]
/-- The `2N × 2N` block Berezanskii matrix associated with `A, B : Matrix ι ι K`:
`2⁻¹ • fromBlocks (A + B) (A - B) (A - B) (A + B)`. -/
def berezanskiiBlock (A B : Matrix ι ι K) : Matrix (ι ⊕ ι) (ι ⊕ ι) K :=
  (2⁻¹ : K) • Matrix.fromBlocks (A + B) (A - B) (A - B) (A + B)

/-- Definitional unfolding of `PaperLib.Matrix.berezanskiiBlock`. -/
theorem berezanskiiBlock_def (A B : Matrix ι ι K) :
    berezanskiiBlock A B = (2⁻¹ : K) • Matrix.fromBlocks (A + B) (A - B) (A - B) (A + B) := by rfl

@[simp, grind =] theorem berezanskiiBlock_inl_inl (A B : Matrix ι ι K) (i j : ι) :
    berezanskiiBlock A B (Sum.inl i) (Sum.inl j) = 2⁻¹ * (A i j + B i j) := by rfl

@[simp, grind =] theorem berezanskiiBlock_inl_inr (A B : Matrix ι ι K) (i j : ι) :
    berezanskiiBlock A B (Sum.inl i) (Sum.inr j) = 2⁻¹ * (A i j - B i j) := by rfl

@[simp, grind =] theorem berezanskiiBlock_inr_inl (A B : Matrix ι ι K) (i j : ι) :
    berezanskiiBlock A B (Sum.inr i) (Sum.inl j) = 2⁻¹ * (A i j - B i j) := by rfl

@[simp, grind =] theorem berezanskiiBlock_inr_inr (A B : Matrix ι ι K) (i j : ι) :
    berezanskiiBlock A B (Sum.inr i) (Sum.inr j) = 2⁻¹ * (A i j + B i j) := by rfl

@[grind =] theorem berezanskiiBlock_zero : berezanskiiBlock (0 : Matrix ι ι K) 0 = 0 := by
  simp [berezanskiiBlock_def, Matrix.fromBlocks_zero]

@[simp, grind =] theorem berezanskiiBlock_add (A₁ B₁ A₂ B₂ : Matrix ι ι K) :
    berezanskiiBlock A₁ B₁ + berezanskiiBlock A₂ B₂ = berezanskiiBlock (A₁ + A₂) (B₁ + B₂) := by
  rw [berezanskiiBlock_def, berezanskiiBlock_def, berezanskiiBlock_def, ← smul_add,
    Matrix.fromBlocks_add]; congr 2 <;> abel

@[simp, grind =] theorem berezanskiiBlock_neg (A B : Matrix ι ι K) :
    -berezanskiiBlock A B = berezanskiiBlock (-A) (-B) := by
  rw [berezanskiiBlock_def, berezanskiiBlock_def, ← smul_neg, Matrix.fromBlocks_neg]
  congr 2 <;> abel

@[simp, grind =] theorem berezanskiiBlock_sub (A₁ B₁ A₂ B₂ : Matrix ι ι K) :
    berezanskiiBlock A₁ B₁ - berezanskiiBlock A₂ B₂ = berezanskiiBlock (A₁ - A₂) (B₁ - B₂) := by
  rw [sub_eq_add_neg, berezanskiiBlock_neg, berezanskiiBlock_add, ← sub_eq_add_neg,
    ← sub_eq_add_neg]

@[simp, grind =] theorem berezanskiiBlock_smul (c : K) (A B : Matrix ι ι K) :
    c • berezanskiiBlock A B = berezanskiiBlock (c • A) (c • B) := by
  rw [berezanskiiBlock_def, berezanskiiBlock_def, smul_comm c (2⁻¹ : K), Matrix.fromBlocks_smul]
  congr 2 <;> simp [smul_add, smul_sub]

@[simp, grind =] theorem transpose_berezanskiiBlock (A B : Matrix ι ι K) :
    (berezanskiiBlock A B)ᵀ = berezanskiiBlock Aᵀ Bᵀ := by
  rw [berezanskiiBlock_def, berezanskiiBlock_def, Matrix.transpose_smul,
    Matrix.fromBlocks_transpose, Matrix.transpose_add, Matrix.transpose_sub]

/-- Orthogonal-similarity construction of `berezanskiiBlock A B` from `fromBlocks A 0 0 B`. -/
theorem conj_berezanskiiBlockTransform_fromBlocks [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι K) :
    (2⁻¹ : K) • (berezanskiiBlockTransform ι K * Matrix.fromBlocks A 0 0 B *
      (berezanskiiBlockTransform ι K)ᵀ) = berezanskiiBlock A B := by
  rw [berezanskiiBlockTransform_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, berezanskiiBlock_def]; simp [sub_eq_add_neg]

section BlockCharZero
variable [CharZero K]
@[simp, grind =] theorem berezanskiiBlock_self (A : Matrix ι ι K) :
    berezanskiiBlock A A = Matrix.fromBlocks A 0 0 A := by
  rw [berezanskiiBlock_def, sub_self, ← two_smul K A, Matrix.fromBlocks_smul, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul, smul_zero]

@[grind =] theorem berezanskiiBlock_one [DecidableEq ι] :
    berezanskiiBlock (1 : Matrix ι ι K) 1 = 1 := by
  rw [berezanskiiBlock_self, Matrix.fromBlocks_one]

@[simp, grind =] theorem berezanskiiBlock_inj {A₁ B₁ A₂ B₂ : Matrix ι ι K} :
    berezanskiiBlock A₁ B₁ = berezanskiiBlock A₂ B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ :=
  ⟨fun h ↦ ⟨Matrix.ext fun i j ↦ (eq_of_half_add_sub (congrFun (congrFun h (.inl i)) (.inl j))
      (congrFun (congrFun h (.inl i)) (.inr j))).1,
    Matrix.ext fun i j ↦ (eq_of_half_add_sub (congrFun (congrFun h (.inl i)) (.inl j))
      (congrFun (congrFun h (.inl i)) (.inr j))).2⟩, fun ⟨hA, hB⟩ ↦ by rw [hA, hB]⟩

@[simp, grind =] theorem berezanskiiBlock_eq_zero_iff {A B : Matrix ι ι K} :
    berezanskiiBlock A B = 0 ↔ A = 0 ∧ B = 0 := by
  rw [← berezanskiiBlock_zero, berezanskiiBlock_inj]

@[simp, grind =] theorem berezanskiiBlock_mul [Fintype ι] (A₁ B₁ A₂ B₂ : Matrix ι ι K) :
    berezanskiiBlock A₁ B₁ * berezanskiiBlock A₂ B₂ = berezanskiiBlock (A₁ * A₂) (B₁ * B₂) := by
  rw [berezanskiiBlock_def, berezanskiiBlock_def, berezanskiiBlock_def, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.fromBlocks_multiply]
  have hsum :
      (A₁ + B₁) * (A₂ + B₂) + (A₁ - B₁) * (A₂ - B₂) = (2 : K) • (A₁ * A₂ + B₁ * B₂) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, two_smul]; abel
  have hdiff :
      (A₁ + B₁) * (A₂ - B₂) + (A₁ - B₁) * (A₂ + B₂) = (2 : K) • (A₁ * A₂ - B₁ * B₂) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, two_smul]; abel
  rw [add_comm ((A₁ - B₁) * (A₂ + B₂)), add_comm ((A₁ - B₁) * (A₂ - B₂)), hsum, hdiff,
    ← Matrix.fromBlocks_smul, smul_smul]
  have h2 : (2⁻¹ : K) * 2⁻¹ * 2 = 2⁻¹ := by field_simp
  rw [h2]

/-- Commutativity characterization for `berezanskiiBlock A B` and `berezanskiiBlock B A`. -/
@[simp, grind =] theorem commute_berezanskiiBlock_swap_iff [Fintype ι] (A B : Matrix ι ι K) :
    Commute (berezanskiiBlock A B) (berezanskiiBlock B A) ↔ Commute A B := by
  rw [commute_iff_eq, commute_iff_eq, berezanskiiBlock_mul, berezanskiiBlock_mul,
    berezanskiiBlock_inj]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm⟩⟩

section FintypeDecidable
variable [Fintype ι] [DecidableEq ι]
@[simp, grind =] theorem berezanskiiBlock_pow (A B : Matrix ι ι K) (n : ℕ) :
    berezanskiiBlock A B ^ n = berezanskiiBlock (A ^ n) (B ^ n) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, berezanskiiBlock_mul]

variable (ι K) in
/-- Bundled `K`-algebra homomorphism embedding `Matrix ι ι K × Matrix ι ι K` into
`Matrix (ι ⊕ ι) (ι ⊕ ι) K` via `PaperLib.Matrix.berezanskiiBlock`. -/
def berezanskiiBlockAlgHom : Matrix ι ι K × Matrix ι ι K →ₐ[K] Matrix (ι ⊕ ι) (ι ⊕ ι) K where
  toFun X := berezanskiiBlock X.1 X.2
  map_one' := berezanskiiBlock_one
  map_mul' X Y := (berezanskiiBlock_mul X.1 X.2 Y.1 Y.2).symm
  map_zero' := berezanskiiBlock_zero
  map_add' X Y := (berezanskiiBlock_add X.1 X.2 Y.1 Y.2).symm
  commutes' c := by
    change berezanskiiBlock (algebraMap K (Matrix ι ι K) c) (algebraMap K (Matrix ι ι K) c) =
      algebraMap K (Matrix (ι ⊕ ι) (ι ⊕ ι) K) c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      ← berezanskiiBlock_smul, berezanskiiBlock_one]

@[simp, grind =] theorem berezanskiiBlockAlgHom_apply (X : Matrix ι ι K × Matrix ι ι K) :
    berezanskiiBlockAlgHom ι K X = berezanskiiBlock X.1 X.2 := by rfl

/-- Deconstruction of `berezanskiiBlock A B` back to `fromBlocks A 0 0 B`. -/
theorem deconstruct_berezanskiiBlock (A B : Matrix ι ι K) :
    (2⁻¹ : K) • ((berezanskiiBlockTransform ι K)ᵀ * berezanskiiBlock A B *
      berezanskiiBlockTransform ι K) = Matrix.fromBlocks A 0 0 B := by
  rw [← conj_berezanskiiBlockTransform_fromBlocks]
  exact deconstruct_aux (transpose_mul_berezanskiiBlockTransform ι K)

/-- Determinant of `berezanskiiBlock A B`: `(berezanskiiBlock A B).det = A.det * B.det`. -/
@[simp, grind =] theorem det_berezanskiiBlock (A B : Matrix ι ι K) :
    (berezanskiiBlock A B).det = A.det * B.det := by
  rw [← conj_berezanskiiBlockTransform_fromBlocks, Matrix.det_smul, Fintype.card_sum,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_berezanskiiBlockTransform,
    Matrix.det_fromBlocks_zero₂₁, pow_add]
  have hc : (2⁻¹ : K) ^ Fintype.card ι * 2 ^ Fintype.card ι = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  linear_combination (norm := ring)
    ((2⁻¹ : K) ^ Fintype.card ι * 2 ^ Fintype.card ι + 1) * (A.det * B.det) * hc

/-- Invertibility characterization for `berezanskiiBlock A B`. -/
@[simp, grind =] theorem isUnit_berezanskiiBlock_iff {A B : Matrix ι ι K} :
    IsUnit (berezanskiiBlock A B) ↔ IsUnit A ∧ IsUnit B := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_iff_isUnit_det, det_berezanskiiBlock, IsUnit.mul_iff]

/-- Inverse of `berezanskiiBlock A B` when `A` and `B` are invertible matrices. -/
theorem inv_berezanskiiBlock {A B : Matrix ι ι K} (hA : IsUnit A) (hB : IsUnit B) :
    (berezanskiiBlock A B)⁻¹ = berezanskiiBlock A⁻¹ B⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [berezanskiiBlock_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det B).mp hB), berezanskiiBlock_one]

/-- Lift of matrix polynomials `P, Q ∈ (Matrix ι ι K)[X]` to `(Matrix (ι ⊕ ι) (ι ⊕ ι) K)[X]` with
`k`-th coefficient `berezanskiiBlock (P.coeff k) (Q.coeff k)`. -/
def berezanskiiPolyBlock (P Q : (Matrix ι ι K)[X]) : (Matrix (ι ⊕ ι) (ι ⊕ ι) K)[X] :=
  (polyProd P Q).map (berezanskiiBlockAlgHom ι K).toRingHom

/-- Definitional characterization of `berezanskiiPolyBlock`. -/
theorem berezanskiiPolyBlock_def (P Q : (Matrix ι ι K)[X]) :
    berezanskiiPolyBlock P Q = (P.sum (fun k A ↦ Polynomial.monomial k (A, (0 : Matrix ι ι K))) +
      Q.sum (fun k B ↦ Polynomial.monomial k ((0 : Matrix ι ι K), B))).map
      (berezanskiiBlockAlgHom ι K).toRingHom := by rfl

@[simp, grind =] theorem coeff_berezanskiiPolyBlock (P Q : (Matrix ι ι K)[X]) (k : ℕ) :
    (berezanskiiPolyBlock P Q).coeff k = berezanskiiBlock (P.coeff k) (Q.coeff k) := by
  rw [berezanskiiPolyBlock, Polynomial.coeff_map, coeff_polyProd]; rfl

@[simp, grind =] theorem berezanskiiPolyBlock_zero :
    berezanskiiPolyBlock (0 : (Matrix ι ι K)[X]) 0 = 0 :=
  (polyLiftRingHom (berezanskiiBlockAlgHom ι K).toRingHom).map_zero

@[simp, grind =] theorem berezanskiiPolyBlock_one :
    berezanskiiPolyBlock (1 : (Matrix ι ι K)[X]) 1 = 1 :=
  (polyLiftRingHom (berezanskiiBlockAlgHom ι K).toRingHom).map_one

@[simp, grind =] theorem berezanskiiPolyBlock_add (P₁ Q₁ P₂ Q₂ : (Matrix ι ι K)[X]) :
    berezanskiiPolyBlock P₁ Q₁ + berezanskiiPolyBlock P₂ Q₂ =
      berezanskiiPolyBlock (P₁ + P₂) (Q₁ + Q₂) :=
  ((polyLiftRingHom (berezanskiiBlockAlgHom ι K).toRingHom).map_add (P₁, Q₁) (P₂, Q₂)).symm

@[simp, grind =] theorem berezanskiiPolyBlock_sub (P₁ Q₁ P₂ Q₂ : (Matrix ι ι K)[X]) :
    berezanskiiPolyBlock P₁ Q₁ - berezanskiiPolyBlock P₂ Q₂ =
      berezanskiiPolyBlock (P₁ - P₂) (Q₁ - Q₂) :=
  ((polyLiftRingHom (berezanskiiBlockAlgHom ι K).toRingHom).map_sub (P₁, Q₁) (P₂, Q₂)).symm

@[simp, grind =] theorem berezanskiiPolyBlock_neg (P Q : (Matrix ι ι K)[X]) :
    -berezanskiiPolyBlock P Q = berezanskiiPolyBlock (-P) (-Q) :=
  ((polyLiftRingHom (berezanskiiBlockAlgHom ι K).toRingHom).map_neg (P, Q)).symm

@[simp, grind =] theorem berezanskiiPolyBlock_mul (P₁ Q₁ P₂ Q₂ : (Matrix ι ι K)[X]) :
    berezanskiiPolyBlock P₁ Q₁ * berezanskiiPolyBlock P₂ Q₂ =
      berezanskiiPolyBlock (P₁ * P₂) (Q₁ * Q₂) :=
  ((polyLiftRingHom (berezanskiiBlockAlgHom ι K).toRingHom).map_mul (P₁, Q₁) (P₂, Q₂)).symm

@[simp, grind =] theorem derivative_berezanskiiPolyBlock (P Q : (Matrix ι ι K)[X]) :
    Polynomial.derivative (berezanskiiPolyBlock P Q) =
      berezanskiiPolyBlock (Polynomial.derivative P) (Polynomial.derivative Q) := by
  rw [berezanskiiPolyBlock, Polynomial.derivative_map, derivative_polyProd, berezanskiiPolyBlock]

/-- Exact `natDegree` of `berezanskiiPolyBlock P Q` for arbitrary `P, Q ∈ (Matrix ι ι K)[X]`. -/
theorem natDegree_berezanskiiPolyBlock_eq_max (P Q : (Matrix ι ι K)[X]) :
    (berezanskiiPolyBlock P Q).natDegree = max P.natDegree Q.natDegree := by
  have hinj : Function.Injective (berezanskiiBlockAlgHom ι K).toRingHom := fun X Y h ↦
    Prod.ext (berezanskiiBlock_inj.mp h).1 (berezanskiiBlock_inj.mp h).2
  rw [berezanskiiPolyBlock, Polynomial.natDegree_map_eq_of_injective hinj, natDegree_polyProd]

/-- When `P` and `Q` both have degree `n`, `berezanskiiPolyBlock P Q` has degree `n`. -/
theorem natDegree_berezanskiiPolyBlock {P Q : (Matrix ι ι K)[X]} {n : ℕ}
    (hPn : P.natDegree = n) (hQn : Q.natDegree = n) :
    (berezanskiiPolyBlock P Q).natDegree = n := by
  rw [natDegree_berezanskiiPolyBlock_eq_max, hPn, hQn, max_self]

/-- Monicity of `berezanskiiPolyBlock P Q` when `P` and `Q` are monic of equal degree. -/
theorem monic_berezanskiiPolyBlock {P Q : (Matrix ι ι K)[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hdeg : P.natDegree = Q.natDegree) : (berezanskiiPolyBlock P Q).Monic :=
  (monic_polyProd hP hQ hdeg).map (berezanskiiBlockAlgHom ι K).toRingHom

@[simp, grind =] theorem eval_berezanskiiPolyBlock (P Q : (Matrix ι ι K)[X]) (X Y : Matrix ι ι K) :
    (berezanskiiPolyBlock P Q).eval (berezanskiiBlock X Y) =
      berezanskiiBlock (P.eval X) (Q.eval Y) :=
  eval_map_polyProd (berezanskiiBlockAlgHom ι K).toRingHom P Q X Y

@[simp, grind =] theorem eval_berezanskiiPolyBlock_smul_one (P Q : (Matrix ι ι K)[X]) (z : K) :
    (berezanskiiPolyBlock P Q).eval (z • 1) =
      berezanskiiBlock (P.eval (z • 1)) (Q.eval (z • 1)) := by
  have hz : (z • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) K)) = berezanskiiBlock (z • 1) (z • 1) := by
    rw [← berezanskiiBlock_smul, berezanskiiBlock_one]
  rw [hz, eval_berezanskiiPolyBlock]

/-- Evaluation of `berezanskiiPolyBlock P Q` at `Matrix.scalar (ι ⊕ ι) z`. -/
theorem eval_berezanskiiPolyBlock_scalar (P Q : (Matrix ι ι K)[X]) (z : K) :
    (berezanskiiPolyBlock P Q).eval (Matrix.scalar (ι ⊕ ι) z) =
      berezanskiiBlock (P.eval (Matrix.scalar ι z)) (Q.eval (Matrix.scalar ι z)) := by
  have hsc1 : Matrix.scalar (ι ⊕ ι) z = z • 1 := by rw [← Algebra.algebraMap_eq_smul_one]; rfl
  have hsc2 : Matrix.scalar ι z = z • 1 := by rw [← Algebra.algebraMap_eq_smul_one]; rfl
  rw [hsc1, hsc2, eval_berezanskiiPolyBlock_smul_one]
end FintypeDecidable
end BlockCharZero
end BlockPairField

/-! ### Non-commutative `2 × 2` Block Benchmark Witness -/

/-- Explicit non-commutativity witness on `2 × 2` rational matrices: for
`A = [[0, 1], [0, 0]]` and `B = [[0, 0], [1, 0]]`, `berezanskiiBlock A B` and
`berezanskiiBlock B A` do not commute in `Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ`. -/
theorem berezanskiiBlock_fin2_rat_mul_ne_comm :
    let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 0], ![1, 0]]
    berezanskiiBlock A B * berezanskiiBlock B A ≠
      berezanskiiBlock B A * berezanskiiBlock A B := by
  intro A B h
  have h00 := congrFun (congrFun ((commute_berezanskiiBlock_swap_iff A B).mp h) 0) 0
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Existential non-commutativity benchmark on `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem exists_berezanskiiBlock_mul_ne_comm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℚ,
      berezanskiiBlock A B * berezanskiiBlock B A ≠
        berezanskiiBlock B A * berezanskiiBlock A B :=
  ⟨Matrix.of ![![0, 1], ![0, 0]], Matrix.of ![![0, 0], ![1, 0]],
    berezanskiiBlock_fin2_rat_mul_ne_comm⟩

end PaperLib.Matrix
