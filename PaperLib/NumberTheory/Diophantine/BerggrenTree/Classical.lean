module

public import PaperLib.NumberTheory.Diophantine.BerggrenTree.Orthogonal
public import PaperLib.NumberTheory.EulerBrick.PythagoreanProduct

/-!
# Classical Integral Berggren Matrices and the Berggren–Barning Tree Theorem

Arithmetic and geometric formalization of the classical ternary Berggren tree of positive primitive
Pythagorean triples. All proofs use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Classical Berggren matrices and Conrad's reflection factorization**: the three integral
   matrices $N_1, N_2, N_3 \in O_Q(\mathbb{Z})$ (`PaperLib.PythagoreanTriple.berggrenMatrix`),
   their Lorentz inverses $G N_d^T G$ (`PaperLib.PythagoreanTriple.berggrenInvMatrix`), group
   bundlings `PaperLib.PythagoreanTriple.berggrenGL` and
   `PaperLib.PythagoreanTriple.berggrenOrthogonal`, and Conrad's rational factorization
   (`PaperLib.PythagoreanTriple.berggrenMatrix_map_rat`).
2. **Cone preservation, parity invariance, and sign-cone identities**: preservation of three-term
   integer greatest common divisors under $\mathrm{GL}_3(\mathbb{Z})$, preservation of
   `PythagoreanTriple.IsPosPrimitive` and strict hypotenuse growth under
   `PaperLib.PythagoreanTriple.berggrenMatrix`, leg-parity invariance modulo $2$, and the two
   sign-cone identities governing inverse branches.
3. **Single-step descent and the Berggren–Barning tree theorem**: minimum hypotenuse $z \ge 5$,
   unique single-step Lorentzian descent
   (`PaperLib.PythagoreanTriple.IsPosPrimitive.existsUnique_berggrenInvMatrix`) for every positive
   primitive triple distinct from $(3, 4, 5)$ and $(4, 3, 5)$, parity disjointness of the
   $(3, 4, 5)$ and $(4, 3, 5)$ branches, word injectivity, and
   `PaperLib.PythagoreanTriple.IsPosPrimitive.existsUnique_berggrenWord` establishing unique
   representation of every positive primitive Pythagorean triple as a word in $N_1, N_2, N_3$
   applied to $(3, 4, 5)$ or $(4, 3, 5)$.

## Main definitions

* `PaperLib.PythagoreanTriple.berggrenMatrix`: the three classical $3 \times 3$ integral Berggren
  matrices $N_1, N_2, N_3$.
* `PaperLib.PythagoreanTriple.berggrenInvMatrix`: their explicit Lorentzian inverses
  $N_d^{-1} = G N_d^T G$.
* `PaperLib.PythagoreanTriple.berggrenGL`: bundling of `PaperLib.PythagoreanTriple.berggrenMatrix`
  in `Matrix.GeneralLinearGroup (Fin 3) ℤ`.
* `PaperLib.PythagoreanTriple.berggrenOrthogonal`: bundling of
  `PaperLib.PythagoreanTriple.berggrenMatrix` in `PaperLib.Matrix.pythagoreanOrthogonalGroup ℤ`.

## Main results

* `PaperLib.PythagoreanTriple.berggrenMatrix_map_rat`: Conrad's rational reflection factorization
  $N_d = R_{(1, 1, 1)} U_{\mathrm{rev}(d)}$.
* `PaperLib.PythagoreanTriple.gcd_three_mulVec_gl`: invariance of three-coordinate integer $\gcd$
  under $\mathrm{GL}_3(\mathbb{Z})$.
* `PaperLib.PythagoreanTriple.sign_cone_identity_left`,
  `PaperLib.PythagoreanTriple.sign_cone_identity_right`: sign-cone algebraic identities on the
  Pythagorean cone.
* `PaperLib.PythagoreanTriple.lt_berggrenMatrix_mulVec_two`,
  `PaperLib.PythagoreanTriple.IsPosPrimitive.berggrenMatrix_mulVec`,
  `PaperLib.PythagoreanTriple.IsPosPrimitive.berggrenWord_mulVec`,
  `PaperLib.PythagoreanTriple.berggrenWord_mulVec_zero_emod_two`,
  `PaperLib.PythagoreanTriple.berggrenWord_mulVec_one_emod_two`: strict hypotenuse growth, cone
  preservation, and leg-parity invariance.
* `PaperLib.PythagoreanTriple.IsPosPrimitive.existsUnique_berggrenInvMatrix`,
  `PaperLib.PythagoreanTriple.berggrenWord_three_four_five_ne_four_three_five`,
  `PaperLib.PythagoreanTriple.berggrenWord_injective_three_four_five`,
  `PaperLib.PythagoreanTriple.berggrenWord_injective_four_three_five`,
  `PaperLib.PythagoreanTriple.IsPosPrimitive.existsUnique_berggrenWord`,
  `PaperLib.PythagoreanTriple.isPosPrimitive_iff_exists_berggrenWord`: single-step descent and the
  Berggren–Barning ternary tree theorem.

## References

* Kenneth Ireland and Michael Rosen, *A Classical Introduction to Modern Number Theory*,
  Springer, 1990, DOI: 10.1007/978-1-4757-2103-4.
* J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer, 1959,
  DOI: 10.1007/978-3-642-62035-5.
* A. Hall, *232. Genealogy of Pythagorean Triads*, The Mathematical Gazette 54 (1970), 377–379,
  DOI: 10.2307/3613860.
* Dan Romik, *The dynamics of Pythagorean Triples*, Transactions of the American Mathematical
  Society 360 (2008), 6045–6064, DOI: 10.1090/s0002-9947-08-04467-x.
-/

public section

open scoped Matrix

namespace PaperLib

namespace PythagoreanTriple

open _root_.PythagoreanTriple

/-! ### Section 1: Classical Berggren Matrices and Conrad's Reflection Factorization -/

/-- The three classical $3 \times 3$ integral Berggren matrices $N_1, N_2, N_3$ indexed by
`Fin 3`. -/
def berggrenMatrix : Fin 3 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => Matrix.of ![![1, -2, 2], ![2, -1, 2], ![2, -2, 3]]
  | 1 => Matrix.of ![![1, 2, 2], ![2, 1, 2], ![2, 2, 3]]
  | 2 => Matrix.of ![![-1, 2, 2], ![-2, 1, 2], ![-2, 2, 3]]

/-- Evaluation of `PaperLib.PythagoreanTriple.berggrenMatrix` at $0$ ($N_1$). -/
theorem berggrenMatrix_zero :
    berggrenMatrix 0 = Matrix.of ![![1, -2, 2], ![2, -1, 2], ![2, -2, 3]] := by rfl

/-- Evaluation of `PaperLib.PythagoreanTriple.berggrenMatrix` at $1$ ($N_2$). -/
theorem berggrenMatrix_one :
    berggrenMatrix 1 = Matrix.of ![![1, 2, 2], ![2, 1, 2], ![2, 2, 3]] := by rfl

/-- Evaluation of `PaperLib.PythagoreanTriple.berggrenMatrix` at $2$ ($N_3$). -/
theorem berggrenMatrix_two :
    berggrenMatrix 2 = Matrix.of ![![-1, 2, 2], ![-2, 1, 2], ![-2, 2, 3]] := by rfl

/-- The third Berggren matrix $N_3$ coincides with the parabolic Berggren matrix $M_1$ over
$\mathbb{Z}$. -/
theorem berggrenMatrix_two_eq_parabolicBerggrenMatrix :
    berggrenMatrix 2 = Matrix.parabolicBerggrenMatrix ℤ 1 := by
  rw [berggrenMatrix_two, Matrix.parabolicBerggrenMatrix_def]
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma mulVec_eq_fin_three (M : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℤ) :
    M *ᵥ v =
      ![M 0 0 * v 0 + M 0 1 * v 1 + M 0 2 * v 2,
        M 1 0 * v 0 + M 1 1 * v 1 + M 1 2 * v 2,
        M 2 0 * v 0 + M 2 1 * v 1 + M 2 2 * v 2] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Coordinate action of $N_1$ (`PaperLib.PythagoreanTriple.berggrenMatrix 0`) on
$v \in \mathbb{Z}^3$. -/
theorem berggrenMatrix_zero_mulVec (v : Fin 3 → ℤ) :
    berggrenMatrix 0 *ᵥ v =
      ![v 0 - 2 * v 1 + 2 * v 2, 2 * v 0 - v 1 + 2 * v 2, 2 * v 0 - 2 * v 1 + 3 * v 2] := by
  rw [mulVec_eq_fin_three, berggrenMatrix_zero]
  ext i; fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]; ring)

/-- Coordinate action of $N_2$ (`PaperLib.PythagoreanTriple.berggrenMatrix 1`) on
$v \in \mathbb{Z}^3$. -/
theorem berggrenMatrix_one_mulVec (v : Fin 3 → ℤ) :
    berggrenMatrix 1 *ᵥ v =
      ![v 0 + 2 * v 1 + 2 * v 2, 2 * v 0 + v 1 + 2 * v 2, 2 * v 0 + 2 * v 1 + 3 * v 2] := by
  rw [mulVec_eq_fin_three, berggrenMatrix_one]
  ext i
  (fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]) <;> ring

/-- Coordinate action of $N_3$ (`PaperLib.PythagoreanTriple.berggrenMatrix 2`) on
$v \in \mathbb{Z}^3$. -/
theorem berggrenMatrix_two_mulVec (v : Fin 3 → ℤ) :
    berggrenMatrix 2 *ᵥ v =
      ![-v 0 + 2 * v 1 + 2 * v 2, -2 * v 0 + v 1 + 2 * v 2, -2 * v 0 + 2 * v 1 + 3 * v 2] := by
  rw [mulVec_eq_fin_three, berggrenMatrix_two]
  ext i
  (fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]) <;> ring

/-- Integral reflection factorization $N_d = R_1 U_{\mathrm{rev}(d)}$ over $\mathbb{Z}$. -/
theorem berggrenMatrix_eq_parabolicReflMatrix_mul_signU (d : Fin 3) :
    berggrenMatrix d = Matrix.parabolicReflMatrix ℤ 1 * Matrix.pythagoreanSignU ℤ d.rev := by
  fin_cases d
  · change berggrenMatrix 0 = Matrix.parabolicReflMatrix ℤ 1 * Matrix.pythagoreanSignU ℤ 2
    rw [berggrenMatrix_zero, Matrix.parabolicReflMatrix_def, Matrix.pythagoreanSignU_two]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  · change berggrenMatrix 1 = Matrix.parabolicReflMatrix ℤ 1 * Matrix.pythagoreanSignU ℤ 1
    rw [berggrenMatrix_one, Matrix.parabolicReflMatrix_def, Matrix.pythagoreanSignU_one]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  · change berggrenMatrix 2 = Matrix.parabolicReflMatrix ℤ 1 * Matrix.pythagoreanSignU ℤ 0
    rw [berggrenMatrix_two, Matrix.parabolicReflMatrix_def, Matrix.pythagoreanSignU_zero]
    ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Each classical Berggren matrix preserves the Lorentzian Gram matrix $\mathrm{diag}(1, 1, -1)$.
-/
theorem berggrenMatrix_gram (d : Fin 3) :
    (berggrenMatrix d)ᵀ * Matrix.pythagoreanGram ℤ * berggrenMatrix d =
      Matrix.pythagoreanGram ℤ := by
  rw [Matrix.pythagoreanGram_def]
  fin_cases d <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- Explicit Lorentzian inverse $N_d^{-1} = G N_d^T G$ of
`PaperLib.PythagoreanTriple.berggrenMatrix d`. -/
def berggrenInvMatrix (d : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.pythagoreanGram ℤ * (berggrenMatrix d)ᵀ * Matrix.pythagoreanGram ℤ

/-- Defining formula for `PaperLib.PythagoreanTriple.berggrenInvMatrix`. -/
theorem berggrenInvMatrix_def (d : Fin 3) :
    berggrenInvMatrix d =
      Matrix.pythagoreanGram ℤ * (berggrenMatrix d)ᵀ * Matrix.pythagoreanGram ℤ := by rfl

@[simp] theorem berggrenMatrix_mul_inv (d : Fin 3) :
    berggrenMatrix d * berggrenInvMatrix d = 1 :=
  Matrix.mul_right_inv_of_pythagoreanGram (berggrenMatrix_gram d)

@[simp] theorem berggrenInvMatrix_mul (d : Fin 3) :
    berggrenInvMatrix d * berggrenMatrix d = 1 :=
  Matrix.mul_left_inv_of_pythagoreanGram (berggrenMatrix_gram d)

@[simp] theorem berggrenMatrix_inv (d : Fin 3) :
    (berggrenMatrix d)⁻¹ = berggrenInvMatrix d :=
  Matrix.inv_eq_right_inv (berggrenMatrix_mul_inv d)

/-- Factorization $N_d^{-1} = U_{\mathrm{rev}(d)} R_1$ of
`PaperLib.PythagoreanTriple.berggrenInvMatrix`. -/
theorem berggrenInvMatrix_eq_signU_mul_parabolicReflMatrix (d : Fin 3) :
    berggrenInvMatrix d = Matrix.pythagoreanSignU ℤ d.rev * Matrix.parabolicReflMatrix ℤ 1 := by
  rw [← berggrenMatrix_inv]
  apply Matrix.inv_eq_right_inv
  rw [berggrenMatrix_eq_parabolicReflMatrix_mul_signU]
  calc
    (Matrix.parabolicReflMatrix ℤ 1 * Matrix.pythagoreanSignU ℤ d.rev) *
        (Matrix.pythagoreanSignU ℤ d.rev * Matrix.parabolicReflMatrix ℤ 1)
      = Matrix.parabolicReflMatrix ℤ 1 *
          (Matrix.pythagoreanSignU ℤ d.rev * Matrix.pythagoreanSignU ℤ d.rev) *
          Matrix.parabolicReflMatrix ℤ 1 := by simp only [Matrix.mul_assoc]
    _ = 1 := by simp

private lemma parabolicReflMatrix_one_mulVec_int (v : Fin 3 → ℤ) :
    Matrix.parabolicReflMatrix ℤ 1 *ᵥ v =
      ![-v 0 - 2 * v 1 + 2 * v 2, -2 * v 0 - v 1 + 2 * v 2, -2 * v 0 - 2 * v 1 + 3 * v 2] := by
  rw [Matrix.parabolicReflMatrix_mulVec]
  ext i; fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)

/-- Coordinate action of $N_1^{-1}$ (`PaperLib.PythagoreanTriple.berggrenInvMatrix 0`) on
$v \in \mathbb{Z}^3$. -/
theorem berggrenInvMatrix_zero_mulVec (v : Fin 3 → ℤ) :
    berggrenInvMatrix 0 *ᵥ v =
      ![v 0 + 2 * v 1 - 2 * v 2, -2 * v 0 - v 1 + 2 * v 2, -2 * v 0 - 2 * v 1 + 3 * v 2] := by
  rw [berggrenInvMatrix_eq_signU_mul_parabolicReflMatrix, show (0 : Fin 3).rev = 2 from rfl,
    ← Matrix.mulVec_mulVec, parabolicReflMatrix_one_mulVec_int, Matrix.pythagoreanSignU_two_mulVec]
  ext i
  (fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons])
  ring

/-- Coordinate action of $N_2^{-1}$ (`PaperLib.PythagoreanTriple.berggrenInvMatrix 1`) on
$v \in \mathbb{Z}^3$. -/
theorem berggrenInvMatrix_one_mulVec (v : Fin 3 → ℤ) :
    berggrenInvMatrix 1 *ᵥ v =
      ![v 0 + 2 * v 1 - 2 * v 2, 2 * v 0 + v 1 - 2 * v 2, -2 * v 0 - 2 * v 1 + 3 * v 2] := by
  rw [berggrenInvMatrix_eq_signU_mul_parabolicReflMatrix, show (1 : Fin 3).rev = 1 from rfl,
    ← Matrix.mulVec_mulVec, parabolicReflMatrix_one_mulVec_int, Matrix.pythagoreanSignU_one_mulVec]
  ext i
  (fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]) <;> ring

/-- Coordinate action of $N_3^{-1}$ (`PaperLib.PythagoreanTriple.berggrenInvMatrix 2`) on
$v \in \mathbb{Z}^3$. -/
theorem berggrenInvMatrix_two_mulVec (v : Fin 3 → ℤ) :
    berggrenInvMatrix 2 *ᵥ v =
      ![-v 0 - 2 * v 1 + 2 * v 2, 2 * v 0 + v 1 - 2 * v 2, -2 * v 0 - 2 * v 1 + 3 * v 2] := by
  rw [berggrenInvMatrix_eq_signU_mul_parabolicReflMatrix, show (2 : Fin 3).rev = 0 from rfl,
    ← Matrix.mulVec_mulVec, parabolicReflMatrix_one_mulVec_int, Matrix.pythagoreanSignU_zero_mulVec]
  ext i
  (fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons])
  ring

/-- Common parent-hypotenuse formula for all three inverse Berggren matrices. -/
theorem berggrenInvMatrix_mulVec_two (d : Fin 3) (v : Fin 3 → ℤ) :
    (berggrenInvMatrix d *ᵥ v) 2 = -2 * v 0 - 2 * v 1 + 3 * v 2 := by
  fin_cases d <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      berggrenInvMatrix_zero_mulVec, berggrenInvMatrix_one_mulVec, berggrenInvMatrix_two_mulVec,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- `PaperLib.PythagoreanTriple.berggrenMatrix d` bundled in
`Matrix.GeneralLinearGroup (Fin 3) ℤ`. -/
def berggrenGL (d : Fin 3) : Matrix.GeneralLinearGroup (Fin 3) ℤ :=
  Matrix.glOfPythagoreanGram (berggrenMatrix_gram d)

@[simp] theorem coe_berggrenGL (d : Fin 3) :
    ((berggrenGL d : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      berggrenMatrix d :=
  Matrix.coe_glOfPythagoreanGram (berggrenMatrix_gram d)

/-- Matrix coercion of the inverse of `PaperLib.PythagoreanTriple.berggrenGL`. -/
theorem coe_berggrenGL_inv (d : Fin 3) :
    (((berggrenGL d)⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      berggrenInvMatrix d :=
  Matrix.coe_glOfPythagoreanGram_inv (berggrenMatrix_gram d)

/-- `PaperLib.PythagoreanTriple.berggrenMatrix d` bundled in
`PaperLib.Matrix.pythagoreanOrthogonalGroup ℤ`. -/
def berggrenOrthogonal (d : Fin 3) : Matrix.pythagoreanOrthogonalGroup ℤ :=
  Matrix.pythagoreanOrthogonalOfGram (berggrenMatrix_gram d)

@[simp] theorem coe_berggrenOrthogonal (d : Fin 3) :
    (berggrenOrthogonal d : Matrix.GeneralLinearGroup (Fin 3) ℤ) = berggrenGL d :=
  Matrix.coe_pythagoreanOrthogonalOfGram (berggrenMatrix_gram d)

/-- `GL₃(ℤ)` coercion of the inverse of `PaperLib.PythagoreanTriple.berggrenOrthogonal`. -/
theorem coe_berggrenOrthogonal_inv (d : Fin 3) :
    (((berggrenOrthogonal d)⁻¹ : Matrix.pythagoreanOrthogonalGroup ℤ) :
      Matrix.GeneralLinearGroup (Fin 3) ℤ) = (berggrenGL d)⁻¹ := by
  rw [Subgroup.coe_inv, coe_berggrenOrthogonal]

/-- Conrad's rational reflection factorization of the classical Berggren matrices:
$N_d = R_{(1, 1, 1)} U_{\mathrm{rev}(d)}$ in $M_3(\mathbb{Q})$. -/
theorem berggrenMatrix_map_rat (d : Fin 3) :
    (berggrenMatrix d).map (Int.castRingHom ℚ) =
      Matrix.pythagoreanReflectionMatrix ℚ ![1, 1, 1] *
        (Matrix.pythagoreanSignU ℤ d.rev).map (Int.castRingHom ℚ) := by
  rw [berggrenMatrix_eq_parabolicReflMatrix_mul_signU, Matrix.map_mul,
    Matrix.map_parabolicReflMatrix, map_one, Matrix.parabolicReflMatrix_eq_reflection]

/-! ### Section 2: Cone Preservation, Parity Invariance, and Sign-Cone Identities -/

private lemma gcd_three_dvd_mulVec (M : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℤ) :
    Int.gcd (Int.gcd (v 0) (v 1) : ℤ) (v 2) ∣
      Int.gcd (Int.gcd ((M *ᵥ v) 0) ((M *ᵥ v) 1) : ℤ) ((M *ᵥ v) 2) := by
  set g : ℕ := Int.gcd (Int.gcd (v 0) (v 1) : ℤ) (v 2)
  have hg01 : (g : ℤ) ∣ (Int.gcd (v 0) (v 1) : ℤ) := Int.gcd_dvd_left _ _
  have hg0 : (g : ℤ) ∣ v 0 := hg01.trans (Int.gcd_dvd_left _ _)
  have hg1 : (g : ℤ) ∣ v 1 := hg01.trans (Int.gcd_dvd_right _ _)
  have hg2 : (g : ℤ) ∣ v 2 := Int.gcd_dvd_right _ _
  have hmv : ∀ i : Fin 3, g ∣ ((M *ᵥ v) i).natAbs := fun i ↦ by
    apply Int.natCast_dvd.mp
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact dvd_add (dvd_add (hg0.mul_left _) (hg1.mul_left _)) (hg2.mul_left _)
  have h01 : g ∣ Int.gcd ((M *ᵥ v) 0) ((M *ᵥ v) 1) := by
    rw [Int.gcd_eq_natAbs]; exact Nat.dvd_gcd (hmv 0) (hmv 1)
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact Nat.dvd_gcd h01 (hmv 2)

/-- Every matrix in $\mathrm{GL}_3(\mathbb{Z})$ preserves the three-coordinate integer $\gcd$ of
any vector in $\mathbb{Z}^3$. -/
theorem gcd_three_mulVec_gl (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (v : Fin 3 → ℤ) :
    Int.gcd (Int.gcd (((A : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v) 0)
        (((A : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v) 1) : ℤ)
      (((A : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v) 2) =
      Int.gcd (Int.gcd (v 0) (v 1) : ℤ) (v 2) := by
  apply Nat.dvd_antisymm
  · have hinv : (((A⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ
        ((A : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v)) = v := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    simpa only [hinv] using
      gcd_three_dvd_mulVec ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)
        ((A : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v)
  · exact gcd_three_dvd_mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) v

/-- Any orthogonal transformation $g \in O_Q(\mathbb{Z})$ carrying a positive primitive Pythagorean
triple into the strictly positive octant produces a positive primitive Pythagorean triple. -/
theorem IsPosPrimitive.of_pythagoreanOrthogonalGroup {v : Fin 3 → ℤ}
    (hv : IsPosPrimitive (v 0) (v 1) (v 2)) (g : Matrix.pythagoreanOrthogonalGroup ℤ)
    (h0 : 0 < (g • v) 0) (h1 : 0 < (g • v) 1) (h2 : 0 < (g • v) 2) :
    IsPosPrimitive ((g • v) 0) ((g • v) 1) ((g • v) 2) := by
  obtain ⟨ht, _, _, _, hgcd⟩ := isPosPrimitive_iff_gcd_three.mp hv
  rw [isPosPrimitive_iff_gcd_three]
  have hQv : QuadraticForm.pythagoreanForm ℤ v = 0 :=
    (QuadraticForm.pythagoreanForm_eq_zero_iff v).mpr (by simpa only [sq] using ht.eq)
  have hQgv : QuadraticForm.pythagoreanForm ℤ (g • v) = 0 := by
    rw [Matrix.pythagoreanForm_pythagoreanOrthogonalGroup_smul, hQv]
  have htgv : PythagoreanTriple ((g • v) 0) ((g • v) 1) ((g • v) 2) := by
    change (g • v) 0 * (g • v) 0 + (g • v) 1 * (g • v) 1 = (g • v) 2 * (g • v) 2
    simpa only [sq] using (QuadraticForm.pythagoreanForm_eq_zero_iff (g • v)).mp hQgv
  refine ⟨htgv, h0, h1, h2, ?_⟩
  rw [Matrix.pythagoreanOrthogonalGroup_smul, gcd_three_mulVec_gl, hgcd]

/-- First sign-cone algebraic identity on the Pythagorean cone $x^2 + y^2 = z^2$:
$(2 z - (x + 2 y))(2 z + (x + 2 y)) = x (3 x - 4 y)$. -/
theorem sign_cone_identity_left {x y z : ℤ} (h : x ^ 2 + y ^ 2 = z ^ 2) :
    (2 * z - (x + 2 * y)) * (2 * z + (x + 2 * y)) = x * (3 * x - 4 * y) := by
  linear_combination 4 * h.symm

/-- Second sign-cone algebraic identity on the Pythagorean cone $x^2 + y^2 = z^2$:
$(2 z - (2 x + y))(2 z + (2 x + y)) = y (3 y - 4 x)$. -/
theorem sign_cone_identity_right {x y z : ℤ} (h : x ^ 2 + y ^ 2 = z ^ 2) :
    (2 * z - (2 * x + y)) * (2 * z + (2 * x + y)) = y * (3 * y - 4 * x) := by
  linear_combination 4 * h.symm

/-- Every Berggren matrix strictly increases the hypotenuse of any positive Pythagorean triple. -/
theorem lt_berggrenMatrix_mulVec_two {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x ^ 2 + y ^ 2 = z ^ 2) (d : Fin 3) :
    z < (berggrenMatrix d *ᵥ ![x, y, z]) 2 := by
  have hxz : x < z := by nlinarith
  have hyz : y < z := by nlinarith
  fin_cases d <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, berggrenMatrix_zero_mulVec,
      berggrenMatrix_one_mulVec, berggrenMatrix_two_mulVec, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    linarith

/-- Each classical Berggren matrix maps any positive primitive Pythagorean triple to a positive
primitive Pythagorean triple. -/
theorem IsPosPrimitive.berggrenMatrix_mulVec {x y z : ℤ} (h : IsPosPrimitive x y z)
    (d : Fin 3) :
    IsPosPrimitive ((berggrenMatrix d *ᵥ ![x, y, z]) 0)
      ((berggrenMatrix d *ᵥ ![x, y, z]) 1) ((berggrenMatrix d *ᵥ ![x, y, z]) 2) := by
  have hx := h.pos_left
  have hy := h.pos_right
  have hz := h.pos_hyp
  have hxz := h.lt_hypotenuse_left
  have hyz := h.lt_hypotenuse_right
  have hv : IsPosPrimitive ((![x, y, z] : Fin 3 → ℤ) 0) ((![x, y, z] : Fin 3 → ℤ) 1)
      ((![x, y, z] : Fin 3 → ℤ) 2) := h
  have hp := IsPosPrimitive.of_pythagoreanOrthogonalGroup hv (berggrenOrthogonal d)
  rw [Matrix.pythagoreanOrthogonalGroup_smul, coe_berggrenOrthogonal, coe_berggrenGL] at hp
  apply hp
  · fin_cases d <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, berggrenMatrix_zero_mulVec,
        berggrenMatrix_one_mulVec, berggrenMatrix_two_mulVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      linarith
  · fin_cases d <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, berggrenMatrix_zero_mulVec,
        berggrenMatrix_one_mulVec, berggrenMatrix_two_mulVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      linarith
  · exact lt_trans hz (lt_berggrenMatrix_mulVec_two hx hy hz h.sq_add_sq d)

/-- Any finite word in the classical Berggren matrices preserves `PythagoreanTriple.IsPosPrimitive`.
-/
theorem IsPosPrimitive.berggrenWord_mulVec {x y z : ℤ} (h : IsPosPrimitive x y z)
    (w : List (Fin 3)) :
    IsPosPrimitive (((w.map berggrenMatrix).prod *ᵥ ![x, y, z]) 0)
      (((w.map berggrenMatrix).prod *ᵥ ![x, y, z]) 1)
      (((w.map berggrenMatrix).prod *ᵥ ![x, y, z]) 2) := by
  induction w with
  | nil => simpa using h
  | cons d t ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
    set u : Fin 3 → ℤ := (t.map berggrenMatrix).prod *ᵥ ![x, y, z]
    have hu : ![u 0, u 1, u 2] = u := by ext i; fin_cases i <;> rfl
    simpa only [hu] using IsPosPrimitive.berggrenMatrix_mulVec ih d

@[simp] theorem berggrenMatrix_mulVec_zero_emod_two (d : Fin 3) (v : Fin 3 → ℤ) :
    (berggrenMatrix d *ᵥ v) 0 % 2 = v 0 % 2 := by
  fin_cases d <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, berggrenMatrix_zero_mulVec,
      berggrenMatrix_one_mulVec, berggrenMatrix_two_mulVec, Matrix.cons_val_zero] <;>
    omega

@[simp] theorem berggrenMatrix_mulVec_one_emod_two (d : Fin 3) (v : Fin 3 → ℤ) :
    (berggrenMatrix d *ᵥ v) 1 % 2 = v 1 % 2 := by
  fin_cases d <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, berggrenMatrix_zero_mulVec,
      berggrenMatrix_one_mulVec, berggrenMatrix_two_mulVec, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    omega

@[simp] theorem berggrenWord_mulVec_zero_emod_two (w : List (Fin 3)) (v : Fin 3 → ℤ) :
    ((w.map berggrenMatrix).prod *ᵥ v) 0 % 2 = v 0 % 2 := by
  induction w with
  | nil => simp
  | cons d t ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec,
      berggrenMatrix_mulVec_zero_emod_two, ih]

@[simp] theorem berggrenWord_mulVec_one_emod_two (w : List (Fin 3)) (v : Fin 3 → ℤ) :
    ((w.map berggrenMatrix).prod *ᵥ v) 1 % 2 = v 1 % 2 := by
  induction w with
  | nil => simp
  | cons d t ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec,
      berggrenMatrix_mulVec_one_emod_two, ih]

/-! ### Section 3: Single-Step Descent and the Berggren–Barning Tree Theorem -/

/-- Every positive primitive Pythagorean triple has hypotenuse at least $5$. -/
theorem IsPosPrimitive.five_le_hyp {x y z : ℤ} (h : IsPosPrimitive x y z) : 5 ≤ z := by
  have hz1 := h.one_lt_hypotenuse
  have hz2 := h.odd_hypotenuse
  have hcase : z = 3 ∨ 5 ≤ z := by omega
  rcases hcase with rfl | h5
  · have hx := h.pos_left
    have hy := h.pos_right
    have hx3 := h.lt_hypotenuse_left
    have hy3 := h.lt_hypotenuse_right
    have hsq := h.sq_add_sq
    nlinarith
  · exact h5

/-- For any positive primitive Pythagorean triple, the third coordinate of
`PaperLib.PythagoreanTriple.berggrenInvMatrix d *ᵥ ![x, y, z]` is strictly positive. -/
theorem IsPosPrimitive.berggrenInvMatrix_two_pos {x y z : ℤ} (h : IsPosPrimitive x y z)
    (d : Fin 3) :
    0 < (berggrenInvMatrix d *ᵥ ![x, y, z]) 2 := by
  rw [berggrenInvMatrix_mulVec_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hx := h.pos_left
  have hy := h.pos_right
  have hz := h.pos_hyp
  have hsq := h.sq_add_sq
  rcases lt_or_gt_of_ne h.legs_ne with hxy | hxy <;> nlinarith [sq_nonneg (x - y)]

/-- For any positive primitive Pythagorean triple, every inverse Berggren matrix strictly decreases
the hypotenuse coordinate. -/
theorem IsPosPrimitive.berggrenInvMatrix_two_lt {x y z : ℤ} (h : IsPosPrimitive x y z)
    (d : Fin 3) :
    (berggrenInvMatrix d *ᵥ ![x, y, z]) 2 < z := by
  rw [berggrenInvMatrix_mulVec_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hx := h.pos_left
  have hy := h.pos_right
  have hz := h.pos_hyp
  have hsq := h.sq_add_sq
  have hsum : z < x + y := by nlinarith
  linarith

private lemma berggrenInvMatrix_unique_pos {w : Fin 3 → ℤ} {d₁ d₂ : Fin 3}
    (h10 : 0 < (berggrenInvMatrix d₁ *ᵥ w) 0) (h11 : 0 < (berggrenInvMatrix d₁ *ᵥ w) 1)
    (h20 : 0 < (berggrenInvMatrix d₂ *ᵥ w) 0) (h21 : 0 < (berggrenInvMatrix d₂ *ᵥ w) 1) :
    d₁ = d₂ := by
  fin_cases d₁ <;> fin_cases d₂ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      berggrenInvMatrix_zero_mulVec, berggrenInvMatrix_one_mulVec, berggrenInvMatrix_two_mulVec,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h10 h11 h20 h21 ⊢
  all_goals linarith

/-- Single-step Lorentzian descent: for every positive primitive Pythagorean triple $(x, y, z)$
distinct from $(3, 4, 5)$ and $(4, 3, 5)$, there exists a unique $d \in \{0, 1, 2\}$ such that
$N_d^{-1} (x, y, z)^T$ is a positive primitive Pythagorean triple (with strictly smaller
hypotenuse). -/
theorem IsPosPrimitive.existsUnique_berggrenInvMatrix {x y z : ℤ} (h : IsPosPrimitive x y z)
    (h345 : (x, y, z) ≠ (3, 4, 5)) (h435 : (x, y, z) ≠ (4, 3, 5)) :
    ∃! d : Fin 3,
      IsPosPrimitive ((berggrenInvMatrix d *ᵥ ![x, y, z]) 0)
        ((berggrenInvMatrix d *ᵥ ![x, y, z]) 1) ((berggrenInvMatrix d *ᵥ ![x, y, z]) 2) := by
  have hx := h.pos_left
  have hy := h.pos_right
  have hz := h.pos_hyp
  have hsq := h.sq_add_sq
  set u : ℤ := x + 2 * y - 2 * z
  set v : ℤ := 2 * x + y - 2 * z
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hid := sign_cone_identity_left hsq
    rw [show 2 * z - (x + 2 * y) = -u by ring, hu0, neg_zero, zero_mul] at hid
    have hlin : x * 3 = y * 4 := by nlinarith
    obtain ⟨rfl, rfl, rfl⟩ :=
      (h.mul_eq_mul_iff isPosPrimitive_three_four_five.symm).mp hlin
    exact h435 rfl
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hid := sign_cone_identity_right hsq
    rw [show 2 * z - (2 * x + y) = -v by ring, hv0, neg_zero, zero_mul] at hid
    have hlin : x * 4 = y * 3 := by nlinarith
    obtain ⟨rfl, rfl, rfl⟩ := (h.mul_eq_mul_iff isPosPrimitive_three_four_five).mp hlin
    exact h345 rfl
  have hnot_both_neg : ¬ (u < 0 ∧ v < 0) := by
    rintro ⟨hu, hv⟩
    have hid1 := sign_cone_identity_left hsq
    have hid2 := sign_cone_identity_right hsq
    have hpos1 : 0 < (2 * z - (x + 2 * y)) * (2 * z + (x + 2 * y)) :=
      mul_pos (by linarith) (by linarith)
    have hpos2 : 0 < (2 * z - (2 * x + y)) * (2 * z + (2 * x + y)) :=
      mul_pos (by linarith) (by linarith)
    rw [hid1] at hpos1
    rw [hid2] at hpos2
    have h3x : 4 * y < 3 * x := by nlinarith
    have h3y : 4 * x < 3 * y := by nlinarith
    linarith
  have hcases : 0 < u ∧ v < 0 ∨ 0 < u ∧ 0 < v ∨ u < 0 ∧ 0 < v := by omega
  have hmk : ∀ d : Fin 3,
      0 < (berggrenInvMatrix d *ᵥ ![x, y, z]) 0 →
      0 < (berggrenInvMatrix d *ᵥ ![x, y, z]) 1 →
      IsPosPrimitive ((berggrenInvMatrix d *ᵥ ![x, y, z]) 0)
        ((berggrenInvMatrix d *ᵥ ![x, y, z]) 1) ((berggrenInvMatrix d *ᵥ ![x, y, z]) 2) := by
    intro d hd0 hd1
    have hv0 : IsPosPrimitive ((![x, y, z] : Fin 3 → ℤ) 0) ((![x, y, z] : Fin 3 → ℤ) 1)
        ((![x, y, z] : Fin 3 → ℤ) 2) := h
    have hp := IsPosPrimitive.of_pythagoreanOrthogonalGroup hv0 (berggrenOrthogonal d)⁻¹
    rw [Matrix.pythagoreanOrthogonalGroup_smul, coe_berggrenOrthogonal_inv,
      coe_berggrenGL_inv] at hp
    exact hp hd0 hd1 (IsPosPrimitive.berggrenInvMatrix_two_pos h d)
  rcases hcases with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have h00 : 0 < (berggrenInvMatrix 0 *ᵥ ![x, y, z]) 0 := by
      rw [berggrenInvMatrix_zero_mulVec]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; linarith
    have h01 : 0 < (berggrenInvMatrix 0 *ᵥ ![x, y, z]) 1 := by
      rw [berggrenInvMatrix_zero_mulVec]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; linarith
    exact ⟨0, hmk 0 h00 h01, fun d' hd' ↦
      berggrenInvMatrix_unique_pos hd'.pos_left hd'.pos_right h00 h01⟩
  · have h10 : 0 < (berggrenInvMatrix 1 *ᵥ ![x, y, z]) 0 := by
      rw [berggrenInvMatrix_one_mulVec]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; linarith
    have h11 : 0 < (berggrenInvMatrix 1 *ᵥ ![x, y, z]) 1 := by
      rw [berggrenInvMatrix_one_mulVec]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; linarith
    exact ⟨1, hmk 1 h10 h11, fun d' hd' ↦
      berggrenInvMatrix_unique_pos hd'.pos_left hd'.pos_right h10 h11⟩
  · have h20 : 0 < (berggrenInvMatrix 2 *ᵥ ![x, y, z]) 0 := by
      rw [berggrenInvMatrix_two_mulVec]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; linarith
    have h21 : 0 < (berggrenInvMatrix 2 *ᵥ ![x, y, z]) 1 := by
      rw [berggrenInvMatrix_two_mulVec]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; linarith
    exact ⟨2, hmk 2 h20 h21, fun d' hd' ↦
      berggrenInvMatrix_unique_pos hd'.pos_left hd'.pos_right h20 h21⟩

/-- The $(3, 4, 5)$ and $(4, 3, 5)$ Berggren subtrees are disjoint, separated by leg parity. -/
theorem berggrenWord_three_four_five_ne_four_three_five (w₁ w₂ : List (Fin 3)) :
    (w₁.map berggrenMatrix).prod *ᵥ ![(3 : ℤ), 4, 5] ≠
      (w₂.map berggrenMatrix).prod *ᵥ ![4, 3, 5] := by
  intro heq
  have hpar := congrArg (fun u : Fin 3 → ℤ ↦ u 0 % 2) heq
  rw [berggrenWord_mulVec_zero_emod_two, berggrenWord_mulVec_zero_emod_two] at hpar
  revert hpar; decide

private lemma berggrenWord_injective_of_root {x₀ y₀ : ℤ} (h₀ : IsPosPrimitive x₀ y₀ 5) :
    Function.Injective (fun w : List (Fin 3) ↦ (w.map berggrenMatrix).prod *ᵥ ![x₀, y₀, 5]) := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ heq; dsimp only at heq
    cases w₂ with
    | nil => rfl
    | cons d₂ t₂ =>
      exfalso
      rw [List.map_nil, List.prod_nil, Matrix.one_mulVec, List.map_cons, List.prod_cons,
        ← Matrix.mulVec_mulVec] at heq
      set u₂ : Fin 3 → ℤ := (t₂.map berggrenMatrix).prod *ᵥ ![x₀, y₀, 5]
      have hu₂ : IsPosPrimitive (u₂ 0) (u₂ 1) (u₂ 2) :=
        IsPosPrimitive.berggrenWord_mulVec h₀ t₂
      have hu₂_eq : ![u₂ 0, u₂ 1, u₂ 2] = u₂ := by ext i; fin_cases i <;> rfl
      have h5 := IsPosPrimitive.five_le_hyp hu₂
      have hlt : u₂ 2 < (berggrenMatrix d₂ *ᵥ u₂) 2 := by
        rw [← hu₂_eq]
        exact lt_berggrenMatrix_mulVec_two hu₂.pos_left hu₂.pos_right hu₂.pos_hyp hu₂.sq_add_sq d₂
      have h2 := congrFun heq 2
      simp only [Fin.isValue, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
      linarith
  | cons d₁ t₁ ih =>
    intro w₂ heq; dsimp only at heq
    cases w₂ with
    | nil =>
      exfalso
      rw [List.map_nil, List.prod_nil, Matrix.one_mulVec, List.map_cons, List.prod_cons,
        ← Matrix.mulVec_mulVec] at heq
      set u₁ : Fin 3 → ℤ := (t₁.map berggrenMatrix).prod *ᵥ ![x₀, y₀, 5]
      have hu₁ : IsPosPrimitive (u₁ 0) (u₁ 1) (u₁ 2) :=
        IsPosPrimitive.berggrenWord_mulVec h₀ t₁
      have hu₁_eq : ![u₁ 0, u₁ 1, u₁ 2] = u₁ := by ext i; fin_cases i <;> rfl
      have h5 := IsPosPrimitive.five_le_hyp hu₁
      have hlt : u₁ 2 < (berggrenMatrix d₁ *ᵥ u₁) 2 := by
        rw [← hu₁_eq]
        exact lt_berggrenMatrix_mulVec_two hu₁.pos_left hu₁.pos_right hu₁.pos_hyp hu₁.sq_add_sq d₁
      have h2 := congrFun heq 2
      simp only [Fin.isValue, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
      linarith
    | cons d₂ t₂ =>
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, List.map_cons, List.prod_cons,
        ← Matrix.mulVec_mulVec] at heq
      set u₁ : Fin 3 → ℤ := (t₁.map berggrenMatrix).prod *ᵥ ![x₀, y₀, 5]
      set u₂ : Fin 3 → ℤ := (t₂.map berggrenMatrix).prod *ᵥ ![x₀, y₀, 5]
      set q : Fin 3 → ℤ := berggrenMatrix d₁ *ᵥ u₁
      have hu₁ : IsPosPrimitive (u₁ 0) (u₁ 1) (u₁ 2) :=
        IsPosPrimitive.berggrenWord_mulVec h₀ t₁
      have hu₂ : IsPosPrimitive (u₂ 0) (u₂ 1) (u₂ 2) :=
        IsPosPrimitive.berggrenWord_mulVec h₀ t₂
      have hinv₁ : berggrenInvMatrix d₁ *ᵥ q = u₁ := by
        rw [show q = berggrenMatrix d₁ *ᵥ u₁ from rfl, Matrix.mulVec_mulVec,
          berggrenInvMatrix_mul, Matrix.one_mulVec]
      have hinv₂ : berggrenInvMatrix d₂ *ᵥ q = u₂ := by
        rw [show q = berggrenMatrix d₂ *ᵥ u₂ from heq, Matrix.mulVec_mulVec,
          berggrenInvMatrix_mul, Matrix.one_mulVec]
      have hd : d₁ = d₂ := berggrenInvMatrix_unique_pos
        (by rw [hinv₁]; exact hu₁.pos_left) (by rw [hinv₁]; exact hu₁.pos_right)
        (by rw [hinv₂]; exact hu₂.pos_left) (by rw [hinv₂]; exact hu₂.pos_right)
      subst hd
      have hu_eq : u₁ = u₂ := hinv₁.symm.trans hinv₂
      exact congrArg (d₁ :: ·) (ih hu_eq)

/-- Word evaluation on $(3, 4, 5)$ is injective on `List (Fin 3)`. -/
theorem berggrenWord_injective_three_four_five :
    Function.Injective (fun w : List (Fin 3) ↦ (w.map berggrenMatrix).prod *ᵥ ![(3 : ℤ), 4, 5]) :=
  berggrenWord_injective_of_root isPosPrimitive_three_four_five

/-- Word evaluation on $(4, 3, 5)$ is injective on `List (Fin 3)`. -/
theorem berggrenWord_injective_four_three_five :
    Function.Injective (fun w : List (Fin 3) ↦ (w.map berggrenMatrix).prod *ᵥ ![(4 : ℤ), 3, 5]) :=
  berggrenWord_injective_of_root isPosPrimitive_three_four_five.symm

private lemma exists_berggrenWord_aux :
    ∀ n : ℕ, ∀ {x y z : ℤ}, z.toNat ≤ n → IsPosPrimitive x y z →
      ∃ w : List (Fin 3),
        ![x, y, z] = (w.map berggrenMatrix).prod *ᵥ ![3, 4, 5] ∨
          ![x, y, z] = (w.map berggrenMatrix).prod *ᵥ ![4, 3, 5]
  | 0, x, y, z, hzn, h => by
    have hz5 := IsPosPrimitive.five_le_hyp h
    omega
  | n + 1, x, y, z, hzn, h => by
    by_cases h345 : (x, y, z) = (3, 4, 5)
    · rcases Prod.mk.inj h345 with ⟨rfl, h45⟩
      rcases Prod.mk.inj h45 with ⟨rfl, rfl⟩
      exact ⟨[], Or.inl (by simp)⟩
    · by_cases h435 : (x, y, z) = (4, 3, 5)
      · rcases Prod.mk.inj h435 with ⟨rfl, h35⟩
        rcases Prod.mk.inj h35 with ⟨rfl, rfl⟩
        exact ⟨[], Or.inr (by simp)⟩
      · obtain ⟨d, hd, _⟩ := IsPosPrimitive.existsUnique_berggrenInvMatrix h h345 h435
        set p : Fin 3 → ℤ := berggrenInvMatrix d *ᵥ ![x, y, z]
        have hp_lt : p 2 < z := IsPosPrimitive.berggrenInvMatrix_two_lt h d
        have hp_pos : 0 < p 2 := hd.pos_hyp
        have hz_pos : 0 < z := h.pos_hyp
        have hpn : (p 2).toNat ≤ n := by omega
        obtain ⟨w', hw'⟩ := exists_berggrenWord_aux n hpn hd
        have hp_eta : ![p 0, p 1, p 2] = p := by ext i; fin_cases i <;> rfl
        have hrec : berggrenMatrix d *ᵥ p = ![x, y, z] := by
          rw [show p = berggrenInvMatrix d *ᵥ ![x, y, z] from rfl, Matrix.mulVec_mulVec,
            berggrenMatrix_mul_inv, Matrix.one_mulVec]
        refine ⟨d :: w', ?_⟩
        rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rcases hw' with hleft | hright
        · left; rw [← hleft, hp_eta, hrec]
        · right; rw [← hright, hp_eta, hrec]

/-- **Berggren–Barning Tree Theorem**: every positive primitive Pythagorean triple $(x, y, z)$
is obtained from $(3, 4, 5)$ or $(4, 3, 5)$ by a unique word in the classical Berggren matrices
$N_1, N_2, N_3$. -/
theorem IsPosPrimitive.existsUnique_berggrenWord {x y z : ℤ} (h : IsPosPrimitive x y z) :
    ∃! w : List (Fin 3),
      ![x, y, z] = (w.map berggrenMatrix).prod *ᵥ ![3, 4, 5] ∨
        ![x, y, z] = (w.map berggrenMatrix).prod *ᵥ ![4, 3, 5] := by
  obtain ⟨w, hw⟩ := exists_berggrenWord_aux z.toNat le_rfl h
  refine ⟨w, hw, fun w' hw' ↦ ?_⟩
  rcases hw with hw1 | hw2 <;> rcases hw' with hw'1 | hw'2
  · exact berggrenWord_injective_three_four_five (hw'1.symm.trans hw1)
  · exfalso
    exact berggrenWord_three_four_five_ne_four_three_five w w' (hw1.symm.trans hw'2)
  · exfalso
    exact berggrenWord_three_four_five_ne_four_three_five w' w (hw'1.symm.trans hw2)
  · exact berggrenWord_injective_four_three_five (hw'2.symm.trans hw2)

/-- Complete bidirectional Berggren classification of positive primitive Pythagorean triples. -/
theorem isPosPrimitive_iff_exists_berggrenWord {x y z : ℤ} :
    IsPosPrimitive x y z ↔
      ∃ w : List (Fin 3),
        ![x, y, z] = (w.map berggrenMatrix).prod *ᵥ ![3, 4, 5] ∨
          ![x, y, z] = (w.map berggrenMatrix).prod *ᵥ ![4, 3, 5] := by
  refine ⟨fun h ↦ let ⟨w, hw, _⟩ := IsPosPrimitive.existsUnique_berggrenWord h; ⟨w, hw⟩, ?_⟩
  rintro ⟨w, hleft | hright⟩
  · have hp := IsPosPrimitive.berggrenWord_mulVec isPosPrimitive_three_four_five w
    have hx : x = ((w.map berggrenMatrix).prod *ᵥ ![3, 4, 5]) 0 := congrFun hleft 0
    have hy : y = ((w.map berggrenMatrix).prod *ᵥ ![3, 4, 5]) 1 := congrFun hleft 1
    have hz : z = ((w.map berggrenMatrix).prod *ᵥ ![3, 4, 5]) 2 := congrFun hleft 2
    rwa [← hx, ← hy, ← hz] at hp
  · have hp := IsPosPrimitive.berggrenWord_mulVec isPosPrimitive_three_four_five.symm w
    have hx : x = ((w.map berggrenMatrix).prod *ᵥ ![4, 3, 5]) 0 := congrFun hright 0
    have hy : y = ((w.map berggrenMatrix).prod *ᵥ ![4, 3, 5]) 1 := congrFun hright 1
    have hz : z = ((w.map berggrenMatrix).prod *ᵥ ![4, 3, 5]) 2 := congrFun hright 2
    rwa [← hx, ← hy, ← hz] at hp

/-- First child of $(3, 4, 5)$ in the Berggren tree: $N_1 (3, 4, 5)^T = (5, 12, 13)^T$. -/
theorem berggrenMatrix_zero_three_four_five :
    berggrenMatrix 0 *ᵥ ![3, 4, 5] = ![5, 12, 13] := by
  ext i; fin_cases i <;> decide

/-- Second child of $(3, 4, 5)$ in the Berggren tree: $N_2 (3, 4, 5)^T = (21, 20, 29)^T$. -/
theorem berggrenMatrix_one_three_four_five :
    berggrenMatrix 1 *ᵥ ![3, 4, 5] = ![21, 20, 29] := by
  ext i; fin_cases i <;> decide

/-- Third child of $(3, 4, 5)$ in the Berggren tree: $N_3 (3, 4, 5)^T = (15, 8, 17)^T$. -/
theorem berggrenMatrix_two_three_four_five :
    berggrenMatrix 2 *ᵥ ![3, 4, 5] = ![15, 8, 17] := by
  ext i; fin_cases i <;> decide

/-- Sharpness of primitivity: the non-primitive triple $(6, 8, 10)$ does not appear in the
Berggren tree. -/
theorem not_exists_berggrenWord_six_eight_ten :
    ¬ ∃ w : List (Fin 3),
      ![(6 : ℤ), 8, 10] = (w.map berggrenMatrix).prod *ᵥ ![3, 4, 5] ∨
        ![(6 : ℤ), 8, 10] = (w.map berggrenMatrix).prod *ᵥ ![4, 3, 5] := by
  rw [← isPosPrimitive_iff_exists_berggrenWord]
  exact not_isPosPrimitive_six_eight_ten

/-- Sharpness of positivity: the signed primitive triple $(-3, 4, 5)$ does not appear in the
Berggren tree. -/
theorem not_exists_berggrenWord_neg_three_four_five :
    ¬ ∃ w : List (Fin 3),
      ![(-3 : ℤ), 4, 5] = (w.map berggrenMatrix).prod *ᵥ ![3, 4, 5] ∨
        ![(-3 : ℤ), 4, 5] = (w.map berggrenMatrix).prod *ᵥ ![4, 3, 5] := by
  rw [← isPosPrimitive_iff_exists_berggrenWord]
  intro h
  have hx := h.pos_left
  omega

end PythagoreanTriple

end PaperLib
