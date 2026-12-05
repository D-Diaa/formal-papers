module

public import Mathlib.Algebra.Lie.Classical
public import TauCeti.NumberTheory.BinaryQuadraticForm.OfMatrix

/-!
# Orbital Discriminants, Quadrichotomy, and Spin $\mathrm{SL}_2$ Isometries on $\mathrm{GL}_2$

On the geometric side of the Arthur–Selberg trace formula for $\mathrm{GL}_2$, conjugacy classes of
$2 \times 2$ matrices are classified by the characteristic-polynomial discriminant
`Matrix.discr A = A.trace ^ 2 - 4 * A.det`, while $\mathfrak{sl}_2 \cong \mathfrak{so}_{2, 1}$
identifies `LieAlgebra.SpecialLinear.sl (Fin 2) R` with a quadratic space on which
$\mathrm{SL}_2(R)$ acts by orthogonal spin isometries under matrix conjugation.

This module develops these structures directly on Mathlib's `Matrix.discr`,
`Set.range (Matrix.scalar (Fin 2))`, `Matrix.IsParabolic`, `Matrix.IsElliptic`,
`Matrix.IsHyperbolic`, `GL (Fin 2) R`, `SL(2, R)`, `LieAlgebra.SpecialLinear.sl (Fin 2) R`, and
`TauCeti.BinaryQuadraticForm.ofMatrix`.

## Main declarations

- `Matrix.weylDisc`, `Matrix.discr_fin_two_eq_sub_sq_add`, `Matrix.discr_fin_two_eq_discrim`,
  `Matrix.discr_fin_two_eq_discrim_ofMatrix`: Weyl discriminant, completed-square identity, and
  quadratic / binary-quadratic-form discriminant bridges for `Matrix.discr`.
- `Matrix.HasNonSquareDiscr`, `Matrix.hasNonSquareDiscr_iff_not_exists_isRoot_charpoly`:
  non-square discriminant predicate and characteristic-polynomial root criterion.
- `Matrix.discr_eq_zero_iff_mem_range_scalar_or_isParabolic`,
  `Matrix.mem_range_scalar_or_isParabolic_or_isElliptic_or_isHyperbolic`,
  `Matrix.not_isElliptic_of_isSymm`, `Matrix.not_isParabolic_of_isSymm`:
  four-class orbital quadrichotomy and symmetric-matrix classification.
- `Matrix.orbSumScal`, `Matrix.orbSumPar`, `Matrix.orbSumEll`, `Matrix.orbSumHyp`,
  `Matrix.sum_eq_orbSumScal_add_orbSumPar_add_orbSumEll_add_orbSumHyp`,
  `Matrix.IsArthurSelbergBalanced`:
  central, parabolic, elliptic, and hyperbolic orbital sums and Arthur–Selberg trace balance.
- `Matrix.mem_sl_fin_two_iff`, `Matrix.tracelessQuad`, `Matrix.tracelessBilin`,
  `Matrix.bqfTracelessMatrix`, `Matrix.sl2Conj`, `Matrix.sl2ConjSlLinearEquiv`:
  $\mathfrak{sl}_2(R)$ trace characterization, level-$N$ forms, binary-quadratic-form embedding,
  and $\mathrm{SL}_2(R)$ spin isometry action.
-/

@[expose] public section

open scoped MatrixGroups

namespace Matrix

/-! ### 1. Characteristic and Weyl Discriminants -/

section CharWeylDiscriminant
variable {R : Type*} [CommRing R]

/-- The polynomial Weyl eigenvalue discriminant $D_{\mathrm{Weyl}}(\alpha, \beta) = (\alpha -
\beta)^2$ of a pair of torus parameters $\alpha, \beta \in R$ over a commutative ring $R$. -/
def weylDisc (α β : R) : R := (α - β) ^ 2

/-- Unfolding formula `Matrix.weylDisc α β = (α - β) ^ 2`. -/
@[simp, grind =] lemma weylDisc_apply (α β : R) : weylDisc α β = (α - β) ^ 2 := rfl

/-- Weyl symmetry $D_{\mathrm{Weyl}}(\alpha, \beta) = D_{\mathrm{Weyl}}(\beta, \alpha)$. -/
theorem weylDisc_comm (α β : R) : weylDisc α β = weylDisc β α := by
  rw [weylDisc_apply, weylDisc_apply]; ring

/-- The Weyl discriminant vanishes along the repeated-eigenvalue diagonal. -/
theorem weylDisc_self (α : R) : weylDisc α α = 0 := by
  rw [weylDisc_apply, sub_self, sq, mul_zero]

/-- Shift invariance $D_{\mathrm{Weyl}}(\alpha + c, \beta + c) = D_{\mathrm{Weyl}}(\alpha, \beta)$
of `Matrix.weylDisc`. -/
theorem weylDisc_add_right (α β c : R) : weylDisc (α + c) (β + c) = weylDisc α β :=
  by rw [weylDisc_apply, weylDisc_apply]; ring

/-- Degree-$2$ scalar homogeneity $D_{\mathrm{Weyl}}(s\alpha, s\beta) = s^2
D_{\mathrm{Weyl}}(\alpha, \beta)$ of `Matrix.weylDisc`. -/
theorem weylDisc_mul_left (s α β : R) : weylDisc (s * α) (s * β) = s ^ 2 * weylDisc α β := by
  rw [weylDisc_apply, weylDisc_apply]; ring

/-- Completed-square coordinate formula $\Delta(A) = (A_{0,0} - A_{1,1})^2 + 4 A_{0,1} A_{1,0}$ for
Mathlib's `Matrix.discr` on $M_2(R)$. -/
theorem discr_fin_two_eq_sub_sq_add (A : Matrix (Fin 2) (Fin 2) R) :
    A.discr = (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 := by
  rw [discr_fin_two, trace_fin_two, det_fin_two]; ring

/-- Completed-square formula for `Matrix.discr` on an explicit $2 \times 2$ matrix. -/
@[simp, grind =] theorem discr_of_fin_two (a b c d : R) :
    (Matrix.of ![![a, b], ![c, d]]).discr = (a - d) ^ 2 + 4 * b * c := by
  rw [discr_fin_two_eq_sub_sq_add]; rfl

/-- Bridge identifying `Matrix.discr` on $M_2(R)$ with Mathlib's quadratic `discrim` on the
coefficients $(1, -\mathrm{tr}(A), \det(A))$ of $X^2 - \mathrm{tr}(A) X + \det(A)$. -/
theorem discr_fin_two_eq_discrim (A : Matrix (Fin 2) (Fin 2) R) :
    A.discr = discrim 1 (-A.trace) A.det := by rw [discr_fin_two, discrim]; ring

/-- Bridge identifying `Matrix.discr` on $M_2(R)$ with the binary-quadratic-form discriminant of
`TauCeti.BinaryQuadraticForm.ofMatrix A`. -/
theorem discr_fin_two_eq_discrim_ofMatrix (A : Matrix (Fin 2) (Fin 2) R) :
    A.discr = (TauCeti.BinaryQuadraticForm.ofMatrix A).discrim :=
  (TauCeti.BinaryQuadraticForm.discrim_ofMatrix_eq_discr A).symm

/-- Transpose invariance $\Delta(A^{\mathsf{T}}) = \Delta(A)$ of `Matrix.discr` on $M_2(R)$. -/
@[simp, grind =] theorem discr_fin_two_transpose (A : Matrix (Fin 2) (Fin 2) R) :
    Aᵀ.discr = A.discr := by rw [discr_fin_two, discr_fin_two, trace_transpose, det_transpose]

/-- Scalar homogeneity $\Delta(s \cdot A) = s^2 \Delta(A)$ of `Matrix.discr` on $M_2(R)$. -/
@[simp, grind =] theorem discr_fin_two_smul (s : R) (A : Matrix (Fin 2) (Fin 2) R) :
    (s • A).discr = s ^ 2 * A.discr := by
  rw [discr_fin_two_eq_sub_sq_add, discr_fin_two_eq_sub_sq_add]
  simp only [Matrix.smul_apply, smul_eq_mul]; ring

/-- The discriminant of the zero $2 \times 2$ matrix vanishes. -/
@[simp, grind =] theorem discr_fin_two_zero : (0 : Matrix (Fin 2) (Fin 2) R).discr = 0 := by
  rw [discr_fin_two_eq_sub_sq_add]; simp

/-- The discriminant of the $2 \times 2$ identity matrix vanishes. -/
@[simp, grind =] theorem discr_fin_two_one : (1 : Matrix (Fin 2) (Fin 2) R).discr = 0 := by
  rw [discr_fin_two, trace_one, Fintype.card_fin, det_one]; ring

/-- Every scalar $2 \times 2$ matrix `Matrix.scalar (Fin 2) s` has discriminant zero. -/
theorem discr_fin_two_scalar (s : R) : (scalar (Fin 2) s).discr = 0 := by
  rw [scalar_apply, ← smul_one_eq_diagonal, discr_fin_two_smul, discr_fin_two_one, mul_zero]

/-- For any upper-triangular $2 \times 2$ matrix $A$ ($A_{1,0} = 0$), `Matrix.discr` equals
`Matrix.weylDisc` of its diagonal entries $(A_{0,0}, A_{1,1})$. -/
theorem discr_fin_two_eq_weylDisc_of_one_zero_eq_zero {A : Matrix (Fin 2) (Fin 2) R}
    (h : A 1 0 = 0) : A.discr = weylDisc (A 0 0) (A 1 1) := by
  rw [discr_fin_two_eq_sub_sq_add, h, mul_zero, add_zero, weylDisc_apply]

/-- For `Matrix.diagonal d`, `Matrix.discr` equals `Matrix.weylDisc (d 0) (d 1)`. -/
@[simp, grind =] theorem discr_fin_two_diagonal (d : Fin 2 → R) :
    (diagonal d).discr = weylDisc (d 0) (d 1) :=
  discr_fin_two_eq_weylDisc_of_one_zero_eq_zero (diagonal_apply_ne' d (by decide))

/-- Predicate asserting that $A \in M_2(R)$ has non-square discriminant $\Delta(A)$ in $R$. -/
def HasNonSquareDiscr (A : Matrix (Fin 2) (Fin 2) R) : Prop := ¬ IsSquare A.discr

/-- Definitional equation for `Matrix.HasNonSquareDiscr`. -/
lemma hasNonSquareDiscr_def (A : Matrix (Fin 2) (Fin 2) R) :
    A.HasNonSquareDiscr = ¬ IsSquare A.discr := rfl

/-- Characterization of `Matrix.HasNonSquareDiscr` as `¬ IsSquare A.discr`. -/
@[simp, grind =] lemma hasNonSquareDiscr_iff (A : Matrix (Fin 2) (Fin 2) R) :
    A.HasNonSquareDiscr ↔ ¬ IsSquare A.discr := Iff.rfl

/-- $\mathrm{GL}_2(R)$-conjugation invariance of `Matrix.HasNonSquareDiscr`. -/
theorem hasNonSquareDiscr_conj_iff (g : GL (Fin 2) R)
    (A : Matrix (Fin 2) (Fin 2) R) :
    (g.val * A * g.val⁻¹).HasNonSquareDiscr ↔ A.HasNonSquareDiscr := by
  rw [hasNonSquareDiscr_iff, hasNonSquareDiscr_iff, discr_conj]

/-- Forward transport of `Matrix.HasNonSquareDiscr` under $\mathrm{GL}_2(R)$-conjugation. -/
theorem HasNonSquareDiscr.conj {A : Matrix (Fin 2) (Fin 2) R} (h : A.HasNonSquareDiscr)
    (g : GL (Fin 2) R) : (g.val * A * g.val⁻¹).HasNonSquareDiscr :=
  (hasNonSquareDiscr_conj_iff g A).mpr h
end CharWeylDiscriminant

section CharpolyField

private lemma isSquare_sub_four_mul_iff_exists_root {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (m d : F) : IsSquare (m ^ 2 - 4 * d) ↔ ∃ r : F, r ^ 2 - m * r + d = 0 := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨(m + s) / 2, ?_⟩,
    fun ⟨r, hr⟩ ↦ ⟨2 * r - m, by linear_combination -4 * hr⟩⟩
  have hcalc : ((m + s) / 2) ^ 2 - m * ((m + s) / 2) + d = (s * s - (m ^ 2 - 4 * d)) / 4 := by
    field_simp [h2, h4]; ring
  rw [hcalc, ← hs, sub_self, zero_div]

/-- Over any field $F$ with $(2 : F) \neq 0$, a $2 \times 2$ matrix $A \in M_2(F)$ has non-square
discriminant if and only if its characteristic polynomial has no root in $F$. -/
theorem hasNonSquareDiscr_iff_not_exists_isRoot_charpoly {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (A : Matrix (Fin 2) (Fin 2) F) :
    A.HasNonSquareDiscr ↔ ¬ ∃ r : F, A.charpoly.IsRoot r := by
  rw [hasNonSquareDiscr_iff, discr_fin_two, isSquare_sub_four_mul_iff_exists_root h2]
  simp [charpoly_fin_two, Polynomial.IsRoot]

/-- Positive non-vacuity witness: $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in
M_2(\mathbb{Q})$ has discriminant $-4$ and satisfies `Matrix.HasNonSquareDiscr`. -/
theorem exists_hasNonSquareDiscr_rat : ∃ A : Matrix (Fin 2) (Fin 2) ℚ, A.HasNonSquareDiscr := by
  refine ⟨Matrix.of ![![0, -1], ![1, 0]], ?_⟩
  rw [hasNonSquareDiscr_iff, discr_of_fin_two]; rintro ⟨s, hs⟩; linarith [mul_self_nonneg s]

/-- Negative non-tautology witness: $I_2 \in M_2(\mathbb{Q})$ has $\Delta(I_2) = 0 = 0^2$ and does
not satisfy `Matrix.HasNonSquareDiscr`. -/
theorem exists_not_hasNonSquareDiscr_rat :
    ∃ A : Matrix (Fin 2) (Fin 2) ℚ, ¬ A.HasNonSquareDiscr :=
  ⟨1, by rw [hasNonSquareDiscr_iff, discr_fin_two_one]; push Not; exact ⟨0, by ring⟩⟩
end CharpolyField

/-! ### 2. Orbital Quadrichotomy and Arthur–Selberg Trace Balance -/

section OrbitalCommRing
variable {R : Type*} [CommRing R]

/-- Unfolding characterization of Mathlib's `Matrix.IsParabolic` on $M_2(R)$. -/
theorem isParabolic_iff (A : Matrix (Fin 2) (Fin 2) R) :
    A.IsParabolic ↔ A ∉ Set.range (scalar (Fin 2)) ∧ A.discr = 0 := Iff.rfl

/-- Every central (scalar) matrix in `Set.range (Matrix.scalar (Fin 2))` has discriminant zero. -/
theorem discr_eq_zero_of_mem_range_scalar {A : Matrix (Fin 2) (Fin 2) R}
    (hA : A ∈ Set.range (scalar (Fin 2))) : A.discr = 0 := by
  rcases hA with ⟨c, rfl⟩; exact discr_fin_two_scalar c

/-- Over any commutative ring $R$, a $2 \times 2$ matrix $A \in M_2(R)$ satisfies $\Delta(A) = 0$ if
and only if $A$ is either central (`A ∈ Set.range (scalar (Fin 2))`) or parabolic
(`A.IsParabolic`). -/
theorem discr_eq_zero_iff_mem_range_scalar_or_isParabolic (A : Matrix (Fin 2) (Fin 2) R) :
    A.discr = 0 ↔ A ∈ Set.range (scalar (Fin 2)) ∨ A.IsParabolic := by
  rw [isParabolic_iff]
  by_cases hA : A ∈ Set.range (scalar (Fin 2))
  · simp [hA, discr_eq_zero_of_mem_range_scalar hA]
  · simp [hA]

/-- $\mathrm{GL}_2(R)$-conjugation invariance of the central class `Set.range (scalar (Fin 2))`. -/
theorem mem_range_scalar_conj_iff (g : GL (Fin 2) R)
    (A : Matrix (Fin 2) (Fin 2) R) :
    g.val * A * g.val⁻¹ ∈ Set.range (scalar (Fin 2)) ↔ A ∈ Set.range (scalar (Fin 2)) := by
  simp_rw [Set.mem_range, ← coe_units_inv, Units.eq_mul_inv_iff_mul_eq, scalar_apply,
    ← smul_eq_diagonal_mul, smul_eq_mul_diagonal, Units.mul_right_inj]

/-- Forward transport of `Matrix.IsParabolic` under $\mathrm{GL}_2(R)$-conjugation. -/
theorem IsParabolic.conj {A : Matrix (Fin 2) (Fin 2) R} (h : A.IsParabolic) (g : GL (Fin 2) R) :
    (g.val * A * g.val⁻¹).IsParabolic := (isParabolic_conj_iff g).mpr h

/-- The central and parabolic orbital classes in $M_2(R)$ are disjoint. -/
theorem disjoint_range_scalar_isParabolic :
    Disjoint (Set.range (scalar (Fin 2) : R → Matrix (Fin 2) (Fin 2) R)) {A | A.IsParabolic} :=
  Set.disjoint_left.mpr fun _ hscal hpar ↦ hpar.1 hscal

/-- For a symmetric $2 \times 2$ matrix $A$ ($A^{\mathsf{T}} = A$), the discriminant is a sum of two
squares: $\Delta(A) = (A_{0,0} - A_{1,1})^2 + (2 A_{0,1})^2$. -/
theorem discr_fin_two_eq_add_sq_of_isSymm {A : Matrix (Fin 2) (Fin 2) R} (hA : A.IsSymm) :
    A.discr = (A 0 0 - A 1 1) ^ 2 + (2 * A 0 1) ^ 2 := by
  have h10 : A 1 0 = A 0 1 := by simpa [transpose_apply] using congr_fun (congr_fun hA 0) 1
  rw [discr_fin_two_eq_sub_sq_add, h10]; ring

/-- Over any commutative ring, a symmetric $2 \times 2$ matrix $A$ is central if and only if
$A_{0,0} = A_{1,1}$ and $A_{0,1} = 0$. -/
theorem mem_range_scalar_iff_of_isSymm {A : Matrix (Fin 2) (Fin 2) R} (hA : A.IsSymm) :
    A ∈ Set.range (scalar (Fin 2)) ↔ A 0 0 = A 1 1 ∧ A 0 1 = 0 := by
  have h10 : A 1 0 = A 0 1 := by simpa [transpose_apply] using congr_fun (congr_fun hA 0) 1
  refine ⟨by rintro ⟨c, rfl⟩; simp, fun ⟨hd, h01⟩ ↦ ⟨A 0 0, ?_⟩⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [hd, h01, h10]
end OrbitalCommRing

section OrbitalPreorder
variable {R : Type*} [CommRing R] [Preorder R]

/-- Unfolding characterization of Mathlib's `Matrix.IsElliptic` on $M_2(R)$. -/
theorem isElliptic_iff (A : Matrix (Fin 2) (Fin 2) R) : A.IsElliptic ↔ A.discr < 0 := Iff.rfl

/-- Unfolding characterization of Mathlib's `Matrix.IsHyperbolic` on $M_2(R)$. -/
theorem isHyperbolic_iff (A : Matrix (Fin 2) (Fin 2) R) : A.IsHyperbolic ↔ 0 < A.discr := Iff.rfl

/-- Forward transport of `Matrix.IsElliptic` under $\mathrm{GL}_2(R)$-conjugation. -/
theorem IsElliptic.conj {A : Matrix (Fin 2) (Fin 2) R} (h : A.IsElliptic) (g : GL (Fin 2) R) :
    (g.val * A * g.val⁻¹).IsElliptic := (isElliptic_conj_iff g).mpr h

/-- Forward transport of `Matrix.IsHyperbolic` under $\mathrm{GL}_2(R)$-conjugation. -/
theorem IsHyperbolic.conj {A : Matrix (Fin 2) (Fin 2) R} (h : A.IsHyperbolic) (g : GL (Fin 2) R) :
    (g.val * A * g.val⁻¹).IsHyperbolic := (isHyperbolic_conj_iff g).mpr h

/-- The central and elliptic orbital classes in $M_2(R)$ are disjoint. -/
theorem disjoint_range_scalar_isElliptic :
    Disjoint (Set.range (scalar (Fin 2) : R → Matrix (Fin 2) (Fin 2) R)) {A | A.IsElliptic} :=
  Set.disjoint_left.mpr fun _ hscal hell ↦ (ne_of_lt hell) (discr_eq_zero_of_mem_range_scalar hscal)

/-- The central and hyperbolic orbital classes in $M_2(R)$ are disjoint. -/
theorem disjoint_range_scalar_isHyperbolic :
    Disjoint (Set.range (scalar (Fin 2) : R → Matrix (Fin 2) (Fin 2) R)) {A | A.IsHyperbolic} :=
  Set.disjoint_left.mpr fun _ hscal hhyp ↦ (ne_of_gt hhyp) (discr_eq_zero_of_mem_range_scalar hscal)

/-- The parabolic and elliptic orbital classes in $M_2(R)$ are disjoint. -/
theorem disjoint_isParabolic_isElliptic :
    Disjoint {A : Matrix (Fin 2) (Fin 2) R | A.IsParabolic} {A | A.IsElliptic} :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (ne_of_lt h₂) h₁.2

/-- The parabolic and hyperbolic orbital classes in $M_2(R)$ are disjoint. -/
theorem disjoint_isParabolic_isHyperbolic :
    Disjoint {A : Matrix (Fin 2) (Fin 2) R | A.IsParabolic} {A | A.IsHyperbolic} :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (ne_of_gt h₂) h₁.2

/-- The elliptic and hyperbolic orbital classes in $M_2(R)$ are disjoint. -/
theorem disjoint_isElliptic_isHyperbolic :
    Disjoint {A : Matrix (Fin 2) (Fin 2) R | A.IsElliptic} {A | A.IsHyperbolic} :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ lt_asymm h₁ h₂
end OrbitalPreorder

section OrbitalLinearOrder
variable {R : Type*} [CommRing R] [LinearOrder R]

/-- Exhaustive four-way orbital quadrichotomy: over a linearly ordered commutative ring $R$, every
$2 \times 2$ matrix $A \in M_2(R)$ is central (`A ∈ Set.range (scalar (Fin 2))`), parabolic,
elliptic, or hyperbolic. -/
theorem mem_range_scalar_or_isParabolic_or_isElliptic_or_isHyperbolic
    (A : Matrix (Fin 2) (Fin 2) R) :
    A ∈ Set.range (scalar (Fin 2)) ∨ A.IsParabolic ∨ A.IsElliptic ∨ A.IsHyperbolic := by
  rcases lt_trichotomy A.discr 0 with hlt | heq | hgt
  · exact Or.inr (Or.inr (Or.inl hlt))
  · exact ((discr_eq_zero_iff_mem_range_scalar_or_isParabolic A).mp heq).imp id Or.inl
  · exact Or.inr (Or.inr (Or.inr hgt))
end OrbitalLinearOrder

section OrbitalStrictOrderedRing
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Every symmetric $2 \times 2$ matrix over a strictly ordered commutative ring has nonnegative
discriminant. -/
theorem discr_fin_two_nonneg_of_isSymm {A : Matrix (Fin 2) (Fin 2) R} (hA : A.IsSymm) :
    0 ≤ A.discr := by
  rw [discr_fin_two_eq_add_sq_of_isSymm hA]
  exact add_nonneg (sq_nonneg (A 0 0 - A 1 1)) (sq_nonneg (2 * A 0 1))

/-- A symmetric $2 \times 2$ matrix over a strictly ordered commutative ring is never elliptic. -/
theorem not_isElliptic_of_isSymm {A : Matrix (Fin 2) (Fin 2) R} (hA : A.IsSymm) : ¬ A.IsElliptic :=
  not_lt_of_ge (discr_fin_two_nonneg_of_isSymm hA)

/-- Over a strictly ordered commutative ring, a symmetric $2 \times 2$ matrix $A$ is central if and
only if its discriminant vanishes. -/
theorem mem_range_scalar_iff_discr_eq_zero_of_isSymm {A : Matrix (Fin 2) (Fin 2) R}
    (hA : A.IsSymm) : A ∈ Set.range (scalar (Fin 2)) ↔ A.discr = 0 := by
  rw [mem_range_scalar_iff_of_isSymm hA, discr_fin_two_eq_add_sq_of_isSymm hA,
    add_eq_zero_iff_of_nonneg (sq_nonneg (A 0 0 - A 1 1)) (sq_nonneg (2 * A 0 1)),
    sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, mul_eq_zero]
  simp

/-- A symmetric $2 \times 2$ matrix over a strictly ordered commutative ring is never parabolic. -/
theorem not_isParabolic_of_isSymm {A : Matrix (Fin 2) (Fin 2) R} (hA : A.IsSymm) :
    ¬ A.IsParabolic :=
  fun ⟨hnot, h0⟩ ↦ hnot ((mem_range_scalar_iff_discr_eq_zero_of_isSymm hA).mpr h0)

/-- Over a strictly ordered commutative ring, a symmetric $2 \times 2$ matrix $A$ is hyperbolic if
and only if $A_{0,0} \neq A_{1,1}$ or $A_{0,1} \neq 0$. -/
theorem isHyperbolic_iff_of_isSymm {A : Matrix (Fin 2) (Fin 2) R} (hA : A.IsSymm) :
    A.IsHyperbolic ↔ A 0 0 ≠ A 1 1 ∨ A 0 1 ≠ 0 := by
  rw [← not_and_or, ← mem_range_scalar_iff_of_isSymm hA,
    mem_range_scalar_iff_discr_eq_zero_of_isSymm hA, isHyperbolic_iff, lt_iff_le_and_ne, ne_comm]
  exact and_iff_right (discr_fin_two_nonneg_of_isSymm hA)

/-- Every elliptic $2 \times 2$ matrix over a strictly ordered commutative ring has non-square
discriminant. -/
theorem IsElliptic.hasNonSquareDiscr {A : Matrix (Fin 2) (Fin 2) R} (hA : A.IsElliptic) :
    A.HasNonSquareDiscr := by
  rintro ⟨s, hs⟩; have hlt : A.discr < 0 := hA; linarith [mul_self_nonneg s]
end OrbitalStrictOrderedRing

section OrbitalIntWitnesses

/-- Concrete central witness over $\mathbb{Z}$: $I_2 \in M_2(\mathbb{Z})$ belongs to `Set.range
(Matrix.scalar (Fin 2))`. -/
theorem one_mem_range_scalar_int : (1 : Matrix (Fin 2) (Fin 2) ℤ) ∈ Set.range (scalar (Fin 2)) :=
  ⟨1, map_one (scalar (Fin 2))⟩

/-- Concrete parabolic witness over $\mathbb{Z}$: $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in
M_2(\mathbb{Z})$ is parabolic. -/
theorem shear_isParabolic_int : (Matrix.of ![![(1 : ℤ), 1], ![0, 1]]).IsParabolic :=
  (isParabolic_iff_of_upperTriangular rfl).mpr ⟨rfl, one_ne_zero⟩

/-- Concrete elliptic witness over $\mathbb{Z}$: $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in
M_2(\mathbb{Z})$ has $\Delta = -4 < 0$ and satisfies `Matrix.IsElliptic`. -/
theorem rot_isElliptic_int : (Matrix.of ![![(0 : ℤ), -1], ![1, 0]]).IsElliptic := by
  rw [isElliptic_iff, discr_of_fin_two]; decide

/-- Concrete hyperbolic witness over $\mathbb{Z}$: $\begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix} \in
M_2(\mathbb{Z})$ has $\Delta = 1 > 0$ and satisfies `Matrix.IsHyperbolic`. -/
theorem splitDiag_isHyperbolic_int : (Matrix.of ![![(2 : ℤ), 0], ![0, 1]]).IsHyperbolic := by
  rw [isHyperbolic_iff, discr_of_fin_two]; decide

/-- Existential witness for `Matrix.IsParabolic` in $M_2(\mathbb{Z})$. -/
theorem exists_isParabolic_int : ∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.IsParabolic :=
  ⟨Matrix.of ![![1, 1], ![0, 1]], shear_isParabolic_int⟩

/-- Negative witness for `Matrix.IsParabolic` in $M_2(\mathbb{Z})$: $I_2$ is central, hence not
parabolic. -/
theorem exists_not_isParabolic_int : ∃ A : Matrix (Fin 2) (Fin 2) ℤ, ¬ A.IsParabolic :=
  ⟨1, fun h ↦ h.1 one_mem_range_scalar_int⟩

/-- Existential witness for `Matrix.IsElliptic` in $M_2(\mathbb{Z})$. -/
theorem exists_isElliptic_int : ∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.IsElliptic :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], rot_isElliptic_int⟩

/-- Negative witness for `Matrix.IsElliptic` in $M_2(\mathbb{Z})$. -/
theorem exists_not_isElliptic_int : ∃ A : Matrix (Fin 2) (Fin 2) ℤ, ¬ A.IsElliptic :=
  ⟨1, by rw [isElliptic_iff, discr_fin_two_one]; decide⟩

/-- Existential witness for `Matrix.IsHyperbolic` in $M_2(\mathbb{Z})$. -/
theorem exists_isHyperbolic_int : ∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.IsHyperbolic :=
  ⟨Matrix.of ![![2, 0], ![0, 1]], splitDiag_isHyperbolic_int⟩

/-- Negative witness for `Matrix.IsHyperbolic` in $M_2(\mathbb{Z})$. -/
theorem exists_not_isHyperbolic_int : ∃ A : Matrix (Fin 2) (Fin 2) ℤ, ¬ A.IsHyperbolic :=
  ⟨1, by rw [isHyperbolic_iff, discr_fin_two_one]; decide⟩
end OrbitalIntWitnesses

section OrbitalSumsCommRing
variable {R M : Type*} [CommRing R] [AddCommMonoid M]

/-- The central (scalar) orbital sum $\sum_{A \in S,\, A \in R \cdot I_2} w(A)$ over a finite set $S
\subseteq M_2(R)$ of orbital representatives. -/
noncomputable def orbSumScal (S : Finset (Matrix (Fin 2) (Fin 2) R))
    (w : Matrix (Fin 2) (Fin 2) R → M) : M := by
  classical exact ∑ A ∈ S with A ∈ Set.range (scalar (Fin 2)), w A

/-- Definitional formula for `Matrix.orbSumScal` with any `DecidablePred` instance. -/
lemma orbSumScal_def (S : Finset (Matrix (Fin 2) (Fin 2) R)) (w : Matrix (Fin 2) (Fin 2) R → M)
    [DecidablePred fun A : Matrix (Fin 2) (Fin 2) R ↦ A ∈ Set.range (scalar (Fin 2))] :
    orbSumScal S w = ∑ A ∈ S with A ∈ Set.range (scalar (Fin 2)), w A := by
  dsimp only [orbSumScal]; congr

/-- The scalar orbital sum over the empty finset vanishes. -/
@[simp, grind =] lemma orbSumScal_empty (w : Matrix (Fin 2) (Fin 2) R → M) :
    orbSumScal (∅ : Finset (Matrix (Fin 2) (Fin 2) R)) w = 0 := by
  classical rw [orbSumScal_def, Finset.filter_empty, Finset.sum_empty]

/-- The scalar orbital sum of the zero weight vanishes. -/
@[simp, grind =] lemma orbSumScal_zero (S : Finset (Matrix (Fin 2) (Fin 2) R)) :
    orbSumScal S (0 : Matrix (Fin 2) (Fin 2) R → M) = 0 := by classical simp [orbSumScal_def]

/-- Additivity of `Matrix.orbSumScal` in the orbital weight. -/
theorem orbSumScal_add (S : Finset (Matrix (Fin 2) (Fin 2) R))
    (w₁ w₂ : Matrix (Fin 2) (Fin 2) R → M) :
    orbSumScal S (w₁ + w₂) = orbSumScal S w₁ + orbSumScal S w₂ := by
  classical simp only [orbSumScal_def, Pi.add_apply, Finset.sum_add_distrib]

/-- The parabolic orbital sum $\sum_{A \in S,\, \mathrm{IsParabolic}(A)} w(A)$ over a finite set $S
\subseteq M_2(R)$ of orbital representatives. -/
noncomputable def orbSumPar (S : Finset (Matrix (Fin 2) (Fin 2) R))
    (w : Matrix (Fin 2) (Fin 2) R → M) : M := by classical exact ∑ A ∈ S with A.IsParabolic, w A

/-- Definitional formula for `Matrix.orbSumPar` with any `DecidablePred` instance. -/
lemma orbSumPar_def (S : Finset (Matrix (Fin 2) (Fin 2) R)) (w : Matrix (Fin 2) (Fin 2) R → M)
    [DecidablePred fun A : Matrix (Fin 2) (Fin 2) R ↦ A.IsParabolic] :
    orbSumPar S w = ∑ A ∈ S with A.IsParabolic, w A := by dsimp only [orbSumPar]; congr

/-- The parabolic orbital sum over the empty finset vanishes. -/
@[simp, grind =] lemma orbSumPar_empty (w : Matrix (Fin 2) (Fin 2) R → M) :
    orbSumPar (∅ : Finset (Matrix (Fin 2) (Fin 2) R)) w = 0 := by
  classical rw [orbSumPar_def, Finset.filter_empty, Finset.sum_empty]

/-- The parabolic orbital sum of the zero weight vanishes. -/
@[simp, grind =] lemma orbSumPar_zero (S : Finset (Matrix (Fin 2) (Fin 2) R)) :
    orbSumPar S (0 : Matrix (Fin 2) (Fin 2) R → M) = 0 := by classical simp [orbSumPar_def]

/-- Additivity of `Matrix.orbSumPar` in the orbital weight. -/
theorem orbSumPar_add (S : Finset (Matrix (Fin 2) (Fin 2) R))
    (w₁ w₂ : Matrix (Fin 2) (Fin 2) R → M) :
    orbSumPar S (w₁ + w₂) = orbSumPar S w₁ + orbSumPar S w₂ := by
  classical simp only [orbSumPar_def, Pi.add_apply, Finset.sum_add_distrib]

end OrbitalSumsCommRing

section OrbitalSumsPreorder
variable {R M : Type*} [CommRing R] [Preorder R] [AddCommMonoid M]

/-- The elliptic orbital sum $\sum_{A \in S,\, \mathrm{IsElliptic}(A)} w(A)$ over a finite set $S
\subseteq M_2(R)$ of orbital representatives. -/
noncomputable def orbSumEll (S : Finset (Matrix (Fin 2) (Fin 2) R))
    (w : Matrix (Fin 2) (Fin 2) R → M) : M := by classical exact ∑ A ∈ S with A.IsElliptic, w A

/-- Definitional formula for `Matrix.orbSumEll` with any `DecidablePred` instance. -/
lemma orbSumEll_def (S : Finset (Matrix (Fin 2) (Fin 2) R)) (w : Matrix (Fin 2) (Fin 2) R → M)
    [DecidablePred fun A : Matrix (Fin 2) (Fin 2) R ↦ A.IsElliptic] :
    orbSumEll S w = ∑ A ∈ S with A.IsElliptic, w A := by dsimp only [orbSumEll]; congr

/-- The elliptic orbital sum over the empty finset vanishes. -/
@[simp, grind =] lemma orbSumEll_empty (w : Matrix (Fin 2) (Fin 2) R → M) :
    orbSumEll (∅ : Finset (Matrix (Fin 2) (Fin 2) R)) w = 0 := by
  classical rw [orbSumEll_def, Finset.filter_empty, Finset.sum_empty]

/-- The elliptic orbital sum of the zero weight vanishes. -/
@[simp, grind =] lemma orbSumEll_zero (S : Finset (Matrix (Fin 2) (Fin 2) R)) :
    orbSumEll S (0 : Matrix (Fin 2) (Fin 2) R → M) = 0 := by classical simp [orbSumEll_def]

/-- Additivity of `Matrix.orbSumEll` in the orbital weight. -/
theorem orbSumEll_add (S : Finset (Matrix (Fin 2) (Fin 2) R))
    (w₁ w₂ : Matrix (Fin 2) (Fin 2) R → M) :
    orbSumEll S (w₁ + w₂) = orbSumEll S w₁ + orbSumEll S w₂ := by
  classical simp only [orbSumEll_def, Pi.add_apply, Finset.sum_add_distrib]

/-- The hyperbolic orbital sum $\sum_{A \in S,\, \mathrm{IsHyperbolic}(A)} w(A)$ over a finite set
$S \subseteq M_2(R)$ of orbital representatives. -/
noncomputable def orbSumHyp (S : Finset (Matrix (Fin 2) (Fin 2) R))
    (w : Matrix (Fin 2) (Fin 2) R → M) : M := by classical exact ∑ A ∈ S with A.IsHyperbolic, w A

/-- Definitional formula for `Matrix.orbSumHyp` with any `DecidablePred` instance. -/
lemma orbSumHyp_def (S : Finset (Matrix (Fin 2) (Fin 2) R)) (w : Matrix (Fin 2) (Fin 2) R → M)
    [DecidablePred fun A : Matrix (Fin 2) (Fin 2) R ↦ A.IsHyperbolic] :
    orbSumHyp S w = ∑ A ∈ S with A.IsHyperbolic, w A := by dsimp only [orbSumHyp]; congr

/-- The hyperbolic orbital sum over the empty finset vanishes. -/
@[simp, grind =] lemma orbSumHyp_empty (w : Matrix (Fin 2) (Fin 2) R → M) :
    orbSumHyp (∅ : Finset (Matrix (Fin 2) (Fin 2) R)) w = 0 := by
  classical rw [orbSumHyp_def, Finset.filter_empty, Finset.sum_empty]

/-- The hyperbolic orbital sum of the zero weight vanishes. -/
@[simp, grind =] lemma orbSumHyp_zero (S : Finset (Matrix (Fin 2) (Fin 2) R)) :
    orbSumHyp S (0 : Matrix (Fin 2) (Fin 2) R → M) = 0 := by classical simp [orbSumHyp_def]

/-- Additivity of `Matrix.orbSumHyp` in the orbital weight. -/
theorem orbSumHyp_add (S : Finset (Matrix (Fin 2) (Fin 2) R))
    (w₁ w₂ : Matrix (Fin 2) (Fin 2) R → M) :
    orbSumHyp S (w₁ + w₂) = orbSumHyp S w₁ + orbSumHyp S w₂ := by
  classical simp only [orbSumHyp_def, Pi.add_apply, Finset.sum_add_distrib]

end OrbitalSumsPreorder

section OrbitalSumsAndBalance
variable {R M ι : Type*} [CommRing R] [LinearOrder R] [AddCommMonoid M]

/-- Exact four-term geometric-side orbital decomposition: any finite sum over $S \subseteq M_2(R)$
decomposes into its central, parabolic, elliptic, and hyperbolic orbital partial sums. -/
theorem sum_eq_orbSumScal_add_orbSumPar_add_orbSumEll_add_orbSumHyp
    (S : Finset (Matrix (Fin 2) (Fin 2) R)) (w : Matrix (Fin 2) (Fin 2) R → M) :
    ∑ A ∈ S, w A = orbSumScal S w + orbSumPar S w + orbSumEll S w + orbSumHyp S w := by
  classical
  rw [orbSumScal_def, orbSumPar_def, orbSumEll_def, orbSumHyp_def,
    ← Finset.sum_filter_add_sum_filter_not S (fun A ↦ A.discr = 0) w]
  have hzero : ({A ∈ S | A.discr = 0} : Finset _) =
      ({A ∈ S | A ∈ Set.range (scalar (Fin 2))} ∪ {A ∈ S | A.IsParabolic}) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_union,
      discr_eq_zero_iff_mem_range_scalar_or_isParabolic, and_or_left]
  have hnonzero : ({A ∈ S | ¬ A.discr = 0} : Finset _) =
      ({A ∈ S | A.IsElliptic} ∪ {A ∈ S | A.IsHyperbolic}) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_union, ← ne_eq, ne_iff_lt_or_gt, isElliptic_iff,
      isHyperbolic_iff, and_or_left]
  have hd₁ : Disjoint ({A ∈ S | A ∈ Set.range (scalar (Fin 2))} : Finset _)
      {A ∈ S | A.IsParabolic} := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.1 h₁
  have hd₂ : Disjoint ({A ∈ S | A.IsElliptic} : Finset _) {A ∈ S | A.IsHyperbolic} :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ lt_asymm h₁ h₂
  rw [hzero, Finset.sum_union hd₁, hnonzero, Finset.sum_union hd₂, ← add_assoc]

/-- Decomposed $\mathrm{GL}_2$ Arthur–Selberg spectral-geometric trace balance: the discrete
spectral sum $\sum_{\pi \in S_{\mathrm{disc}}} w_{\mathrm{disc}}(\pi)$ plus the continuous
Eisenstein term $w_{\mathrm{cont}}$ equals the sum of the central, parabolic, elliptic, and
hyperbolic orbital sums over $S_{\mathrm{orb}} \subseteq M_2(R)$. -/
def IsArthurSelbergBalanced (S_disc : Finset ι) (w_disc : ι → M) (w_cont : M)
    (S_orb : Finset (Matrix (Fin 2) (Fin 2) R)) (w_orb : Matrix (Fin 2) (Fin 2) R → M) : Prop :=
  (∑ π ∈ S_disc, w_disc π) + w_cont =
    orbSumScal S_orb w_orb + orbSumPar S_orb w_orb + orbSumEll S_orb w_orb + orbSumHyp S_orb w_orb

/-- Definitional equation for `Matrix.IsArthurSelbergBalanced`. -/
lemma isArthurSelbergBalanced_def (S_disc : Finset ι) (w_disc : ι → M) (w_cont : M)
    (S_orb : Finset (Matrix (Fin 2) (Fin 2) R)) (w_orb : Matrix (Fin 2) (Fin 2) R → M) :
    IsArthurSelbergBalanced S_disc w_disc w_cont S_orb w_orb =
      ((∑ π ∈ S_disc, w_disc π) + w_cont =
        orbSumScal S_orb w_orb + orbSumPar S_orb w_orb + orbSumEll S_orb w_orb +
          orbSumHyp S_orb w_orb) := rfl

/-- Logical characterization of `Matrix.IsArthurSelbergBalanced`. -/
@[simp, grind =] lemma isArthurSelbergBalanced_iff (S_disc : Finset ι) (w_disc : ι → M) (w_cont : M)
    (S_orb : Finset (Matrix (Fin 2) (Fin 2) R)) (w_orb : Matrix (Fin 2) (Fin 2) R → M) :
    IsArthurSelbergBalanced S_disc w_disc w_cont S_orb w_orb ↔
      (∑ π ∈ S_disc, w_disc π) + w_cont =
        orbSumScal S_orb w_orb + orbSumPar S_orb w_orb + orbSumEll S_orb w_orb +
          orbSumHyp S_orb w_orb := Iff.rfl

/-- Under `Matrix.IsArthurSelbergBalanced`, the discrete plus continuous spectral trace equals the
unfiltered geometric orbital sum $\sum_{A \in S_{\mathrm{orb}}} w_{\mathrm{orb}}(A)$. -/
theorem IsArthurSelbergBalanced.sum_eq_sum_orb
    {S_disc : Finset ι} {w_disc : ι → M} {w_cont : M}
    {S_orb : Finset (Matrix (Fin 2) (Fin 2) R)} {w_orb : Matrix (Fin 2) (Fin 2) R → M}
    (h : IsArthurSelbergBalanced S_disc w_disc w_cont S_orb w_orb) :
    (∑ π ∈ S_disc, w_disc π) + w_cont = ∑ A ∈ S_orb, w_orb A := by
  rw [h, ← sum_eq_orbSumScal_add_orbSumPar_add_orbSumEll_add_orbSumHyp]
end OrbitalSumsAndBalance

section OrbitalSpectralBounds
variable {R M ι : Type*} [CommRing R] [LinearOrder R]
  [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]

/-- Subset spectral positivity bound: under `Matrix.IsArthurSelbergBalanced` with nonnegative
discrete weights and nonnegative continuous contribution, every sub-sum over $T \subseteq
S_{\mathrm{disc}}$ is bounded above by the full geometric orbital sum. -/
theorem IsArthurSelbergBalanced.sum_subset_le_sum_orb
    {S_disc : Finset ι} {w_disc : ι → M} {w_cont : M}
    {S_orb : Finset (Matrix (Fin 2) (Fin 2) R)} {w_orb : Matrix (Fin 2) (Fin 2) R → M}
    (h : IsArthurSelbergBalanced S_disc w_disc w_cont S_orb w_orb)
    (hd : ∀ π ∈ S_disc, 0 ≤ w_disc π) (hc : 0 ≤ w_cont) {T : Finset ι} (hT : T ⊆ S_disc) :
    ∑ π ∈ T, w_disc π ≤ ∑ A ∈ S_orb, w_orb A := by
  rw [← h.sum_eq_sum_orb]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hT fun π hπ _ ↦ hd π hπ).trans
    (le_add_of_nonneg_right hc)

/-- Singleton spectral positivity bound: under `Matrix.IsArthurSelbergBalanced` with nonnegative
discrete weights and nonnegative continuous contribution, any single discrete term
$w_{\mathrm{disc}}(\pi_0)$ ($\pi_0 \in S_{\mathrm{disc}}$) is bounded above by the full
geometric orbital sum. -/
theorem IsArthurSelbergBalanced.single_le_sum_orb
    {S_disc : Finset ι} {w_disc : ι → M} {w_cont : M}
    {S_orb : Finset (Matrix (Fin 2) (Fin 2) R)} {w_orb : Matrix (Fin 2) (Fin 2) R → M}
    (h : IsArthurSelbergBalanced S_disc w_disc w_cont S_orb w_orb)
    (hd : ∀ π ∈ S_disc, 0 ≤ w_disc π) (hc : 0 ≤ w_cont) {π₀ : ι} (hπ₀ : π₀ ∈ S_disc) :
    w_disc π₀ ≤ ∑ A ∈ S_orb, w_orb A := by
  rw [← h.sum_eq_sum_orb]
  exact (Finset.single_le_sum hd hπ₀).trans (le_add_of_nonneg_right hc)

/-- Nonnegativity of the geometric orbital sum when discrete and continuous spectral terms are
nonnegative. -/
theorem IsArthurSelbergBalanced.sum_orb_nonneg
    {S_disc : Finset ι} {w_disc : ι → M} {w_cont : M}
    {S_orb : Finset (Matrix (Fin 2) (Fin 2) R)} {w_orb : Matrix (Fin 2) (Fin 2) R → M}
    (h : IsArthurSelbergBalanced S_disc w_disc w_cont S_orb w_orb)
    (hd : ∀ π ∈ S_disc, 0 ≤ w_disc π) (hc : 0 ≤ w_cont) : 0 ≤ ∑ A ∈ S_orb, w_orb A := by
  simpa using h.sum_subset_le_sum_orb hd hc (Finset.empty_subset S_disc)

private lemma ne_of_entry_ne {A B : Matrix (Fin 2) (Fin 2) ℤ} {i j : Fin 2} (h : A i j ≠ B i j) :
    A ≠ B := fun hab ↦ h (congr_fun (congr_fun hab i) j)

/-- Positive non-vacuity witness for `Matrix.IsArthurSelbergBalanced` over $\mathbb{Z}$ on a
four-element orbital set containing central, parabolic, elliptic, and hyperbolic representatives
in $M_2(\mathbb{Z})$. -/
theorem exists_isArthurSelbergBalanced_int :
    ∃ (S_orb : Finset (Matrix (Fin 2) (Fin 2) ℤ)) (w_disc : ℤ → ℤ) (w_cont : ℤ)
      (w_orb : Matrix (Fin 2) (Fin 2) ℤ → ℤ),
      S_orb.Nonempty ∧
      IsArthurSelbergBalanced ({0, 1, 2} : Finset ℤ) w_disc w_cont S_orb w_orb := by
  let A_scal : Matrix (Fin 2) (Fin 2) ℤ := 1
  let A_par : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![0, 1]]
  let A_ell : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, -1], ![1, 0]]
  let A_hyp : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 0], ![0, 1]]
  let S_orb : Finset (Matrix (Fin 2) (Fin 2) ℤ) := {A_scal, A_par, A_ell, A_hyp}
  have hsp : A_scal ≠ A_par := ne_of_entry_ne (i := 0) (j := 1) (by decide)
  have hse : A_scal ≠ A_ell := ne_of_entry_ne (i := 0) (j := 0) (by decide)
  have hsh : A_scal ≠ A_hyp := ne_of_entry_ne (i := 0) (j := 0) (by decide)
  have hpe : A_par ≠ A_ell := ne_of_entry_ne (i := 0) (j := 0) (by decide)
  have hph : A_par ≠ A_hyp := ne_of_entry_ne (i := 0) (j := 0) (by decide)
  have heh : A_ell ≠ A_hyp := ne_of_entry_ne (i := 0) (j := 0) (by decide)
  refine ⟨S_orb, fun n ↦ n + 2, 3, fun _ ↦ 3, ⟨A_scal, by simp [S_orb]⟩, ?_⟩
  rw [isArthurSelbergBalanced_iff, ← sum_eq_orbSumScal_add_orbSumPar_add_orbSumEll_add_orbSumHyp]
  have hcard : ∑ _A ∈ S_orb, (3 : ℤ) = 12 := by simp [S_orb, hsp, hse, hsh, hpe, hph, heh]
  rw [hcard]; decide

/-- Negative non-tautology witness for `Matrix.IsArthurSelbergBalanced` over $\mathbb{Z}$. -/
theorem exists_not_isArthurSelbergBalanced_int :
    ∃ (S_orb : Finset (Matrix (Fin 2) (Fin 2) ℤ)) (w_disc : ℤ → ℤ) (w_cont : ℤ)
      (w_orb : Matrix (Fin 2) (Fin 2) ℤ → ℤ),
      ¬ IsArthurSelbergBalanced ({0, 1} : Finset ℤ) w_disc w_cont S_orb w_orb := by
  refine ⟨{1}, fun _ ↦ 1, 0, fun _ ↦ 5, fun h ↦ ?_⟩
  have hsum := h.sum_eq_sum_orb; simp at hsum
end OrbitalSpectralBounds

/-! ### 3. The Trace-Zero Lie Subalgebra $\mathfrak{sl}_2(R)$ and Spin $\mathrm{SL}_2$ Isometries -/

section TracelessSpinSpace
variable {R : Type*} [CommRing R]

/-- Membership characterization for Mathlib's special linear Lie subalgebra
`LieAlgebra.SpecialLinear.sl (Fin 2) R`: $X \in \mathfrak{sl}_2(R) \iff \mathrm{tr}(X) = 0$. -/
@[simp, grind =] theorem mem_sl_fin_two_iff {X : Matrix (Fin 2) (Fin 2) R} :
    X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) R ↔ X.trace = 0 := Iff.rfl

/-- Positive non-vacuity witness: a nonzero matrix in `LieAlgebra.SpecialLinear.sl (Fin 2) ℤ`. -/
theorem exists_mem_sl_fin_two_int :
    ∃ X : Matrix (Fin 2) (Fin 2) ℤ, X ≠ 0 ∧ X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℤ :=
  ⟨Matrix.of ![![1, 0], ![0, -1]],
    fun h ↦ by have h00 := congr_fun (congr_fun h 0) 0; revert h00; decide,
    by rw [mem_sl_fin_two_iff, trace_fin_two]; decide⟩

/-- Negative witness: $I_2 \in M_2(\mathbb{Z})$ does not belong to $\mathfrak{sl}_2(\mathbb{Z})$. -/
theorem exists_not_mem_sl_fin_two_int :
    ∃ X : Matrix (Fin 2) (Fin 2) ℤ, X ∉ LieAlgebra.SpecialLinear.sl (Fin 2) ℤ :=
  ⟨1, by rw [mem_sl_fin_two_iff, trace_fin_two]; decide⟩

/-- Every $X \in \mathfrak{sl}_2(R)$ satisfies $X_{1,1} = -X_{0,0}$. -/
theorem one_one_eq_neg_zero_zero_of_mem_sl {X : Matrix (Fin 2) (Fin 2) R}
    (hX : X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) R) : X 1 1 = -X 0 0 :=
  eq_neg_of_add_eq_zero_right (by have ht := mem_sl_fin_two_iff.mp hX; rwa [trace_fin_two] at ht)

/-- Every $X \in \mathfrak{sl}_2(R)$ satisfies $\Delta(X) = -4\det(X)$. -/
theorem discr_fin_two_of_mem_sl {X : Matrix (Fin 2) (Fin 2) R}
    (hX : X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) R) : X.discr = -4 * X.det := by
  rw [discr_fin_two, mem_sl_fin_two_iff.mp hX]; ring

/-- The level-$N$ determinant quadratic form $Q_N(X) = -N\det(X)$ on $M_2(R)$. -/
def tracelessQuad (N : R) (X : Matrix (Fin 2) (Fin 2) R) : R := -N * X.det

/-- Definitional equation for `Matrix.tracelessQuad`. -/
lemma tracelessQuad_def (N : R) (X : Matrix (Fin 2) (Fin 2) R) : tracelessQuad N X = -N * X.det :=
  rfl

/-- `Matrix.tracelessQuad` vanishes at the zero matrix. -/
@[simp, grind =] lemma tracelessQuad_zero (N : R) :
    tracelessQuad N (0 : Matrix (Fin 2) (Fin 2) R) = 0 := by simp [tracelessQuad_def]

/-- `Matrix.tracelessQuad` vanishes at level $N = 0$. -/
@[simp, grind =] lemma tracelessQuad_zero_left (X : Matrix (Fin 2) (Fin 2) R) :
    tracelessQuad 0 X = 0 := by simp [tracelessQuad_def]

/-- Evenness $Q_N(-X) = Q_N(X)$ of `Matrix.tracelessQuad`. -/
@[simp, grind =] lemma tracelessQuad_neg (N : R) (X : Matrix (Fin 2) (Fin 2) R) :
    tracelessQuad N (-X) = tracelessQuad N X := by
  rw [tracelessQuad_def, tracelessQuad_def, det_neg, Fintype.card_fin]; ring

/-- Quadratic scalar homogeneity $Q_N(c X) = c^2 Q_N(X)$ of `Matrix.tracelessQuad`. -/
@[simp, grind =] lemma tracelessQuad_smul (N c : R) (X : Matrix (Fin 2) (Fin 2) R) :
    tracelessQuad N (c • X) = c ^ 2 * tracelessQuad N X := by
  rw [tracelessQuad_def, tracelessQuad_def, det_smul, Fintype.card_fin]; ring

/-- The level-$N$ symmetric trace bilinear form $B_N(X, Y) = N\,\mathrm{tr}(X Y)$ on $M_2(R)$. -/
def tracelessBilin (N : R) (X Y : Matrix (Fin 2) (Fin 2) R) : R := N * (X * Y).trace

/-- Definitional equation for `Matrix.tracelessBilin`. -/
lemma tracelessBilin_def (N : R) (X Y : Matrix (Fin 2) (Fin 2) R) :
    tracelessBilin N X Y = N * (X * Y).trace := rfl

/-- Symmetry $B_N(X, Y) = B_N(Y, X)$ of `Matrix.tracelessBilin`. -/
theorem tracelessBilin_comm (N : R) (X Y : Matrix (Fin 2) (Fin 2) R) :
    tracelessBilin N X Y = tracelessBilin N Y X := by
  rw [tracelessBilin_def, tracelessBilin_def, trace_mul_comm]

/-- `Matrix.tracelessBilin` vanishes when its first matrix argument is zero. -/
@[simp, grind =] lemma tracelessBilin_zero_left (N : R) (Y : Matrix (Fin 2) (Fin 2) R) :
    tracelessBilin N 0 Y = 0 := by simp [tracelessBilin_def]

/-- `Matrix.tracelessBilin` vanishes when its second matrix argument is zero. -/
@[simp, grind =] lemma tracelessBilin_zero_right (N : R) (X : Matrix (Fin 2) (Fin 2) R) :
    tracelessBilin N X 0 = 0 := by simp [tracelessBilin_def]

/-- `Matrix.tracelessBilin` vanishes at level $N = 0$. -/
@[simp, grind =] lemma tracelessBilin_zero_level (X Y : Matrix (Fin 2) (Fin 2) R) :
    tracelessBilin 0 X Y = 0 := by simp [tracelessBilin_def]

/-- Left negation linearity $B_N(-X, Y) = -B_N(X, Y)$ of `Matrix.tracelessBilin`. -/
@[simp, grind =] lemma tracelessBilin_neg_left (N : R) (X Y : Matrix (Fin 2) (Fin 2) R) :
    tracelessBilin N (-X) Y = -tracelessBilin N X Y := by
  rw [tracelessBilin_def, tracelessBilin_def, neg_mul, trace_neg, mul_neg]

/-- Right negation linearity $B_N(X, -Y) = -B_N(X, Y)$ of `Matrix.tracelessBilin`. -/
@[simp, grind =] lemma tracelessBilin_neg_right (N : R) (X Y : Matrix (Fin 2) (Fin 2) R) :
    tracelessBilin N X (-Y) = -tracelessBilin N X Y := by
  rw [tracelessBilin_def, tracelessBilin_def, mul_neg, trace_neg, mul_neg]

/-- Left additivity of `Matrix.tracelessBilin`. -/
theorem tracelessBilin_add_left (N : R) (X₁ X₂ Y : Matrix (Fin 2) (Fin 2) R) :
    tracelessBilin N (X₁ + X₂) Y = tracelessBilin N X₁ Y + tracelessBilin N X₂ Y := by
  rw [tracelessBilin_def, tracelessBilin_def, tracelessBilin_def, add_mul, trace_add, mul_add]

/-- Right additivity of `Matrix.tracelessBilin`. -/
theorem tracelessBilin_add_right (N : R) (X Y₁ Y₂ : Matrix (Fin 2) (Fin 2) R) :
    tracelessBilin N X (Y₁ + Y₂) = tracelessBilin N X Y₁ + tracelessBilin N X Y₂ := by
  rw [tracelessBilin_def, tracelessBilin_def, tracelessBilin_def, mul_add, trace_add, mul_add]

/-- Left scalar linearity of `Matrix.tracelessBilin`. -/
theorem tracelessBilin_smul_left (N c : R) (X Y : Matrix (Fin 2) (Fin 2) R) :
    tracelessBilin N (c • X) Y = c * tracelessBilin N X Y := by
  rw [tracelessBilin_def, tracelessBilin_def, smul_mul, trace_smul, smul_eq_mul]; ring

/-- Right scalar linearity of `Matrix.tracelessBilin`. -/
theorem tracelessBilin_smul_right (N c : R) (X Y : Matrix (Fin 2) (Fin 2) R) :
    tracelessBilin N X (c • Y) = c * tracelessBilin N X Y := by
  rw [tracelessBilin_def, tracelessBilin_def, Matrix.mul_smul, trace_smul, smul_eq_mul]; ring

/-- Coordinate formula $Q_N(X) = N(X_{0,0}^2 + X_{0,1} X_{1,0})$ for $X \in \mathfrak{sl}_2(R)$. -/
theorem tracelessQuad_eq_mul_sq_add_of_mem_sl (N : R) {X : Matrix (Fin 2) (Fin 2) R}
    (hX : X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) R) :
    tracelessQuad N X = N * (X 0 0 ^ 2 + X 0 1 * X 1 0) := by
  rw [tracelessQuad_def, det_fin_two, one_one_eq_neg_zero_zero_of_mem_sl hX]; ring

/-- Coordinate formula $B_N(X, Y) = N(2 X_{0,0} Y_{0,0} + X_{0,1} Y_{1,0} + X_{1,0} Y_{0,1})$ for
$X, Y \in \mathfrak{sl}_2(R)$. -/
theorem tracelessBilin_eq_of_mem_sl (N : R) {X Y : Matrix (Fin 2) (Fin 2) R}
    (hX : X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) R)
    (hY : Y ∈ LieAlgebra.SpecialLinear.sl (Fin 2) R) :
    tracelessBilin N X Y = N * (2 * X 0 0 * Y 0 0 + X 0 1 * Y 1 0 + X 1 0 * Y 0 1) := by
  rw [tracelessBilin_def, trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two,
    one_one_eq_neg_zero_zero_of_mem_sl hX, one_one_eq_neg_zero_zero_of_mem_sl hY]
  ring

/-- Universal $2 \times 2$ Cayley–Hamilton polarization identity on $M_2(R)$. -/
theorem tracelessQuad_add (N : R) (X Y : Matrix (Fin 2) (Fin 2) R) :
    tracelessQuad N (X + Y) =
      tracelessQuad N X + tracelessQuad N Y + tracelessBilin N X Y - N * (X.trace * Y.trace) := by
  simp only [tracelessQuad_def, tracelessBilin_def, det_fin_two, trace_fin_two,
    Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Polarization identity $Q_N(X + Y) - Q_N(X) - Q_N(Y) = B_N(X, Y)$ when $\mathrm{tr}(X) = 0$. -/
theorem tracelessQuad_sub_eq_tracelessBilin_of_trace_eq_zero (N : R) {X : Matrix (Fin 2) (Fin 2) R}
    (hX : X.trace = 0) (Y : Matrix (Fin 2) (Fin 2) R) :
    tracelessQuad N (X + Y) - tracelessQuad N X - tracelessQuad N Y = tracelessBilin N X Y := by
  rw [tracelessQuad_add, hX, zero_mul, mul_zero, sub_zero]; ring

/-- Polarization identity restricted to elements $X \in \mathfrak{sl}_2(R)$. -/
theorem tracelessQuad_sub_eq_tracelessBilin_of_mem_sl (N : R) {X : Matrix (Fin 2) (Fin 2) R}
    (hX : X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) R) (Y : Matrix (Fin 2) (Fin 2) R) :
    tracelessQuad N (X + Y) - tracelessQuad N X - tracelessQuad N Y = tracelessBilin N X Y :=
  tracelessQuad_sub_eq_tracelessBilin_of_trace_eq_zero N (mem_sl_fin_two_iff.mp hX) Y

/-- Universal diagonal relation $B_N(X, X) = 2 Q_N(X) + N\,\mathrm{tr}(X)^2$ on $M_2(R)$. -/
theorem tracelessBilin_self (N : R) (X : Matrix (Fin 2) (Fin 2) R) :
    tracelessBilin N X X = 2 * tracelessQuad N X + N * X.trace ^ 2 := by
  simp only [tracelessBilin_def, tracelessQuad_def, det_fin_two, trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Diagonal quadratic identity $B_N(X, X) = 2 Q_N(X)$ for trace-zero $X \in M_2(R)$. -/
theorem tracelessBilin_self_of_trace_eq_zero (N : R) {X : Matrix (Fin 2) (Fin 2) R}
    (hX : X.trace = 0) : tracelessBilin N X X = 2 * tracelessQuad N X := by
  rw [tracelessBilin_self, hX, sq, zero_mul, mul_zero, add_zero]

/-- Diagonal quadratic identity $B_N(X, X) = 2 Q_N(X)$ for $X \in \mathfrak{sl}_2(R)$. -/
theorem tracelessBilin_self_of_mem_sl (N : R) {X : Matrix (Fin 2) (Fin 2) R}
    (hX : X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) R) :
    tracelessBilin N X X = 2 * tracelessQuad N X :=
  tracelessBilin_self_of_trace_eq_zero N (mem_sl_fin_two_iff.mp hX)

/-- Binary-quadratic-form trace-zero matrix embedding associating $\begin{pmatrix} b & 2c \\ -2a &
-b \end{pmatrix} \in M_2(R)$ to $(a, b, c)$ over $R$. -/
def bqfTracelessMatrix (a b c : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![b, 2 * c], ![-2 * a, -b]]

/-- Definitional equation for `Matrix.bqfTracelessMatrix`. -/
lemma bqfTracelessMatrix_def (a b c : R) :
    bqfTracelessMatrix a b c = Matrix.of ![![b, 2 * c], ![-2 * a, -b]] := rfl

/-- The $(0, 0)$ entry of `Matrix.bqfTracelessMatrix a b c` is $b$. -/
@[simp, grind =]
lemma bqfTracelessMatrix_zero_zero (a b c : R) : bqfTracelessMatrix a b c 0 0 = b := rfl

/-- The $(0, 1)$ entry of `Matrix.bqfTracelessMatrix a b c` is $2c$. -/
@[simp, grind =]
lemma bqfTracelessMatrix_zero_one (a b c : R) : bqfTracelessMatrix a b c 0 1 = 2 * c := rfl

/-- The $(1, 0)$ entry of `Matrix.bqfTracelessMatrix a b c` is $-2a$. -/
@[simp, grind =]
lemma bqfTracelessMatrix_one_zero (a b c : R) : bqfTracelessMatrix a b c 1 0 = -2 * a := rfl

/-- The $(1, 1)$ entry of `Matrix.bqfTracelessMatrix a b c` is $-b$. -/
@[simp, grind =]
lemma bqfTracelessMatrix_one_one (a b c : R) : bqfTracelessMatrix a b c 1 1 = -b := rfl

/-- Every matrix `Matrix.bqfTracelessMatrix a b c` has trace zero. -/
@[simp, grind =] theorem trace_bqfTracelessMatrix (a b c : R) :
    (bqfTracelessMatrix a b c).trace = 0 := by
  rw [trace_fin_two, bqfTracelessMatrix_zero_zero, bqfTracelessMatrix_one_one, add_neg_cancel]

/-- Every matrix `Matrix.bqfTracelessMatrix a b c` belongs to $\mathfrak{sl}_2(R)$. -/
theorem bqfTracelessMatrix_mem_sl (a b c : R) :
    bqfTracelessMatrix a b c ∈ LieAlgebra.SpecialLinear.sl (Fin 2) R :=
  trace_bqfTracelessMatrix a b c

/-- Determinant of `Matrix.bqfTracelessMatrix a b c`: $\det X(a, b, c) = 4 a c - b^2$. -/
@[simp, grind =] theorem det_bqfTracelessMatrix (a b c : R) :
    (bqfTracelessMatrix a b c).det = 4 * a * c - b ^ 2 := by
  rw [det_fin_two, bqfTracelessMatrix_zero_zero, bqfTracelessMatrix_zero_one,
    bqfTracelessMatrix_one_zero, bqfTracelessMatrix_one_one]; ring

/-- Evaluating `Matrix.tracelessQuad N` on `Matrix.bqfTracelessMatrix a b c` recovers $N$ times the
binary quadratic discriminant $b^2 - 4 a c$. -/
@[simp, grind =] theorem tracelessQuad_bqfTracelessMatrix (N a b c : R) :
    tracelessQuad N (bqfTracelessMatrix a b c) = N * (b ^ 2 - 4 * a * c) := by
  rw [tracelessQuad_def, det_bqfTracelessMatrix]; ring

/-- Matrix discriminant of `Matrix.bqfTracelessMatrix a b c`. -/
theorem discr_bqfTracelessMatrix (a b c : R) :
    (bqfTracelessMatrix a b c).discr = 4 * (b ^ 2 - 4 * a * c) := by
  rw [discr_fin_two, trace_bqfTracelessMatrix, det_bqfTracelessMatrix]; ring

/-- Adjoint spin conjugation $g \cdot X = g X g^{-1}$ of $g \in \mathrm{SL}_2(R)$ on $M_2(R)$. -/
def sl2Conj (g : SL(2, R)) (X : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  g.1 * X * (g⁻¹).1

/-- Definitional equation for `Matrix.sl2Conj`. -/
lemma sl2Conj_def (g : SL(2, R)) (X : Matrix (Fin 2) (Fin 2) R) :
    sl2Conj g X = g.1 * X * (g⁻¹).1 := rfl

/-- Conjugation by $1 \in \mathrm{SL}_2(R)$ acts as the identity on $M_2(R)$. -/
@[simp, grind =] theorem sl2Conj_one (X : Matrix (Fin 2) (Fin 2) R) :
    sl2Conj (1 : SL(2, R)) X = X := by
  rw [sl2Conj_def, inv_one, SpecialLinearGroup.coe_one, one_mul, mul_one]

/-- Group action law $(g_1 g_2) \cdot X = g_1 \cdot (g_2 \cdot X)$ of `Matrix.sl2Conj`. -/
theorem sl2Conj_mul (g₁ g₂ : SL(2, R)) (X : Matrix (Fin 2) (Fin 2) R) :
    sl2Conj (g₁ * g₂) X = sl2Conj g₁ (sl2Conj g₂ X) := by
  rw [sl2Conj_def, sl2Conj_def, sl2Conj_def, _root_.mul_inv_rev, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_mul]
  simp only [Matrix.mul_assoc]

/-- Central sign invariance $(-g) \cdot X = g \cdot X$ of the adjoint spin action. -/
@[simp, grind =] theorem sl2Conj_neg_left (g : SL(2, R)) (X : Matrix (Fin 2) (Fin 2) R) :
    sl2Conj (-g) X = sl2Conj g X := by
  have hneg : (-g : SL(2, R))⁻¹ = -g⁻¹ := by
    apply mul_left_cancel (a := -g); rw [mul_inv_cancel, neg_mul_neg, mul_inv_cancel]
  rw [sl2Conj_def, sl2Conj_def, hneg, SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_neg]
  simp

/-- `Matrix.sl2Conj` fixes the zero matrix. -/
@[simp, grind =] lemma sl2Conj_zero (g : SL(2, R)) :
    sl2Conj g (0 : Matrix (Fin 2) (Fin 2) R) = 0 := by simp [sl2Conj_def]

/-- Additivity of `Matrix.sl2Conj` in the matrix argument. -/
theorem sl2Conj_add (g : SL(2, R)) (X Y : Matrix (Fin 2) (Fin 2) R) :
    sl2Conj g (X + Y) = sl2Conj g X + sl2Conj g Y := by
  rw [sl2Conj_def, sl2Conj_def, sl2Conj_def, mul_add, add_mul]

/-- `Matrix.sl2Conj` commutes with matrix negation. -/
@[simp, grind =] lemma sl2Conj_neg (g : SL(2, R)) (X : Matrix (Fin 2) (Fin 2) R) :
    sl2Conj g (-X) = -sl2Conj g X := by rw [sl2Conj_def, sl2Conj_def, mul_neg, neg_mul]

/-- $R$-scalar linearity of `Matrix.sl2Conj`. -/
theorem sl2Conj_smul (g : SL(2, R)) (c : R) (X : Matrix (Fin 2) (Fin 2) R) :
    sl2Conj g (c • X) = c • sl2Conj g X := by
  rw [sl2Conj_def, sl2Conj_def, Matrix.mul_smul, Matrix.smul_mul]

/-- Multiplicativity $\mathrm{sl2Conj}(g, X Y) = \mathrm{sl2Conj}(g, X)\,\mathrm{sl2Conj}(g, Y)$ of
$\mathrm{SL}_2(R)$ adjoint conjugation. -/
theorem sl2Conj_matrix_mul (g : SL(2, R)) (X Y : Matrix (Fin 2) (Fin 2) R) :
    sl2Conj g (X * Y) = sl2Conj g X * sl2Conj g Y := by
  have hinv : (g⁻¹).1 * g.1 = 1 := by
    rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
  calc
    sl2Conj g (X * Y) = g.1 * X * ((g⁻¹).1 * g.1) * Y * (g⁻¹).1 := by
      rw [hinv, sl2Conj_def]; simp only [mul_one, Matrix.mul_assoc]
    _ = sl2Conj g X * sl2Conj g Y := by simp only [sl2Conj_def, Matrix.mul_assoc]

/-- Trace invariance $\mathrm{tr}(g X g^{-1}) = \mathrm{tr}(X)$ under `Matrix.sl2Conj`. -/
@[simp, grind =] theorem trace_sl2Conj (g : SL(2, R)) (X : Matrix (Fin 2) (Fin 2) R) :
    (sl2Conj g X).trace = X.trace := by
  have hinv : (g⁻¹).1 * g.1 = 1 := by
    rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
  rw [sl2Conj_def, trace_mul_comm, ← Matrix.mul_assoc, hinv, one_mul]

/-- Membership in `LieAlgebra.SpecialLinear.sl (Fin 2) R` is invariant under `Matrix.sl2Conj`. -/
theorem sl2Conj_mem_sl_iff (g : SL(2, R)) (X : Matrix (Fin 2) (Fin 2) R) :
    sl2Conj g X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) R ↔
      X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) R := by
  rw [mem_sl_fin_two_iff, mem_sl_fin_two_iff, trace_sl2Conj]

/-- `LieAlgebra.SpecialLinear.sl (Fin 2) R` is closed under `Matrix.sl2Conj`. -/
theorem sl2Conj_mem_sl (g : SL(2, R)) {X : Matrix (Fin 2) (Fin 2) R}
    (hX : X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) R) :
    sl2Conj g X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) R := (sl2Conj_mem_sl_iff g X).mpr hX

/-- Determinant invariance $\det(g X g^{-1}) = \det(X)$ under `Matrix.sl2Conj`. -/
@[simp, grind =] theorem det_sl2Conj (g : SL(2, R)) (X : Matrix (Fin 2) (Fin 2) R) :
    (sl2Conj g X).det = X.det := by
  rw [sl2Conj_def, det_mul, det_mul, g.prop, (g⁻¹).prop, one_mul, mul_one]

/-- Matrix discriminant invariance under `Matrix.sl2Conj`. -/
@[simp, grind =] theorem discr_sl2Conj (g : SL(2, R)) (X : Matrix (Fin 2) (Fin 2) R) :
    (sl2Conj g X).discr = X.discr := by
  rw [discr_fin_two, discr_fin_two, trace_sl2Conj, det_sl2Conj]

/-- Orthogonal spin invariance $Q_N(g X g^{-1}) = Q_N(X)$ of `Matrix.tracelessQuad`. -/
@[simp, grind =] theorem tracelessQuad_sl2Conj (N : R) (g : SL(2, R))
    (X : Matrix (Fin 2) (Fin 2) R) : tracelessQuad N (sl2Conj g X) = tracelessQuad N X := by
  rw [tracelessQuad_def, tracelessQuad_def, det_sl2Conj]

/-- Orthogonal spin invariance $B_N(g X g^{-1}, g Y g^{-1}) = B_N(X, Y)$ of `Matrix.tracelessBilin`.
-/
@[simp, grind =] theorem tracelessBilin_sl2Conj (N : R) (g : SL(2, R))
    (X Y : Matrix (Fin 2) (Fin 2) R) :
    tracelessBilin N (sl2Conj g X) (sl2Conj g Y) = tracelessBilin N X Y := by
  rw [tracelessBilin_def, tracelessBilin_def, ← sl2Conj_matrix_mul, trace_sl2Conj]

/-- Bundled $R$-linear automorphism of `LieAlgebra.SpecialLinear.sl (Fin 2) R` induced by
`Matrix.sl2Conj g`. -/
def sl2ConjSlLinearEquiv (g : SL(2, R)) :
    LieAlgebra.SpecialLinear.sl (Fin 2) R ≃ₗ[R] LieAlgebra.SpecialLinear.sl (Fin 2) R where
  toFun X := ⟨sl2Conj g X.1, sl2Conj_mem_sl g X.2⟩
  invFun X := ⟨sl2Conj g⁻¹ X.1, sl2Conj_mem_sl g⁻¹ X.2⟩
  left_inv X := Subtype.ext (by dsimp only; rw [← sl2Conj_mul, inv_mul_cancel, sl2Conj_one])
  right_inv X := Subtype.ext (by dsimp only; rw [← sl2Conj_mul, mul_inv_cancel, sl2Conj_one])
  map_add' X Y := Subtype.ext (sl2Conj_add g X.1 Y.1)
  map_smul' c X := Subtype.ext (sl2Conj_smul g c X.1)

/-- Underlying matrix formula for `Matrix.sl2ConjSlLinearEquiv g`. -/
@[simp, grind =] lemma coe_sl2ConjSlLinearEquiv_apply (g : SL(2, R))
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) R) :
    ((sl2ConjSlLinearEquiv g X : LieAlgebra.SpecialLinear.sl (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) = sl2Conj g X.1 := rfl

/-- Underlying matrix formula for `(Matrix.sl2ConjSlLinearEquiv g).symm`. -/
@[simp, grind =] lemma coe_sl2ConjSlLinearEquiv_symm_apply (g : SL(2, R))
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) R) :
    (((sl2ConjSlLinearEquiv g).symm X : LieAlgebra.SpecialLinear.sl (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) = sl2Conj g⁻¹ X.1 := rfl

/-- `Matrix.sl2ConjSlLinearEquiv` sends `1` to `LinearEquiv.refl`. -/
@[simp] theorem sl2ConjSlLinearEquiv_one :
    sl2ConjSlLinearEquiv (1 : SL(2, R)) = LinearEquiv.refl R _ := by ext X i j; simp

/-- `Matrix.sl2ConjSlLinearEquiv` respects multiplication in $\mathrm{SL}_2(R)$. -/
theorem sl2ConjSlLinearEquiv_mul (g₁ g₂ : SL(2, R)) :
    sl2ConjSlLinearEquiv (g₁ * g₂) =
      (sl2ConjSlLinearEquiv g₂).trans (sl2ConjSlLinearEquiv g₁) := by ext X i j; simp [sl2Conj_mul]
end TracelessSpinSpace
end Matrix
