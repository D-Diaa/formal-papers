module

public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

/-!
# Contiguous Principal Submatrices, Band Equivalence, and Maximum-Entropy Optimality

Foundational linear-algebraic and spectral infrastructure for positive-definite band completion on
`Matrix (Fin T) (Fin T) ℝ`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Contiguous principal submatrices (`PaperLib.Matrix.contigSubmatrix`)**: extraction of the
   `len × len` contiguous block at offset `s` (`s + len ≤ T`), nested composition, and inheritance
   of symmetry, Hermitian symmetry, positive semidefiniteness, positive definiteness, and
   `(m, m)`-bandedness.
2. **Band-matching equivalence (`PaperLib.Matrix.AgreesOnBand`) and symmetric bandwidth**:
   equivalence relation `A ≡_m B` (`|i - j| ≤ m → A i j = B i j`), anti-monotonicity in `m`,
   restriction to contiguous submatrices, full-equality collapse when `T ≤ m + 1`, and
   absolute-difference characterization `PaperLib.Matrix.isBanded_self_iff` of
   `Matrix.IsBanded A m m`.
3. **Dempster's trace orthogonality**: vanishing of `(P * (A - B)).trace` when `P.IsBanded m m` and
   `AgreesOnBand A B m`, and the identity `(S₀⁻¹ * S).trace = (T : ℝ)` for invertible `S₀` with
   `(m, m)`-banded inverse.
4. **Strict spectral log-determinant inequality and Dempster maximum-entropy optimality**:
   `Real.log X.det ≤ X.trace - (T : ℝ)` with equality iff `X = 1` for `X.PosDef`, implying that any
   positive-definite `S₀` with `(S₀⁻¹).IsBanded m m` strictly maximizes `Real.log S.det` over
   positive-definite `S` satisfying `AgreesOnBand S S₀ m`, and hence is uniquely determined by its
   `m`-band entries.

## Main definitions

- `PaperLib.Matrix.contigSubmatrix`
- `PaperLib.Matrix.AgreesOnBand`

## Main results

- `PaperLib.Matrix.contigSubmatrix_contigSubmatrix`, `PaperLib.Matrix.contigSubmatrix_zero_self`,
  `PaperLib.Matrix.IsSymm.contigSubmatrix`, `PaperLib.Matrix.IsHermitian.contigSubmatrix`,
  `PaperLib.Matrix.PosSemidef.contigSubmatrix`, `PaperLib.Matrix.PosDef.contigSubmatrix`,
  `PaperLib.Matrix.IsBanded.contigSubmatrix`.
- `PaperLib.Matrix.agreesOnBand_iff`, `PaperLib.Matrix.AgreesOnBand.refl`,
  `PaperLib.Matrix.AgreesOnBand.symm`, `PaperLib.Matrix.AgreesOnBand.trans`,
  `PaperLib.Matrix.AgreesOnBand.mono`, `PaperLib.Matrix.AgreesOnBand.contigSubmatrix`,
  `PaperLib.Matrix.agreesOnBand_iff_eq_of_le`.
- `PaperLib.Matrix.isBanded_self_iff`, `PaperLib.Matrix.isBanded_of_le`.
- `PaperLib.Matrix.trace_mul_sub_eq_zero_of_isBanded`,
  `PaperLib.Matrix.trace_mul_eq_of_isBanded`,
  `PaperLib.Matrix.trace_inv_mul_eq_card_of_isBanded`.
- `PaperLib.Matrix.PosDef.log_det_le_trace_sub`,
  `PaperLib.Matrix.PosDef.log_det_eq_trace_sub_iff`,
  `PaperLib.Matrix.PosDef.log_det_le_of_isBanded_inv`,
  `PaperLib.Matrix.PosDef.log_det_eq_iff_of_isBanded_inv`,
  `PaperLib.Matrix.PosDef.log_det_lt_of_isBanded_inv_of_ne`,
  `PaperLib.Matrix.PosDef.eq_of_isBanded_inv_of_agreesOnBand`.

## References

* A. P. Dempster, *Covariance Selection*, Biometrics 28 (1972), 157–175,
  doi:10.2307/2528966.
* H. Dym and I. Gohberg, *Extensions of band matrices with band inverses*, Linear Algebra and its
  Applications 36 (1981), 1–24, doi:10.1016/0024-3795(81)90215-9.
* R. Grone, C. R. Johnson, E. M. Sá, and H. Wolkowicz, *Positive definite completions of partial
  Hermitian matrices*, Linear Algebra and its Applications 58 (1984), 109–124,
  doi:10.1016/0024-3795(84)90207-6.
* I. Gohberg, S. Goldberg, and M. A. Kaashoek, *Classes of Linear Operators. Vol. I*, Operator
  Theory: Advances and Applications 49, Birkhäuser, Basel, 1990,
  doi:10.1007/978-3-0348-7509-7.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, doi:10.1017/cbo9781139020411.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Contiguous principal submatrices -/

section ContigSubmatrix

variable {R : Type*}

/-- The `len × len` contiguous principal submatrix of `C : Matrix (Fin T) (Fin T) R` starting at
offset `s` (`s + len ≤ T`), with `(i, j)`-entry `C (s + i) (s + j)`. -/
@[expose]
def contigSubmatrix {T : ℕ} (C : Matrix (Fin T) (Fin T) R) (s len : ℕ) (h : s + len ≤ T) :
    Matrix (Fin len) (Fin len) R :=
  fun i j ↦ C ⟨s + i.1, by omega⟩ ⟨s + j.1, by omega⟩

theorem contigSubmatrix_def {T : ℕ} (C : Matrix (Fin T) (Fin T) R) (s len : ℕ) (h : s + len ≤ T) :
    contigSubmatrix C s len h = fun i j ↦ C ⟨s + i.1, by omega⟩ ⟨s + j.1, by omega⟩ :=
  rfl

@[simp, grind =]
theorem contigSubmatrix_apply {T : ℕ} (C : Matrix (Fin T) (Fin T) R) (s len : ℕ) (h : s + len ≤ T)
    (i j : Fin len) :
    contigSubmatrix C s len h i j = C ⟨s + i.1, by omega⟩ ⟨s + j.1, by omega⟩ :=
  rfl

/-- `contigSubmatrix` agrees with `Matrix.submatrix` along the offset embedding `i ↦ s + i`. -/
theorem contigSubmatrix_eq_submatrix {T : ℕ} (C : Matrix (Fin T) (Fin T) R) (s len : ℕ)
    (h : s + len ≤ T) :
    contigSubmatrix C s len h =
      C.submatrix (fun i : Fin len ↦ ⟨s + i.1, by omega⟩)
        (fun i : Fin len ↦ ⟨s + i.1, by omega⟩) :=
  rfl

/-- Nested extraction of contiguous principal submatrices adds the offsets. -/
theorem contigSubmatrix_contigSubmatrix {T : ℕ} (C : Matrix (Fin T) (Fin T) R)
    (s₁ len₁ : ℕ) (h₁ : s₁ + len₁ ≤ T) (s₂ len₂ : ℕ) (h₂ : s₂ + len₂ ≤ len₁) :
    contigSubmatrix (contigSubmatrix C s₁ len₁ h₁) s₂ len₂ h₂ =
      contigSubmatrix C (s₁ + s₂) len₂ (by omega) := by
  ext i j
  simp only [contigSubmatrix_apply]
  congr 1 <;> exact Fin.ext (Nat.add_assoc _ _ _).symm

/-- Extracting the full `T × T` contiguous submatrix at offset `0` returns `C`. -/
@[simp]
theorem contigSubmatrix_zero_self {T : ℕ} (C : Matrix (Fin T) (Fin T) R) (h : 0 + T ≤ T) :
    contigSubmatrix C 0 T h = C := by
  ext i j
  simp

/-- Contiguous principal submatrices depend proof-irrelevantly on the bound `s + len ≤ T`. -/
theorem contigSubmatrix_proof_irrel {T : ℕ} (C : Matrix (Fin T) (Fin T) R) (s len : ℕ)
    (h₁ h₂ : s + len ≤ T) :
    contigSubmatrix C s len h₁ = contigSubmatrix C s len h₂ :=
  rfl

@[simp]
theorem contigSubmatrix_transpose {T : ℕ} (C : Matrix (Fin T) (Fin T) R) (s len : ℕ)
    (h : s + len ≤ T) :
    contigSubmatrix Cᵀ s len h = (contigSubmatrix C s len h)ᵀ :=
  rfl

@[simp]
theorem contigSubmatrix_conjTranspose [Star R] {T : ℕ} (C : Matrix (Fin T) (Fin T) R) (s len : ℕ)
    (h : s + len ≤ T) :
    contigSubmatrix Cᴴ s len h = (contigSubmatrix C s len h)ᴴ :=
  rfl

/-- Every contiguous principal submatrix of a symmetric matrix is symmetric. -/
theorem IsSymm.contigSubmatrix {T : ℕ} {C : Matrix (Fin T) (Fin T) R} (hC : C.IsSymm)
    (s len : ℕ) (h : s + len ≤ T) : (contigSubmatrix C s len h).IsSymm := by
  rw [contigSubmatrix_eq_submatrix]
  exact hC.submatrix _

/-- Every contiguous principal submatrix of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.contigSubmatrix [Star R] {T : ℕ} {C : Matrix (Fin T) (Fin T) R}
    (hC : C.IsHermitian) (s len : ℕ) (h : s + len ≤ T) :
    (contigSubmatrix C s len h).IsHermitian := by
  rw [contigSubmatrix_eq_submatrix]
  exact hC.submatrix _

/-- Every contiguous principal submatrix of an `(l, u)`-banded matrix is `(l, u)`-banded. -/
theorem IsBanded.contigSubmatrix [Zero R] {T l u : ℕ} {C : Matrix (Fin T) (Fin T) R}
    (hC : C.IsBanded l u) (s len : ℕ) (h : s + len ≤ T) :
    (contigSubmatrix C s len h).IsBanded l u := by
  rw [isBanded_def] at hC ⊢
  intro i j hgt
  simp only [contigSubmatrix_apply]
  exact hC ⟨s + i.1, by omega⟩ ⟨s + j.1, by omega⟩ (by simpa [Nat.cast_add] using hgt)

end ContigSubmatrix

section ContigSubmatrixDefinite

variable {R : Type*} [Ring R] [PartialOrder R] [StarRing R]

/-- Every contiguous principal submatrix of a positive-semidefinite matrix is positive
semidefinite. -/
theorem PosSemidef.contigSubmatrix {T : ℕ} {C : Matrix (Fin T) (Fin T) R} (hC : C.PosSemidef)
    (s len : ℕ) (h : s + len ≤ T) : (contigSubmatrix C s len h).PosSemidef := by
  rw [contigSubmatrix_eq_submatrix]
  exact hC.submatrix _

/-- Every contiguous principal submatrix of a positive-definite matrix is positive definite. -/
theorem PosDef.contigSubmatrix {T : ℕ} {C : Matrix (Fin T) (Fin T) R} (hC : C.PosDef)
    (s len : ℕ) (h : s + len ≤ T) : (contigSubmatrix C s len h).PosDef := by
  rw [contigSubmatrix_eq_submatrix]
  refine hC.submatrix fun i j hij ↦ ?_
  have hval : s + i.1 = s + j.1 := congrArg Fin.val hij
  exact Fin.ext (by omega)

end ContigSubmatrixDefinite

/-! ### Band-matching equivalence and symmetric bandwidth -/

section AgreesOnBand

variable {R : Type*}

/-- Two `T × T` matrices `A` and `B` agree on the `m`-band (`A ≡_m B`) if `A i j = B i j` whenever
`|(i : ℤ) - (j : ℤ)| ≤ m`. -/
@[expose]
def AgreesOnBand {T : ℕ} (A B : Matrix (Fin T) (Fin T) R) (m : ℕ) : Prop :=
  ∀ i j : Fin T, |(i : ℤ) - (j : ℤ)| ≤ (m : ℤ) → A i j = B i j

theorem agreesOnBand_def {T : ℕ} (A B : Matrix (Fin T) (Fin T) R) (m : ℕ) :
    AgreesOnBand A B m ↔ ∀ i j : Fin T, |(i : ℤ) - (j : ℤ)| ≤ (m : ℤ) → A i j = B i j :=
  Iff.rfl

@[grind =]
theorem agreesOnBand_iff {T : ℕ} {A B : Matrix (Fin T) (Fin T) R} {m : ℕ} :
    AgreesOnBand A B m ↔ ∀ i j : Fin T, |(i : ℤ) - (j : ℤ)| ≤ (m : ℤ) → A i j = B i j :=
  Iff.rfl

/-- `AgreesOnBand` is reflexive. -/
theorem AgreesOnBand.refl {T : ℕ} (A : Matrix (Fin T) (Fin T) R) (m : ℕ) :
    AgreesOnBand A A m :=
  fun _ _ _ ↦ rfl

/-- `AgreesOnBand` is symmetric. -/
theorem AgreesOnBand.symm {T : ℕ} {A B : Matrix (Fin T) (Fin T) R} {m : ℕ}
    (h : AgreesOnBand A B m) : AgreesOnBand B A m :=
  fun i j hij ↦ (h i j hij).symm

/-- `AgreesOnBand` is transitive. -/
theorem AgreesOnBand.trans {T : ℕ} {A B C : Matrix (Fin T) (Fin T) R} {m : ℕ}
    (hAB : AgreesOnBand A B m) (hBC : AgreesOnBand B C m) : AgreesOnBand A C m :=
  fun i j hij ↦ (hAB i j hij).trans (hBC i j hij)

/-- `AgreesOnBand` is anti-monotone in the bandwidth `m`: agreement on a wider band `m₂` implies
agreement on any narrower band `m₁ ≤ m₂`. -/
theorem AgreesOnBand.mono {T : ℕ} {A B : Matrix (Fin T) (Fin T) R} {m₁ m₂ : ℕ}
    (h : AgreesOnBand A B m₂) (hm : m₁ ≤ m₂) : AgreesOnBand A B m₁ :=
  fun i j hij ↦ h i j (hij.trans (Nat.cast_le.mpr hm))

/-- Band agreement is inherited by every contiguous principal submatrix. -/
theorem AgreesOnBand.contigSubmatrix {T : ℕ} {A B : Matrix (Fin T) (Fin T) R} {m : ℕ}
    (h : AgreesOnBand A B m) (s len : ℕ) (hs : s + len ≤ T) :
    AgreesOnBand (contigSubmatrix A s len hs) (contigSubmatrix B s len hs) m := by
  intro i j hij
  simp only [contigSubmatrix_apply]
  refine h ⟨s + i.1, by omega⟩ ⟨s + j.1, by omega⟩ ?_
  simpa [Nat.cast_add] using hij

/-- When `T ≤ m + 1`, every index pair in `Fin T` lies within distance `m`, so `AgreesOnBand A B m`
is equivalent to full matrix equality `A = B`. -/
theorem agreesOnBand_iff_eq_of_le {T m : ℕ} {A B : Matrix (Fin T) (Fin T) R} (hT : T ≤ m + 1) :
    AgreesOnBand A B m ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ AgreesOnBand.refl A m⟩
  ext i j
  exact h i j (by rw [abs_le]; omega)

/-- Symmetric bandwidth characterization: `A.IsBanded m m` holds if and only if `A i j = 0`
whenever `|(i : ℤ) - (j : ℤ)| > m`. -/
theorem isBanded_self_iff {T : ℕ} {A : Matrix (Fin T) (Fin T) R} [Zero R] {m : ℕ} :
    A.IsBanded m m ↔ ∀ i j : Fin T, |(i : ℤ) - (j : ℤ)| > (m : ℤ) → A i j = 0 := by
  rw [isBanded_def]
  refine ⟨fun h i j hij ↦ h i j ?_, fun h i j hij ↦ h i j ?_⟩
  · rw [gt_iff_lt, lt_abs] at hij; omega
  · rw [gt_iff_lt, lt_abs]; omega

/-- When `T ≤ m + 1`, every `T × T` matrix is automatically `(m, m)`-banded. -/
theorem isBanded_of_le [Zero R] {T m : ℕ} (A : Matrix (Fin T) (Fin T) R) (hT : T ≤ m + 1) :
    A.IsBanded m m := by
  rw [isBanded_self_iff]
  intro i j hij
  exfalso
  rw [gt_iff_lt, lt_abs] at hij
  omega

end AgreesOnBand

/-! ### Dempster's trace orthogonality -/

section TraceOrthogonality

/-- **Dempster's trace orthogonality**: if `P` has symmetric bandwidth `m` (`P.IsBanded m m`) and
`A` and `B` agree on the `m`-band, then `(P * (A - B)).trace = 0`. -/
theorem trace_mul_sub_eq_zero_of_isBanded {R : Type*} [Ring R] {T m : ℕ}
    {P A B : Matrix (Fin T) (Fin T) R} (hP : P.IsBanded m m) (hAB : AgreesOnBand A B m) :
    (P * (A - B)).trace = 0 := by
  rw [isBanded_self_iff] at hP
  rw [trace]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [diag_apply, _root_.Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [_root_.Matrix.sub_apply]
  by_cases hij : |(i : ℤ) - (j : ℤ)| ≤ (m : ℤ)
  · have hji : |(j : ℤ) - (i : ℤ)| ≤ (m : ℤ) := by rwa [abs_sub_comm]
    rw [hAB j i hji, sub_self, mul_zero]
  · rw [hP i j (not_le.mp hij), zero_mul]

/-- If `P.IsBanded m m` and `AgreesOnBand A B m`, then `(P * A).trace = (P * B).trace`. -/
theorem trace_mul_eq_of_isBanded {R : Type*} [Ring R] {T m : ℕ}
    {P A B : Matrix (Fin T) (Fin T) R} (hP : P.IsBanded m m) (hAB : AgreesOnBand A B m) :
    (P * A).trace = (P * B).trace := by
  have h0 := trace_mul_sub_eq_zero_of_isBanded hP hAB
  rwa [_root_.Matrix.mul_sub, trace_sub, sub_eq_zero] at h0

/-- For `S₀, S : Matrix (Fin T) (Fin T) ℝ` with `(S₀⁻¹).IsBanded m m` and
`AgreesOnBand S S₀ m`, one has `(S₀⁻¹ * (S - S₀)).trace = 0`. -/
theorem trace_inv_mul_sub_eq_zero_of_isBanded {T m : ℕ} {S₀ S : Matrix (Fin T) (Fin T) ℝ}
    (hBand : (S₀⁻¹).IsBanded m m) (hAg : AgreesOnBand S S₀ m) :
    (S₀⁻¹ * (S - S₀)).trace = 0 :=
  trace_mul_sub_eq_zero_of_isBanded hBand hAg

/-- **Dempster's trace identity**: for an invertible matrix `S₀ : Matrix (Fin T) (Fin T) ℝ` whose
inverse is `(m, m)`-banded and any `S` agreeing with `S₀` on the `m`-band,
`(S₀⁻¹ * S).trace = (T : ℝ)`. -/
theorem trace_inv_mul_eq_card_of_isBanded {T m : ℕ} {S₀ S : Matrix (Fin T) (Fin T) ℝ}
    (hUnit : IsUnit S₀) (hBand : (S₀⁻¹).IsBanded m m) (hAg : AgreesOnBand S S₀ m) :
    (S₀⁻¹ * S).trace = (T : ℝ) := by
  have hdet : IsUnit S₀.det := (isUnit_iff_isUnit_det S₀).mp hUnit
  rw [trace_mul_eq_of_isBanded hBand hAg, nonsing_inv_mul _ hdet, trace_one, Fintype.card_fin]

end TraceOrthogonality

/-! ### Strict spectral log-determinant inequality and maximum-entropy optimality -/

section LogDetOptimality

/-- **Strict spectral log-determinant upper bound**: for every positive-definite real matrix
`X : Matrix (Fin T) (Fin T) ℝ`, `Real.log X.det ≤ X.trace - (T : ℝ)`. -/
theorem PosDef.log_det_le_trace_sub {T : ℕ} {X : Matrix (Fin T) (Fin T) ℝ} (hX : X.PosDef) :
    Real.log X.det ≤ X.trace - (T : ℝ) := by
  have hdet : X.det = ∏ i : Fin T, hX.isHermitian.eigenvalues i := by
    simpa using hX.isHermitian.det_eq_prod_eigenvalues
  have htr : X.trace = ∑ i : Fin T, hX.isHermitian.eigenvalues i := by
    simpa using hX.isHermitian.trace_eq_sum_eigenvalues
  have hpos : ∀ i : Fin T, 0 < hX.isHermitian.eigenvalues i := hX.eigenvalues_pos
  rw [hdet, Real.log_prod (fun i _ ↦ (hpos i).ne'), htr]
  calc
    ∑ i : Fin T, Real.log (hX.isHermitian.eigenvalues i)
      ≤ ∑ i : Fin T, (hX.isHermitian.eigenvalues i - 1) :=
        Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (hpos i)
    _ = (∑ i : Fin T, hX.isHermitian.eigenvalues i) - (T : ℝ) := by
        simp [Finset.sum_sub_distrib]

/-- Equality `Real.log X.det = X.trace - (T : ℝ)` holds for positive-definite
`X : Matrix (Fin T) (Fin T) ℝ` if and only if `X = 1`. -/
theorem PosDef.log_det_eq_trace_sub_iff {T : ℕ} {X : Matrix (Fin T) (Fin T) ℝ} (hX : X.PosDef) :
    Real.log X.det = X.trace - (T : ℝ) ↔ X = 1 := by
  refine ⟨fun heq ↦ ?_, fun h1 ↦ by subst h1; simp⟩
  have hdet : X.det = ∏ i : Fin T, hX.isHermitian.eigenvalues i := by
    simpa using hX.isHermitian.det_eq_prod_eigenvalues
  have htr : X.trace = ∑ i : Fin T, hX.isHermitian.eigenvalues i := by
    simpa using hX.isHermitian.trace_eq_sum_eigenvalues
  have hpos : ∀ i : Fin T, 0 < hX.isHermitian.eigenvalues i := hX.eigenvalues_pos
  have hsum_eq :
      ∑ i : Fin T, Real.log (hX.isHermitian.eigenvalues i) =
        ∑ i : Fin T, (hX.isHermitian.eigenvalues i - 1) := by
    rw [hdet, Real.log_prod (fun i _ ↦ (hpos i).ne'), htr] at heq
    linarith [show ∑ i : Fin T, (hX.isHermitian.eigenvalues i - 1) =
      (∑ i : Fin T, hX.isHermitian.eigenvalues i) - (T : ℝ) by simp [Finset.sum_sub_distrib]]
  have heig_one : ∀ i : Fin T, hX.isHermitian.eigenvalues i = 1 := by
    intro i
    by_contra hne
    have hlt : Real.log (hX.isHermitian.eigenvalues i) < hX.isHermitian.eigenvalues i - 1 :=
      Real.log_lt_sub_one_of_pos (hpos i) hne
    have hsum_lt :
        ∑ j : Fin T, Real.log (hX.isHermitian.eigenvalues j) <
          ∑ j : Fin T, (hX.isHermitian.eigenvalues j - 1) :=
      Finset.sum_lt_sum (fun j _ ↦ Real.log_le_sub_one_of_pos (hpos j)) ⟨i, Finset.mem_univ i, hlt⟩
    exact hsum_lt.ne hsum_eq
  have hdiag :
      diagonal (RCLike.ofReal ∘ hX.isHermitian.eigenvalues) = (1 : Matrix (Fin T) (Fin T) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [heig_one i]
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  calc
    X = Unitary.conjStarAlgAut ℝ _ hX.isHermitian.eigenvectorUnitary
          (diagonal (RCLike.ofReal ∘ hX.isHermitian.eigenvalues)) :=
        hX.isHermitian.spectral_theorem
    _ = 1 := by rw [hdiag, map_one]

/-- Helper packaging Cholesky conjugation `X = Fᵀ * S * F` where `F * Fᵀ = S₀⁻¹`. -/
private theorem cholesky_conj_identities {T m : ℕ} {S₀ S : Matrix (Fin T) (Fin T) ℝ}
    (hS₀ : S₀.PosDef) (hS : S.PosDef) (hBand : (S₀⁻¹).IsBanded m m)
    (hAg : AgreesOnBand S S₀ m) :
    ∃ F : Matrix (Fin T) (Fin T) ℝ,
      IsUnit F ∧ F * Fᵀ = S₀⁻¹ ∧ (Fᵀ * S * F).PosDef ∧
      Real.log (Fᵀ * S * F).det = Real.log S.det - Real.log S₀.det ∧
      (Fᵀ * S * F).trace = (T : ℝ) := by
  let A : TauCeti.PosDefMatrix T :=
    ⟨⟨S₀⁻¹, isHermitian_iff_isSelfAdjoint.mp hS₀.inv.isHermitian⟩, hS₀.inv⟩
  let F : Matrix (Fin T) (Fin T) ℝ := (TauCeti.cholesky A).1
  have hFF : F * Fᵀ = S₀⁻¹ := TauCeti.cholesky_mul_transpose A
  have hUnitF : IsUnit F := vecMul_injective_iff_isUnit.mp (TauCeti.cholesky A).vecMul_injective
  have hXpos : (Fᵀ * S * F).PosDef := by
    have hstar : star F = Fᵀ := rfl
    rw [← hstar]
    exact (_root_.Matrix.IsUnit.posDef_star_left_conjugate_iff hUnitF).mpr hS
  have hdetF_mul : F.det * F.det = (S₀.det)⁻¹ := by
    have h1 := congrArg _root_.Matrix.det hFF
    rw [det_mul, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv'] at h1
    exact h1
  have hdetX : (Fᵀ * S * F).det = (S₀.det)⁻¹ * S.det := by
    rw [det_mul, det_mul, det_transpose]
    calc
      F.det * S.det * F.det = (F.det * F.det) * S.det := by ring
      _ = (S₀.det)⁻¹ * S.det := by rw [hdetF_mul]
  have hlogX : Real.log (Fᵀ * S * F).det = Real.log S.det - Real.log S₀.det := by
    rw [hdetX, Real.log_mul (inv_ne_zero hS₀.det_pos.ne') hS.det_pos.ne', Real.log_inv]
    ring
  have htrX : (Fᵀ * S * F).trace = (T : ℝ) := by
    rw [trace_mul_comm, ← _root_.Matrix.mul_assoc, hFF]
    exact trace_inv_mul_eq_card_of_isBanded hS₀.isUnit hBand hAg
  exact ⟨F, hUnitF, hFF, hXpos, hlogX, htrX⟩

/-- **Dempster's maximum-entropy inequality**: if `S₀` and `S` are positive definite,
`(S₀⁻¹).IsBanded m m`, and `AgreesOnBand S S₀ m`, then `Real.log S.det ≤ Real.log S₀.det`. -/
theorem PosDef.log_det_le_of_isBanded_inv {T m : ℕ} {S₀ S : Matrix (Fin T) (Fin T) ℝ}
    (hS₀ : S₀.PosDef) (hS : S.PosDef) (hBand : (S₀⁻¹).IsBanded m m)
    (hAg : AgreesOnBand S S₀ m) :
    Real.log S.det ≤ Real.log S₀.det := by
  obtain ⟨F, -, -, hXpos, hlogX, htrX⟩ := cholesky_conj_identities hS₀ hS hBand hAg
  have hle := PosDef.log_det_le_trace_sub hXpos
  linarith

/-- **Strictness of Dempster's maximum-entropy inequality**: under `hS₀ : S₀.PosDef`,
`hS : S.PosDef`, `(S₀⁻¹).IsBanded m m`, and `AgreesOnBand S S₀ m`, equality
`Real.log S.det = Real.log S₀.det` holds if and only if `S = S₀`. -/
theorem PosDef.log_det_eq_iff_of_isBanded_inv {T m : ℕ} {S₀ S : Matrix (Fin T) (Fin T) ℝ}
    (hS₀ : S₀.PosDef) (hS : S.PosDef) (hBand : (S₀⁻¹).IsBanded m m)
    (hAg : AgreesOnBand S S₀ m) :
    Real.log S.det = Real.log S₀.det ↔ S = S₀ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨F, hUnitF, hFF, hXpos, hlogX, htrX⟩ := cholesky_conj_identities hS₀ hS hBand hAg
  have hXeq : Real.log (Fᵀ * S * F).det = (Fᵀ * S * F).trace - (T : ℝ) := by linarith
  have hX1 : Fᵀ * S * F = 1 := (PosDef.log_det_eq_trace_sub_iff hXpos).mp hXeq
  have hdetF : IsUnit F.det := (isUnit_iff_isUnit_det F).mp hUnitF
  have hdetS₀ : IsUnit S₀.det := (isUnit_iff_isUnit_det S₀).mp hS₀.isUnit
  have hmul : (S₀⁻¹ * S) * F = F := by
    calc
      (S₀⁻¹ * S) * F = (F * Fᵀ) * S * F := by rw [hFF]
      _ = F * (Fᵀ * S * F) := by simp only [_root_.Matrix.mul_assoc]
      _ = F := by rw [hX1, _root_.Matrix.mul_one]
  have hinv_mul : S₀⁻¹ * S = 1 := by
    have h2 := congrArg (· * F⁻¹) hmul
    simpa only [_root_.Matrix.mul_assoc, mul_nonsing_inv F hdetF, _root_.Matrix.mul_one] using h2
  have h3 := congrArg (S₀ * ·) hinv_mul
  simpa only [← _root_.Matrix.mul_assoc, mul_nonsing_inv S₀ hdetS₀, _root_.Matrix.one_mul,
    _root_.Matrix.mul_one] using h3

/-- If `S ≠ S₀` under the hypotheses of Dempster's theorem, then
`Real.log S.det < Real.log S₀.det`. -/
theorem PosDef.log_det_lt_of_isBanded_inv_of_ne {T m : ℕ} {S₀ S : Matrix (Fin T) (Fin T) ℝ}
    (hS₀ : S₀.PosDef) (hS : S.PosDef) (hBand : (S₀⁻¹).IsBanded m m)
    (hAg : AgreesOnBand S S₀ m) (hne : S ≠ S₀) :
    Real.log S.det < Real.log S₀.det :=
  lt_of_le_of_ne (PosDef.log_det_le_of_isBanded_inv hS₀ hS hBand hAg)
    fun heq ↦ hne ((PosDef.log_det_eq_iff_of_isBanded_inv hS₀ hS hBand hAg).mp heq)

/-- **Uniqueness of positive-definite completions with `(m, m)`-banded inverse**: if `S₁` and `S₂`
are positive definite, both `S₁⁻¹` and `S₂⁻¹` are `(m, m)`-banded, and `AgreesOnBand S₁ S₂ m`, then
`S₁ = S₂`. -/
theorem PosDef.eq_of_isBanded_inv_of_agreesOnBand {T m : ℕ} {S₁ S₂ : Matrix (Fin T) (Fin T) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hB₁ : (S₁⁻¹).IsBanded m m) (hB₂ : (S₂⁻¹).IsBanded m m)
    (hAg : AgreesOnBand S₁ S₂ m) :
    S₁ = S₂ := by
  have h12 : Real.log S₁.det ≤ Real.log S₂.det :=
    PosDef.log_det_le_of_isBanded_inv hS₂ hS₁ hB₂ hAg
  have h21 : Real.log S₂.det ≤ Real.log S₁.det :=
    PosDef.log_det_le_of_isBanded_inv hS₁ hS₂ hB₁ hAg.symm
  exact (PosDef.log_det_eq_iff_of_isBanded_inv hS₂ hS₁ hB₂ hAg).mp (le_antisymm h12 h21)

end LogDetOptimality

end PaperLib.Matrix
