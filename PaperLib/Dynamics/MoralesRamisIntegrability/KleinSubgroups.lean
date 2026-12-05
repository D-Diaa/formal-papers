module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# $\mathrm{SU}(2)$ Unitarization and Klein Pole-Counting for $\mathrm{SL}_2(\mathbb{C})$

This module provides the $2 \times 2$ linear-algebraic helpers, explicit Cholesky unitarization
into $\mathrm{SU}(2)$, the $\mathrm{SU}(2)$ trace-angle bound, and Klein's pole-counting
classification of finite primitive subgroups of $\mathrm{PSU}(2)$ acting on traceless Hermitian
involutions.

## Main declarations

- `Dynamics.Sl2HasCommonEigenvector`, `Dynamics.Sl2PreservesLinePair`: reducibility and
  imprimitive dihedral predicates on subgroups of $\mathrm{SL}_2(\mathbb{C})$.
- `Dynamics.IsSU2Matrix`, `Dynamics.sl2CenterSubgroup`: $\mathrm{SU}(2)$ membership and the
  central $\{\pm I\}$ subgroup of a subgroup of $\mathrm{SL}_2(\mathbb{C})$.
- `Dynamics.mat2_cayley_hamilton`, `Dynamics.exists_ne_zero_mulVec`,
  `Dynamics.exists_eigenvector_of_det_zero`, `Dynamics.vec_basis_det_ne_zero_of_eigenvectors`,
  `Dynamics.mem_span_of_mulVec_eq_smul_unique`, `Dynamics.exists_roots_charpoly_sl2`,
  `Dynamics.trace_eq_sum_of_eigenvectors`: elementary $2 \times 2$ complex matrix lemmas.
- `Dynamics.su2_entries`, `Dynamics.su2_unitarize`, `Dynamics.su2_angle_bound`,
  `Dynamics.pole_counting_orders`: Cholesky unitarization, strict angle bound, and Klein
  element-order restriction to the tetrahedral, octahedral, and icosahedral triples.
-/

public section

namespace Dynamics

section Sl2MatrixHelpers

private abbrev SL2C := Matrix.SpecialLinearGroup (Fin 2) ℂ

private abbrev Mat2C := Matrix (Fin 2) (Fin 2) ℂ

/-- Cayley–Hamilton identity $A^2 - \mathrm{tr}(A) A + \det(A) I = 0$ for $2 \times 2$ complex
matrices. -/
theorem mat2_cayley_hamilton (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A * A - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

private lemma mulVec_eq_zero_of_basis {A : Mat2C} {v₁ v₂ : Fin 2 → ℂ}
    (hdet : (Matrix.of ![v₁, v₂]).det ≠ 0) (h1 : A.mulVec v₁ = 0) (h2 : A.mulVec v₂ = 0) :
    A = 0 := by
  let P : Mat2C := (Matrix.of ![v₁, v₂]).transpose
  have hPdet : P.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet
  have hAP : A * P = 0 := by
    ext i j
    fin_cases j
    · have := congr_fun h1 i
      simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    · have := congr_fun h2 i
      simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hPdet)
  calc A = A * (P * P⁻¹) := by rw [hPinv, Matrix.mul_one]
    _ = (A * P) * P⁻¹ := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [hAP, Matrix.zero_mul]

/-- A nonzero $2 \times 2$ complex matrix has a nonzero image vector. -/
theorem exists_ne_zero_mulVec {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ≠ 0) :
    ∃ u : Fin 2 → ℂ, A.mulVec u ≠ 0 := by
  by_contra h
  push Not at h
  apply hA
  ext i j
  have hj := congr_fun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using hj

/-- A singular $2 \times 2$ complex matrix has a nonzero kernel vector. -/
theorem exists_eigenvector_of_det_zero {A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : A.det = 0) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A.mulVec v = 0 := by
  by_cases h0 : A = 0
  · exact ⟨![1, 0], fun h ↦ by simpa using congr_fun h 0, by simp [h0]⟩
  · have htr : A * (Matrix.adjugate A) = 0 := by rw [Matrix.mul_adjugate, hdet, zero_smul]
    have hadj : Matrix.adjugate A ≠ 0 := by
      intro h
      apply h0
      ext i j
      have h00 := congr_fun (congr_fun h 0) 0
      have h01 := congr_fun (congr_fun h 0) 1
      have h10 := congr_fun (congr_fun h 1) 0
      have h11 := congr_fun (congr_fun h 1) 1
      simp [Matrix.adjugate_fin_two] at h00 h01 h10 h11
      fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨u, hu⟩ := exists_ne_zero_mulVec hadj
    refine ⟨(Matrix.adjugate A).mulVec u, hu, ?_⟩
    rw [Matrix.mulVec_mulVec, htr, Matrix.zero_mulVec]

/-- Eigenvectors of a $2 \times 2$ matrix for distinct eigenvalues form a nonsingular pair. -/
theorem vec_basis_det_ne_zero_of_eigenvectors {A : Matrix (Fin 2) (Fin 2) ℂ} {l₁ l₂ : ℂ}
    (hne : l₁ ≠ l₂) {v₁ v₂ : Fin 2 → ℂ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (he₁ : A.mulVec v₁ = l₁ • v₁) (he₂ : A.mulVec v₂ = l₂ • v₂) :
    (Matrix.of ![v₁, v₂]).det ≠ 0 := by
  intro hdet
  have hdetT : (Matrix.of ![v₁, v₂]).transpose.det = 0 := by
    rw [Matrix.det_transpose]; exact hdet
  obtain ⟨c, hcne, hc0⟩ := exists_eigenvector_of_det_zero hdetT
  have hlin : c 0 • v₁ + c 1 • v₂ = 0 := by
    ext i
    have hi := congr_fun hc0 i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hi
  have hA : A.mulVec (c 0 • v₁ + c 1 • v₂) = 0 := by rw [hlin, Matrix.mulVec_zero]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, he₁, he₂] at hA
  have h1 : (l₁ - l₂) • (c 0 • v₁) = 0 := by
    have hsub : (c 0 • (l₁ • v₁) + c 1 • (l₂ • v₂)) - l₂ • (c 0 • v₁ + c 1 • v₂) = 0 := by
      rw [hA, hlin, smul_zero, sub_zero]
    have heq : (l₁ - l₂) • (c 0 • v₁) =
        (c 0 • (l₁ • v₁) + c 1 • (l₂ • v₂)) - l₂ • (c 0 • v₁ + c 1 • v₂) := by
      ext i; simp; ring
    rw [heq, hsub]
  have hc0z : c 0 = 0 := by
    rcases smul_eq_zero.mp h1 with hsub | hcv
    · exact absurd (sub_eq_zero.mp hsub) hne
    · exact (smul_eq_zero.mp hcv).resolve_right hv₁
  rw [hc0z, zero_smul, zero_add] at hlin
  have hc1z : c 1 = 0 := (smul_eq_zero.mp hlin).resolve_right hv₂
  apply hcne
  ext i; fin_cases i <;> assumption

private lemma exists_smul_of_det_eq_zero {v w : Fin 2 → ℂ} (hv : v ≠ 0)
    (hdet : (Matrix.of ![v, w]).det = 0) : ∃ c : ℂ, w = c • v := by
  have h01 : v 0 * w 1 - v 1 * w 0 = 0 := by simpa [Matrix.det_fin_two] using hdet
  by_cases hv0 : v 0 ≠ 0
  · refine ⟨w 0 / v 0, ?_⟩
    ext i; fin_cases i
    · simp [div_mul_cancel₀ _ hv0]
    · change w 1 = w 0 / v 0 * v 1
      field_simp [hv0]
      linear_combination h01
  · push Not at hv0
    have hv1 : v 1 ≠ 0 := by
      intro hv1; apply hv; ext i; fin_cases i <;> assumption
    have hw0 : w 0 = 0 := by
      rw [hv0, zero_mul, zero_sub, neg_eq_zero] at h01
      exact (mul_eq_zero.mp h01).resolve_left hv1
    refine ⟨w 1 / v 1, ?_⟩
    ext i; fin_cases i
    · simp [hv0, hw0]
    · simp [div_mul_cancel₀ _ hv1]

/-- For a non-scalar $2 \times 2$ matrix $A \ne \lambda I$, every $\lambda$-eigenvector is a
scalar multiple of any given nonzero $\lambda$-eigenvector. -/
theorem mem_span_of_mulVec_eq_smul_unique {A : Matrix (Fin 2) (Fin 2) ℂ} {l : ℂ}
    {v w : Fin 2 → ℂ} (hAne : A ≠ l • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (hv : v ≠ 0)
    (hAv : A.mulVec v = l • v) (hAw : A.mulVec w = l • w) :
    ∃ c : ℂ, w = c • v := by
  by_contra h
  have hdet : (Matrix.of ![v, w]).det ≠ 0 := fun hd ↦ h (exists_smul_of_det_eq_zero hv hd)
  apply hAne
  have hzero : A - l • (1 : Mat2C) = 0 := by
    apply mulVec_eq_zero_of_basis hdet
    · rw [Matrix.sub_mulVec, hAv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
    · rw [Matrix.sub_mulVec, hAw, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  exact sub_eq_zero.mp hzero

private lemma exists_sq_eq_complex (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]

/-- Every monic quadratic $X^2 - t X + 1$ over $\mathbb{C}$ splits into two roots with sum $t$
and product $1$. -/
theorem exists_roots_charpoly_sl2 (t : ℂ) :
    ∃ l₁ l₂ : ℂ, l₁ + l₂ = t ∧ l₁ * l₂ = 1 := by
  obtain ⟨d, hd⟩ := exists_sq_eq_complex (t ^ 2 - 4)
  refine ⟨(t + d) / 2, (t - d) / 2, by ring, ?_⟩
  have h : ((t + d) / 2) * ((t - d) / 2) = (t ^ 2 - d ^ 2) / 4 := by ring
  rw [h, hd]; ring

/-- If a $2 \times 2$ matrix acts diagonally on a nonsingular pair of vectors with eigenvalues
$m_1, m_2$, then its trace equals $m_1 + m_2$. -/
theorem trace_eq_sum_of_eigenvectors {A : Matrix (Fin 2) (Fin 2) ℂ} {v₁ v₂ : Fin 2 → ℂ}
    {m₁ m₂ : ℂ} (hdet : (Matrix.of ![v₁, v₂]).det ≠ 0)
    (h1 : A.mulVec v₁ = m₁ • v₁) (h2 : A.mulVec v₂ = m₂ • v₂) :
    A.trace = m₁ + m₂ := by
  let P : Mat2C := (Matrix.of ![v₁, v₂]).transpose
  have hPdet : P.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hPdet)
  have hPinv' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hPdet)
  have hAP : A * P = P * Matrix.diagonal ![m₁, m₂] := by
    ext i j
    fin_cases j
    · have := congr_fun h1 i
      simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using this
    · have := congr_fun h2 i
      simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using this
  have hconj : P⁻¹ * A * P = Matrix.diagonal ![m₁, m₂] := by
    rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, hPinv, Matrix.one_mul]
  have htr : (P⁻¹ * A * P).trace = A.trace := by
    rw [Matrix.trace_mul_cycle, hPinv', Matrix.one_mul]
  rw [← htr, hconj]
  simp [Matrix.trace, Fin.sum_univ_two]

end Sl2MatrixHelpers

section Predicates

/-- A subgroup $H \le \mathrm{SL}_2(\mathbb{C})$ is reducible if all its elements share a common
nonzero eigenvector in $\mathbb{C}^2$. -/
@[expose]
def Sl2HasCommonEigenvector (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) : Prop :=
  ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g ∈ H, ∃ c : ℂ, g.1.mulVec v = c • v

/-- Unfolding equivalence for `Sl2HasCommonEigenvector`. -/
lemma sl2HasCommonEigenvector_iff {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)} :
    Sl2HasCommonEigenvector H ↔
      ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g ∈ H, ∃ c : ℂ, g.1.mulVec v = c • v := Iff.rfl

/-- A subgroup $H \le \mathrm{SL}_2(\mathbb{C})$ preserves an unordered pair of distinct lines in
$\mathbb{C}^2$ if there exists a basis $(v_1, v_2)$ on which every element acts diagonally or
anti-diagonally. -/
@[expose]
def Sl2PreservesLinePair (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) : Prop :=
  ∃ v₁ v₂ : Fin 2 → ℂ, (Matrix.of ![v₁, v₂]).det ≠ 0 ∧
    ∀ g ∈ H,
      (∃ c₁ c₂ : ℂ, g.1.mulVec v₁ = c₁ • v₁ ∧ g.1.mulVec v₂ = c₂ • v₂) ∨
      (∃ c₁ c₂ : ℂ, g.1.mulVec v₁ = c₁ • v₂ ∧ g.1.mulVec v₂ = c₂ • v₁)

/-- Unfolding equivalence for `Sl2PreservesLinePair`. -/
lemma sl2PreservesLinePair_iff {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)} :
    Sl2PreservesLinePair H ↔
      ∃ v₁ v₂ : Fin 2 → ℂ, (Matrix.of ![v₁, v₂]).det ≠ 0 ∧
        ∀ g ∈ H,
          (∃ c₁ c₂ : ℂ, g.1.mulVec v₁ = c₁ • v₁ ∧ g.1.mulVec v₂ = c₂ • v₂) ∨
          (∃ c₁ c₂ : ℂ, g.1.mulVec v₁ = c₁ • v₂ ∧ g.1.mulVec v₂ = c₂ • v₁) := Iff.rfl

/-- A $2 \times 2$ complex matrix lies in $\mathrm{SU}(2)$ when $\det A = 1$ and $A^* A = I$. -/
@[expose]
def IsSU2Matrix (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  A.det = 1 ∧ A.conjTranspose * A = 1

/-- Unfolding equivalence for `IsSU2Matrix`. -/
lemma isSU2Matrix_iff {A : Matrix (Fin 2) (Fin 2) ℂ} :
    IsSU2Matrix A ↔ A.det = 1 ∧ A.conjTranspose * A = 1 := Iff.rfl

/-- The central $\{\pm I\}$ subgroup inside a subgroup $U \le \mathrm{SL}_2(\mathbb{C})$. -/
@[expose]
def sl2CenterSubgroup (U : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) : Subgroup U where
  carrier := {g : U | g.1.1 = 1 ∨ g.1.1 = -1}
  mul_mem' := by
    rintro x y (hx | hx) (hy | hy) <;>
      change x.1.1 * y.1.1 = 1 ∨ x.1.1 * y.1.1 = -1 <;>
      simp [hx, hy]
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro x (hx | hx)
    · left; change x⁻¹.1.1 = 1
      have h1 : x⁻¹.1.1 * x.1.1 = 1 := by
        change (x⁻¹ * x).1.1 = 1; rw [inv_mul_cancel]; rfl
      rw [hx, Matrix.mul_one] at h1; exact h1
    · right; change x⁻¹.1.1 = -1
      have h1 : x⁻¹.1.1 * x.1.1 = 1 := by
        change (x⁻¹ * x).1.1 = 1; rw [inv_mul_cancel]; rfl
      rw [hx, Matrix.mul_neg, Matrix.mul_one] at h1
      exact eq_neg_of_add_eq_zero_left (by rw [← neg_neg x⁻¹.1.1, h1]; abel)

/-- Membership characterization for `sl2CenterSubgroup`. -/
@[simp]
lemma mem_sl2CenterSubgroup_iff {U : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)} {g : U} :
    g ∈ sl2CenterSubgroup U ↔ g.1.1 = 1 ∨ g.1.1 = -1 := Iff.rfl

instance sl2CenterSubgroup_normal (U : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) :
    (sl2CenterSubgroup U).Normal :=
  ⟨fun x hx g ↦ by
    rcases hx with hx | hx
    · left; change g.1.1 * x.1.1 * g⁻¹.1.1 = 1
      rw [hx, Matrix.mul_one]; change (g * g⁻¹).1.1 = 1; rw [mul_inv_cancel]; rfl
    · right; change g.1.1 * x.1.1 * g⁻¹.1.1 = -1
      rw [hx, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
      have h1 : g.1.1 * g⁻¹.1.1 = 1 := by
        change (g * g⁻¹).1.1 = 1; rw [mul_inv_cancel]; rfl
      rw [h1]⟩

end Predicates

section Unitarization

/-- Entrywise characterization of matrices in $\mathrm{SU}(2)$. -/
theorem su2_entries {A : Matrix (Fin 2) (Fin 2) ℂ} (h : IsSU2Matrix A) :
    A 1 1 = star (A 0 0) ∧ A 1 0 = -star (A 0 1) ∧
    (A 0 0).re ^ 2 + (A 0 0).im ^ 2 + (A 0 1).re ^ 2 + (A 0 1).im ^ 2 = 1 := by
  have hinv : A⁻¹ = A.conjTranspose := by
    have hA : IsUnit A.det := by rw [h.1]; exact isUnit_one
    calc A⁻¹ = (A.conjTranspose * A) * A⁻¹ := by rw [h.2, Matrix.one_mul]
      _ = A.conjTranspose * (A * A⁻¹) := by rw [Matrix.mul_assoc]
      _ = A.conjTranspose := by rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
  have hadj : A⁻¹ = Matrix.adjugate A := by
    rw [Matrix.inv_def, h.1, Ring.inverse_one, one_smul]
  have heq : A.conjTranspose = Matrix.adjugate A := hinv.symm.trans hadj
  have h00 : star (A 0 0) = A 1 1 := by
    have := congr_fun (congr_fun heq 0) 0
    simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using this
  have h01 : star (A 1 0) = -A 0 1 := by
    have := congr_fun (congr_fun heq 0) 1
    simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using this
  have h10 : A 1 0 = -star (A 0 1) := by
    have := congr_arg star h01
    simpa using this
  have hdet : A 0 0 * star (A 0 0) + A 0 1 * star (A 0 1) = 1 := by
    have hd := h.1
    rw [Matrix.det_fin_two, ← h00, h10] at hd
    linear_combination hd
  have hre := congr_arg Complex.re hdet
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.one_re, mul_neg, sub_neg_eq_add] at hre
  exact ⟨h00.symm, h10, by linear_combination hre⟩

private lemma su2_mul_conjTranspose {A : Mat2C} (h : IsSU2Matrix A) :
    A * A.conjTranspose = 1 := by
  have hA : IsUnit A.det := by rw [h.1]; exact isUnit_one
  have hinv : A⁻¹ = A.conjTranspose := by
    calc A⁻¹ = (A.conjTranspose * A) * A⁻¹ := by rw [h.2, Matrix.one_mul]
      _ = A.conjTranspose * (A * A⁻¹) := by rw [Matrix.mul_assoc]
      _ = A.conjTranspose := by rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
  rw [← hinv, Matrix.mul_nonsing_inv A hA]

/-- Weyl's unitary trick via explicit $2 \times 2$ Cholesky factorization: every finite subgroup
$H \le \mathrm{SL}_2(\mathbb{C})$ is conjugate in $\mathrm{GL}_2(\mathbb{C})$ into
$\mathrm{SU}(2)$. -/
theorem su2_unitarize {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)} [Finite H] :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ, R.det ≠ 0 ∧ ∀ g ∈ H, IsSU2Matrix (R * g.1 * R⁻¹) := by
  let finH : Finset H := @Finset.univ H (Fintype.ofFinite H)
  let S : Mat2C := ∑ g ∈ finH, g.1.1.conjTranspose * g.1.1
  have hSherm : S.conjTranspose = S := by
    simp [S, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hSquad : ∀ v : Fin 2 → ℂ,
      (star v ⬝ᵥ S.mulVec v).re =
        ∑ g ∈ finH, ((g.1.1.mulVec v 0).re ^ 2 + (g.1.1.mulVec v 0).im ^ 2 +
          (g.1.1.mulVec v 1).re ^ 2 + (g.1.1.mulVec v 1).im ^ 2) := by
    intro v
    have hsum : star v ⬝ᵥ S.mulVec v =
        ∑ g ∈ finH, star (g.1.1.mulVec v) ⬝ᵥ g.1.1.mulVec v := by
      simp only [S, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
    rw [hsum, Complex.re_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
      Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hSpos : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ S.mulVec v).re := by
    intro v hv
    rw [hSquad v]
    have h1mem : (1 : H) ∈ finH := @Finset.mem_univ H (Fintype.ofFinite H) _
    have hnonneg : ∀ g ∈ finH,
        0 ≤ ((g.1.1.mulVec v 0).re ^ 2 + (g.1.1.mulVec v 0).im ^ 2 +
          (g.1.1.mulVec v 1).re ^ 2 + (g.1.1.mulVec v 1).im ^ 2) :=
      fun _ _ ↦ by positivity
    have h1pos : 0 < (((1 : H).1.1.mulVec v 0).re ^ 2 + ((1 : H).1.1.mulVec v 0).im ^ 2 +
        ((1 : H).1.1.mulVec v 1).re ^ 2 + ((1 : H).1.1.mulVec v 1).im ^ 2) := by
      have h1v : (1 : H).1.1.mulVec v = v := Matrix.one_mulVec v
      rw [h1v]
      by_contra hle; push Not at hle
      have h0r : (v 0).re = 0 := by
        nlinarith [sq_nonneg (v 0).im, sq_nonneg (v 1).re, sq_nonneg (v 1).im]
      have h0i : (v 0).im = 0 := by
        nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 1).re, sq_nonneg (v 1).im]
      have h1r : (v 1).re = 0 := by
        nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im, sq_nonneg (v 1).im]
      have h1i : (v 1).im = 0 := by
        nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im, sq_nonneg (v 1).re]
      apply hv; ext i; fin_cases i <;> exact Complex.ext (by assumption) (by assumption)
    exact lt_of_lt_of_le h1pos (Finset.single_le_sum hnonneg h1mem)
  have hS00_im : (S 0 0).im = 0 := by
    have h00 := congr_fun (congr_fun hSherm 0) 0
    simp [Matrix.conjTranspose_apply, Complex.ext_iff] at h00
    linarith
  have hS11_im : (S 1 1).im = 0 := by
    have h11 := congr_fun (congr_fun hSherm 1) 1
    simp [Matrix.conjTranspose_apply, Complex.ext_iff] at h11
    linarith
  have hS10 : S 1 0 = star (S 0 1) := by
    have h10 := congr_fun (congr_fun hSherm 1) 0
    simpa [Matrix.conjTranspose_apply] using h10.symm
  have hS00_pos : 0 < (S 0 0).re := by
    have h := hSpos ![1, 0] (fun h0 ↦ by simpa using congr_fun h0 0)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have hSdet_pos : 0 < (S 0 0).re * (S 1 1).re - ((S 0 1).re ^ 2 + (S 0 1).im ^ 2) := by
    let v : Fin 2 → ℂ := ![-S 0 1, S 0 0]
    have hv : v ≠ 0 := by
      intro h0
      have h1 : S 0 0 = 0 := congr_fun h0 1
      rw [h1] at hS00_pos; simp at hS00_pos
    have hpos := hSpos v hv
    have hcalc : (star v ⬝ᵥ S.mulVec v).re =
        (S 0 0).re * ((S 0 0).re * (S 1 1).re - ((S 0 1).re ^ 2 + (S 0 1).im ^ 2)) := by
      have hS00_eq : S 0 0 = ((S 0 0).re : ℂ) := Complex.ext rfl (by simp [hS00_im])
      have hS11_eq : S 1 1 = ((S 1 1).re : ℂ) := Complex.ext rfl (by simp [hS11_im])
      have hdot : star v ⬝ᵥ S.mulVec v =
          S 0 0 * (S 0 0 * S 1 1 - S 0 1 * star (S 0 1)) := by
        simp only [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, hS10]
        rw [hS00_eq, Complex.star_def, Complex.conj_ofReal]; ring
      rw [hdot, hS00_eq, hS11_eq]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [hcalc] at hpos
    exact pos_of_mul_pos_right hpos (le_of_lt hS00_pos)
  set a : ℝ := Real.sqrt (S 0 0).re
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hS00_pos
  have ha_sq : a ^ 2 = (S 0 0).re := Real.sq_sqrt (le_of_lt hS00_pos)
  set d : ℝ := Real.sqrt ((S 0 0).re * (S 1 1).re - ((S 0 1).re ^ 2 + (S 0 1).im ^ 2)) / a
  have hd_pos : 0 < d := div_pos (Real.sqrt_pos.mpr hSdet_pos) ha_pos
  let R : Mat2C := !![(a : ℂ), S 0 1 / (a : ℂ); 0, (d : ℂ)]
  have hRdet : R.det ≠ 0 := by
    simp only [R, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ha_pos))
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hd_pos))
  have hRSR : R.conjTranspose * R = S := by
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha_pos)
    have hS00_eq : S 0 0 = ((S 0 0).re : ℂ) := Complex.ext rfl (by simp [hS00_im])
    have hS11_eq : S 1 1 = ((S 1 1).re : ℂ) := Complex.ext rfl (by simp [hS11_im])
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp
    · change (R.conjTranspose * R) 0 0 = S 0 0
      simp only [R, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
        Complex.conj_ofReal, map_zero, mul_zero, add_zero]
      rw [hS00_eq, ← ha_sq]; push_cast; ring
    · change (R.conjTranspose * R) 0 1 = S 0 1
      simp only [R, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
        Complex.conj_ofReal, map_zero, zero_mul, add_zero]
      exact mul_div_cancel₀ _ haC
    · change (R.conjTranspose * R) 1 0 = S 1 0
      simp only [R, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
        map_div₀, Complex.conj_ofReal, mul_zero, add_zero, hS10]
      exact div_mul_cancel₀ _ haC
    · change (R.conjTranspose * R) 1 1 = S 1 1
      simp only [R, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
        map_div₀, Complex.conj_ofReal]
      have hd_sq : (d : ℂ) * (d : ℂ) =
          (((S 0 0).re * (S 1 1).re - ((S 0 1).re ^ 2 + (S 0 1).im ^ 2) : ℝ) : ℂ) /
            ((a : ℂ) * (a : ℂ)) := by
        have h1 : d * d =
            ((S 0 0).re * (S 1 1).re - ((S 0 1).re ^ 2 + (S 0 1).im ^ 2)) / (a * a) := by
          simp only [d, div_mul_div_comm, Real.mul_self_sqrt (le_of_lt hSdet_pos)]
        exact_mod_cast h1
      have hnorm : (starRingEnd ℂ) (S 0 1) * S 0 1 =
          (((S 0 1).re ^ 2 + (S 0 1).im ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext <;>
          simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.ofReal_re, Complex.ofReal_im] <;> ring
      have haa : (a : ℂ) * (a : ℂ) = ((S 0 0).re : ℂ) := by
        have h1 : a * a = (S 0 0).re := by rw [← sq, ha_sq]
        exact_mod_cast h1
      rw [div_mul_div_comm, hnorm, hd_sq, haa, hS11_eq]
      have hS00C : ((S 0 0).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hS00_pos)
      field_simp [hS00C]; push_cast; simp only [Complex.ofReal_re]; ring
  have hSinv : ∀ g : H, g.1.1.conjTranspose * S * g.1.1 = S := by
    intro g
    simp only [S, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_equiv (Equiv.mulRight g) (fun _ ↦ by simp [finH]) fun x _ ↦ ?_
    change g.1.1.conjTranspose * (x.1.1.conjTranspose * x.1.1) * g.1.1 =
      (x.1.1 * g.1.1).conjTranspose * (x.1.1 * g.1.1)
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨R, hRdet, fun g hg ↦ ⟨?_, ?_⟩⟩
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, g.2, mul_one,
      Ring.mul_inverse_cancel _ (isUnit_iff_ne_zero.mpr hRdet)]
  · have hRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hRdet)
    have hRinv' : R⁻¹.conjTranspose * R.conjTranspose = 1 := by
      rw [← Matrix.conjTranspose_mul, hRinv, Matrix.conjTranspose_one]
    have hSinv_g := hSinv ⟨g, hg⟩
    calc (R * g.1 * R⁻¹).conjTranspose * (R * g.1 * R⁻¹)
        = (R⁻¹.conjTranspose * g.1.conjTranspose * R.conjTranspose) * (R * g.1 * R⁻¹) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = R⁻¹.conjTranspose * (g.1.conjTranspose * (R.conjTranspose * R) * g.1) * R⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = R⁻¹.conjTranspose * S * R⁻¹ := by rw [hRSR, hSinv_g]
      _ = R⁻¹.conjTranspose * (R.conjTranspose * R) * R⁻¹ := by rw [hRSR]
      _ = (R⁻¹.conjTranspose * R.conjTranspose) * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRinv', hRinv, Matrix.one_mul]

/-- For an irreducible pair $U_0, U_1 \in \mathrm{SU}(2)$ with $\mathrm{tr}(U_0) = 2\cos(\pi/k)$,
$\mathrm{tr}(U_1) = 0$, and $\mathrm{tr}(U_0 U_1) = 2\cos(\pi \nu)$, diagonalizing $U_0$ in
$\mathrm{SU}(2)$ gives $\cos(\pi \nu) = -r \sin(\pi / k)$ for some $r \in (-1, 1)$. -/
theorem su2_angle_bound {k : ℤ} {nu : ℂ} {U₀ U₁ : Matrix (Fin 2) (Fin 2) ℂ}
    (hU₀ : IsSU2Matrix U₀) (hU₁ : IsSU2Matrix U₁)
    (htr₀ : U₀.trace = 2 * Complex.cos (Real.pi / (k : ℂ)))
    (htr₁ : U₁.trace = 0)
    (htr₀₁ : (U₀ * U₁).trace = 2 * Complex.cos (Real.pi * nu))
    (hnred : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (∃ c₀ : ℂ, U₀.mulVec v = c₀ • v) ∧
      (∃ c₁ : ℂ, U₁.mulVec v = c₁ • v)) :
    ∃ r : ℝ, |r| < 1 ∧
      Complex.cos (Real.pi * nu) = ((-r * Real.sin (Real.pi / (k : ℝ)) : ℝ) : ℂ) := by
  set z₀ : ℂ := Complex.exp (Real.pi * Complex.I / (k : ℂ))
  have hdet0 : (U₀ - z₀ • (1 : Mat2C)).det = 0 := by
    have h1 : (U₀ - z₀ • (1 : Mat2C)).det = z₀ ^ 2 - U₀.trace * z₀ + U₀.det := by
      simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]; ring
    rw [h1, htr₀, hU₀.1]
    have hcos : 2 * Complex.cos (Real.pi / (k : ℂ)) = z₀ + z₀⁻¹ := by
      rw [Complex.cos, ← Complex.exp_neg]
      have ha : (Real.pi : ℂ) / (k : ℂ) * Complex.I = Real.pi * Complex.I / (k : ℂ) := by ring
      have hb : -((Real.pi : ℂ) / (k : ℂ)) * Complex.I = -(Real.pi * Complex.I / (k : ℂ)) := by ring
      rw [ha, hb]; ring
    rw [hcos]
    have hzi : z₀⁻¹ * z₀ = 1 := inv_mul_cancel₀ (Complex.exp_ne_zero _)
    linear_combination -hzi
  obtain ⟨v, hvne, hv0⟩ := exists_eigenvector_of_det_zero hdet0
  have hU₀v : U₀.mulVec v = z₀ • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv0
    exact sub_eq_zero.mp hv0
  set nv : ℝ := Real.sqrt ((v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2)
  have hnv_pos : 0 < nv := by
    apply Real.sqrt_pos.mpr
    by_contra hle; push Not at hle
    have h0r : (v 0).re = 0 := by
      nlinarith [sq_nonneg (v 0).im, sq_nonneg (v 1).re, sq_nonneg (v 1).im]
    have h0i : (v 0).im = 0 := by
      nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 1).re, sq_nonneg (v 1).im]
    have h1r : (v 1).re = 0 := by
      nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im, sq_nonneg (v 1).im]
    have h1i : (v 1).im = 0 := by
      nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im, sq_nonneg (v 1).re]
    apply hvne; ext i; fin_cases i <;> exact Complex.ext (by assumption) (by assumption)
  set e : Fin 2 → ℂ := ((nv : ℂ)⁻¹) • v
  have he_norm : (e 0) * star (e 0) + (e 1) * star (e 1) = 1 := by
    have hsq : nv * nv = (v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    have hne : (nv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnv_pos)
    have hvv : v 0 * star (v 0) + v 1 * star (v 1) = ((nv * nv : ℝ) : ℂ) := by
      rw [hsq]; apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im] <;> ring
    simp only [e, Pi.smul_apply, smul_eq_mul, map_mul, Complex.star_def, map_inv₀,
      Complex.conj_ofReal]
    have hcalc : (nv : ℂ)⁻¹ * v 0 * ((nv : ℂ)⁻¹ * (starRingEnd ℂ) (v 0)) +
        (nv : ℂ)⁻¹ * v 1 * ((nv : ℂ)⁻¹ * (starRingEnd ℂ) (v 1)) =
        ((nv : ℂ) * (nv : ℂ))⁻¹ * (v 0 * star (v 0) + v 1 * star (v 1)) := by
      simp only [Complex.star_def]; ring
    rw [hcalc, hvv]
    push_cast
    exact inv_mul_cancel₀ (mul_ne_zero hne hne)
  let Q : Mat2C := !![e 0, -star (e 1); e 1, star (e 0)]
  have hQsu2 : IsSU2Matrix Q := by
    have he_norm' : e 0 * (starRingEnd ℂ) (e 0) + e 1 * (starRingEnd ℂ) (e 1) = 1 := he_norm
    refine ⟨?_, ?_⟩
    · simp only [Q, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination he_norm
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      · linear_combination he_norm'
      · ring
      · ring
      · linear_combination he_norm'
  have hQinv : Q * Q.conjTranspose = 1 := su2_mul_conjTranspose hQsu2
  have hconj_su2 : ∀ A : Mat2C, IsSU2Matrix A → IsSU2Matrix (Q.conjTranspose * A * Q) := by
    intro A hA
    refine ⟨?_, ?_⟩
    · have hQd : Q.conjTranspose.det = 1 := by
        rw [Matrix.det_conjTranspose, hQsu2.1, star_one]
      rw [Matrix.det_mul, Matrix.det_mul, hQd, hA.1, hQsu2.1]; ring
    · calc (Q.conjTranspose * A * Q).conjTranspose * (Q.conjTranspose * A * Q)
          = Q.conjTranspose * A.conjTranspose * (Q * Q.conjTranspose) * A * Q := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
        _ = Q.conjTranspose * (A.conjTranspose * A) * Q := by
            rw [hQinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Q.conjTranspose * Q := by rw [hA.2, Matrix.mul_one]
        _ = 1 := hQsu2.2
  set V₀ := Q.conjTranspose * U₀ * Q
  set V₁ := Q.conjTranspose * U₁ * Q
  have hV₀su2 : IsSU2Matrix V₀ := hconj_su2 U₀ hU₀
  have hV₁su2 : IsSU2Matrix V₁ := hconj_su2 U₁ hU₁
  have hU₀e : U₀.mulVec e = z₀ • e := by
    simp only [e]; rw [Matrix.mulVec_smul, hU₀v, smul_comm]
  have hV₀_col0 : V₀.mulVec ![1, 0] = z₀ • ![1, 0] := by
    have hQe0 : Q.mulVec ![1, 0] = e := by
      ext i; fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [V₀, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hQe0, hU₀e, Matrix.mulVec_smul]
    rw [← hQe0, Matrix.mulVec_mulVec, hQsu2.2, Matrix.one_mulVec]
  have hV₀_00 : V₀ 0 0 = z₀ := by
    have := congr_fun hV₀_col0 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hV₀_10 : V₀ 1 0 = 0 := by
    have := congr_fun hV₀_col0 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  obtain ⟨hV₀_11, hV₀_01_star, _⟩ := su2_entries hV₀su2
  have hV₀_01 : V₀ 0 1 = 0 := by
    have := congr_arg star hV₀_01_star
    simpa [hV₀_10] using this.symm
  have hV₀_11_eq : V₀ 1 1 = z₀⁻¹ := by
    rw [hV₀_11, hV₀_00, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 1; simp [Complex.conj_ofReal]; ring
  obtain ⟨hV₁_11, hV₁_10, hV₁_norm⟩ := su2_entries hV₁su2
  have hV₁_tr : V₁.trace = 0 := by
    rw [show V₁.trace = U₁.trace by
      simp only [V₁]; rw [Matrix.trace_mul_cycle, hQinv, Matrix.one_mul], htr₁]
  have hV₁_re0 : (V₁ 0 0).re = 0 := by
    rw [Matrix.trace_fin_two, hV₁_11] at hV₁_tr
    have hre := congr_arg Complex.re hV₁_tr
    simp at hre
    linarith
  set r : ℝ := (V₁ 0 0).im
  have hV₁_00 : V₁ 0 0 = (r : ℂ) * Complex.I :=
    Complex.ext (by simp [hV₁_re0]) (by simp [r])
  have hV₁_11_eq : V₁ 1 1 = -(r : ℂ) * Complex.I := by
    rw [hV₁_11, hV₁_00]; simp
  have hV₁_01_ne : V₁ 0 1 ≠ 0 := by
    intro h0
    apply hnred
    have hene : e ≠ 0 := fun h ↦ hnv_pos.ne' (by
      have := congr_arg (fun u : Fin 2 → ℂ ↦ (nv : ℂ) • u) h
      simp only [e, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hnv_pos)),
        one_smul, smul_zero] at this
      exact absurd this hvne)
    refine ⟨e, hene, ⟨z₀, hU₀e⟩, ⟨V₁ 0 0, ?_⟩⟩
    have hQe0 : Q.mulVec ![1, 0] = e := by
      ext i; fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hV₁_10_0 : V₁ 1 0 = 0 := by rw [hV₁_10, h0, star_zero, neg_zero]
    have hV₁e0 : V₁.mulVec ![1, 0] = (V₁ 0 0) • ![1, 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hV₁_10_0]
    calc U₁.mulVec e = (Q * Q.conjTranspose * U₁ * Q).mulVec ![1, 0] := by
          rw [hQinv, Matrix.one_mul, ← Matrix.mulVec_mulVec, hQe0]
      _ = Q.mulVec (V₁.mulVec ![1, 0]) := by
          simp only [V₁, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      _ = Q.mulVec ((V₁ 0 0) • ![1, 0]) := by rw [hV₁e0]
      _ = (V₁ 0 0) • e := by rw [Matrix.mulVec_smul, hQe0]
  have hr_lt : |r| < 1 := by
    have hpos : 0 < (V₁ 0 1).re ^ 2 + (V₁ 0 1).im ^ 2 := by
      by_contra hle; push Not at hle
      have hre : (V₁ 0 1).re = 0 := by nlinarith [sq_nonneg (V₁ 0 1).im]
      have him : (V₁ 0 1).im = 0 := by nlinarith [sq_nonneg (V₁ 0 1).re]
      exact hV₁_01_ne (Complex.ext hre him)
    have hr2 : r ^ 2 < 1 := by rw [hV₁_re0] at hV₁_norm; linarith
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have htr_prod : (V₀ * V₁).trace = (U₀ * U₁).trace := by
    have h1 : V₀ * V₁ = Q.conjTranspose * (U₀ * U₁) * Q := by
      simp only [V₀, V₁]
      calc Q.conjTranspose * U₀ * Q * (Q.conjTranspose * U₁ * Q)
          = Q.conjTranspose * U₀ * (Q * Q.conjTranspose) * U₁ * Q := by
            simp only [Matrix.mul_assoc]
        _ = Q.conjTranspose * (U₀ * U₁) * Q := by
            rw [hQinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_cycle, hQinv, Matrix.one_mul]
  refine ⟨r, hr_lt, ?_⟩
  have htr_calc : (V₀ * V₁).trace = 2 * ((-r * Real.sin (Real.pi / (k : ℝ)) : ℝ) : ℂ) := by
    rw [Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hV₀_00, hV₀_01, hV₀_10, hV₀_11_eq,
      hV₁_00, hV₁_11_eq, zero_mul, add_zero, zero_add]
    have hsin : Complex.sin ((Real.pi : ℂ) / (k : ℂ)) = (z₀ - z₀⁻¹) / (2 * Complex.I) := by
      rw [Complex.sin]
      simp only [z₀, ← Complex.exp_neg]
      have ha : (Real.pi : ℂ) / (k : ℂ) * Complex.I = Real.pi * Complex.I / (k : ℂ) := by ring
      have hb : -((Real.pi : ℂ) / (k : ℂ)) * Complex.I = -(Real.pi * Complex.I / (k : ℂ)) := by
        ring
      rw [ha, hb]; simp only [div_eq_mul_inv, mul_inv, Complex.inv_I]; ring
    push_cast; rw [hsin]; simp only [div_eq_mul_inv, mul_inv, Complex.inv_I]; ring
  rw [htr₀₁] at htr_prod
  linear_combination (htr_prod.symm.trans htr_calc) / 2

end Unitarization

section KleinPoles

private abbrev SU2Sphere := {X : Mat2C // X.conjTranspose = X ∧ X.trace = 0 ∧ X.det = -1}

private lemma su2Sphere_sq (X : SU2Sphere) : X.1 * X.1 = 1 := by
  have h := mat2_cayley_hamilton X.1
  rw [X.2.2.1, X.2.2.2] at h
  simp only [zero_smul, sub_zero, neg_smul, one_smul] at h
  exact sub_eq_zero.mp h

private lemma su2Sphere_eigenvectors (X : SU2Sphere) :
    X.1 ≠ (1 : ℂ) • (1 : Mat2C) ∧ X.1 ≠ (-1 : ℂ) • (1 : Mat2C) ∧
    ∃ v₁ v₂ : Fin 2 → ℂ, v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ (Matrix.of ![v₁, v₂]).det ≠ 0 ∧
      X.1.mulVec v₁ = (1 : ℂ) • v₁ ∧ X.1.mulVec v₂ = (-1 : ℂ) • v₂ := by
  have hX2 : X.1 * X.1 = 1 := su2Sphere_sq X
  have hne1 : X.1 ≠ (1 : ℂ) • (1 : Mat2C) := by
    intro h; have := X.2.2.1; rw [h] at this
    simp [Matrix.trace] at this
  have hnen1 : X.1 ≠ (-1 : ℂ) • (1 : Mat2C) := by
    intro h; have := X.2.2.1; rw [h] at this
    simp [Matrix.trace] at this
  have hfac1 : (X.1 - (1 : Mat2C)) * (X.1 + (1 : Mat2C)) = 0 := by
    simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hX2]; abel
  have hfac2 : (X.1 + (1 : Mat2C)) * (X.1 - (1 : Mat2C)) = 0 := by
    simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hX2]; abel
  obtain ⟨u₁, hu₁⟩ := exists_ne_zero_mulVec (by
    intro h; apply hnen1; rw [neg_smul, one_smul]; exact eq_neg_of_add_eq_zero_left h)
  set v₁ := (X.1 + (1 : Mat2C)).mulVec u₁
  have hXv₁ : X.1.mulVec v₁ = (1 : ℂ) • v₁ := by
    have h0 : (X.1 - (1 : Mat2C)).mulVec v₁ = 0 := by
      simp only [v₁, Matrix.mulVec_mulVec, hfac1, Matrix.zero_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h0; simpa using sub_eq_zero.mp h0
  obtain ⟨u₂, hu₂⟩ := exists_ne_zero_mulVec (sub_ne_zero.mpr (by simpa using hne1))
  set v₂ := (X.1 - (1 : Mat2C)).mulVec u₂
  have hXv₂ : X.1.mulVec v₂ = (-1 : ℂ) • v₂ := by
    have h0 : (X.1 + (1 : Mat2C)).mulVec v₂ = 0 := by
      simp only [v₂, Matrix.mulVec_mulVec, hfac2, Matrix.zero_mulVec]
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at h0
    rw [neg_smul, one_smul]; exact eq_neg_of_add_eq_zero_left h0
  have hdet : (Matrix.of ![v₁, v₂]).det ≠ 0 :=
    vec_basis_det_ne_zero_of_eigenvectors (by norm_num) hu₁ hu₂ hXv₁ hXv₂
  exact ⟨hne1, hnen1, v₁, v₂, hu₁, hu₂, hdet, hXv₁, hXv₂⟩

private lemma su2Sphere_comm_iff {X Y : SU2Sphere} :
    X.1 * Y.1 = Y.1 * X.1 ↔ X.1 = Y.1 ∨ X.1 = -Y.1 := by
  constructor
  · intro hcomm
    have hY2 : Y.1 * Y.1 = 1 := su2Sphere_sq Y
    obtain ⟨hne1, hnen1, v₁, v₂, hu₁, hu₂, hdet, hXv₁, hXv₂⟩ := su2Sphere_eigenvectors X
    have hXY₁ : X.1.mulVec (Y.1.mulVec v₁) = (1 : ℂ) • (Y.1.mulVec v₁) := by
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hXv₁, Matrix.mulVec_smul]
    have hXY₂ : X.1.mulVec (Y.1.mulVec v₂) = (-1 : ℂ) • (Y.1.mulVec v₂) := by
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hXv₂, Matrix.mulVec_smul]
    obtain ⟨m₁, hm₁⟩ := mem_span_of_mulVec_eq_smul_unique hne1 hu₁ hXv₁ hXY₁
    obtain ⟨m₂, hm₂⟩ := mem_span_of_mulVec_eq_smul_unique hnen1 hu₂ hXv₂ hXY₂
    have hm₁_sq : m₁ ^ 2 = 1 := by
      have h1 : Y.1.mulVec (Y.1.mulVec v₁) = v₁ := by
        rw [Matrix.mulVec_mulVec, hY2, Matrix.one_mulVec]
      rw [hm₁, Matrix.mulVec_smul, hm₁, smul_smul] at h1
      have h2 : (m₁ * m₁ - 1) • v₁ = 0 := by rw [sub_smul, one_smul, h1, sub_self]
      have h3 := (smul_eq_zero.mp h2).resolve_right hu₁
      rw [sq]; exact sub_eq_zero.mp h3
    have hm_sum : m₁ + m₂ = 0 := by
      rw [← trace_eq_sum_of_eigenvectors hdet hm₁ hm₂, Y.2.2.1]
    have hfacm : (m₁ - 1) * (m₁ + 1) = 0 := by linear_combination hm₁_sq
    rcases mul_eq_zero.mp hfacm with h1 | h2
    · left
      have hm1 : m₁ = 1 := sub_eq_zero.mp h1
      have hm2 : m₂ = -1 := by linear_combination hm_sum - hm1
      apply sub_eq_zero.mp
      apply mulVec_eq_zero_of_basis hdet
      · rw [Matrix.sub_mulVec, hXv₁, hm₁, hm1, sub_self]
      · rw [Matrix.sub_mulVec, hXv₂, hm₂, hm2, sub_self]
    · right
      have hm1 : m₁ = -1 := eq_neg_of_add_eq_zero_left h2
      have hm2 : m₂ = 1 := by linear_combination hm_sum - hm1
      apply eq_neg_of_add_eq_zero_left
      apply mulVec_eq_zero_of_basis hdet
      · rw [Matrix.add_mulVec, hXv₁, hm₁, hm1, one_smul, neg_smul, one_smul, add_neg_cancel]
      · rw [Matrix.add_mulVec, hXv₂, hm₂, hm2, one_smul, neg_smul, one_smul, neg_add_cancel]
  · rintro (h | h)
    · rw [h]
    · rw [h]; simp

private lemma exists_unique_poles_su2 {U : Mat2C} (hU : IsSU2Matrix U)
    (hne1 : U ≠ 1) (hnen1 : U ≠ -1) :
    ∃ p : SU2Sphere, ∀ X : SU2Sphere,
      U * X.1 * U.conjTranspose = X.1 ↔ X.1 = p.1 ∨ X.1 = -p.1 := by
  obtain ⟨h11, h10, hnorm⟩ := su2_entries hU
  set a : ℝ := (U 0 0).re
  have htr : U.trace = (2 * a : ℂ) := by
    rw [Matrix.trace_fin_two, h11]
    apply Complex.ext
    · simp [a]; ring
    · simp [a]
  have hs_pos : 0 < 1 - a ^ 2 := by
    have hne : (U 0 0).im ^ 2 + (U 0 1).re ^ 2 + (U 0 1).im ^ 2 ≠ 0 := by
      intro h0
      have hi : (U 0 0).im = 0 := by nlinarith [sq_nonneg (U 0 1).re, sq_nonneg (U 0 1).im]
      have hbr : (U 0 1).re = 0 := by nlinarith [sq_nonneg (U 0 0).im, sq_nonneg (U 0 1).im]
      have hbi : (U 0 1).im = 0 := by nlinarith [sq_nonneg (U 0 0).im, sq_nonneg (U 0 1).re]
      have hb0 : U 0 1 = 0 := Complex.ext hbr hbi
      have ha2 : a ^ 2 = 1 := by nlinarith [hnorm]
      have hfac : (a - 1) * (a + 1) = 0 := by linear_combination ha2
      rcases mul_eq_zero.mp hfac with ha1 | han1
      · apply hne1; ext i j; fin_cases i <;> fin_cases j <;> dsimp
        · exact Complex.ext (by simp; linarith) (by simp [hi])
        · simpa using hb0
        · simp [h10, hb0]
        · change U 1 1 = 1
          rw [h11]
          exact Complex.ext (by simp; linarith) (by simp [hi])
      · apply hnen1; ext i j; fin_cases i <;> fin_cases j <;> dsimp
        · exact Complex.ext (by simp; linarith) (by simp [hi])
        · simpa using hb0
        · simp [h10, hb0]
        · change U 1 1 = -1
          rw [h11]
          exact Complex.ext (by simp; linarith) (by simp [hi])
    have hge : 0 ≤ (U 0 0).im ^ 2 + (U 0 1).re ^ 2 + (U 0 1).im ^ 2 := by positivity
    have hgt : 0 < (U 0 0).im ^ 2 + (U 0 1).re ^ 2 + (U 0 1).im ^ 2 :=
      lt_of_le_of_ne hge (Ne.symm hne)
    linarith [hnorm]
  set r : ℝ := Real.sqrt (1 - a ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
  have hr_sq : r ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (le_of_lt hs_pos)
  set P : Mat2C := (-Complex.I / (r : ℂ)) • (U - (a : ℂ) • (1 : Mat2C))
  have hU_add_conj : U + U.conjTranspose = ((2 * a : ℝ) : ℂ) • (1 : Mat2C) := by
    ext i j; fin_cases i <;> fin_cases j <;> dsimp
    · simp [Complex.ext_iff, a]; ring
    · simp [h10]
    · simp [h10]
    · simp [h11, Complex.ext_iff, a]; ring
  have hPherm : P.conjTranspose = P := by
    simp only [P, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Complex.star_def, map_div₀, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    have hUs : U.conjTranspose - (a : ℂ) • (1 : Mat2C) = -(U - (a : ℂ) • (1 : Mat2C)) := by
      have h2 : ((2 * a : ℝ) : ℂ) • (1 : Mat2C) =
          (a : ℂ) • (1 : Mat2C) + (a : ℂ) • (1 : Mat2C) := by
        rw [← add_smul]; congr 1; push_cast; ring
      rw [h2] at hU_add_conj
      ext i j
      have := congr_fun (congr_fun hU_add_conj i) j
      simp only [Matrix.add_apply] at this
      simp only [Matrix.sub_apply, Matrix.neg_apply]
      linear_combination this
    rw [hUs, smul_neg, ← neg_smul, neg_div]
  have hPtr : P.trace = 0 := by
    simp only [P, Matrix.trace_smul, Matrix.trace_sub, htr, smul_eq_mul]
    have h1tr : (1 : Mat2C).trace = 2 := by simp [Matrix.trace]
    rw [h1tr]; ring
  have hPsq : P * P = 1 := by
    have hch := mat2_cayley_hamilton U
    rw [htr, hU.1] at hch
    have hUsub : (U - (a : ℂ) • (1 : Mat2C)) * (U - (a : ℂ) • (1 : Mat2C)) =
        (((a ^ 2 - 1 : ℝ) : ℂ)) • (1 : Mat2C) := by
      have hexp : (U - (a : ℂ) • (1 : Mat2C)) * (U - (a : ℂ) • (1 : Mat2C)) =
          U * U - (2 * (a : ℂ)) • U + ((a : ℂ) ^ 2) • (1 : Mat2C) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [hexp]
      ext i j
      have := congr_fun (congr_fun hch i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul] at this ⊢
      push_cast; linear_combination this
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hUsub]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    have hcoeff : -Complex.I / (r : ℂ) * (-Complex.I / (r : ℂ)) * (((a ^ 2 - 1 : ℝ) : ℂ)) = 1 := by
      have hrr : (r : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) := by exact_mod_cast hr_sq
      field_simp [hrC]
      rw [hrr]; push_cast
      linear_combination (a ^ 2 - 1 : ℂ) * Complex.I_sq
    rw [← mul_assoc, hcoeff, one_smul]
  have hPdet : P.det = -1 := by
    have hch := mat2_cayley_hamilton P
    rw [hPsq, hPtr, zero_smul, sub_zero] at hch
    have h00 := congr_fun (congr_fun hch 0) 0
    simp at h00; linear_combination h00
  let p : SU2Sphere := ⟨P, hPherm, hPtr, hPdet⟩
  have hUeq : U = (a : ℂ) • (1 : Mat2C) + ((r : ℂ) * Complex.I) • p.1 := by
    simp only [p, P, smul_smul]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    have hcoeff : (r : ℂ) * Complex.I * (-Complex.I / (r : ℂ)) = 1 := by
      field_simp [hrC]; linear_combination -Complex.I_sq
    rw [hcoeff, one_smul, add_sub_cancel]
  refine ⟨p, fun X ↦ ?_⟩
  rw [← su2Sphere_comm_iff (X := X) (Y := p)]
  have hUinv : U.conjTranspose * U = 1 := hU.2
  have hUinv' : U * U.conjTranspose = 1 := su2_mul_conjTranspose hU
  constructor
  · intro hfix
    have hcommU : U * X.1 = X.1 * U := by
      calc U * X.1 = (U * X.1 * U.conjTranspose) * U := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hUinv, Matrix.mul_one]
        _ = X.1 * U := by rw [hfix]
    rw [hUeq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul] at hcommU
    have hcancel := add_left_cancel hcommU
    have hcne : (r : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)) Complex.I_ne_zero
    exact (smul_right_inj hcne).mp hcancel.symm
  · intro hcomm
    have hcommU : U * X.1 = X.1 * U := by
      rw [hUeq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hcomm]
    rw [hcommU, Matrix.mul_assoc, hUinv', Matrix.mul_one]

private lemma klein_triple_arith {a b c N : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hN : 0 < N) (heq : (1 : ℚ) / a + 1 / b + 1 / c = 1 + 2 / N) :
    (N = 2 * a ∨ N = 2 * b ∨ N = 2 * c) ∨
    (∀ x ∈ ({a, b, c} : Finset ℕ), x = 2 ∨ x = 3) ∨
    (∀ x ∈ ({a, b, c} : Finset ℕ), x = 2 ∨ x = 3 ∨ x = 4) ∨
    (∀ x ∈ ({a, b, c} : Finset ℕ), x = 2 ∨ x = 3 ∨ x = 5) := by
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNQ : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hclear : (N : ℚ) * (b * c + a * c + a * b) = (a : ℚ) * b * c * (N + 2) := by
    field_simp [haQ, hbQ, hcQ, hNQ] at heq
    linear_combination heq
  have hnat : N * (b * c + a * c + a * b) = a * b * c * (N + 2) := by exact_mod_cast hclear
  have hstrict : a * b * c < b * c + a * c + a * b := by nlinarith
  have h632 : ∀ x y z : ℕ, 6 ≤ x → 3 ≤ y → 2 ≤ z → x * y * z < y * z + x * z + x * y → False := by
    intro x y z hx hy hz hlt
    have h1 : 6 * (y * z) ≤ x * (y * z) := Nat.mul_le_mul_right (y * z) hx
    have h2 : 3 * (x * z) ≤ y * (x * z) := Nat.mul_le_mul_right (x * z) hy
    have h3 : 2 * (x * y) ≤ z * (x * y) := Nat.mul_le_mul_right (x * y) hz
    nlinarith
  by_cases h2 : (a = 2 ∧ b = 2) ∨ (a = 2 ∧ c = 2) ∨ (b = 2 ∧ c = 2)
  · left
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; right; nlinarith
    · right; left; nlinarith
    · left; nlinarith
  · push Not at h2
    have hle5 : a ≤ 5 ∧ b ≤ 5 ∧ c ≤ 5 := by
      refine ⟨?_, ?_, ?_⟩
      · by_contra hgt; push Not at hgt
        have hbc : 3 ≤ b ∨ 3 ≤ c := by omega
        rcases hbc with hb3 | hc3
        · exact h632 a b c (by omega) hb3 hc hstrict
        · exact h632 a c b (by omega) hc3 hb (by nlinarith)
      · by_contra hgt; push Not at hgt
        have hac : 3 ≤ a ∨ 3 ≤ c := by omega
        rcases hac with ha3 | hc3
        · exact h632 b a c (by omega) ha3 hc (by nlinarith)
        · exact h632 b c a (by omega) hc3 ha (by nlinarith)
      · by_contra hgt; push Not at hgt
        have hab : 3 ≤ a ∨ 3 ≤ b := by omega
        rcases hab with ha3 | hb3
        · exact h632 c a b (by omega) ha3 hb (by nlinarith)
        · exact h632 c b a (by omega) hb3 ha (by nlinarith)
    obtain ⟨ha5, hb5, hc5⟩ := hle5
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      first
      | omega
      | (right; left; decide)
      | (right; right; left; decide)
      | (right; right; right; decide)

private lemma klein_pole_counting_core {G P : Type*} [Group G] [Fintype G] [Fintype P]
    [DecidableEq P]
    (act : G → P → P) (hact1 : ∀ X : P, act 1 X = X)
    (hactm : ∀ g₁ g₂ : G, ∀ X : P, act (g₁ * g₂) X = act g₁ (act g₂ X))
    (hGgt1 : 1 < Fintype.card G)
    (hfix2 : ∀ q : G, q ≠ 1 → (Finset.univ.filter (fun X : P ↦ act q X = X)).card = 2)
    (hnonempty : ∀ X : P, ∃ q : G, q ≠ 1 ∧ act q X = X)
    (hno1 : ∀ X : P, (Finset.univ.filter (fun Y : P ↦ ∃ g : G, act g X = Y)).card ≠ 1)
    (hno2 : ∀ X : P, (Finset.univ.filter (fun Y : P ↦ ∃ g : G, act g X = Y)).card ≠ 2) :
    (∀ q : G, orderOf q ∣ 2 ∨ orderOf q ∣ 3) ∨
    (∀ q : G, orderOf q ∣ 2 ∨ orderOf q ∣ 3 ∨ orderOf q ∣ 4) ∨
    (∀ q : G, orderOf q ∣ 2 ∨ orderOf q ∣ 3 ∨ orderOf q ∣ 5) := by
  classical
  let N := Fintype.card G
  have hNpos : 0 < N := by omega
  let orbOf : P → Finset P := fun X ↦ Finset.univ.filter (fun Y : P ↦ ∃ g : G, act g X = Y)
  let stabOf : P → Finset G := fun X ↦ Finset.univ.filter (fun g : G ↦ act g X = X)
  let orbs : Finset (Finset P) := Finset.univ.image orbOf
  have hmem_orb : ∀ X : P, X ∈ orbOf X := fun X ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ X, ⟨1, hact1 X⟩⟩
  have horb_eq_of_mem : ∀ {X Y : P}, Y ∈ orbOf X → orbOf Y = orbOf X := by
    intro X Y hY
    obtain ⟨g, hg⟩ := (Finset.mem_filter.mp hY).2
    ext Z
    simp only [orbOf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hh⟩; exact ⟨h * g, by rw [hactm, hg, hh]⟩
    · rintro ⟨h, hh⟩; exact ⟨h * g⁻¹, by rw [← hg, ← hactm, mul_assoc, inv_mul_cancel, mul_one, hh]⟩
  have hstab_card_eq : ∀ {X Y : P}, Y ∈ orbOf X → (stabOf Y).card = (stabOf X).card := by
    intro X Y hY
    obtain ⟨g, hg⟩ := (Finset.mem_filter.mp hY).2
    refine Finset.card_bij (fun q _ ↦ g⁻¹ * q * g) ?_ ?_ ?_
    · intro q hq
      have hq' : act q Y = Y := (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hactm, hactm, hg, hq', ← hg, ← hactm, inv_mul_cancel, hact1]
    · intro q₁ _ q₂ _ h
      calc q₁ = g * (g⁻¹ * q₁ * g) * g⁻¹ := by group
        _ = g * (g⁻¹ * q₂ * g) * g⁻¹ := by rw [h]
        _ = q₂ := by group
    · intro q hq
      have hq' : act q X = X := (Finset.mem_filter.mp hq).2
      refine ⟨g * q * g⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
      rw [← hg, hactm, hactm, ← hactm g⁻¹ g X, inv_mul_cancel, hact1, hq']
  have horb_stab_mul : ∀ X : P, (orbOf X).card * (stabOf X).card = N := by
    intro X
    have hmap : ∀ g ∈ (Finset.univ : Finset G), act g X ∈ orbOf X := fun g _ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨g, rfl⟩⟩
    have hsum : ∑ Y ∈ orbOf X, (Finset.univ.filter (fun g : G ↦ act g X = Y)).card = N := by
      have h := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G))
        (t := orbOf X) (g := fun g : G ↦ act g X) hmap (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
      exact h
    have hfiber : ∀ Y ∈ orbOf X,
        (Finset.univ.filter (fun g : G ↦ act g X = Y)).card = (stabOf X).card := by
      intro Y hY
      obtain ⟨g₀, hg₀⟩ := (Finset.mem_filter.mp hY).2
      refine Finset.card_bij (fun g _ ↦ g₀⁻¹ * g) ?_ ?_ ?_
      · intro g hg
        have hg' : act g X = Y := (Finset.mem_filter.mp hg).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hactm, hg', ← hg₀, ← hactm, inv_mul_cancel, hact1]
      · intro g₁ _ g₂ _ h
        calc g₁ = g₀ * (g₀⁻¹ * g₁) := by group
          _ = g₀ * (g₀⁻¹ * g₂) := by rw [h]
          _ = g₂ := by group
      · intro q hq
        have hq' : act q X = X := (Finset.mem_filter.mp hq).2
        refine ⟨g₀ * q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
        rw [hactm, hq', hg₀]
    rw [← hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hstab_ge2 : ∀ X : P, 2 ≤ (stabOf X).card := by
    intro X
    obtain ⟨q, hqne, hqfix⟩ := hnonempty X
    have hsub : ({q, (1 : G)} : Finset G) ⊆ stabOf X := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      rcases hx with rfl | rfl; exacts [hqfix, hact1 X]
    have hcard2 : ({q, (1 : G)} : Finset G).card = 2 := Finset.card_pair hqne
    have hle := Finset.card_le_card hsub; omega
  let pairs : Finset (G × P) := Finset.univ.filter (fun p : G × P ↦ p.1 ≠ 1 ∧ act p.1 p.2 = p.2)
  have hcount_left : pairs.card = 2 * (N - 1) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := pairs)
      (t := Finset.univ.filter (fun q : G ↦ q ≠ 1)) (g := Prod.fst)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, (Finset.mem_filter.mp hp).2.1⟩)
      (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib
    have h1 : pairs.card =
        ∑ q ∈ Finset.univ.filter (fun q : G ↦ q ≠ 1),
          (Finset.univ.filter (fun X : P ↦ act q X = X)).card := by
      rw [← hfib]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqne : q ≠ 1 := (Finset.mem_filter.mp hq).2
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro p hp
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hp.2] at hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, hp.1.2⟩
      · intro p₁ hp₁ p₂ hp₂ h
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
      · intro X hX
        refine ⟨(q, X), ?_, rfl⟩
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hqne, (Finset.mem_filter.mp hX).2⟩, trivial⟩
    rw [h1, Finset.sum_congr rfl (fun q hq ↦ hfix2 q (Finset.mem_filter.mp hq).2),
      Finset.sum_const, smul_eq_mul, mul_comm]
    have hcard_ne1 : (Finset.univ.filter (fun q : G ↦ q ≠ 1)).card = N - 1 := by
      have hsub : Finset.univ.filter (fun q : G ↦ q ≠ 1) = (Finset.univ : Finset G).erase 1 := by
        ext q; simp [Finset.mem_erase]
      rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [hcard_ne1]
  have horb_rep : ∀ o ∈ orbs, ∃ X : P, orbOf X = o := fun o ho ↦ by
    obtain ⟨X, _, hX⟩ := Finset.mem_image.mp ho; exact ⟨X, hX⟩
  let rep : ∀ o : Finset P, o ∈ orbs → P := fun o ho ↦ Classical.choose (horb_rep o ho)
  have hrep : ∀ (o : Finset P) (ho : o ∈ orbs), orbOf (rep o ho) = o :=
    fun o ho ↦ Classical.choose_spec (horb_rep o ho)
  let stabSize : Finset P → ℕ := fun o ↦
    if ho : o ∈ orbs then (stabOf (rep o ho)).card else 0
  have hstabSize_eq : ∀ (X : P), stabSize (orbOf X) = (stabOf X).card := by
    intro X
    have hmem : orbOf X ∈ orbs := Finset.mem_image.mpr ⟨X, Finset.mem_univ X, rfl⟩
    simp only [stabSize, hmem, ↓reduceDIte]
    have hXmem : X ∈ orbOf (rep (orbOf X) hmem) := by
      rw [hrep (orbOf X) hmem]; exact hmem_orb X
    exact (hstab_card_eq hXmem).symm
  have hcount_right : pairs.card = ∑ o ∈ orbs, o.card * (stabSize o - 1) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := pairs)
      (t := (Finset.univ : Finset P)) (g := Prod.snd)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib
    have h1 : pairs.card = ∑ X : P, ((stabOf X).card - 1) := by
      rw [← hfib]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      have hbij : (pairs.filter (fun p : G × P ↦ p.2 = X)).card =
          ((stabOf X).erase 1).card := by
        refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
        · intro p hp
          simp only [pairs, stabOf, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase] at hp ⊢
          rw [hp.2] at hp; exact ⟨hp.1.1, hp.1.2⟩
        · intro p₁ hp₁ p₂ hp₂ h
          exact Prod.ext h ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
        · intro q hq
          simp only [stabOf, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(q, X), ?_, rfl⟩
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨hq.1, hq.2⟩, trivial⟩
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, hact1 X⟩)]
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset P))
      (t := orbs) (g := orbOf) (fun X _ ↦ Finset.mem_image.mpr ⟨X, Finset.mem_univ X, rfl⟩)]
    refine Finset.sum_congr rfl fun o ho ↦ ?_
    have hfilt_eq : Finset.univ.filter (fun X : P ↦ orbOf X = o) = o := by
      ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h ▸ hmem_orb X, fun hX ↦ by rw [← hrep o ho] at hX ⊢; exact horb_eq_of_mem hX⟩
    rw [hfilt_eq]
    calc ∑ X ∈ o, ((stabOf X).card - 1)
        = ∑ _X ∈ o, (stabSize o - 1) := Finset.sum_congr rfl fun X hX ↦ by
            have hXo : orbOf X = o := by rw [← hrep o ho] at hX ⊢; exact horb_eq_of_mem hX
            rw [← hXo, hstabSize_eq X]
      _ = o.card * (stabSize o - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have horb_mul : ∀ o ∈ orbs, o.card * stabSize o = N := fun o ho ↦ by
    rw [← hrep o ho, hstabSize_eq (rep o ho)]; exact horb_stab_mul (rep o ho)
  have hstab_ge2' : ∀ o ∈ orbs, 2 ≤ stabSize o := fun o ho ↦ by
    rw [← hrep o ho, hstabSize_eq (rep o ho)]; exact hstab_ge2 (rep o ho)
  have hklein_Q : (2 : ℚ) - 2 / N = ∑ o ∈ orbs, (1 - 1 / (stabSize o : ℚ)) := by
    have hnat : 2 * (N - 1) = ∑ o ∈ orbs, o.card * (stabSize o - 1) :=
      hcount_left.symm.trans hcount_right
    have hQ : (2 : ℚ) * (N - 1) = ∑ o ∈ orbs, (o.card : ℚ) * ((stabSize o : ℚ) - 1) := by
      have h1 : ((2 * (N - 1) : ℕ) : ℚ) = ((∑ o ∈ orbs, o.card * (stabSize o - 1) : ℕ) : ℚ) :=
        congr_arg Nat.cast hnat
      push_cast at h1
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h1
      refine h1.trans (Finset.sum_congr rfl fun o ho ↦ ?_)
      have h2 := hstab_ge2' o ho
      rw [Nat.cast_sub (by omega : 1 ≤ stabSize o), Nat.cast_one]
    have hNQ : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm : ∀ o ∈ orbs, (o.card : ℚ) * ((stabSize o : ℚ) - 1) / N =
        1 - 1 / (stabSize o : ℚ) := by
      intro o ho
      have hsQ : (stabSize o : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hstab_ge2' o ho; omega)
      have hmulQ : (o.card : ℚ) * (stabSize o : ℚ) = N := by exact_mod_cast horb_mul o ho
      field_simp [hNQ, hsQ]; linear_combination hmulQ * ((stabSize o : ℚ) - 1)
    calc (2 : ℚ) - 2 / N = (2 * ((N : ℚ) - 1)) / N := by field_simp [hNQ]
      _ = (∑ o ∈ orbs, (o.card : ℚ) * ((stabSize o : ℚ) - 1)) / N := by rw [hQ]
      _ = ∑ o ∈ orbs, (o.card : ℚ) * ((stabSize o : ℚ) - 1) / N := by
            simp only [div_eq_mul_inv, Finset.sum_mul]
      _ = ∑ o ∈ orbs, (1 - 1 / (stabSize o : ℚ)) := Finset.sum_congr rfl hterm
  have hcard_orbs : orbs.card = 3 := by
    have hlt4 : orbs.card < 4 := by
      by_contra hge; push Not at hge
      have hsum_ge : (orbs.card : ℚ) * (1 / 2) ≤ ∑ o ∈ orbs, (1 - 1 / (stabSize o : ℚ)) := by
        calc (orbs.card : ℚ) * (1 / 2) = ∑ _o ∈ orbs, (1 / 2 : ℚ) := by simp
          _ ≤ ∑ o ∈ orbs, (1 - 1 / (stabSize o : ℚ)) := Finset.sum_le_sum fun o ho ↦ by
              have hs : (2 : ℚ) ≤ (stabSize o : ℚ) := by exact_mod_cast hstab_ge2' o ho
              have hle : 1 / (stabSize o : ℚ) ≤ 1 / 2 :=
                one_div_le_one_div_of_le (by norm_num) hs
              linarith
      rw [← hklein_Q] at hsum_ge
      have h4 : (4 : ℚ) ≤ orbs.card := by exact_mod_cast hge
      have hpos : (0 : ℚ) < 2 / N := div_pos (by norm_num) (Nat.cast_pos.mpr hNpos)
      linarith
    have hgt1 : 1 < orbs.card := by
      by_contra hle; push Not at hle
      have hsum_lt : ∑ o ∈ orbs, (1 - 1 / (stabSize o : ℚ)) < 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; norm_num
        · obtain ⟨o₀, ho₀⟩ := Finset.card_eq_one.mp h1
          have ho₀_mem : o₀ ∈ orbs := by rw [ho₀]; exact Finset.mem_singleton_self o₀
          rw [ho₀, Finset.sum_singleton]
          have hpos : (0 : ℚ) < 1 / (stabSize o₀ : ℚ) :=
            div_pos one_pos (Nat.cast_pos.mpr (by have := hstab_ge2' o₀ ho₀_mem; omega))
          linarith
      rw [← hklein_Q] at hsum_lt
      have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast hGgt1
      have hle1 : (2 : ℚ) / N ≤ 1 := (div_le_one (by linarith)).mpr hN2
      linarith
    have hne2 : orbs.card ≠ 2 := by
      intro h2
      obtain ⟨o₀, o₁, hne01, hset2⟩ := Finset.card_eq_two.mp h2
      have ho₀ : o₀ ∈ orbs := by rw [hset2]; simp
      have ho₁ : o₁ ∈ orbs := by rw [hset2]; simp
      rw [hset2, Finset.sum_pair hne01] at hklein_Q
      have hs_le : ∀ o ∈ orbs, (stabSize o : ℚ) ≤ N := fun o ho ↦ by
        have hmul := horb_mul o ho
        have hpos : 0 < o.card := by
          rw [← hrep o ho]; exact Finset.card_pos.mpr ⟨rep o ho, hmem_orb _⟩
        exact_mod_cast (by nlinarith : stabSize o ≤ N)
      have hinv0 : (1 : ℚ) / N ≤ 1 / (stabSize o₀ : ℚ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr (by have := hstab_ge2' o₀ ho₀; omega))
          (hs_le o₀ ho₀)
      have hinv1 : (1 : ℚ) / N ≤ 1 / (stabSize o₁ : ℚ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr (by have := hstab_ge2' o₁ ho₁; omega))
          (hs_le o₁ ho₁)
      have h2N : (2 : ℚ) / N = 2 * ((1 : ℚ) / N) := by ring
      have heq0 : (1 : ℚ) / (stabSize o₀ : ℚ) = 1 / N := by linarith
      have hs0N_Q : (stabSize o₀ : ℚ) = N := inv_injective (by simpa [one_div] using heq0)
      have hs0N : stabSize o₀ = N := by exact_mod_cast hs0N_Q
      have horb1 : o₀.card = 1 := by have := horb_mul o₀ ho₀; rw [hs0N] at this; nlinarith
      rw [← hrep o₀ ho₀] at horb1; exact hno1 (rep o₀ ho₀) horb1
    omega
  obtain ⟨o₀, o₁, o₂, hne01, hne02, hne12, hset3⟩ := Finset.card_eq_three.mp hcard_orbs
  have ho₀ : o₀ ∈ orbs := by rw [hset3]; simp
  have ho₁ : o₁ ∈ orbs := by rw [hset3]; simp
  have ho₂ : o₂ ∈ orbs := by rw [hset3]; simp
  have hsum3 : (1 : ℚ) / stabSize o₀ + 1 / stabSize o₁ + 1 / stabSize o₂ = 1 + 2 / N := by
    have h3 : ∑ o ∈ orbs, (1 - 1 / (stabSize o : ℚ)) =
        (1 - 1 / (stabSize o₀ : ℚ)) + (1 - 1 / (stabSize o₁ : ℚ)) +
        (1 - 1 / (stabSize o₂ : ℚ)) := by
      rw [hset3, Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12]; ring
    linarith [hklein_Q, h3]
  have htri := klein_triple_arith (hstab_ge2' o₀ ho₀) (hstab_ge2' o₁ ho₁) (hstab_ge2' o₂ ho₂)
    hNpos hsum3
  have hno2' : ¬ (N = 2 * stabSize o₀ ∨ N = 2 * stabSize o₁ ∨ N = 2 * stabSize o₂) := by
    rintro (h | h | h)
    · have h2 : o₀.card = 2 := by have := horb_mul o₀ ho₀; have := hstab_ge2' o₀ ho₀; nlinarith
      rw [← hrep o₀ ho₀] at h2; exact hno2 (rep o₀ ho₀) h2
    · have h2 : o₁.card = 2 := by have := horb_mul o₁ ho₁; have := hstab_ge2' o₁ ho₁; nlinarith
      rw [← hrep o₁ ho₁] at h2; exact hno2 (rep o₁ ho₁) h2
    · have h2 : o₂.card = 2 := by have := horb_mul o₂ ho₂; have := hstab_ge2' o₂ ho₂; nlinarith
      rw [← hrep o₂ ho₂] at h2; exact hno2 (rep o₂ ho₂) h2
  have hord_dvd : ∀ q : G, q ≠ 1 → ∃ o ∈ orbs, orderOf q ∣ stabSize o := by
    intro q hqne
    obtain ⟨X, hXmem⟩ := Finset.card_pos.mp (by rw [hfix2 q hqne]; omega)
    have hqfix : act q X = X := (Finset.mem_filter.mp hXmem).2
    refine ⟨orbOf X, Finset.mem_image.mpr ⟨X, Finset.mem_univ X, rfl⟩, ?_⟩
    rw [hstabSize_eq X]
    let stabSub : Subgroup G :=
      { carrier := {g : G | act g X = X}
        mul_mem' := fun {a b} ha hb ↦ by change act (a * b) X = X; rw [hactm, hb, ha]
        one_mem' := hact1 X
        inv_mem' := fun {a} ha ↦ by
          change act a⁻¹ X = X
          calc act a⁻¹ X = act a⁻¹ (act a X) := by rw [ha]
            _ = act (a⁻¹ * a) X := (hactm a⁻¹ a X).symm
            _ = X := by rw [inv_mul_cancel, hact1] }
    have hcard_sub : Fintype.card stabSub = (stabOf X).card := by rw [Fintype.card_subtype]; rfl
    have hqmem : q ∈ stabSub := hqfix
    have hord_sub : orderOf (⟨q, hqmem⟩ : stabSub) = orderOf q := Subgroup.orderOf_mk q hqmem
    rw [← hcard_sub, ← hord_sub]; exact orderOf_dvd_card
  have hall_orbs :
      ∀ o ∈ orbs, stabSize o ∈ ({stabSize o₀, stabSize o₁, stabSize o₂} : Finset ℕ) := by
    intro o ho; rw [hset3] at ho
    simp only [Finset.mem_insert, Finset.mem_singleton] at ho ⊢
    rcases ho with rfl | rfl | rfl <;> simp
  rcases htri with h2 | hA4 | hS4 | hA5
  · exact absurd h2 hno2'
  · left; intro q
    by_cases hq : q = 1
    · left; rw [hq, orderOf_one]; exact one_dvd 2
    · obtain ⟨o, ho_mem, ho⟩ := hord_dvd q hq
      rcases hA4 (stabSize o) (hall_orbs o ho_mem) with h | h <;> rw [h] at ho
      · exact Or.inl ho
      · exact Or.inr ho
  · right; left; intro q
    by_cases hq : q = 1
    · left; rw [hq, orderOf_one]; exact one_dvd 2
    · obtain ⟨o, ho_mem, ho⟩ := hord_dvd q hq
      rcases hS4 (stabSize o) (hall_orbs o ho_mem) with h | h | h <;> rw [h] at ho
      · exact Or.inl ho
      · exact Or.inr (Or.inl ho)
      · exact Or.inr (Or.inr ho)
  · right; right; intro q
    by_cases hq : q = 1
    · left; rw [hq, orderOf_one]; exact one_dvd 2
    · obtain ⟨o, ho_mem, ho⟩ := hord_dvd q hq
      rcases hA5 (stabSize o) (hall_orbs o ho_mem) with h | h | h <;> rw [h] at ho
      · exact Or.inl ho
      · exact Or.inr (Or.inl ho)
      · exact Or.inr (Or.inr ho)

/-- Klein's pole-counting element-order restriction for a finite primitive subgroup
$U \le \mathrm{SU}(2)$: every element of the projective quotient $U / (U \cap \{\pm I\})$ has
order dividing one of the numbers in $\{2, 3\}$ ($A_4$), $\{2, 3, 4\}$ ($S_4$), or
$\{2, 3, 5\}$ ($A_5$). -/
theorem pole_counting_orders {U : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)} [Finite U]
    (hsu2 : ∀ g ∈ U, IsSU2Matrix g.1)
    (hnred : ¬ Sl2HasCommonEigenvector U) (hndih : ¬ Sl2PreservesLinePair U)
    (hgt1 : ∃ g ∈ U, g.1 ≠ 1 ∧ g.1 ≠ -1) :
    (∀ g : U ⧸ sl2CenterSubgroup U, orderOf g ∣ 2 ∨ orderOf g ∣ 3) ∨
    (∀ g : U ⧸ sl2CenterSubgroup U, orderOf g ∣ 2 ∨ orderOf g ∣ 3 ∨ orderOf g ∣ 4) ∨
    (∀ g : U ⧸ sl2CenterSubgroup U, orderOf g ∣ 2 ∨ orderOf g ∣ 3 ∨ orderOf g ∣ 5) := by
  classical
  let Z := sl2CenterSubgroup U
  let G := U ⧸ Z
  have hGfin : Finite G := Finite.of_surjective (QuotientGroup.mk (s := Z)) Quotient.exists_rep
  let instFinG : Fintype G := Fintype.ofFinite G
  have hmk_eq_one : ∀ g : U, QuotientGroup.mk (s := Z) g = (1 : G) ↔ g ∈ Z := fun g ↦ by
    change QuotientGroup.mk (s := Z) g = QuotientGroup.mk (s := Z) 1 ↔ g ∈ Z
    rw [QuotientGroup.eq, mul_one, inv_mem_iff]
  have hact_wd : ∀ (g : U) (X : SU2Sphere),
      (g.1.1 * X.1 * g.1.1.conjTranspose).conjTranspose = g.1.1 * X.1 * g.1.1.conjTranspose ∧
      (g.1.1 * X.1 * g.1.1.conjTranspose).trace = 0 ∧
      (g.1.1 * X.1 * g.1.1.conjTranspose).det = -1 := by
    intro g X
    have hsu := hsu2 g.1 g.2
    refine ⟨?_, ?_, ?_⟩
    · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, X.2.1,
        Matrix.mul_assoc]
    · rw [Matrix.trace_mul_cycle, hsu.2, Matrix.one_mul, X.2.2.1]
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hsu.1, star_one, X.2.2.2]; ring
  let actU : U → SU2Sphere → SU2Sphere := fun g X ↦
    ⟨g.1.1 * X.1 * g.1.1.conjTranspose, hact_wd g X⟩
  have hact_Z : ∀ (g₁ g₂ : U) (X : SU2Sphere),
      QuotientGroup.mk (s := Z) g₁ = QuotientGroup.mk (s := Z) g₂ → actU g₁ X = actU g₂ X := by
    intro g₁ g₂ X hq
    have hmem : g₁⁻¹ * g₂ ∈ Z := QuotientGroup.eq.mp hq
    have hg₂ : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
    ext : 1
    rcases hmem with h1 | h1
    · have heq : g₂.1.1 = g₁.1.1 := by
        rw [hg₂]; change g₁.1.1 * (g₁⁻¹ * g₂).1.1 = g₁.1.1; rw [h1, Matrix.mul_one]
      simp [actU, heq]
    · have heq : g₂.1.1 = -g₁.1.1 := by
        rw [hg₂]; change g₁.1.1 * (g₁⁻¹ * g₂).1.1 = -g₁.1.1
        rw [h1, Matrix.mul_neg, Matrix.mul_one]
      simp [actU, heq]
  let actG : G → SU2Sphere → SU2Sphere := fun q X ↦
    Quotient.liftOn' q (fun g ↦ actU g X) (fun a b hab ↦ hact_Z a b X (Quotient.sound' hab))
  have hactG_one : ∀ X : SU2Sphere, actG 1 X = X := fun X ↦ by
    ext : 1; change (1 : Mat2C) * X.1 * (1 : Mat2C).conjTranspose = X.1; simp
  have hactG_mul : ∀ (q₁ q₂ : G) (X : SU2Sphere), actG (q₁ * q₂) X = actG q₁ (actG q₂ X) := by
    intro q₁ q₂ X
    refine Quotient.inductionOn₂' q₁ q₂ fun g₁ g₂ ↦ ?_
    ext : 1
    change (g₁.1.1 * g₂.1.1) * X.1 * (g₁.1.1 * g₂.1.1).conjTranspose =
      g₁.1.1 * (g₂.1.1 * X.1 * g₂.1.1.conjTranspose) * g₁.1.1.conjTranspose
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hpoles : ∀ q : G, q ≠ 1 →
      ∃ p : SU2Sphere, ∀ X : SU2Sphere, actG q X = X ↔ X.1 = p.1 ∨ X.1 = -p.1 := by
    intro q hq
    refine Quotient.inductionOn' q (fun g hg ↦ ?_) hq
    have hnotZ : g ∉ Z := fun hmem ↦ hg ((hmk_eq_one g).mpr hmem)
    obtain ⟨p, hp⟩ := exists_unique_poles_su2 (hsu2 g.1 g.2) (fun h ↦ hnotZ (Or.inl h))
      (fun h ↦ hnotZ (Or.inr h))
    exact ⟨p, fun X ↦ by
      have : actG (QuotientGroup.mk (s := Z) g) X = X ↔
          g.1.1 * X.1 * g.1.1.conjTranspose = X.1 := Subtype.ext_iff
      rw [this, hp]⟩
  let negS : SU2Sphere → SU2Sphere := fun X ↦
    ⟨-X.1, by simp [X.2.1], by simp [X.2.2.1], by simp [Matrix.det_neg, X.2.2.2]⟩
  have hneg_ne : ∀ X : SU2Sphere, negS X ≠ X := fun X h ↦ by
    have hmat : -X.1 = X.1 := congr_arg Subtype.val h
    have h0 : X.1 = 0 := by
      ext i j
      have hij := congr_fun (congr_fun hmat i) j
      simp only [Matrix.neg_apply] at hij; simp only [Matrix.zero_apply]
      linear_combination -hij / 2
    have hsq := su2Sphere_sq X; rw [h0, Matrix.mul_zero] at hsq
    have := congr_fun (congr_fun hsq 0) 0; norm_num at this
  let Poles := {X : SU2Sphere // ∃ q : G, q ≠ 1 ∧ actG q X = X}
  let actP : G → Poles → Poles := fun g X ↦ ⟨actG g X.1, by
    obtain ⟨q, hq1, hqX⟩ := X.2
    refine ⟨g * q * g⁻¹, fun h ↦ hq1 (by
      calc q = g⁻¹ * (g * q * g⁻¹) * g := by group
        _ = 1 := by rw [h]; group), ?_⟩
    rw [hactG_mul, hactG_mul, ← hactG_mul g⁻¹ g X.1, inv_mul_cancel, hactG_one, hqX]⟩
  have hactP1 : ∀ X : Poles, actP 1 X = X := fun X ↦ Subtype.ext (hactG_one X.1)
  have hactPm : ∀ (g₁ g₂ : G) (X : Poles), actP (g₁ * g₂) X = actP g₁ (actP g₂ X) :=
    fun g₁ g₂ X ↦ Subtype.ext (hactG_mul g₁ g₂ X.1)
  have hPfin : Finite Poles := by
    let f : {q : G // q ≠ 1} × Bool → Poles := fun ⟨⟨q, hq⟩, b⟩ ↦
      let p := Classical.choose (hpoles q hq)
      have hp := Classical.choose_spec (hpoles q hq)
      if b then ⟨p, ⟨q, hq, (hp p).mpr (Or.inl rfl)⟩⟩
      else ⟨negS p, ⟨q, hq, (hp (negS p)).mpr (Or.inr rfl)⟩⟩
    exact Finite.of_surjective f (by
      rintro ⟨X, q, hq, hqX⟩
      rcases (Classical.choose_spec (hpoles q hq) X).mp hqX with h1 | h2
      · exact ⟨⟨⟨q, hq⟩, true⟩, Subtype.ext (Subtype.ext h1.symm)⟩
      · exact ⟨⟨⟨q, hq⟩, false⟩, Subtype.ext (Subtype.ext h2.symm)⟩)
  let instFinP : Fintype Poles := Fintype.ofFinite Poles
  have hGgt1 : 1 < @Fintype.card G instFinG := by
    obtain ⟨g, hgU, hne1, hnen1⟩ := hgt1
    have hqne : QuotientGroup.mk (s := Z) (⟨g, hgU⟩ : U) ≠ 1 := fun h ↦
      ((hmk_eq_one ⟨g, hgU⟩).mp h).elim hne1 hnen1
    exact (@Fintype.one_lt_card_iff G instFinG).mpr ⟨QuotientGroup.mk ⟨g, hgU⟩, 1, hqne⟩
  refine @klein_pole_counting_core G Poles _ instFinG instFinP _ actP hactP1 hactPm hGgt1
    ?_ ?_ ?_ ?_
  · intro q hqne
    obtain ⟨p, hp⟩ := hpoles q hqne
    let p1 : Poles := ⟨p, ⟨q, hqne, (hp p).mpr (Or.inl rfl)⟩⟩
    let p2 : Poles := ⟨negS p, ⟨q, hqne, (hp (negS p)).mpr (Or.inr rfl)⟩⟩
    have hne12 : p1 ≠ p2 := fun h ↦ hneg_ne p (congr_arg Subtype.val h).symm
    have hset : @Finset.filter Poles (fun X ↦ actP q X = X) _ (@Finset.univ Poles instFinP) =
        {p1, p2} := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      change Subtype.mk (actG q X.1) _ = X ↔ _
      rw [Subtype.ext_iff, hp X.1]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (Subtype.ext (Subtype.ext h1)))
        (fun h2 ↦ Or.inr (Subtype.ext (Subtype.ext h2))),
        fun h ↦ h.elim (fun h1 ↦ Or.inl (by rw [h1])) (fun h2 ↦ Or.inr (by rw [h2]))⟩
    rw [hset, Finset.card_pair hne12]
  · intro X; obtain ⟨q, hqne, hqfix⟩ := X.2; exact ⟨q, hqne, Subtype.ext hqfix⟩
  · intro X hcard1
    obtain ⟨Y₀, hY₀⟩ := Finset.card_eq_one.mp hcard1
    have hmem : ∀ q : G, actP q X = Y₀ := fun q ↦ Finset.mem_singleton.mp (hY₀ ▸
      Finset.mem_filter.mpr ⟨@Finset.mem_univ Poles instFinP _, ⟨q, rfl⟩⟩)
    have hXY₀ : X = Y₀ := by simpa [hactP1] using hmem 1
    obtain ⟨hYne, _, v, _, hvne, _, _, hYv, _⟩ := su2Sphere_eigenvectors X.1
    apply hnred; refine ⟨v, hvne, fun g hg ↦ ?_⟩
    have hcomm : g.1 * X.1.1 = X.1.1 * g.1 := by
      have hf : g.1 * X.1.1 * g.1.conjTranspose = X.1.1 :=
        congr_arg (fun Y : Poles ↦ Y.1.1)
          ((hmem (QuotientGroup.mk (s := Z) ⟨g, hg⟩)).trans hXY₀.symm)
      calc g.1 * X.1.1 = (g.1 * X.1.1 * g.1.conjTranspose) * g.1 := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, (hsu2 g hg).2, Matrix.mul_one]
        _ = X.1.1 * g.1 := by rw [hf]
    have hYgv : X.1.1.mulVec (g.1.mulVec v) = (1 : ℂ) • (g.1.mulVec v) := by
      rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hYv, Matrix.mulVec_smul]
    exact mem_span_of_mulVec_eq_smul_unique hYne hvne hYv hYgv
  · intro P₁ hcard2
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard2
    have hmem_ab : ∀ g : G, actP g P₁ = a ∨ actP g P₁ = b := fun g ↦ by
      have hg : actP g P₁ ∈ @Finset.filter Poles (fun Y ↦ ∃ g : G, actP g P₁ = Y) _
          (@Finset.univ Poles instFinP) :=
        Finset.mem_filter.mpr ⟨@Finset.mem_univ Poles instFinP _, ⟨g, rfl⟩⟩
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hg
      exact hg
    have ha_or_b : P₁ = a ∨ P₁ = b := by simpa [hactP1] using hmem_ab 1
    obtain ⟨P₂, hP₂orb, hne12, hpair⟩ : ∃ P₂ : Poles,
        (∃ g : G, actP g P₁ = P₂) ∧ P₁ ≠ P₂ ∧ ∀ g : G, actP g P₁ = P₁ ∨ actP g P₁ = P₂ := by
      rcases ha_or_b with rfl | rfl
      · have hb : b ∈ @Finset.filter Poles (fun Y ↦ ∃ g : G, actP g P₁ = Y) _
            (@Finset.univ Poles instFinP) := by rw [hset]; simp
        exact ⟨b, (Finset.mem_filter.mp hb).2, hab, hmem_ab⟩
      · have ha : a ∈ @Finset.filter Poles (fun Y ↦ ∃ g : G, actP g P₁ = Y) _
            (@Finset.univ Poles instFinP) := by rw [hset]; simp
        exact ⟨a, (Finset.mem_filter.mp ha).2, hab.symm, fun g ↦ (hmem_ab g).symm⟩
    obtain ⟨s, hsne, hsfix⟩ := P₁.2
    have hsP₂ : actG s P₂.1 = P₂.1 := by
      obtain ⟨g₂, hg₂⟩ := hP₂orb
      have hsg := hpair (s * g₂); rw [hactPm, hg₂] at hsg
      rcases hsg with h1 | h2
      · exfalso
        have h1' : actG s P₂.1 = actG s P₁.1 := (congr_arg Subtype.val h1).trans hsfix.symm
        have h2' : P₂.1 = P₁.1 := by
          calc P₂.1 = actG (s⁻¹ * s) P₂.1 := by rw [inv_mul_cancel, hactG_one]
            _ = actG s⁻¹ (actG s P₁.1) := by rw [hactG_mul, h1']
            _ = P₁.1 := by rw [← hactG_mul, inv_mul_cancel, hactG_one]
        exact hne12 (Subtype.ext h2'.symm)
      · exact congr_arg Subtype.val h2
    have hP₂neg : P₂.1.1 = -P₁.1.1 := by
      obtain ⟨p, hp⟩ := hpoles s hsne
      rcases (hp P₁.1).mp hsfix with h1 | h1 <;> rcases (hp P₂.1).mp hsP₂ with h2 | h2
      · exact absurd (Subtype.ext (Subtype.ext (h1.trans h2.symm))) hne12
      · rw [h2, ← h1]
      · rw [h1, h2, neg_neg]
      · exact absurd (Subtype.ext (Subtype.ext (h1.trans h2.symm))) hne12
    obtain ⟨hXne, hXnen, v₁, v₂, hu₁, hu₂, hdet, hXv₁, hXv₂⟩ := su2Sphere_eigenvectors P₁.1
    apply hndih; refine ⟨v₁, v₂, hdet, fun g hg ↦ ?_⟩
    rcases hpair (QuotientGroup.mk (s := Z) ⟨g, hg⟩) with hfix | hswap
    · have hcomm : g.1 * P₁.1.1 = P₁.1.1 * g.1 := by
        have hf : g.1 * P₁.1.1 * g.1.conjTranspose = P₁.1.1 :=
          congr_arg (fun Y : Poles ↦ Y.1.1) hfix
        calc g.1 * P₁.1.1 = (g.1 * P₁.1.1 * g.1.conjTranspose) * g.1 := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, (hsu2 g hg).2, Matrix.mul_one]
          _ = P₁.1.1 * g.1 := by rw [hf]
      have h1 : P₁.1.1.mulVec (g.1.mulVec v₁) = (1 : ℂ) • (g.1.mulVec v₁) := by
        rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hXv₁, Matrix.mulVec_smul]
      have h2 : P₁.1.1.mulVec (g.1.mulVec v₂) = (-1 : ℂ) • (g.1.mulVec v₂) := by
        rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hXv₂, Matrix.mulVec_smul]
      obtain ⟨c₁, hc₁⟩ := mem_span_of_mulVec_eq_smul_unique hXne hu₁ hXv₁ h1
      obtain ⟨c₂, hc₂⟩ := mem_span_of_mulVec_eq_smul_unique hXnen hu₂ hXv₂ h2
      exact Or.inl ⟨c₁, c₂, hc₁, hc₂⟩
    · have hanti : g.1 * P₁.1.1 = -P₁.1.1 * g.1 := by
        have hf : g.1 * P₁.1.1 * g.1.conjTranspose = -P₁.1.1 :=
          (congr_arg (fun Y : Poles ↦ Y.1.1) hswap).trans hP₂neg
        calc g.1 * P₁.1.1 = (g.1 * P₁.1.1 * g.1.conjTranspose) * g.1 := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, (hsu2 g hg).2, Matrix.mul_one]
          _ = -P₁.1.1 * g.1 := by rw [hf]
      have hanti' : P₁.1.1 * g.1 = -(g.1 * P₁.1.1) := by rw [hanti, Matrix.neg_mul, neg_neg]
      have h1 : P₁.1.1.mulVec (g.1.mulVec v₁) = (-1 : ℂ) • (g.1.mulVec v₁) := by
        rw [Matrix.mulVec_mulVec, hanti', Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hXv₁,
          Matrix.mulVec_smul, one_smul, neg_smul, one_smul]
      have h2 : P₁.1.1.mulVec (g.1.mulVec v₂) = (1 : ℂ) • (g.1.mulVec v₂) := by
        rw [Matrix.mulVec_mulVec, hanti', Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hXv₂,
          Matrix.mulVec_smul, neg_smul, one_smul, neg_neg]
      obtain ⟨c₁, hc₁⟩ := mem_span_of_mulVec_eq_smul_unique hXnen hu₂ hXv₂ h1
      obtain ⟨c₂, hc₂⟩ := mem_span_of_mulVec_eq_smul_unique hXne hu₁ hXv₁ h2
      exact Or.inr ⟨c₁, c₂, hc₁, hc₂⟩

end KleinPoles

end Dynamics
