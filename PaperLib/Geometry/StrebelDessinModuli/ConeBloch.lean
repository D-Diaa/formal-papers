module

public import PaperLib.Geometry.StrebelDessinModuli.ConeQuadDiff

/-!
# Bloch-Vector `SU(2)` Algebra for Four Trace-Zero Monodromy Matrices

This module proves the pure `SU(2)` algebra needed to construct a global meromorphic quadratic
differential from a `(3π, 3π, 3π, 3π)` cone spherical metric:
1. Diagonal and anti-diagonal `SU(2)` subgroups and the even-parity constraint on four diagonal
   or anti-diagonal `SU(2)` matrices multiplying to `± 1`.
2. Bloch-sphere representation of trace-zero `SU(2)` matrices and simultaneous `SU(2)` conjugation
   of four trace-zero `SU(2)` matrices satisfying `R 0 * R 1 * R 2 * R 3 = ± 1` to all
   anti-diagonal or all diagonal form.
3. Exact compatibility with the Type B (`‖a‖² = ‖b‖²`) and Type A (`a = 0 ∨ b = 0`) conditions
   of `ConeQuadDiff`.
-/

public noncomputable section

open Complex Matrix
open scoped MatrixGroups

namespace TauCeti.RiemannSurface

/-- A matrix `R ∈ GL (Fin 2) ℂ` is trace-zero `SU(2)` if `IsSU2 R` and `R 0 0 + R 1 1 = 0`. -/
@[expose] def IsTraceZeroSU2 (R : GL (Fin 2) ℂ) : Prop :=
  IsSU2 R ∧ R 0 0 + R 1 1 = 0

/-- A matrix `M ∈ GL (Fin 2) ℂ` is diagonal `SU(2)` if `IsSU2 M` and `M 0 1 = 0 ∧ M 1 0 = 0`. -/
@[expose] def IsDiagSU2 (M : GL (Fin 2) ℂ) : Prop :=
  IsSU2 M ∧ M 0 1 = 0 ∧ M 1 0 = 0

/-- A matrix `M ∈ GL (Fin 2) ℂ` is anti-diagonal `SU(2)` if `IsSU2 M` and its diagonal is `0`. -/
@[expose] def IsAntiDiagSU2 (M : GL (Fin 2) ℂ) : Prop :=
  IsSU2 M ∧ M 0 0 = 0 ∧ M 1 1 = 0

/-- A matrix `M ∈ GL (Fin 2) ℂ` is diagonal or anti-diagonal `SU(2)`. -/
@[expose] def IsDiagOrAntiDiagSU2 (M : GL (Fin 2) ℂ) : Prop :=
  IsDiagSU2 M ∨ IsAntiDiagSU2 M

/-- Explicit inverse formula `(su2GL a b hab)⁻¹ = su2GL (star a) (-b) _`. -/
lemma su2GL_inv_eq (a b : ℂ) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    (su2GL a b hab)⁻¹ = su2GL (star a) (-b) (by simpa using hab) := by
  apply inv_eq_of_mul_eq_one_left
  ext i j
  have ha : (starRingEnd ℂ) a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hb : (starRingEnd ℂ) b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have habC : ((‖a‖ ^ 2 : ℝ) : ℂ) + ((‖b‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hab
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination ha + hb + habC
  · ring
  · ring
  · linear_combination ha + hb + habC

/-- If an `SU(2)` matrix acts trivially on `OnePoint ℂ`, then it equals `1` or `-1`. -/
lemma su2_eq_pm_one_of_smul_eq_id {M : GL (Fin 2) ℂ} (hM : IsSU2 M)
    (hid : ∀ x : OnePoint ℂ, M • x = x) :
    (M : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (M : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rcases hM with ⟨a, b, hab, rfl⟩
  have h0 : su2GL a b hab • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := hid _
  have hb0 : b = 0 := by
    rw [OnePoint.smul_some_eq_ite] at h0
    simp only [su2GL_00, su2GL_01, su2GL_10, su2GL_11, mul_zero, zero_add] at h0
    split_ifs at h0 with hsa
    · exact absurd h0 (OnePoint.coe_ne_infty 0).symm
    · exact (div_eq_zero_iff.mp (OnePoint.coe_injective h0)).resolve_right hsa
  have ha_norm : ‖a‖ = 1 := by
    rw [hb0, norm_zero, zero_pow two_ne_zero, add_zero] at hab
    nlinarith [norm_nonneg a]
  have ha_ne : a ≠ 0 := by rw [← norm_ne_zero_iff, ha_norm]; norm_num
  have hstar_a : star a = a⁻¹ := by
    have h1 : a * star a = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha_norm]; norm_num
    exact eq_inv_of_mul_eq_one_right h1
  have h1 : su2GL a b hab • ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := hid _
  have ha_sq : a ^ 2 = 1 := by
    rw [OnePoint.smul_some_eq_ite] at h1
    simp only [su2GL_00, su2GL_01, su2GL_10, su2GL_11, hb0, star_zero, neg_zero,
      zero_add, add_zero, mul_one, hstar_a, inv_ne_zero ha_ne, ↓reduceIte, div_inv_eq_mul] at h1
    have hmul : a * a = 1 := OnePoint.coe_injective h1
    simpa [sq] using hmul
  have hcases : a = 1 ∨ a = -1 := by
    have hfac : (a - 1) * (a + 1) = 0 := by linear_combination ha_sq
    rcases mul_eq_zero.mp hfac with hm | hp
    · exact Or.inl (sub_eq_zero.mp hm)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hp)
  rcases hcases with rfl | rfl
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [hb0]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [hb0]

@[simp] lemma isDiagSU2_one : IsDiagSU2 (1 : GL (Fin 2) ℂ) :=
  ⟨isSU2_one, by simp, by simp⟩

@[simp] lemma isDiagOrAntiDiagSU2_one : IsDiagOrAntiDiagSU2 (1 : GL (Fin 2) ℂ) :=
  Or.inl isDiagSU2_one

@[simp] lemma isAntiDiagSU2_su2InvGL : IsAntiDiagSU2 su2InvGL :=
  ⟨isSU2_su2InvGL, by simp, by simp⟩

@[simp] lemma isDiagOrAntiDiagSU2_su2InvGL : IsDiagOrAntiDiagSU2 su2InvGL :=
  Or.inr isAntiDiagSU2_su2InvGL

lemma not_isDiagSU2_and_isAntiDiagSU2 {M : GL (Fin 2) ℂ} :
    ¬ (IsDiagSU2 M ∧ IsAntiDiagSU2 M) := by
  rintro ⟨⟨⟨a, b, hab, rfl⟩, h01, _⟩, ⟨_, h00, _⟩⟩
  simp only [su2GL_00, su2GL_01] at h00 h01
  simp [h00, h01] at hab

lemma isDiagSU2_mul_isDiagSU2 {A B : GL (Fin 2) ℂ}
    (hA : IsDiagSU2 A) (hB : IsDiagSU2 B) : IsDiagSU2 (A * B) := by
  refine ⟨isSU2_mul hA.1 hB.1, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA.2.1, hA.2.2, hB.2.1, hB.2.2]

lemma isDiagSU2_mul_isAntiDiagSU2 {A B : GL (Fin 2) ℂ}
    (hA : IsDiagSU2 A) (hB : IsAntiDiagSU2 B) : IsAntiDiagSU2 (A * B) := by
  refine ⟨isSU2_mul hA.1 hB.1, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA.2.1, hA.2.2, hB.2.1, hB.2.2]

lemma isAntiDiagSU2_mul_isDiagSU2 {A B : GL (Fin 2) ℂ}
    (hA : IsAntiDiagSU2 A) (hB : IsDiagSU2 B) : IsAntiDiagSU2 (A * B) := by
  refine ⟨isSU2_mul hA.1 hB.1, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA.2.1, hA.2.2, hB.2.1, hB.2.2]

lemma isAntiDiagSU2_mul_isAntiDiagSU2 {A B : GL (Fin 2) ℂ}
    (hA : IsAntiDiagSU2 A) (hB : IsAntiDiagSU2 B) : IsDiagSU2 (A * B) := by
  refine ⟨isSU2_mul hA.1 hB.1, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA.2.1, hA.2.2, hB.2.1, hB.2.2]

lemma isDiagOrAntiDiagSU2_mul {A B : GL (Fin 2) ℂ}
    (hA : IsDiagOrAntiDiagSU2 A) (hB : IsDiagOrAntiDiagSU2 B) :
    IsDiagOrAntiDiagSU2 (A * B) := by
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact Or.inl (isDiagSU2_mul_isDiagSU2 hA hB)
  · exact Or.inr (isDiagSU2_mul_isAntiDiagSU2 hA hB)
  · exact Or.inr (isAntiDiagSU2_mul_isDiagSU2 hA hB)
  · exact Or.inl (isAntiDiagSU2_mul_isAntiDiagSU2 hA hB)

lemma isDiagOrAntiDiagSU2_inv {A : GL (Fin 2) ℂ} (hA : IsDiagOrAntiDiagSU2 A) :
    IsDiagOrAntiDiagSU2 A⁻¹ := by
  rcases hA with ⟨⟨a, b, hab, rfl⟩, h01, _⟩ | ⟨⟨a, b, hab, rfl⟩, h00, _⟩
  · left
    simp only [su2GL_01] at h01
    rw [su2GL_inv_eq]
    exact ⟨isSU2_su2GL _ _ _, by simp [h01], by simp [h01]⟩
  · right
    simp only [su2GL_00] at h00
    rw [su2GL_inv_eq]
    exact ⟨isSU2_su2GL _ _ _, by simp [h00], by simp [h00]⟩

lemma isDiagOrAntiDiagSU2_iff_exists_su2GL {M : GL (Fin 2) ℂ} :
    IsDiagOrAntiDiagSU2 M ↔
      ∃ a b : ℂ, ∃ hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1, M = su2GL a b hab ∧ (a = 0 ∨ b = 0) := by
  constructor
  · rintro (⟨⟨a, b, hab, rfl⟩, h01, _⟩ | ⟨⟨a, b, hab, rfl⟩, h00, _⟩)
    · exact ⟨a, b, hab, rfl, Or.inr (by simpa using h01)⟩
    · exact ⟨a, b, hab, rfl, Or.inl (by simpa using h00)⟩
  · rintro ⟨a, b, hab, rfl, rfl | rfl⟩
    · exact Or.inr ⟨isSU2_su2GL _ _ _, by simp, by simp⟩
    · exact Or.inl ⟨isSU2_su2GL _ _ _, by simp, by simp⟩

lemma isDiagOrAntiDiagSU2_of_mat_eq_pm {A B : GL (Fin 2) ℂ}
    (hA : IsSU2 A) (hB : IsDiagOrAntiDiagSU2 B)
    (heq : (A : Matrix (Fin 2) (Fin 2) ℂ) = B ∨ (A : Matrix (Fin 2) (Fin 2) ℂ) = -B) :
    IsDiagOrAntiDiagSU2 A := by
  rcases heq with h | h
  · have hAB : A = B := Units.ext h
    simpa [hAB] using hB
  · rcases hB with ⟨_, h01, h10⟩ | ⟨_, h00, h11⟩
    · left
      refine ⟨hA, ?_, ?_⟩
      · have := congrFun (congrFun h 0) 1; simpa [h01] using this
      · have := congrFun (congrFun h 1) 0; simpa [h10] using this
    · right
      refine ⟨hA, ?_, ?_⟩
      · have := congrFun (congrFun h 0) 0; simpa [h00] using this
      · have := congrFun (congrFun h 1) 1; simpa [h11] using this

/-- If four diagonal-or-anti-diagonal `SU(2)` matrices multiply to `± 1`, then an even number
of them are diagonal. -/
theorem even_card_diag_of_four_diag_or_antiDiag (R : Fin 4 → GL (Fin 2) ℂ)
    (hR : ∀ i, IsDiagOrAntiDiagSU2 (R i))
    (hprod : ((R 0 * R 1 * R 2 * R 3 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨
      ((R 0 * R 1 * R 2 * R 3 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = -1) :
    Even ({i : Fin 4 | IsDiagSU2 (R i)}.ncard) := by
  classical
  have hnot_anti : ¬ IsAntiDiagSU2 (R 0 * R 1 * R 2 * R 3) := by
    rintro ⟨_, h00, _⟩
    rcases hprod with h | h
    · have := congrFun (congrFun h 0) 0; simp [h00] at this
    · have := congrFun (congrFun h 0) 0; simp [h00] at this
  have hset : {i : Fin 4 | IsDiagSU2 (R i)} =
      ((Finset.univ.filter fun i : Fin 4 ↦ IsDiagSU2 (R i) : Finset (Fin 4)) : Set (Fin 4)) := by
    ext i; simp
  rw [hset, Set.ncard_coe_finset, Finset.card_filter, Fin.sum_univ_four]
  have hn {M : GL (Fin 2) ℂ} (h : IsAntiDiagSU2 M) : ¬ IsDiagSU2 M :=
    fun hd ↦ not_isDiagSU2_and_isAntiDiagSU2 ⟨hd, h⟩
  rcases hR 0 with h0 | h0 <;> rcases hR 1 with h1 | h1 <;>
    rcases hR 2 with h2 | h2 <;> rcases hR 3 with h3 | h3
  · simp only [h0, h1, h2, h3, ↓reduceIte]; decide
  · exact absurd (isDiagSU2_mul_isAntiDiagSU2
      (isDiagSU2_mul_isDiagSU2 (isDiagSU2_mul_isDiagSU2 h0 h1) h2) h3) hnot_anti
  · exact absurd (isAntiDiagSU2_mul_isDiagSU2
      (isDiagSU2_mul_isAntiDiagSU2 (isDiagSU2_mul_isDiagSU2 h0 h1) h2) h3) hnot_anti
  · simp [h0, h1, hn h2, hn h3]
  · exact absurd (isAntiDiagSU2_mul_isDiagSU2
      (isAntiDiagSU2_mul_isDiagSU2 (isDiagSU2_mul_isAntiDiagSU2 h0 h1) h2) h3) hnot_anti
  · simp [h0, hn h1, h2, hn h3]
  · simp [h0, hn h1, hn h2, h3]
  · exact absurd (isDiagSU2_mul_isAntiDiagSU2
      (isAntiDiagSU2_mul_isAntiDiagSU2 (isDiagSU2_mul_isAntiDiagSU2 h0 h1) h2) h3) hnot_anti
  · exact absurd (isAntiDiagSU2_mul_isDiagSU2
      (isAntiDiagSU2_mul_isDiagSU2 (isAntiDiagSU2_mul_isDiagSU2 h0 h1) h2) h3) hnot_anti
  · simp [hn h0, h1, h2, hn h3]
  · simp [hn h0, h1, hn h2, h3]
  · exact absurd (isDiagSU2_mul_isAntiDiagSU2
      (isAntiDiagSU2_mul_isAntiDiagSU2 (isAntiDiagSU2_mul_isDiagSU2 h0 h1) h2) h3) hnot_anti
  · simp [hn h0, hn h1, h2, h3]
  · exact absurd (isDiagSU2_mul_isAntiDiagSU2
      (isDiagSU2_mul_isDiagSU2 (isAntiDiagSU2_mul_isAntiDiagSU2 h0 h1) h2) h3) hnot_anti
  · exact absurd (isAntiDiagSU2_mul_isDiagSU2
      (isDiagSU2_mul_isAntiDiagSU2 (isAntiDiagSU2_mul_isAntiDiagSU2 h0 h1) h2) h3) hnot_anti
  · simp [hn h0, hn h1, hn h2, hn h3]

/-- Bloch-sphere parametrization of a trace-zero `SU(2)` matrix by `(x, y, z) ∈ S²`. -/
@[expose] def blochSU2 (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : GL (Fin 2) ℂ :=
  su2GL (I * (z : ℂ)) ((x : ℂ) + I * (y : ℂ)) (by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add]
    linear_combination h)

/-- Every trace-zero `SU(2)` matrix has a Bloch-sphere representation `blochSU2 x y z h`. -/
lemma exists_blochSU2_of_isTraceZeroSU2 {R : GL (Fin 2) ℂ} (hR : IsTraceZeroSU2 R) :
    ∃ x y z : ℝ, ∃ h : x ^ 2 + y ^ 2 + z ^ 2 = 1, R = blochSU2 x y z h := by
  rcases hR with ⟨⟨a, b, hab, rfl⟩, htr⟩
  simp only [su2GL_00, su2GL_11] at htr
  have hare : a.re = 0 := by
    have hre := congrArg Complex.re htr
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
    linarith
  have ha_eq : a = I * (a.im : ℂ) := by apply Complex.ext <;> simp [hare]
  have hb_eq : b = (b.re : ℂ) + I * (b.im : ℂ) := by apply Complex.ext <;> simp
  have hunit : b.re ^ 2 + b.im ^ 2 + a.im ^ 2 = 1 := by
    have ha2 : ‖a‖ ^ 2 = a.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hare]; ring
    have hb2 : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    linarith
  refine ⟨b.re, b.im, a.im, hunit, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [blochSU2, Fin.zero_eta, Fin.mk_one, su2GL_00, su2GL_01, su2GL_10, su2GL_11]
  · exact ha_eq
  · exact hb_eq
  · exact congrArg (fun w : ℂ ↦ -star w) hb_eq
  · exact congrArg star ha_eq

private lemma blochSU2_mul_entries {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (h₁ : x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 = 1) (h₂ : x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 = 1) :
    ((blochSU2 x₁ y₁ z₁ h₁ * blochSU2 x₂ y₂ z₂ h₂) 0 0).im = x₁ * y₂ - y₁ * x₂ ∧
    ((blochSU2 x₁ y₁ z₁ h₁ * blochSU2 x₂ y₂ z₂ h₂) 0 1).re = y₁ * z₂ - z₁ * y₂ ∧
    ((blochSU2 x₁ y₁ z₁ h₁ * blochSU2 x₂ y₂ z₂ h₂) 0 1).im = z₁ * x₂ - x₁ * z₂ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [blochSU2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma blochSU2_sq {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ((blochSU2 x y z h : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = -1 := by
  have hC : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2 + (z : ℂ) ^ 2) = 1 := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochSU2, sq, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -hC + ((z : ℂ) ^ 2 + (y : ℂ) ^ 2) * Complex.I_sq
  · ring
  · ring
  · linear_combination -hC + ((z : ℂ) ^ 2 + (y : ℂ) ^ 2) * Complex.I_sq

/-- Explicit `SU(2)` matrix aligning unit vector `(n₁, n₂, n₃) ∈ S²` to the `z`-axis. -/
private lemma exists_su2_align_axis {n₁ n₂ n₃ : ℝ} (hn : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) :
    ∃ W : GL (Fin 2) ℂ, IsSU2 W ∧
      ∀ {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1),
        (W * blochSU2 x y z h * W⁻¹) 0 0 =
          I * ((n₁ * x + n₂ * y + n₃ * z : ℝ) : ℂ) := by
  by_cases hn3 : n₃ = -1
  · have hn1 : n₁ = 0 := by nlinarith
    have hn2 : n₂ = 0 := by nlinarith
    refine ⟨su2GL 0 1 (by simp), isSU2_su2GL _ _ _, fun {x y z} h ↦ ?_⟩
    rw [su2GL_inv_eq]
    simp [blochSU2, Matrix.mul_apply, Fin.sum_univ_two, hn1, hn2, hn3]
  · have h1p : 0 < 1 + n₃ := by
      have hge : -1 ≤ n₃ := by nlinarith
      rcases eq_or_lt_of_le hge with heq | hlt
      · exact absurd heq.symm hn3
      · linarith
    let α : ℝ := Real.sqrt ((1 + n₃) / 2)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
    have hα_sq : α ^ 2 = (1 + n₃) / 2 := Real.sq_sqrt (by positivity)
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
    let a : ℂ := (α : ℂ)
    let b : ℂ := ((n₂ : ℂ) - I * (n₁ : ℂ)) / (2 * (α : ℂ))
    have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
      have ha2 : ‖a‖ ^ 2 = (1 + n₃) / 2 := by
        simp only [a, Complex.norm_real, Real.norm_eq_abs, sq_abs, hα_sq]
      have hb2 : ‖b‖ ^ 2 = (1 - n₃) / 2 := by
        have hnum : ‖(n₂ : ℂ) - I * (n₁ : ℂ)‖ ^ 2 = n₁ ^ 2 + n₂ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
        have hden : ‖(2 : ℂ) * (α : ℂ)‖ ^ 2 = 2 * (1 + n₃) := by
          rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hα_pos.le,
            mul_pow, hα_sq]
          ring
        rw [show b = ((n₂ : ℂ) - I * (n₁ : ℂ)) / (2 * (α : ℂ)) from rfl, norm_div, div_pow,
          hnum, hden]
        have h12 : n₁ ^ 2 + n₂ ^ 2 = (1 - n₃) * (1 + n₃) := by linear_combination hn
        rw [h12]
        field_simp [h1p.ne']
      linarith
    have hsa : star a = (α : ℂ) := by simp [a]
    have hsb : star b = ((n₂ : ℂ) + I * (n₁ : ℂ)) / (2 * (α : ℂ)) := by
      simp [b]
    have hdiff : a * star a - b * star b = (n₃ : ℂ) := by
      have haa : a * star a = ((1 + n₃ : ℝ) : ℂ) / 2 := by
        rw [hsa]; simp only [a, ← sq]; exact_mod_cast hα_sq
      have hbb : b * star b = ((1 - n₃ : ℝ) : ℂ) / 2 := by
        rw [hsb]
        simp only [b]
        have h12C : (n₂ : ℂ) ^ 2 + (n₁ : ℂ) ^ 2 = (1 - (n₃ : ℂ)) * (1 + (n₃ : ℂ)) := by
          have : n₂ ^ 2 + n₁ ^ 2 = (1 - n₃) * (1 + n₃) := by linear_combination hn
          exact_mod_cast this
        have hα2C : (α : ℂ) ^ 2 = (1 + (n₃ : ℂ)) / 2 := by exact_mod_cast hα_sq
        have h1pC : (1 + (n₃ : ℂ)) ≠ 0 := by exact_mod_cast h1p.ne'
        have hnum : ((n₂ : ℂ) - I * (n₁ : ℂ)) * ((n₂ : ℂ) + I * (n₁ : ℂ)) =
            (1 - (n₃ : ℂ)) * (1 + (n₃ : ℂ)) := by
          linear_combination h12C - (n₁ : ℂ) ^ 2 * Complex.I_sq
        push_cast
        rw [div_mul_div_comm, hnum]
        have hden : (2 * (α : ℂ)) * (2 * (α : ℂ)) = 2 * (1 + (n₃ : ℂ)) := by
          linear_combination 4 * hα2C
        rw [hden]
        field_simp [h1pC]
      rw [haa, hbb]; push_cast; ring
    have ha_sb : a * star b = ((n₂ : ℂ) + I * (n₁ : ℂ)) / 2 := by
      rw [hsb]; simp only [a]; field_simp [hα_ne]
    have hsa_b : star a * b = ((n₂ : ℂ) - I * (n₁ : ℂ)) / 2 := by
      rw [hsa]; simp only [b]; field_simp [hα_ne]
    refine ⟨su2GL a b hab, isSU2_su2GL _ _ _, fun {x y z} h ↦ ?_⟩
    rw [su2GL_inv_eq]
    have hentry :
        (su2GL a b hab * blochSU2 x y z h * su2GL (star a) (-b) (by simpa using hab)) 0 0 =
        (a * star a - b * star b) * (I * (z : ℂ)) +
        a * star b * ((x : ℂ) + I * (y : ℂ)) - star a * b * ((x : ℂ) - I * (y : ℂ)) := by
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, su2GL_00, su2GL_01, su2GL_10,
        su2GL_11, blochSU2, Complex.star_def, map_add, map_mul, Complex.conj_I,
        Complex.conj_ofReal, star_neg]
      ring
    rw [hentry, hdiff, ha_sb, hsa_b]
    push_cast
    ring

private lemma unit_vec_collinear_of_cross_zero {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (h₁ : x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 = 1) (h₂ : x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 = 1)
    (hc1 : y₁ * z₂ - z₁ * y₂ = 0) (hc2 : z₁ * x₂ - x₁ * z₂ = 0) (hc3 : x₁ * y₂ - y₁ * x₂ = 0) :
    (x₂ = x₁ ∧ y₂ = y₁ ∧ z₂ = z₁) ∨ (x₂ = -x₁ ∧ y₂ = -y₁ ∧ z₂ = -z₁) := by
  have hlag : (x₁ * x₂ + y₁ * y₂ + z₁ * z₂) ^ 2 = 1 := by
    nlinarith [h₁, h₂, hc1, hc2, hc3]
  have hdot : x₁ * x₂ + y₁ * y₂ + z₁ * z₂ = 1 ∨ x₁ * x₂ + y₁ * y₂ + z₁ * z₂ = -1 := by
    have : (x₁ * x₂ + y₁ * y₂ + z₁ * z₂ - 1) * (x₁ * x₂ + y₁ * y₂ + z₁ * z₂ + 1) = 0 := by
      linear_combination hlag
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hdot with hpos | hneg
  · left
    have hsum : (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 + (z₂ - z₁) ^ 2 = 0 := by linarith [h₁, h₂, hpos]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · right
    have hsum : (x₂ + x₁) ^ 2 + (y₂ + y₁) ^ 2 + (z₂ + z₁) ^ 2 = 0 := by linarith [h₁, h₂, hneg]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Simultaneous `SU(2)` conjugation of four trace-zero `SU(2)` matrices satisfying
`R 0 * R 1 * R 2 * R 3 = ± 1`: there exists `W ∈ SU(2)` making all four either anti-diagonal
or diagonal. -/
theorem exists_su2_conj_four_traceZero (R : Fin 4 → GL (Fin 2) ℂ)
    (hR : ∀ i, IsTraceZeroSU2 (R i))
    (hprod : ((R 0 * R 1 * R 2 * R 3 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨
      ((R 0 * R 1 * R 2 * R 3 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = -1) :
    ∃ W : GL (Fin 2) ℂ, IsSU2 W ∧
      ((∀ i, IsAntiDiagSU2 (W * R i * W⁻¹)) ∨ (∀ i, IsDiagSU2 (W * R i * W⁻¹))) := by
  choose x y z hunit hReq using fun i ↦ exists_blochSU2_of_isTraceZeroSU2 (hR i)
  have hanti_of_orth : ∀ n₁ n₂ n₃ : ℝ, n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1 →
      (∀ i : Fin 4, n₁ * x i + n₂ * y i + n₃ * z i = 0) →
      ∃ W : GL (Fin 2) ℂ, IsSU2 W ∧ ∀ i, IsAntiDiagSU2 (W * R i * W⁻¹) := by
    intro n₁ n₂ n₃ hn horth
    obtain ⟨W, hW, hW_eq⟩ := exists_su2_align_axis hn
    refine ⟨W, hW, fun i ↦ ?_⟩
    have hsu2 : IsSU2 (W * R i * W⁻¹) := isSU2_mul (isSU2_mul hW (hR i).1) (isSU2_inv hW)
    have h00 : (W * R i * W⁻¹) 0 0 = 0 := by
      rw [hReq i, hW_eq (hunit i), horth i]; simp
    rcases hsu2 with ⟨a, b, hab, hM⟩
    have ha0 : a = 0 := by rw [hM] at h00; simpa using h00
    exact ⟨⟨a, b, hab, hM⟩, h00, by rw [hM]; simp [ha0]⟩
  have h01_32 : ((R 0 * R 1 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((R 3 * R 2 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ∨
      ((R 0 * R 1 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      -((R 3 * R 2 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hsq (i : Fin 4) : ((R i : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        (R i : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
      rw [hReq i]; simpa [sq] using blochSU2_sq (hunit i)
    rcases hprod with h | h
    · left
      have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦
        M * (R 3 : Matrix (Fin 2) (Fin 2) ℂ) * (R 2 : Matrix (Fin 2) (Fin 2) ℂ)) h
      simp only [Units.val_mul, Matrix.one_mul, Matrix.mul_assoc] at hmul
      rw [← Matrix.mul_assoc (R 3 : Matrix (Fin 2) (Fin 2) ℂ) (R 3 : Matrix (Fin 2) (Fin 2) ℂ),
        hsq 3, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, hsq 2, neg_neg,
        Matrix.mul_one] at hmul
      simpa [Units.val_mul, Matrix.mul_assoc] using hmul
    · right
      have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦
        M * (R 3 : Matrix (Fin 2) (Fin 2) ℂ) * (R 2 : Matrix (Fin 2) (Fin 2) ℂ)) h
      simp only [Units.val_mul, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_assoc] at hmul
      rw [← Matrix.mul_assoc (R 3 : Matrix (Fin 2) (Fin 2) ℂ) (R 3 : Matrix (Fin 2) (Fin 2) ℂ),
        hsq 3, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, hsq 2, neg_neg,
        Matrix.mul_one] at hmul
      simpa [Units.val_mul, Matrix.mul_assoc] using hmul
  let c1 : ℝ := y 0 * z 1 - z 0 * y 1
  let c2 : ℝ := z 0 * x 1 - x 0 * z 1
  let c3 : ℝ := x 0 * y 1 - y 0 * x 1
  let d1 : ℝ := y 3 * z 2 - z 3 * y 2
  let d2 : ℝ := z 3 * x 2 - x 3 * z 2
  let d3 : ℝ := x 3 * y 2 - y 3 * x 2
  have hcross_eq : (c1 = d1 ∧ c2 = d2 ∧ c3 = d3) ∨ (c1 = -d1 ∧ c2 = -d2 ∧ c3 = -d3) := by
    have h01 := blochSU2_mul_entries (hunit 0) (hunit 1)
    have h32 := blochSU2_mul_entries (hunit 3) (hunit 2)
    rw [← hReq 0, ← hReq 1] at h01
    rw [← hReq 3, ← hReq 2] at h32
    rcases h01_32 with h | h
    · left
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).im) h
      have h01r := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).re) h
      have h01i := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).im) h
      exact ⟨by linarith [h01.2.1, h32.2.1, h01r],
        by linarith [h01.2.2, h32.2.2, h01i], by linarith [h01.1, h32.1, h00]⟩
    · right
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).im) h
      have h01r := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).re) h
      have h01i := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).im) h
      simp only [Matrix.neg_apply, Complex.neg_re, Complex.neg_im] at h00 h01r h01i
      exact ⟨by linarith [h01.2.1, h32.2.1, h01r],
        by linarith [h01.2.2, h32.2.2, h01i], by linarith [h01.1, h32.1, h00]⟩
  by_cases hc_nz : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 ≠ 0
  · have hc_pos : 0 < c1 ^ 2 + c2 ^ 2 + c3 ^ 2 :=
      lt_of_le_of_ne (by positivity) hc_nz.symm
    let r : ℝ := Real.sqrt (c1 ^ 2 + c2 ^ 2 + c3 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hc_pos
    have hr_sq : r ^ 2 = c1 ^ 2 + c2 ^ 2 + c3 ^ 2 := Real.sq_sqrt hc_pos.le
    have hn : (c1 / r) ^ 2 + (c2 / r) ^ 2 + (c3 / r) ^ 2 = 1 := by
      field_simp [hr_pos.ne']; linarith
    obtain ⟨W, hW, hanti⟩ := hanti_of_orth (c1 / r) (c2 / r) (c3 / r) hn fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, c1, c2, c3]; field_simp [hr_pos.ne']; ring
      · simp only [Fin.mk_one, c1, c2, c3]; field_simp [hr_pos.ne']; ring
      · rcases hcross_eq with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          simp only [Fin.reduceFinMk, h1, h2, h3, d1, d2, d3] <;>
          field_simp [hr_pos.ne'] <;> ring
      · rcases hcross_eq with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          simp only [Fin.reduceFinMk, h1, h2, h3, d1, d2, d3] <;>
          field_simp [hr_pos.ne'] <;> ring
    exact ⟨W, hW, Or.inl hanti⟩
  · push Not at hc_nz
    have hc1 : c1 = 0 := by nlinarith
    have hc2 : c2 = 0 := by nlinarith
    have hc3 : c3 = 0 := by nlinarith
    have hd1 : d1 = 0 := by rcases hcross_eq with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> linarith
    have hd2 : d2 = 0 := by rcases hcross_eq with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> linarith
    have hd3 : d3 = 0 := by rcases hcross_eq with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> linarith
    have hv01 := unit_vec_collinear_of_cross_zero (hunit 0) (hunit 1) hc1 hc2 hc3
    have hv32 := unit_vec_collinear_of_cross_zero (hunit 3) (hunit 2) hd1 hd2 hd3
    let e1 : ℝ := y 0 * z 2 - z 0 * y 2
    let e2 : ℝ := z 0 * x 2 - x 0 * z 2
    let e3 : ℝ := x 0 * y 2 - y 0 * x 2
    by_cases he_nz : e1 ^ 2 + e2 ^ 2 + e3 ^ 2 ≠ 0
    · have he_pos : 0 < e1 ^ 2 + e2 ^ 2 + e3 ^ 2 :=
        lt_of_le_of_ne (by positivity) he_nz.symm
      let r : ℝ := Real.sqrt (e1 ^ 2 + e2 ^ 2 + e3 ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr he_pos
      have hr_sq : r ^ 2 = e1 ^ 2 + e2 ^ 2 + e3 ^ 2 := Real.sq_sqrt he_pos.le
      have hn : (e1 / r) ^ 2 + (e2 / r) ^ 2 + (e3 / r) ^ 2 = 1 := by
        field_simp [hr_pos.ne']; linarith
      obtain ⟨W, hW, hanti⟩ := hanti_of_orth (e1 / r) (e2 / r) (e3 / r) hn fun i ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, e1, e2, e3]; field_simp [hr_pos.ne']; ring
        · rcases hv01 with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ <;>
            simp only [Fin.mk_one, hx, hy, hz, e1, e2, e3] <;> field_simp [hr_pos.ne'] <;> ring
        · simp only [Fin.reduceFinMk, e1, e2, e3]; field_simp [hr_pos.ne']; ring
        · rcases hv32 with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
          · have hx' : x 3 = x 2 := hx.symm
            have hy' : y 3 = y 2 := hy.symm
            have hz' : z 3 = z 2 := hz.symm
            simp only [Fin.reduceFinMk, hx', hy', hz', e1, e2, e3]
            field_simp [hr_pos.ne']; ring
          · have hx' : x 3 = -x 2 := by linarith
            have hy' : y 3 = -y 2 := by linarith
            have hz' : z 3 = -z 2 := by linarith
            simp only [Fin.reduceFinMk, hx', hy', hz', e1, e2, e3]
            field_simp [hr_pos.ne']; ring
      exact ⟨W, hW, Or.inl hanti⟩
    · push Not at he_nz
      have he1 : e1 = 0 := by nlinarith
      have he2 : e2 = 0 := by nlinarith
      have he3 : e3 = 0 := by nlinarith
      have hv02 := unit_vec_collinear_of_cross_zero (hunit 0) (hunit 2) he1 he2 he3
      obtain ⟨W, hW, hW_eq⟩ := exists_su2_align_axis (hunit 0)
      refine ⟨W, hW, Or.inr fun i ↦ ?_⟩
      have hsu2 : IsSU2 (W * R i * W⁻¹) := isSU2_mul (isSU2_mul hW (hR i).1) (isSU2_inv hW)
      have hdot : x 0 * x i + y 0 * y i + z 0 * z i = 1 ∨
          x 0 * x i + y 0 * y i + z 0 * z i = -1 := by
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · left; simpa [sq] using hunit 0
        · rcases hv01 with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
          · left; rw [hx, hy, hz]; simpa [sq] using hunit 0
          · right; rw [hx, hy, hz]; linarith [hunit 0]
        · rcases hv02 with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
          · left; rw [hx, hy, hz]; simpa [sq] using hunit 0
          · right; rw [hx, hy, hz]; linarith [hunit 0]
        · rcases hv32 with ⟨hx3, hy3, hz3⟩ | ⟨hx3, hy3, hz3⟩ <;>
            rcases hv02 with ⟨hx2, hy2, hz2⟩ | ⟨hx2, hy2, hz2⟩
          · left; rw [← hx3, ← hy3, ← hz3, hx2, hy2, hz2]; simpa [sq] using hunit 0
          · right; rw [← hx3, ← hy3, ← hz3, hx2, hy2, hz2]; linarith [hunit 0]
          · right
            have hx' : x 3 = -x 0 := by linarith
            have hy' : y 3 = -y 0 := by linarith
            have hz' : z 3 = -z 0 := by linarith
            rw [hx', hy', hz']; linarith [hunit 0]
          · left
            have hx' : x 3 = x 0 := by linarith
            have hy' : y 3 = y 0 := by linarith
            have hz' : z 3 = z 0 := by linarith
            rw [hx', hy', hz']; simpa [sq] using hunit 0
      have h00_norm : ‖(W * R i * W⁻¹) 0 0‖ = 1 := by
        rw [hReq i, hW_eq (hunit i)]
        rcases hdot with h1 | h1 <;> simp [h1]
      rcases hsu2 with ⟨a, b, hab, hM⟩
      have ha_norm : ‖a‖ = 1 := by rw [hM] at h00_norm; simpa using h00_norm
      have hb0 : b = 0 := by
        have : ‖b‖ ^ 2 = 0 := by rw [ha_norm] at hab; linarith
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
      exact ⟨⟨a, b, hab, hM⟩, by rw [hM]; simp [hb0], by rw [hM]; simp [hb0]⟩

/-- Compatibility with `ConeQuadDiff` Type B: if `U * R * U⁻¹ = ± diag(I, -I)` and
`W * R * W⁻¹` is anti-diagonal, then `W * U⁻¹ = su2GL a b hab` satisfies `‖a‖² = ‖b‖²`. -/
theorem su2_norm_eq_of_conj_antiDiag {R U W : GL (Fin 2) ℂ}
    (hU : IsSU2 U) (hW : IsSU2 W)
    (hD01 : (U * R * U⁻¹) 0 1 = 0) (hD10 : (U * R * U⁻¹) 1 0 = 0)
    (hDdiag : ((U * R * U⁻¹) 0 0 = I ∧ (U * R * U⁻¹) 1 1 = -I) ∨
      ((U * R * U⁻¹) 0 0 = -I ∧ (U * R * U⁻¹) 1 1 = I))
    (hanti : IsAntiDiagSU2 (W * R * W⁻¹)) :
    ∃ a b : ℂ, ∃ hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1,
      W * U⁻¹ = su2GL a b hab ∧ ‖a‖ ^ 2 = ‖b‖ ^ 2 := by
  obtain ⟨a, b, hab, hM⟩ := isSU2_mul hW (isSU2_inv hU)
  refine ⟨a, b, hab, hM, ?_⟩
  let D : GL (Fin 2) ℂ := U * R * U⁻¹
  have hconj : W * R * W⁻¹ = (su2GL a b hab) * D * (su2GL a b hab)⁻¹ := by
    simp only [D]; rw [← hM]; group
  have h00 : (((su2GL a b hab : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
      (D : Matrix (Fin 2) (Fin 2) ℂ) *
      ((su2GL (star a) (-b) (by simpa using hab) : GL (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ)) 0 0 = 0 := by
    have h1 := hanti.2.1
    rw [hconj, su2GL_inv_eq] at h1
    simpa [Units.val_mul] using h1
  have haa : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hbb : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rcases hDdiag with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hcalc : (((su2GL a b hab : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        (D : Matrix (Fin 2) (Fin 2) ℂ) *
        ((su2GL (star a) (-b) (by simpa using hab) : GL (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ)) 0 0 = I * (a * star a - b * star b) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, su2GL_00, su2GL_01, su2GL_10,
        star_neg, neg_neg, D]
      rw [hD01, hD10, h0, h1]; ring
    rw [hcalc, haa, hbb] at h00
    have hsub : ((‖a‖ ^ 2 : ℝ) : ℂ) - ((‖b‖ ^ 2 : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp h00).resolve_left Complex.I_ne_zero
    exact sub_eq_zero.mp (Complex.ofReal_injective (by simpa using hsub))
  · have hcalc : (((su2GL a b hab : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        (D : Matrix (Fin 2) (Fin 2) ℂ) *
        ((su2GL (star a) (-b) (by simpa using hab) : GL (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ)) 0 0 = -I * (a * star a - b * star b) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, su2GL_00, su2GL_01, su2GL_10,
        star_neg, neg_neg, D]
      rw [hD01, hD10, h0, h1]; ring
    rw [hcalc, haa, hbb] at h00
    have hsub : ((‖a‖ ^ 2 : ℝ) : ℂ) - ((‖b‖ ^ 2 : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp h00).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    exact sub_eq_zero.mp (Complex.ofReal_injective (by simpa using hsub))

/-- Compatibility with `ConeQuadDiff` Type A: if `U * R * U⁻¹ = ± diag(I, -I)` and
`W * R * W⁻¹` is diagonal, then `W * U⁻¹ = su2GL a b hab` satisfies `a = 0 ∨ b = 0`. -/
theorem su2_zero_of_conj_diag {R U W : GL (Fin 2) ℂ}
    (hU : IsSU2 U) (hW : IsSU2 W)
    (hD01 : (U * R * U⁻¹) 0 1 = 0) (hD10 : (U * R * U⁻¹) 1 0 = 0)
    (hDdiag : ((U * R * U⁻¹) 0 0 = I ∧ (U * R * U⁻¹) 1 1 = -I) ∨
      ((U * R * U⁻¹) 0 0 = -I ∧ (U * R * U⁻¹) 1 1 = I))
    (hdiag : IsDiagSU2 (W * R * W⁻¹)) :
    ∃ a b : ℂ, ∃ hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1,
      W * U⁻¹ = su2GL a b hab ∧ (a = 0 ∨ b = 0) := by
  obtain ⟨a, b, hab, hM⟩ := isSU2_mul hW (isSU2_inv hU)
  refine ⟨a, b, hab, hM, ?_⟩
  let D : GL (Fin 2) ℂ := U * R * U⁻¹
  have hconj : W * R * W⁻¹ = (su2GL a b hab) * D * (su2GL a b hab)⁻¹ := by
    simp only [D]; rw [← hM]; group
  have h01 : (((su2GL a b hab : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
      (D : Matrix (Fin 2) (Fin 2) ℂ) *
      ((su2GL (star a) (-b) (by simpa using hab) : GL (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = 0 := by
    have h1 := hdiag.2.1
    rw [hconj, su2GL_inv_eq] at h1
    simpa [Units.val_mul] using h1
  rcases hDdiag with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hcalc : (((su2GL a b hab : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        (D : Matrix (Fin 2) (Fin 2) ℂ) *
        ((su2GL (star a) (-b) (by simpa using hab) : GL (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = -(2 * I) * (a * b) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, su2GL_00, su2GL_01, su2GL_11,
        star_star, D]
      rw [hD01, hD10, h0, h1]; ring
    rw [hcalc] at h01
    have h2I : -(2 * I) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    exact mul_eq_zero.mp ((mul_eq_zero.mp h01).resolve_left h2I)
  · have hcalc : (((su2GL a b hab : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        (D : Matrix (Fin 2) (Fin 2) ℂ) *
        ((su2GL (star a) (-b) (by simpa using hab) : GL (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = (2 * I) * (a * b) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, su2GL_00, su2GL_01, su2GL_11,
        star_star, D]
      rw [hD01, hD10, h0, h1]; ring
    rw [hcalc] at h01
    have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact mul_eq_zero.mp ((mul_eq_zero.mp h01).resolve_left h2I)

/-- If `R₁, R₂` are anti-diagonal `SU(2)` matrices with `R₂ ≠ ±R₁`, and `M ∈ SU(2)` conjugates
both into anti-diagonal `SU(2)` matrices, then `M` is diagonal or anti-diagonal. -/
theorem isDiagOrAntiDiagSU2_of_conj_two_antiDiag {R₁ R₂ M : GL (Fin 2) ℂ}
    (h1 : IsAntiDiagSU2 R₁) (h2 : IsAntiDiagSU2 R₂) (hM : IsSU2 M)
    (hne1 : (R₂ : Matrix (Fin 2) (Fin 2) ℂ) ≠ (R₁ : Matrix (Fin 2) (Fin 2) ℂ))
    (hne2 : (R₂ : Matrix (Fin 2) (Fin 2) ℂ) ≠ -(R₁ : Matrix (Fin 2) (Fin 2) ℂ))
    (hc1 : IsAntiDiagSU2 (M * R₁ * M⁻¹)) (hc2 : IsAntiDiagSU2 (M * R₂ * M⁻¹)) :
    IsDiagOrAntiDiagSU2 M := by
  rcases hM with ⟨a, b, hab, rfl⟩
  rcases h1 with ⟨⟨a₁, u₁, hu₁, rfl⟩, ha₁, _⟩
  rcases h2 with ⟨⟨a₂, u₂, hu₂, rfl⟩, ha₂, _⟩
  simp only [su2GL_00] at ha₁ ha₂
  subst ha₁; subst ha₂
  have hnorm1 : ‖u₁‖ = 1 := by
    have : ‖u₁‖ ^ 2 = 1 := by simpa using hu₁
    nlinarith [norm_nonneg u₁]
  have hnorm2 : ‖u₂‖ = 1 := by
    have : ‖u₂‖ ^ 2 = 1 := by simpa using hu₂
    nlinarith [norm_nonneg u₂]
  have hconj00 : ∀ {u : ℂ} (hu : ‖(0 : ℂ)‖ ^ 2 + ‖u‖ ^ 2 = 1),
      (su2GL a b hab * su2GL 0 u hu * (su2GL a b hab)⁻¹) 0 0 =
        (a * star b) * u - star ((a * star b) * u) := by
    intro u hu
    rw [su2GL_inv_eq]
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, su2GL_00, su2GL_01,
      su2GL_10, su2GL_11, star_mul', star_star, star_neg, star_zero]
    ring
  have heq1 : star ((a * star b) * u₁) = (a * star b) * u₁ := by
    have h00 := hc1.2.1
    rw [hconj00] at h00
    exact (sub_eq_zero.mp h00).symm
  have heq2 : star ((a * star b) * u₂) = (a * star b) * u₂ := by
    have h00 := hc2.2.1
    rw [hconj00] at h00
    exact (sub_eq_zero.mp h00).symm
  let c : ℂ := a * star b
  have hprod_self : star (c * u₁ * star (c * u₂)) = c * u₁ * star (c * u₂) := by
    rw [star_mul', star_star, heq1, heq2, mul_comm]
  have hprod_eq : c * u₁ * star (c * u₂) = ((‖c‖ ^ 2 : ℝ) : ℂ) * (u₁ * star u₂) := by
    have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [star_mul', ← hcc]; ring
  have him0 : ‖c‖ ^ 2 * (u₁ * star u₂).im = 0 := by
    have him := congrArg Complex.im hprod_self
    rw [hprod_eq, Complex.star_def, Complex.conj_im, Complex.im_ofReal_mul,
      ← Complex.star_def] at him
    linarith
  have hu_im_ne : (u₁ * star u₂).im ≠ 0 := by
    intro him
    have hre_sq : (u₁ * star u₂).re ^ 2 = 1 := by
      have h12 : ‖u₁ * star u₂‖ = 1 := by simp [hnorm1, hnorm2]
      have hsq : ‖u₁ * star u₂‖ ^ 2 = 1 := by rw [h12]; norm_num
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him] at hsq
      linarith
    have hpm : u₁ * star u₂ = 1 ∨ u₁ * star u₂ = -1 := by
      have hre : (u₁ * star u₂).re = 1 ∨ (u₁ * star u₂).re = -1 := by
        rcases mul_eq_zero.mp (show ((u₁ * star u₂).re - 1) * ((u₁ * star u₂).re + 1) = 0 by
          linarith) with h | h
        · left; linarith
        · right; linarith
      rcases hre with hr | hr
      · left; exact Complex.ext (by rw [hr]; simp) (by rw [him]; simp)
      · right; exact Complex.ext (by rw [hr]; simp) (by rw [him]; simp)
    have hu2_mul : star u₂ * u₂ = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hnorm2]; norm_num
    rcases hpm with h | h
    · have hu21 : u₂ = u₁ := by
        calc u₂ = 1 * u₂ := (one_mul u₂).symm
          _ = (u₁ * star u₂) * u₂ := by rw [h]
          _ = u₁ * (star u₂ * u₂) := mul_assoc _ _ _
          _ = u₁ := by rw [hu2_mul, mul_one]
      apply hne1
      ext i j; fin_cases i <;> fin_cases j <;> simp [hu21]
    · have hu21 : u₂ = -u₁ := by
        calc u₂ = -(-1 * u₂) := by ring
          _ = -((u₁ * star u₂) * u₂) := by rw [h]
          _ = -(u₁ * (star u₂ * u₂)) := by rw [mul_assoc]
          _ = -u₁ := by rw [hu2_mul, mul_one]
      apply hne2
      ext i j; fin_cases i <;> fin_cases j <;> simp [hu21]
  have hc0 : c = 0 := by
    have : ‖c‖ ^ 2 = 0 := (mul_eq_zero.mp him0).resolve_right hu_im_ne
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  rcases mul_eq_zero.mp hc0 with ha0 | hsb0
  · right
    exact ⟨isSU2_su2GL a b hab, by simp [ha0], by simp [ha0]⟩
  · have hb0 : b = 0 := by simpa using congrArg star hsb0
    left
    exact ⟨isSU2_su2GL a b hab, by simp [hb0], by simp [hb0]⟩

/-- If every `R i` is anti-diagonal `SU(2)` and equals `± R 0`, then there is `W ∈ SU(2)`
conjugating every `R i` into a diagonal `SU(2)` matrix. -/
theorem exists_su2_conj_all_diag_of_antiDiag_collinear {R : Fin 4 → GL (Fin 2) ℂ}
    (hR : ∀ i, IsAntiDiagSU2 (R i))
    (hcol : ∀ i, (R i : Matrix (Fin 2) (Fin 2) ℂ) = (R 0 : Matrix (Fin 2) (Fin 2) ℂ) ∨
      (R i : Matrix (Fin 2) (Fin 2) ℂ) = -(R 0 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ W : GL (Fin 2) ℂ, IsSU2 W ∧ ∀ i, IsDiagSU2 (W * R i * W⁻¹) := by
  have htr0 : IsTraceZeroSU2 (R 0) :=
    ⟨(hR 0).1, by rw [(hR 0).2.1, (hR 0).2.2, add_zero]⟩
  obtain ⟨x, y, z, hxyz, hR0⟩ := exists_blochSU2_of_isTraceZeroSU2 htr0
  obtain ⟨W, hW, hW_eq⟩ := exists_su2_align_axis hxyz
  refine ⟨W, hW, fun i ↦ ?_⟩
  have h00_0 : (W * R 0 * W⁻¹) 0 0 = I := by
    rw [hR0, hW_eq hxyz]
    have : x * x + y * y + z * z = 1 := by linear_combination hxyz
    simp [this]
  have hsu2_0 : IsSU2 (W * R 0 * W⁻¹) := isSU2_mul (isSU2_mul hW (hR 0).1) (isSU2_inv hW)
  have hdiag0 : IsDiagSU2 (W * R 0 * W⁻¹) := by
    rcases hsu2_0 with ⟨a, b, hab, hM⟩
    have ha_norm : ‖a‖ = 1 := by
      have : a = I := by rw [hM] at h00_0; simpa using h00_0
      simp [this]
    have hb0 : b = 0 := by
      have : ‖b‖ ^ 2 = 0 := by rw [ha_norm] at hab; linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    exact ⟨⟨a, b, hab, hM⟩, by rw [hM]; simp [hb0], by rw [hM]; simp [hb0]⟩
  have hsu2_i : IsSU2 (W * R i * W⁻¹) := isSU2_mul (isSU2_mul hW (hR i).1) (isSU2_inv hW)
  rcases hcol i with hi | hi
  · have heq : ((W * R i * W⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        ((W * R 0 * W⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [Units.val_mul, hi]
    exact ⟨hsu2_i, by rw [heq]; exact hdiag0.2.1, by rw [heq]; exact hdiag0.2.2⟩
  · have heq : ((W * R i * W⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        -((W * R 0 * W⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [Units.val_mul, hi, Matrix.mul_neg, Matrix.neg_mul]
    exact ⟨hsu2_i, by rw [heq, Matrix.neg_apply, hdiag0.2.1, neg_zero],
      by rw [heq, Matrix.neg_apply, hdiag0.2.2, neg_zero]⟩

end TauCeti.RiemannSurface
