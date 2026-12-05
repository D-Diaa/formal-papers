module

public import TauCeti.RepresentationTheory.SU2.LieAlgebra
public import TauCeti.Analysis.Matrix.L2OpNorm
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The `su(2)` Lie-Algebra Coordinates, Rodrigues Exponential, and `SO(3)` Model Elements

Explicit `(t, z) : ℝ × ℂ` coordinates on $\mathfrak{su}(2)$, the Rodrigues exponential formula and
`C^∞` smoothness of `su2Exp`, and canonical geodesic/anti-commuting model elements in `TauCeti.SU2`
and `Matrix.specialOrthogonalGroup (Fin 3) ℝ` with their double-cover images and conjugation laws.
-/

public section
namespace Dynamics
open scoped Matrix Nat

/-! ### Section 1: `su(2)` Bracket Coordinates and Norm Identity -/
section Bracket

/-- Explicit `(t, z) ∈ ℝ × ℂ` coordinate parametrization of traceless skew-adjoint `2 × 2`
complex matrices `su(2)`. -/
def su2Bracket (t : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Complex.I * (t : ℂ), z], ![-(starRingEnd ℂ z), -(Complex.I * (t : ℂ))]]

/-- Definitional formula for `Dynamics.su2Bracket`. -/
theorem su2Bracket_def (t : ℝ) (z : ℂ) : su2Bracket t z =
    Matrix.of ![![Complex.I * (t : ℂ), z], ![-(starRingEnd ℂ z), -(Complex.I * (t : ℂ))]] :=
  (rfl)

@[simp, grind =] theorem su2Bracket_apply_zero_zero (t : ℝ) (z : ℂ) :
    su2Bracket t z 0 0 = Complex.I * (t : ℂ) := (rfl)

@[simp, grind =] theorem su2Bracket_apply_zero_one (t : ℝ) (z : ℂ) :
    su2Bracket t z 0 1 = z := (rfl)

@[simp, grind =] theorem su2Bracket_apply_one_zero (t : ℝ) (z : ℂ) :
    su2Bracket t z 1 0 = -(starRingEnd ℂ z) := (rfl)

@[simp, grind =] theorem su2Bracket_apply_one_one (t : ℝ) (z : ℂ) :
    su2Bracket t z 1 1 = -(Complex.I * (t : ℂ)) := (rfl)

@[simp, grind =] theorem su2Bracket_zero : su2Bracket 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem su2Bracket_add (t₁ t₂ : ℝ) (z₁ z₂ : ℂ) :
    su2Bracket (t₁ + t₂) (z₁ + z₂) = su2Bracket t₁ z₁ + su2Bracket t₂ z₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp, grind =] theorem su2Bracket_smul (c t : ℝ) (z : ℂ) :
    su2Bracket (c * t) ((c : ℂ) * z) = c • su2Bracket t z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring

@[simp, grind =] theorem su2Bracket_neg (t : ℝ) (z : ℂ) :
    su2Bracket (-t) (-z) = -su2Bracket t z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Injectivity of the `(t, z)` coordinate parametrization `Dynamics.su2Bracket`. -/
theorem su2Bracket_injective : Function.Injective (fun p : ℝ × ℂ ↦ su2Bracket p.1 p.2) := by
  rintro ⟨t₁, z₁⟩ ⟨t₂, z₂⟩ h
  have h01 : z₁ = z₂ := by simpa using congrFun (congrFun h 0) 1
  have h00 : Complex.I * (t₁ : ℂ) = Complex.I * (t₂ : ℂ) := by
    simpa using congrFun (congrFun h 0) 0
  exact Prod.ext (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h00)) h01

theorem su2Bracket_inj {t₁ t₂ : ℝ} {z₁ z₂ : ℂ} :
    su2Bracket t₁ z₁ = su2Bracket t₂ z₂ ↔ t₁ = t₂ ∧ z₁ = z₂ :=
  ⟨fun h ↦ Prod.ext_iff.mp (@su2Bracket_injective (t₁, z₁) (t₂, z₂) h),
    fun ⟨ht, hz⟩ ↦ ht ▸ hz ▸ rfl⟩

@[simp] theorem su2Bracket_eq_zero_iff {t : ℝ} {z : ℂ} :
    su2Bracket t z = 0 ↔ t = 0 ∧ z = 0 := by rw [← su2Bracket_zero, su2Bracket_inj]

@[simp, grind =] theorem su2Bracket_conjTranspose (t : ℝ) (z : ℂ) :
    (su2Bracket t z)ᴴ = -su2Bracket t z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

@[simp, grind =] theorem su2Bracket_trace (t : ℝ) (z : ℂ) : (su2Bracket t z).trace = 0 := by
  simp [Matrix.trace_fin_two]

/-- The square of `su2Bracket t z` is `-(t ^ 2 + ‖z‖²)` times the identity matrix. -/
theorem su2Bracket_sq (t : ℝ) (z : ℂ) : (su2Bracket t z) ^ 2 =
    -((t ^ 2 + Complex.normSq z : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_apply, sq] <;> ring

/-- The determinant of `su2Bracket t z` is `t ^ 2 + ‖z‖²`. -/
theorem su2Bracket_det (t : ℝ) (z : ℂ) :
    (su2Bracket t z).det = ((t ^ 2 + Complex.normSq z : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]; apply Complex.ext <;> simp [Complex.normSq_apply, sq]; ring

/-- Bridge between `Dynamics.su2Bracket` and `TauCeti.pauli`: `su2Bracket t z` is `i` times the
Pauli matrix at `(Im z, Re z, t)`. -/
theorem su2Bracket_eq_I_smul_pauli (t : ℝ) (z : ℂ) :
    su2Bracket t z = Complex.I • TauCeti.pauli ![z.im, z.re, t] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, smul_eq_mul, TauCeti.pauli_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
    apply Complex.ext <;> simp

/-- Every `su2Bracket t z` belongs to the skew-adjoint subspace of `2 × 2` complex matrices. -/
theorem su2Bracket_mem_skewAdjoint (t : ℝ) (z : ℂ) :
    su2Bracket t z ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose, su2Bracket_conjTranspose]

/-- Euclidean radius `√(t ^ 2 + ‖z‖²)` associated with `su2Bracket t z`. -/
noncomputable def su2BracketRadius (t : ℝ) (z : ℂ) : ℝ := Real.sqrt (t ^ 2 + Complex.normSq z)

/-- Definitional formula for `Dynamics.su2BracketRadius`. -/
theorem su2BracketRadius_def (t : ℝ) (z : ℂ) :
    su2BracketRadius t z = Real.sqrt (t ^ 2 + Complex.normSq z) := (rfl)

theorem su2BracketRadius_nonneg (t : ℝ) (z : ℂ) : 0 ≤ su2BracketRadius t z := Real.sqrt_nonneg _

theorem su2BracketRadius_sq (t : ℝ) (z : ℂ) :
    su2BracketRadius t z ^ 2 = t ^ 2 + Complex.normSq z :=
  Real.sq_sqrt (add_nonneg (sq_nonneg t) (Complex.normSq_nonneg z))

@[simp, grind =] theorem su2BracketRadius_zero : su2BracketRadius 0 0 = 0 := by
  simp [su2BracketRadius_def]

@[simp, grind =] theorem su2BracketRadius_neg_left (t : ℝ) (z : ℂ) :
    su2BracketRadius (-t) z = su2BracketRadius t z := by simp [su2BracketRadius_def]

@[simp, grind =] theorem su2BracketRadius_neg_right (t : ℝ) (z : ℂ) :
    su2BracketRadius t (-z) = su2BracketRadius t z := by simp [su2BracketRadius_def]

theorem su2BracketRadius_neg (t : ℝ) (z : ℂ) :
    su2BracketRadius (-t) (-z) = su2BracketRadius t z := by simp

@[simp, grind =] theorem su2BracketRadius_conj (t : ℝ) (z : ℂ) :
    su2BracketRadius t (starRingEnd ℂ z) = su2BracketRadius t z := by simp [su2BracketRadius_def]

theorem su2BracketRadius_eq_zero_iff {t : ℝ} {z : ℂ} :
    su2BracketRadius t z = 0 ↔ t = 0 ∧ z = 0 := by
  rw [su2BracketRadius_def, Real.sqrt_eq_zero (add_nonneg (sq_nonneg t) (Complex.normSq_nonneg z))]
  exact ⟨fun h ↦ ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg t, Complex.normSq_nonneg z]),
    Complex.normSq_eq_zero.mp (by nlinarith [sq_nonneg t, Complex.normSq_nonneg z])⟩,
    fun ⟨ht, hz⟩ ↦ by subst ht hz; simp⟩

/-- Restatement of `su2Bracket_sq` in terms of `su2BracketRadius t z`. -/
theorem su2Bracket_sq_eq_neg_radius_sq (t : ℝ) (z : ℂ) : (su2Bracket t z) ^ 2 =
    -((su2BracketRadius t z ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [su2BracketRadius_sq, su2Bracket_sq]

section L2Norm
open scoped Matrix.Norms.L2Operator

/-- The `ℓ²` operator norm of `su2Bracket t z` equals `su2BracketRadius t z`. -/
theorem norm_su2Bracket (t : ℝ) (z : ℂ) : ‖su2Bracket t z‖ = su2BracketRadius t z := by
  have hmul : (su2Bracket t z)ᴴ * su2Bracket t z =
      Matrix.diagonal (fun _ : Fin 2 ↦ ((su2BracketRadius t z ^ 2 : ℝ) : ℂ)) := by
    rw [su2Bracket_conjTranspose, neg_mul, ← sq, su2Bracket_sq_eq_neg_radius_sq, neg_smul, neg_neg]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hnorm_sq : ‖su2Bracket t z‖ * ‖su2Bracket t z‖ = su2BracketRadius t z ^ 2 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hmul, Matrix.l2_opNorm_diagonal]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) (su2BracketRadius_nonneg t z)).mp
    (by simpa [sq] using hnorm_sq)

/-- Smoothness (`C^∞`) of the coordinate map `(t, z) ↦ su2Bracket t z`. -/
theorem contDiff_su2Bracket : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ ↦ su2Bracket p.1 p.2) :=
  ({ toFun := fun p : ℝ × ℂ ↦ su2Bracket p.1 p.2
     map_add' := fun p q ↦ by simp [su2Bracket_add]
     map_smul' := fun c p ↦ by
       simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.real_smul,
         RingHom.id_apply, su2Bracket_smul] } :
    ℝ × ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ).toContinuousLinearMap.contDiff

end L2Norm
end Bracket

/-! ### Section 2: Rodrigues Exponential Map on `su(2)` -/

section Exponential

private lemma su2Bracket_pow_even (t : ℝ) (z : ℂ) (n : ℕ) : (su2Bracket t z) ^ (2 * n) =
    ((-1 : ℂ) ^ n * (su2BracketRadius t z : ℂ) ^ (2 * n)) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, pow_add, ih, su2Bracket_sq_eq_neg_radius_sq, smul_mul_smul_comm, mul_one]
    congr 1; push_cast; ring

private lemma su2Bracket_pow_odd (t : ℝ) (z : ℂ) (n : ℕ) : (su2Bracket t z) ^ (2 * n + 1) =
    ((-1 : ℂ) ^ n * (su2BracketRadius t z : ℂ) ^ (2 * n)) • su2Bracket t z := by
  rw [pow_succ, su2Bracket_pow_even, smul_mul_assoc, one_mul]

/-- **Rodrigues formula** for the matrix exponential of `su2Bracket t z`. -/
theorem exp_su2Bracket_rodrigues (t : ℝ) (z : ℂ) : NormedSpace.exp (su2Bracket t z) =
    (Real.cos (su2BracketRadius t z) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Real.sinc (su2BracketRadius t z) : ℂ) • su2Bracket t z := by
  set r := su2BracketRadius t z; set X := su2Bracket t z
  by_cases hr : r = 0
  · obtain ⟨ht0, hz0⟩ := su2BracketRadius_eq_zero_iff.mp hr; subst ht0 hz0; simp [X, r]
  · open scoped Matrix.Norms.L2Operator in
    let instAlg : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
      Matrix.l2OpNormedAlgebraReal (n := Fin 2) (𝕜 := ℂ)
    let mkCLM : Matrix (Fin 2) (Fin 2) ℂ → (ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) := fun M ↦
      { toFun := fun c ↦ (c : ℂ) • M, map_add' := fun a b ↦ by simp [add_smul]
        map_smul' := fun c a ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, Complex.ofReal_mul, ← Complex.real_smul,
            smul_assoc]
        cont := Complex.continuous_ofReal.smul continuous_const }
    have heven : HasSum (fun n : ℕ ↦ ((2 * n)!⁻¹ : ℝ) • X ^ (2 * n))
        ((Real.cos r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      refine ((mkCLM 1).hasSum (Real.hasSum_cos r)).congr_fun fun n ↦ ?_
      dsimp only [mkCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      rw [su2Bracket_pow_even, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      congr 1; push_cast; ring
    have hsin : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * r ^ (2 * n) / ((2 * n + 1)! : ℝ))
        (Real.sinc r) := by
      rw [Real.sinc_of_ne_zero hr]
      refine ((Real.hasSum_sin r).div_const r).congr_fun fun n ↦ ?_; rw [pow_succ]; field_simp [hr]
    have hodd : HasSum (fun n : ℕ ↦ ((2 * n + 1)!⁻¹ : ℝ) • X ^ (2 * n + 1))
        ((Real.sinc r : ℂ) • X) := by
      refine ((mkCLM X).hasSum hsin).congr_fun fun n ↦ ?_
      dsimp only [mkCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      rw [su2Bracket_pow_odd, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      congr 1; push_cast; ring
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X).unique (heven.even_add_odd hodd)

/-- `NormedSpace.exp (su2Bracket t z)` belongs to `Matrix.specialUnitaryGroup (Fin 2) ℂ`. -/
theorem exp_su2Bracket_mem_su2 (t : ℝ) (z : ℂ) :
    NormedSpace.exp (su2Bracket t z) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    let instQ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) :=
      { norm_smul_le := fun q A ↦ by
          have hq : q • A = ((q : ℝ) : ℂ) • A := by ext i j; simp [Rat.smul_def]
          rw [hq]; exact (norm_smul_le ((q : ℝ) : ℂ) A).trans_eq
            (by rw [Complex.norm_real, Rat.norm_cast_real]) }
    exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (su2Bracket_mem_skewAdjoint t z)
  · rw [exp_su2Bracket_rodrigues]
    set r := su2BracketRadius t z; set c := Real.cos r; set s := Real.sinc r
    have hdet : ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • su2Bracket t z).det =
        ((c ^ 2 + (s * r) ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        su2Bracket_apply_zero_zero, su2Bracket_apply_zero_one, su2Bracket_apply_one_zero,
        su2Bracket_apply_one_one, Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero,
        ite_true, mul_one, mul_zero, zero_add]
      push_cast; rw [mul_pow, show (r : ℂ) ^ 2 = (t : ℂ) ^ 2 + (Complex.normSq z : ℂ) by
        exact_mod_cast su2BracketRadius_sq t z, ← Complex.mul_conj z]
      linear_combination -((s : ℂ) * (t : ℂ)) ^ 2 * Complex.I_sq
    have hsinc : s * r = Real.sin r := by
      by_cases hr : r = 0 <;> simp [s, hr, Real.sinc_of_ne_zero]
    rw [hdet, hsinc, Real.cos_sq_add_sin_sq, Complex.ofReal_one]

/-- Exponential map `su2Exp : ℝ × ℂ → TauCeti.SU2` sending `(t, z)` to `exp (su2Bracket t z)`. -/
noncomputable def su2Exp (t : ℝ) (z : ℂ) : TauCeti.SU2 :=
  ⟨NormedSpace.exp (su2Bracket t z), exp_su2Bracket_mem_su2 t z⟩

/-- Definitional formula for `Dynamics.su2Exp`. -/
theorem su2Exp_def (t : ℝ) (z : ℂ) :
    su2Exp t z = ⟨NormedSpace.exp (su2Bracket t z), exp_su2Bracket_mem_su2 t z⟩ := (rfl)

@[simp, grind =] theorem coe_su2Exp (t : ℝ) (z : ℂ) :
    (su2Exp t z : Matrix (Fin 2) (Fin 2) ℂ) = NormedSpace.exp (su2Bracket t z) := (rfl)

@[simp, grind =] theorem su2Exp_zero : su2Exp 0 0 = 1 := by apply Subtype.ext; simp

private lemma coe_inv_su2 (g : TauCeti.SU2) :
    ((g⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) = (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
  have hunit : IsUnit (g : Matrix (Fin 2) (Fin 2) ℂ).det := by
    rw [(Matrix.mem_specialUnitaryGroup_iff.mp g.2).2]; exact isUnit_one
  exact (Matrix.inv_eq_right_inv (congrArg Subtype.val (mul_inv_cancel g))).symm

@[simp, grind =] theorem su2Exp_neg (t : ℝ) (z : ℂ) : su2Exp (-t) (-z) = (su2Exp t z)⁻¹ := by
  apply Subtype.ext; rw [coe_su2Exp, su2Bracket_neg, Matrix.exp_neg, ← coe_su2Exp, ← coe_inv_su2]

/-- **Rodrigues formula** for `Dynamics.su2Exp t z` as a `2 × 2` complex matrix. -/
theorem su2Exp_rodrigues (t : ℝ) (z : ℂ) : (su2Exp t z : Matrix (Fin 2) (Fin 2) ℂ) =
    (Real.cos (su2BracketRadius t z) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Real.sinc (su2BracketRadius t z) : ℂ) • su2Bracket t z := by
  rw [coe_su2Exp, exp_su2Bracket_rodrigues]

section L2Smooth
open scoped Matrix.Norms.L2Operator
/-- Smoothness (`C^∞`) of the exponential map `(t, z) ↦ su2Exp t z` into `2 × 2` matrices. -/
theorem contDiff_coe_su2Exp :
    ContDiff ℝ (⊤ : ℕ∞) fun (p : ℝ × ℂ) ↦ (su2Exp p.1 p.2 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hfun : (fun p : ℝ × ℂ ↦ (su2Exp p.1 p.2 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ NormedSpace.exp A) ∘
        (fun p : ℝ × ℂ ↦ su2Bracket p.1 p.2) := by ext p i j; simp [coe_su2Exp]
  have hexp : ContDiff ℂ (⊤ : ℕ∞)
      (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) :=
    AnalyticOnNhd.contDiff fun A _ ↦ NormedSpace.exp_analytic A
  rw [hfun]; exact (hexp.restrict_scalars ℝ).comp contDiff_su2Bracket
end L2Smooth
end Exponential

/-! ### Section 3: Geodesic & Anti-Commuting Model Elements and Conjugation Identities -/
section ModelElements
private theorem su2AntiDiag_mem :
    Matrix.of ![![(0 : ℂ), 1], ![-1, 0]] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]), by simp [Matrix.det_fin_two]⟩

/-- The canonical anti-commuting involution element `[[0, 1], [-1, 0]]` in `TauCeti.SU2`. -/
def su2AntiDiag : TauCeti.SU2 := ⟨Matrix.of ![![(0 : ℂ), 1], ![-1, 0]], su2AntiDiag_mem⟩

/-- Definitional formula for the underlying matrix of `Dynamics.su2AntiDiag`. -/
theorem coe_su2AntiDiag :
    (su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![(0 : ℂ), 1], ![-1, 0]] := (rfl)

@[simp, grind =] theorem su2AntiDiag_apply_zero_zero :
    (su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := (rfl)

@[simp, grind =] theorem su2AntiDiag_apply_zero_one :
    (su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 1 := (rfl)

@[simp, grind =] theorem su2AntiDiag_apply_one_zero :
    (su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -1 := (rfl)

@[simp, grind =] theorem su2AntiDiag_apply_one_one :
    (su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := (rfl)

/-- The square of `su2AntiDiag` in `2 × 2` matrices is `-1`. -/
theorem su2AntiDiag_sq : (su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = -1 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The inverse of `su2AntiDiag` has underlying matrix `-su2AntiDiag`. -/
theorem su2AntiDiag_inv : ((su2AntiDiag⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
    -(su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hmem : -(su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr (by
      rw [star_neg, neg_mul_neg]; exact Matrix.mem_unitaryGroup_iff.mp
        (Matrix.specialUnitaryGroup_le_unitaryGroup su2AntiDiag.2)),
      by simp [Matrix.det_neg, (Matrix.mem_specialUnitaryGroup_iff.mp su2AntiDiag.2).2]⟩
  have hmul : su2AntiDiag * ⟨-(su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ), hmem⟩ = 1 := by
    apply Subtype.ext
    rw [Submonoid.coe_mul, mul_neg, show (su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ) *
      su2AntiDiag = -1 by simpa [sq] using su2AntiDiag_sq, neg_neg, OneMemClass.coe_one]
  exact congrArg Subtype.val (eq_inv_of_mul_eq_one_right hmul).symm

/-- `su2AntiDiag` equals `su2Exp 0 (π / 2)`. -/
theorem su2AntiDiag_eq_su2Exp : su2AntiDiag = su2Exp 0 (Real.pi / 2) := by
  apply Subtype.ext; rw [su2Exp_rodrigues]
  have hr : su2BracketRadius 0 (Real.pi / 2) = Real.pi / 2 := by
    rw [su2BracketRadius_def, zero_pow two_ne_zero, zero_add, Complex.normSq_div,
      Complex.normSq_ofReal, Complex.normSq_ofNat,
      show Real.pi * Real.pi / (2 * 2) = (Real.pi / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hr, Real.cos_pi_div_two, Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [map_ofNat, Complex.conj_ofReal]

/-- The maximal-torus geodesic `E_r(x) = torusExp (2π r x)` in `TauCeti.SU2`. -/
noncomputable def su2Geodesic (r x : ℝ) : TauCeti.SU2 :=
  TauCeti.SU2.torusExp (2 * Real.pi * r * x)

/-- Definitional formula for `Dynamics.su2Geodesic`. -/
theorem su2Geodesic_def (r x : ℝ) :
    su2Geodesic r x = TauCeti.SU2.torusExp (2 * Real.pi * r * x) := (rfl)

@[simp, grind =] theorem coe_su2Geodesic (r x : ℝ) :
    (su2Geodesic r x : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp ((2 * Real.pi * r * x : ℝ) * Complex.I),
        Complex.exp (-((2 * Real.pi * r * x : ℝ) * Complex.I))] := by
  rw [su2Geodesic_def, TauCeti.SU2.coe_torusExp]

@[simp, grind =] theorem su2Geodesic_zero (r : ℝ) : su2Geodesic r 0 = 1 := by
  simp [su2Geodesic_def]

@[simp, grind =] theorem su2Geodesic_zero_left (x : ℝ) : su2Geodesic 0 x = 1 := by
  simp [su2Geodesic_def]

theorem su2Geodesic_add (r x y : ℝ) :
    su2Geodesic r (x + y) = su2Geodesic r x * su2Geodesic r y := by
  rw [su2Geodesic_def, mul_add, TauCeti.SU2.torusExp_add]; rfl

@[simp, grind =] theorem su2Geodesic_neg (r x : ℝ) :
    su2Geodesic r (-x) = (su2Geodesic r x)⁻¹ := by
  rw [su2Geodesic_def, mul_neg, TauCeti.SU2.torusExp_neg]; rfl

/-- Half-integer geodesic `su2Geodesic (1 / 2)` is `1`-antiperiodic. -/
theorem su2Geodesic_add_one_half (x : ℝ) :
    (su2Geodesic (1 / 2) (x + 1) : Matrix (Fin 2) (Fin 2) ℂ) =
      -(su2Geodesic (1 / 2) x : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [su2Geodesic_add, Submonoid.coe_mul, coe_su2Geodesic (1 / 2) 1,
    show ((2 * Real.pi * (1 / 2) * 1 : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by
      push_cast; ring,
    show Matrix.diagonal ![Complex.exp (Real.pi * Complex.I),
      Complex.exp (-(Real.pi * Complex.I))] = -(1 : Matrix (Fin 2) (Fin 2) ℂ) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.exp_neg], mul_neg_one]

section GeodesicSmooth
open scoped Matrix.Norms.L2Operator

/-- Smoothness (`C^∞`) of the torus geodesic `x ↦ (su2Geodesic r x : Matrix (Fin 2) (Fin 2) ℂ)`. -/
theorem contDiff_coe_su2Geodesic (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦ (su2Geodesic r x : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hfun : (fun x : ℝ ↦ (su2Geodesic r x : Matrix (Fin 2) (Fin 2) ℂ)) =
      (fun x : ℝ ↦ (su2Exp (2 * Real.pi * r * x) 0 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext x i j; set θ := 2 * Real.pi * r * x
    have hexp : (su2Exp θ 0 : Matrix (Fin 2) (Fin 2) ℂ) =
        (su2Geodesic r x : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [su2Exp_rodrigues, coe_su2Geodesic, show su2BracketRadius θ 0 = |θ| by
        rw [su2BracketRadius_def]; simp [Real.sqrt_sq_eq_abs]]
      have hsinc_mul : Real.sinc |θ| * θ = Real.sin θ := by
        by_cases h : θ = 0
        · simp [h]
        · rcases lt_or_gt_of_ne h with hlt | hgt
          · rw [abs_of_neg hlt, Real.sinc_neg, Real.sinc_of_ne_zero hlt.ne]; field_simp [hlt.ne]
          · rw [abs_of_pos hgt, Real.sinc_of_ne_zero hgt.ne']; field_simp [hgt.ne']
      have hre := congrArg Complex.ofReal hsinc_mul; push_cast at hre
      ext a b; fin_cases a <;> fin_cases b
      · rw [show ((2 * Real.pi * r * x : ℝ) : ℂ) = (θ : ℂ) from rfl, Complex.exp_mul_I]
        simp [Complex.ofReal_cos]; linear_combination Complex.I * hre
      · simp
      · simp
      · change (Real.cos |θ| : ℂ) * 1 + (Real.sinc |θ| : ℂ) * su2Bracket θ 0 1 1 =
            Complex.exp (-(((2 * Real.pi * r * x : ℝ) : ℂ) * Complex.I))
        have hexp11 : Complex.exp (-(((2 * Real.pi * r * x : ℝ) : ℂ) * Complex.I)) =
            Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I := by
          rw [show -(((2 * Real.pi * r * x : ℝ) : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by
            dsimp only [θ]; push_cast; ring, Complex.exp_mul_I, Complex.ofReal_neg,
            Complex.cos_neg, Complex.sin_neg]; ring
        rw [Real.cos_abs, mul_one, su2Bracket_apply_one_one, hexp11, Complex.ofReal_cos]
        linear_combination -Complex.I * hre
    exact congrFun (congrFun hexp.symm i) j
  rw [hfun]; exact contDiff_coe_su2Exp.comp ((contDiff_const.mul contDiff_id).prodMk contDiff_const)

end GeodesicSmooth

private theorem so3RotZ_mem (x : ℝ) :
    Matrix.of ![![Real.cos (2 * Real.pi * x), -Real.sin (2 * Real.pi * x), 0],
      ![Real.sin (2 * Real.pi * x), Real.cos (2 * Real.pi * x), 0],
      ![(0 : ℝ), 0, 1]] ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mpr ?_,
    by simp [Matrix.det_fin_three]; linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * x)⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    try linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * x)
  all_goals ring

/-- Planar rotation by angle `2π x` around the third coordinate axis in `SO(3)`. -/
noncomputable def so3RotZ (x : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of ![![Real.cos (2 * Real.pi * x), -Real.sin (2 * Real.pi * x), 0],
    ![Real.sin (2 * Real.pi * x), Real.cos (2 * Real.pi * x), 0],
    ![(0 : ℝ), 0, 1]], so3RotZ_mem x⟩

/-- Definitional formula for the underlying `3 × 3` matrix of `Dynamics.so3RotZ`. -/
theorem coe_so3RotZ (x : ℝ) : (so3RotZ x : Matrix (Fin 3) (Fin 3) ℝ) =
    Matrix.of ![![Real.cos (2 * Real.pi * x), -Real.sin (2 * Real.pi * x), 0],
      ![Real.sin (2 * Real.pi * x), Real.cos (2 * Real.pi * x), 0],
      ![(0 : ℝ), 0, 1]] := (rfl)

@[simp, grind =] theorem so3RotZ_zero : so3RotZ 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [coe_so3RotZ]

theorem so3RotZ_add (x y : ℝ) : so3RotZ (x + y) = so3RotZ x * so3RotZ y := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_so3RotZ, Matrix.mul_apply, Fin.sum_univ_three, mul_add,
      Real.cos_add, Real.sin_add] <;> ring

@[simp, grind =] theorem so3RotZ_neg (x : ℝ) : so3RotZ (-x) = (so3RotZ x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← so3RotZ_add, neg_add_cancel, so3RotZ_zero])

/-- `so3RotZ` is `1`-periodic. -/
theorem periodic_so3RotZ : Function.Periodic so3RotZ 1 := by
  intro x; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_so3RotZ, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

section RotZSmooth
open scoped Matrix.Norms.L2Operator

/-- Smoothness (`C^∞`) of the axial rotation family `x ↦ (so3RotZ x : Matrix (Fin 3) (Fin 3) ℝ)`. -/
theorem contDiff_coe_so3RotZ :
    ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦ (so3RotZ x : Matrix (Fin 3) (Fin 3) ℝ) := by
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]
  have hfun : (fun x : ℝ ↦ (so3RotZ x : Matrix (Fin 3) (Fin 3) ℝ)) =
      fun x ↦ Real.cos (2 * Real.pi * x) • C + Real.sin (2 * Real.pi * x) • S + D := by
    ext x i j; fin_cases i <;> fin_cases j <;> simp [coe_so3RotZ, C, S, D]
  have hcos : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦ Real.cos (2 * Real.pi * x) • C :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const
  have hsin : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦ Real.sin (2 * Real.pi * x) • S :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const
  rw [hfun]; exact (hcos.add hsin).add contDiff_const

end RotZSmooth

/-- Under `TauCeti.SU2.toSO3`, the geodesic `su2Geodesic (-1 / 2) x` maps to `so3RotZ x`. -/
theorem toSO3_su2Geodesic_neg_half (x : ℝ) :
    TauCeti.SU2.toSO3 (su2Geodesic (-1 / 2) x) = so3RotZ x := by
  apply Subtype.ext; rw [su2Geodesic_def, TauCeti.SU2.torusExp_def, TauCeti.SU2.coe_toSO3_torusHom]
  have hz : ((Circle.exp (2 * Real.pi * (-1 / 2) * x) : ℂ) ^ 2) =
      (Real.cos (2 * Real.pi * x) : ℂ) + (-Real.sin (2 * Real.pi * x) : ℂ) * Complex.I := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (((2 * Real.pi * (-1 / 2) * x : ℝ) : ℂ) * Complex.I) =
        ((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : ((Circle.exp (2 * Real.pi * (-1 / 2) * x) : ℂ) ^ 2).re =
      Real.cos (2 * Real.pi * x) := by
    rw [hz]; simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have him : ((Circle.exp (2 * Real.pi * (-1 / 2) * x) : ℂ) ^ 2).im =
      -Real.sin (2 * Real.pi * x) := by
    rw [hz]; simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [hre, him, neg_neg, coe_so3RotZ]

private theorem diag_so3_mem (d : Fin 3 → ℝ) (hd : ∀ i, d i = 1 ∨ d i = -1)
    (hdet : ∏ i, d i = 1) : Matrix.diagonal d ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mpr (by
    ext i j; simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.one_apply,
      Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; rcases hd i with hi | hi <;> simp [hi]
    · rfl), by simpa [Matrix.det_diagonal] using hdet⟩

/-- Image of `su2AntiDiag` under `TauCeti.SU2.toSO3`: `diag(-1, 1, -1)`. -/
def so3AntiDiag : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.diagonal ![-1, 1, -1], diag_so3_mem _
    (fun i ↦ by fin_cases i <;> simp) (by simp [Fin.prod_univ_three])⟩

theorem coe_so3AntiDiag :
    (so3AntiDiag : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![-1, 1, -1] := (rfl)

@[simp, grind =] theorem so3AntiDiag_mul_self : so3AntiDiag * so3AntiDiag = 1 := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_so3AntiDiag, Matrix.mul_apply, Fin.sum_univ_three]

@[simp, grind =] theorem so3AntiDiag_inv : so3AntiDiag⁻¹ = so3AntiDiag :=
  inv_eq_of_mul_eq_one_left so3AntiDiag_mul_self

/-- `TauCeti.SU2.toSO3` sends `su2AntiDiag` to `so3AntiDiag = diag(-1, 1, -1)`. -/
theorem toSO3_su2AntiDiag : TauCeti.SU2.toSO3 su2AntiDiag = so3AntiDiag := by
  apply Subtype.ext; rw [TauCeti.SU2.coe_toSO3]
  refine (TauCeti.pauliRotation_eq_iff _).mpr fun x ↦ ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [TauCeti.pauli_apply, coe_so3AntiDiag, coe_su2AntiDiag, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Half-turn rotation `diag(-1, -1, 1)` around the third coordinate axis in `SO(3)`. -/
def so3DiagZ : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.diagonal ![-1, -1, 1], diag_so3_mem _
    (fun i ↦ by fin_cases i <;> simp) (by simp [Fin.prod_univ_three])⟩

theorem coe_so3DiagZ :
    (so3DiagZ : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![-1, -1, 1] := (rfl)

@[simp, grind =] theorem so3DiagZ_mul_self : so3DiagZ * so3DiagZ = 1 := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_so3DiagZ, Matrix.mul_apply, Fin.sum_univ_three]

@[simp, grind =] theorem so3DiagZ_inv : so3DiagZ⁻¹ = so3DiagZ :=
  inv_eq_of_mul_eq_one_left so3DiagZ_mul_self

/-- `TauCeti.SU2.toSO3` sends `su2Geodesic (1 / 2) (1 / 2)` to `so3DiagZ = diag(-1, -1, 1)`. -/
theorem toSO3_su2Geodesic_half_half :
    TauCeti.SU2.toSO3 (su2Geodesic (1 / 2) (1 / 2)) = so3DiagZ := by
  apply Subtype.ext
  rw [su2Geodesic_def, TauCeti.SU2.torusExp_def, TauCeti.SU2.coe_toSO3_torusHom,
    show ((Circle.exp (2 * Real.pi * (1 / 2) * (1 / 2)) : ℂ) ^ 2) = -1 by
      rw [Circle.coe_exp, ← Complex.exp_nat_mul,
        show ((2 : ℕ) : ℂ) * (((2 * Real.pi * (1 / 2) * (1 / 2) : ℝ) : ℂ) * Complex.I) =
          Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]]
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_so3DiagZ]

/-- Conjugating the geodesic `su2Geodesic r x` by `su2AntiDiag` reverses `x`. -/
theorem su2AntiDiag_conj_su2Geodesic (r x : ℝ) :
    su2AntiDiag * su2Geodesic r x * su2AntiDiag⁻¹ = su2Geodesic r (-x) := by
  apply Subtype.ext
  simp only [Submonoid.coe_mul, su2AntiDiag_inv, coe_su2AntiDiag, coe_su2Geodesic]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- Conjugating `su2Bracket t z` by `su2AntiDiag` sends `(t, z)` to `(-t, conj z)`. -/
theorem su2AntiDiag_conj_su2Bracket (t : ℝ) (z : ℂ) :
    (su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ) * su2Bracket t z *
        ((su2AntiDiag⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      su2Bracket (-t) (starRingEnd ℂ z) := by
  rw [su2AntiDiag_inv]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugating `su2Bracket t z` by `su2Geodesic r x` rotates `z` by `exp (4π r x i)`. -/
theorem su2Geodesic_conj_su2Bracket (r x t : ℝ) (z : ℂ) :
    (su2Geodesic r x : Matrix (Fin 2) (Fin 2) ℂ) * su2Bracket t z *
        (((su2Geodesic r x)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      su2Bracket t (Complex.exp (4 * Real.pi * r * x * Complex.I) * z) := by
  have hexp_conj : starRingEnd ℂ (Complex.exp (4 * Real.pi * r * x * Complex.I)) =
      Complex.exp (-(4 * Real.pi * r * x * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, mul_neg]
    congr 2; simp [map_ofNat, Complex.conj_ofReal]
  rw [← su2Geodesic_neg]; simp only [coe_su2Geodesic]
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.cons_val_zero, su2Bracket_apply_zero_zero]
    rw [mul_comm _ (Complex.I * _), mul_assoc, ← Complex.exp_add]; simp
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, su2Bracket_apply_zero_one]
    rw [mul_right_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      su2Bracket_apply_one_zero, map_mul, hexp_conj, mul_neg, neg_mul, neg_inj]
    rw [mul_right_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, su2Bracket_apply_one_one]
    rw [mul_comm _ (-(Complex.I * _)), mul_assoc, ← Complex.exp_add]; simp

private theorem su2_coe_conj_exp (g : TauCeti.SU2) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp A *
        ((g⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((g : Matrix (Fin 2) (Fin 2) ℂ) * A *
        ((g⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [coe_inv_su2, Matrix.exp_conj (g : Matrix (Fin 2) (Fin 2) ℂ) A ⟨⟨g, (g⁻¹ : TauCeti.SU2),
    congrArg Subtype.val (mul_inv_cancel g), congrArg Subtype.val (inv_mul_cancel g)⟩, rfl⟩]

/-- Conjugating `su2Exp t z` by `su2AntiDiag` yields `su2Exp (-t) (conj z)`. -/
theorem su2AntiDiag_conj_su2Exp (t : ℝ) (z : ℂ) :
    su2AntiDiag * su2Exp t z * su2AntiDiag⁻¹ = su2Exp (-t) (starRingEnd ℂ z) := by
  apply Subtype.ext; simp only [Submonoid.coe_mul, coe_su2Exp]
  rw [su2_coe_conj_exp, su2AntiDiag_conj_su2Bracket]

/-- Conjugating `su2Exp t z` by `su2Geodesic r x` rotates `z` by `exp (4π r x i)`. -/
theorem su2Geodesic_conj_su2Exp (r x t : ℝ) (z : ℂ) :
    su2Geodesic r x * su2Exp t z * (su2Geodesic r x)⁻¹ =
      su2Exp t (Complex.exp (4 * Real.pi * r * x * Complex.I) * z) := by
  apply Subtype.ext; simp only [Submonoid.coe_mul, coe_su2Exp]
  rw [su2_coe_conj_exp, su2Geodesic_conj_su2Bracket]

/-- Conjugating `so3RotZ x` by `so3AntiDiag` yields `so3RotZ (-x)`. -/
theorem so3AntiDiag_conj_so3RotZ (x : ℝ) :
    so3AntiDiag * so3RotZ x * so3AntiDiag⁻¹ = so3RotZ (-x) := by
  simpa only [map_mul, map_inv, toSO3_su2AntiDiag, toSO3_su2Geodesic_neg_half] using
    congrArg TauCeti.SU2.toSO3 (su2AntiDiag_conj_su2Geodesic (-1 / 2) x)

end ModelElements
end Dynamics
