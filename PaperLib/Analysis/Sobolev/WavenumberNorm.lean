module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.SobolevGraph
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Wavenumber-Weighted Sobolev Norms and Analyticity Classes

Paper-independent algebraic, combinatorial, and Sobolev-norm infrastructure on $\Omega \subseteq
\mathbb{R}^3$: complex symmetric bilinear pairing `MeasureTheory.complexBilin3`, multi-index
factorials and multinomial coefficients, multinomial-weighted $H^m$ Sobolev seminorms and norms,
wavenumber-weighted volume/dual/operator/boundary norms, complex multi-index derivatives, classical
vector jets, and wavenumber-explicit analyticity classes `MeasureTheory.MemWavenumberAnalyticClass`.

All results are proved under standard Lean axioms.
-/

public section

namespace MeasureTheory

open scoped InnerProductSpace

/-! ### Complex symmetric bilinear form on `Vec3C` -/

section ComplexBilin3

/-- Complex symmetric bilinear pairing $a \cdot b = \sum_{j=0}^{2} a_j b_j$ on $\mathbb{C}^3$. -/
noncomputable def complexBilin3 (a b : Vec3C) : ℂ := ∑ j : Fin 3, a j * b j

/-- Unapplied definitional representation of `complexBilin3`. -/
lemma complexBilin3_def : complexBilin3 = fun a b ↦ ∑ j : Fin 3, a j * b j := by rfl

/-- Evaluation of `complexBilin3` as a coordinate sum. -/
@[simp, grind =] lemma complexBilin3_apply (a b : Vec3C) :
    complexBilin3 a b = ∑ j : Fin 3, a j * b j := by rfl

/-- Symmetry $a \cdot b = b \cdot a$ of `complexBilin3`. -/
theorem complexBilin3_comm (a b : Vec3C) : complexBilin3 a b = complexBilin3 b a :=
  Finset.sum_congr rfl fun j _ ↦ mul_comm (a j) (b j)

/-- Left zero annihilation of `complexBilin3`. -/
theorem complexBilin3_zero_left (b : Vec3C) : complexBilin3 0 b = 0 := by simp

/-- Right zero annihilation of `complexBilin3`. -/
theorem complexBilin3_zero_right (a : Vec3C) : complexBilin3 a 0 = 0 := by simp

/-- Left additivity of `complexBilin3`. -/
theorem complexBilin3_add_left (a₁ a₂ b : Vec3C) :
    complexBilin3 (a₁ + a₂) b = complexBilin3 a₁ b + complexBilin3 a₂ b := by
  simp only [complexBilin3_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `complexBilin3`. -/
theorem complexBilin3_add_right (a b₁ b₂ : Vec3C) :
    complexBilin3 a (b₁ + b₂) = complexBilin3 a b₁ + complexBilin3 a b₂ := by
  simp only [complexBilin3_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left $\mathbb{C}$-homogeneity of `complexBilin3`. -/
theorem complexBilin3_smul_left (c : ℂ) (a b : Vec3C) :
    complexBilin3 (c • a) b = c * complexBilin3 a b := by
  simp only [complexBilin3_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Right $\mathbb{C}$-homogeneity of `complexBilin3`. -/
theorem complexBilin3_smul_right (c : ℂ) (a b : Vec3C) :
    complexBilin3 a (c • b) = c * complexBilin3 a b := by
  rw [complexBilin3_comm, complexBilin3_smul_left, complexBilin3_comm]

/-- Relation between `complexBilin3` with conjugated right slot and the Hermitian inner product. -/
theorem complexBilin3_conj_right (a b : Vec3C) :
    complexBilin3 a (WithLp.toLp 2 fun j ↦ star (b j)) = ⟪b, a⟫_ℂ := by
  rw [complexBilin3_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Relation between `complexBilin3` with conjugated left slot and the Hermitian inner product. -/
theorem complexBilin3_conj_left (a b : Vec3C) :
    complexBilin3 (WithLp.toLp 2 fun j ↦ star (a j)) b = ⟪a, b⟫_ℂ := by
  rw [complexBilin3_comm, complexBilin3_conj_right]

/-- Cauchy–Schwarz inequality $\|a \cdot b\| \le \|a\|\,\|b\|$ for `complexBilin3`. -/
theorem norm_complexBilin3_le (a b : Vec3C) : ‖complexBilin3 a b‖ ≤ ‖a‖ * ‖b‖ := by
  let bConj : Vec3C := WithLp.toLp 2 fun j ↦ star (b j)
  have hconj : (WithLp.toLp 2 fun j ↦ star (bConj j)) = b := by ext j; simp [bConj]
  have hnorm : ‖bConj‖ = ‖b‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [bConj]
  have heq : complexBilin3 a b = ⟪bConj, a⟫_ℂ := by rw [← hconj, complexBilin3_conj_right]
  rw [heq]
  calc ‖⟪bConj, a⟫_ℂ‖ ≤ ‖bConj‖ * ‖a‖ := norm_inner_le_norm bConj a
    _ = ‖a‖ * ‖b‖ := by rw [hnorm, mul_comm]

end ComplexBilin3

/-! ### Multi-index factorials and multinomial coefficients -/

section MultiIndexCombinatorics

/-- Multi-index factorial $\alpha! = \prod_i \alpha_i!$ for $\alpha : \mathrm{Fin}\,n \to
\mathbb{N}$. -/
def multiIndexFactorial {n : ℕ} (α : Fin n → ℕ) : ℕ := ∏ i : Fin n, (α i).factorial

/-- Unapplied definitional representation of `multiIndexFactorial`. -/
lemma multiIndexFactorial_def {n : ℕ} :
    (multiIndexFactorial (n := n)) = fun α ↦ ∏ i : Fin n, (α i).factorial := by rfl

/-- Evaluation of `multiIndexFactorial` as a finite product of factorials. -/
@[simp, grind =] lemma multiIndexFactorial_apply {n : ℕ} (α : Fin n → ℕ) :
    multiIndexFactorial α = ∏ i : Fin n, (α i).factorial := by rfl

/-- Positivity $0 < \alpha!$ of `multiIndexFactorial`. -/
theorem multiIndexFactorial_pos {n : ℕ} (α : Fin n → ℕ) : 0 < multiIndexFactorial α :=
  Finset.prod_pos fun i _ ↦ Nat.factorial_pos (α i)

/-- The zero multi-index has factorial $0! = 1$. -/
theorem multiIndexFactorial_zero {n : ℕ} : multiIndexFactorial (0 : Fin n → ℕ) = 1 := by simp

/-- Every unit multi-index has factorial $1$. -/
theorem multiIndexFactorial_unitMultiIndex {n : ℕ} (i : Fin n) :
    multiIndexFactorial (unitMultiIndex i) = 1 := by
  rw [multiIndexFactorial_apply]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji; simp
  · simp [unitMultiIndex_of_ne hji]

/-- Multinomial divisibility $\alpha! \mid |\alpha|!$ for every multi-index $\alpha$. -/
theorem multiIndexFactorial_dvd_abs_factorial {n : ℕ} (α : Fin n → ℕ) :
    multiIndexFactorial α ∣ (multiIndexAbs α).factorial := by
  refine ⟨Nat.multinomial Finset.univ α, ?_⟩
  rw [multiIndexFactorial_apply, multiIndexAbs_apply]
  exact (Nat.multinomial_spec Finset.univ α).symm

/-- Multinomial weight $\binom{|\alpha|}{\alpha} = |\alpha|! / \alpha!$ on multi-indices. -/
def multinomialCoeff {n : ℕ} (α : Fin n → ℕ) : ℕ :=
  (multiIndexAbs α).factorial / multiIndexFactorial α

/-- Unapplied definitional representation of `multinomialCoeff`. -/
lemma multinomialCoeff_def {n : ℕ} :
    (multinomialCoeff (n := n)) = fun α ↦ (multiIndexAbs α).factorial / multiIndexFactorial α := by
  rfl

/-- Evaluation of `multinomialCoeff`. -/
@[simp, grind =] lemma multinomialCoeff_apply {n : ℕ} (α : Fin n → ℕ) :
    multinomialCoeff α = (multiIndexAbs α).factorial / multiIndexFactorial α := by rfl

/-- Exact product identity $\alpha! \binom{|\alpha|}{\alpha} = |\alpha|!$. -/
theorem multiIndexFactorial_mul_multinomialCoeff {n : ℕ} (α : Fin n → ℕ) :
    multiIndexFactorial α * multinomialCoeff α = (multiIndexAbs α).factorial :=
  Nat.mul_div_cancel' (multiIndexFactorial_dvd_abs_factorial α)

/-- Positivity $0 < \binom{|\alpha|}{\alpha}$ of `multinomialCoeff`. -/
theorem multinomialCoeff_pos {n : ℕ} (α : Fin n → ℕ) : 0 < multinomialCoeff α :=
  Nat.div_pos
    (Nat.le_of_dvd (Nat.factorial_pos _) (multiIndexFactorial_dvd_abs_factorial α))
    (multiIndexFactorial_pos α)

/-- Lower bound $1 \le \binom{|\alpha|}{\alpha}$ of `multinomialCoeff`. -/
theorem one_le_multinomialCoeff {n : ℕ} (α : Fin n → ℕ) : 1 ≤ multinomialCoeff α :=
  multinomialCoeff_pos α

/-- The zero multi-index has multinomial weight $1$. -/
theorem multinomialCoeff_zero {n : ℕ} : multinomialCoeff (0 : Fin n → ℕ) = 1 := by simp

/-- Every unit multi-index has multinomial weight $1$. -/
theorem multinomialCoeff_unitMultiIndex {n : ℕ} (i : Fin n) :
    multinomialCoeff (unitMultiIndex i) = 1 := by
  rw [multinomialCoeff_apply, multiIndexAbs_unitMultiIndex, multiIndexFactorial_unitMultiIndex]
  norm_num

end MultiIndexCombinatorics

/-! ### Multinomial-weighted $H^m$ Sobolev seminorms and norms -/

section MultinomialSobolevNorms

variable {V : Type*} [NormedAddCommGroup V] (Ω : Set Euclid3)

private lemma multiIndicesEq_zero_eq_singleton : multiIndicesEq 3 0 = {(0 : Fin 3 → ℕ)} := by
  ext α
  simp only [mem_multiIndicesEq, Finset.mem_singleton, multiIndexAbs_apply,
    Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
  exact ⟨fun h ↦ funext h, fun h i ↦ by simp [h]⟩

private lemma multiIndicesLe_zero_eq_singleton : multiIndicesLe 3 0 = {(0 : Fin 3 → ℕ)} := by
  ext α
  simp only [mem_multiIndicesLe, Nat.le_zero, Finset.mem_singleton, multiIndexAbs_apply,
    Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
  exact ⟨fun h ↦ funext h, fun h i ↦ by simp [h]⟩

private def multiIndicesLeSigmaEquiv (m : ℕ) :
    ((ℓ : Fin (m + 1)) × {α // α ∈ multiIndicesEq 3 ℓ.1}) ≃ {α // α ∈ multiIndicesLe 3 m} where
  toFun p := ⟨p.2.1, mem_multiIndicesLe.mpr
    ((mem_multiIndicesEq.mp p.2.2).le.trans (Nat.lt_succ_iff.mp p.1.2))⟩
  invFun α :=
    ⟨⟨multiIndexAbs α.1, Nat.lt_succ_of_le (mem_multiIndicesLe.mp α.2)⟩,
      ⟨α.1, mem_multiIndicesEq.mpr rfl⟩⟩
  left_inv p := by
    rcases p with ⟨⟨ℓ, hℓ⟩, ⟨α, hα⟩⟩
    have heq : multiIndexAbs α = ℓ := mem_multiIndicesEq.mp hα
    subst heq; rfl
  right_inv α := by cases α; rfl

private lemma sum_multiIndicesLe_eq_sum_fin (m : ℕ) (f : multiIndicesLe 3 m → ℝ) :
    ∑ α : multiIndicesLe 3 m, f α =
      ∑ ℓ : Fin (m + 1), ∑ α : multiIndicesEq 3 ℓ.1,
        f ⟨α.1, mem_multiIndicesLe.mpr
          ((mem_multiIndicesEq.mp α.2).le.trans (Nat.lt_succ_iff.mp ℓ.2))⟩ := by
  rw [← Fintype.sum_equiv (multiIndicesLeSigmaEquiv m) _ f fun _ ↦ rfl, Fintype.sum_sigma]; rfl

/-- Squared multinomial-weighted homogeneous $H^m(\Omega)$ seminorm. -/
noncomputable def sobolevSeminormSqOn (m : ℕ) (U : multiIndicesEq 3 m → Euclid3 → V) : ℝ :=
  ∑ α : multiIndicesEq 3 m, (multinomialCoeff α.1 : ℝ) * lpNorm (U α) 2 (volume.restrict Ω) ^ 2

/-- Unapplied definitional representation of `sobolevSeminormSqOn`. -/
lemma sobolevSeminormSqOn_def : (sobolevSeminormSqOn (V := V)) = fun Ω m U ↦
    ∑ α : multiIndicesEq 3 m,
      (multinomialCoeff α.1 : ℝ) * lpNorm (U α) 2 (volume.restrict Ω) ^ 2 := by rfl

/-- Evaluation of `sobolevSeminormSqOn`. -/
@[simp, grind =] lemma sobolevSeminormSqOn_apply (m : ℕ) (U : multiIndicesEq 3 m → Euclid3 → V) :
    sobolevSeminormSqOn Ω m U = ∑ α : multiIndicesEq 3 m,
      (multinomialCoeff α.1 : ℝ) * lpNorm (U α) 2 (volume.restrict Ω) ^ 2 := by rfl

/-- Nonnegativity of `sobolevSeminormSqOn`. -/
theorem sobolevSeminormSqOn_nonneg (m : ℕ) (U : multiIndicesEq 3 m → Euclid3 → V) :
    0 ≤ sobolevSeminormSqOn Ω m U :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Vanishing of `sobolevSeminormSqOn` on the zero jet. -/
theorem sobolevSeminormSqOn_zero (m : ℕ) :
    sobolevSeminormSqOn Ω m (0 : multiIndicesEq 3 m → Euclid3 → V) = 0 := by simp [lpNorm_zero]

/-- At order $m = 0$, `sobolevSeminormSqOn` reduces to the squared $L^2(\Omega)$ norm. -/
theorem sobolevSeminormSqOn_zero_order (U : multiIndicesEq 3 0 → Euclid3 → V) :
    sobolevSeminormSqOn Ω 0 U = lpNorm (U ⟨0, by simp⟩) 2 (volume.restrict Ω) ^ 2 := by
  rw [sobolevSeminormSqOn_apply]
  have huniv : (Finset.univ : Finset (multiIndicesEq 3 0)) = {⟨0, by simp⟩} := by
    ext ⟨α, hα⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact Finset.mem_singleton.mp (multiIndicesEq_zero_eq_singleton ▸ hα)
  rw [huniv, Finset.sum_singleton]; simp

/-- Multinomial-weighted homogeneous $H^m(\Omega)$ seminorm $|U|_{H^m(\Omega)}$. -/
noncomputable def sobolevSeminormOn (m : ℕ) (U : multiIndicesEq 3 m → Euclid3 → V) : ℝ :=
  Real.sqrt (sobolevSeminormSqOn Ω m U)

/-- Unapplied definitional representation of `sobolevSeminormOn`. -/
lemma sobolevSeminormOn_def : (sobolevSeminormOn (V := V)) = fun Ω m U ↦
    Real.sqrt (sobolevSeminormSqOn Ω m U) := by rfl

/-- Evaluation of `sobolevSeminormOn`. -/
@[simp, grind =] lemma sobolevSeminormOn_apply (m : ℕ) (U : multiIndicesEq 3 m → Euclid3 → V) :
    sobolevSeminormOn Ω m U = Real.sqrt (sobolevSeminormSqOn Ω m U) := by rfl

/-- Nonnegativity of `sobolevSeminormOn`. -/
theorem sobolevSeminormOn_nonneg (m : ℕ) (U : multiIndicesEq 3 m → Euclid3 → V) :
    0 ≤ sobolevSeminormOn Ω m U := Real.sqrt_nonneg _

/-- Vanishing of `sobolevSeminormOn` on the zero jet. -/
theorem sobolevSeminormOn_zero (m : ℕ) :
    sobolevSeminormOn Ω m (0 : multiIndicesEq 3 m → Euclid3 → V) = 0 := by
  rw [sobolevSeminormOn_apply, sobolevSeminormSqOn_zero, Real.sqrt_zero]

/-- At order $m = 0$, `sobolevSeminormOn` equals the $L^2(\Omega)$ norm. -/
theorem sobolevSeminormOn_zero_order (U : multiIndicesEq 3 0 → Euclid3 → V) :
    sobolevSeminormOn Ω 0 U = lpNorm (U ⟨0, by simp⟩) 2 (volume.restrict Ω) := by
  rw [sobolevSeminormOn_apply, sobolevSeminormSqOn_zero_order, Real.sqrt_sq lpNorm_nonneg]

/-- Squared multinomial-weighted full $H^m(\Omega)$ norm. -/
noncomputable def sobolevMultinomNormSqOn (m : ℕ) (U : multiIndicesLe 3 m → Euclid3 → V) : ℝ :=
  ∑ α : multiIndicesLe 3 m, (multinomialCoeff α.1 : ℝ) * lpNorm (U α) 2 (volume.restrict Ω) ^ 2

/-- Unapplied definitional representation of `sobolevMultinomNormSqOn`. -/
lemma sobolevMultinomNormSqOn_def : (sobolevMultinomNormSqOn (V := V)) = fun Ω m U ↦
    ∑ α : multiIndicesLe 3 m,
      (multinomialCoeff α.1 : ℝ) * lpNorm (U α) 2 (volume.restrict Ω) ^ 2 := by rfl

/-- Evaluation of `sobolevMultinomNormSqOn`. -/
@[simp, grind =] lemma sobolevMultinomNormSqOn_apply (m : ℕ)
    (U : multiIndicesLe 3 m → Euclid3 → V) :
    sobolevMultinomNormSqOn Ω m U = ∑ α : multiIndicesLe 3 m,
      (multinomialCoeff α.1 : ℝ) * lpNorm (U α) 2 (volume.restrict Ω) ^ 2 := by rfl

/-- Order-by-order decomposition of `sobolevMultinomNormSqOn` into homogeneous seminorms. -/
theorem sobolevMultinomNormSqOn_eq_sum_seminormSq (m : ℕ) (U : multiIndicesLe 3 m → Euclid3 → V) :
    sobolevMultinomNormSqOn Ω m U = ∑ ℓ : Fin (m + 1), sobolevSeminormSqOn Ω ℓ.1
      (fun α ↦ U ⟨α.1, mem_multiIndicesLe.mpr
        ((mem_multiIndicesEq.mp α.2).le.trans (Nat.lt_succ_iff.mp ℓ.2))⟩) := by
  rw [sobolevMultinomNormSqOn_apply, sum_multiIndicesLe_eq_sum_fin]; rfl

/-- Nonnegativity of `sobolevMultinomNormSqOn`. -/
theorem sobolevMultinomNormSqOn_nonneg (m : ℕ) (U : multiIndicesLe 3 m → Euclid3 → V) :
    0 ≤ sobolevMultinomNormSqOn Ω m U :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Vanishing of `sobolevMultinomNormSqOn` on the zero jet. -/
theorem sobolevMultinomNormSqOn_zero (m : ℕ) :
    sobolevMultinomNormSqOn Ω m (0 : multiIndicesLe 3 m → Euclid3 → V) = 0 := by simp [lpNorm_zero]

/-- Comparison `sobolevHmNormSqOn ≤ sobolevMultinomNormSqOn`. -/
theorem sobolevHmNormSqOn_le_sobolevMultinomNormSqOn (m : ℕ)
    (U : multiIndicesLe 3 m → Euclid3 → V) :
    sobolevHmNormSqOn Ω m U ≤ sobolevMultinomNormSqOn Ω m U := by
  rw [sobolevHmNormSqOn_apply, sobolevMultinomNormSqOn_apply]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  have h1 : (1 : ℝ) ≤ (multinomialCoeff α.1 : ℝ) := by exact_mod_cast one_le_multinomialCoeff α.1
  simpa using mul_le_mul_of_nonneg_right h1 (sq_nonneg (lpNorm (U α) 2 (volume.restrict Ω)))

/-- Multinomial-weighted full $H^m(\Omega)$ Sobolev norm. -/
noncomputable def sobolevMultinomNormOn (m : ℕ) (U : multiIndicesLe 3 m → Euclid3 → V) : ℝ :=
  Real.sqrt (sobolevMultinomNormSqOn Ω m U)

/-- Unapplied definitional representation of `sobolevMultinomNormOn`. -/
lemma sobolevMultinomNormOn_def : (sobolevMultinomNormOn (V := V)) = fun Ω m U ↦
    Real.sqrt (sobolevMultinomNormSqOn Ω m U) := by rfl

/-- Evaluation of `sobolevMultinomNormOn`. -/
@[simp, grind =] lemma sobolevMultinomNormOn_apply (m : ℕ) (U : multiIndicesLe 3 m → Euclid3 → V) :
    sobolevMultinomNormOn Ω m U = Real.sqrt (sobolevMultinomNormSqOn Ω m U) := by rfl

/-- Nonnegativity of `sobolevMultinomNormOn`. -/
theorem sobolevMultinomNormOn_nonneg (m : ℕ) (U : multiIndicesLe 3 m → Euclid3 → V) :
    0 ≤ sobolevMultinomNormOn Ω m U := Real.sqrt_nonneg _

/-- Vanishing of `sobolevMultinomNormOn` on the zero jet. -/
theorem sobolevMultinomNormOn_zero (m : ℕ) :
    sobolevMultinomNormOn Ω m (0 : multiIndicesLe 3 m → Euclid3 → V) = 0 := by
  rw [sobolevMultinomNormOn_apply, sobolevMultinomNormSqOn_zero, Real.sqrt_zero]

/-- Comparison `sobolevHmNormOn Ω m U ≤ sobolevMultinomNormOn Ω m U`. -/
theorem sobolevHmNormOn_le_sobolevMultinomNormOn (m : ℕ) (U : multiIndicesLe 3 m → Euclid3 → V) :
    sobolevHmNormOn Ω m U ≤ sobolevMultinomNormOn Ω m U :=
  Real.sqrt_le_sqrt (sobolevHmNormSqOn_le_sobolevMultinomNormSqOn Ω m U)

end MultinomialSobolevNorms

/-! ### Wavenumber-weighted Sobolev, dual, operator, and boundary norms -/

section WavenumberVolumeNorms

variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] (Ω : Set Euclid3)

/-- Wavenumber-weighted homogeneous Sobolev seminorm $|\rho|^{-\ell} |U|_{H^\ell(\Omega)}$. -/
noncomputable def wavenumberSobolevSeminormOn (ℓ : ℕ) (ρ : ℝ)
    (U : multiIndicesEq 3 ℓ → Euclid3 → V) : ℝ :=
  |ρ| ^ (-(ℓ : ℤ)) * sobolevSeminormOn Ω ℓ U

/-- Unapplied definitional representation of `wavenumberSobolevSeminormOn`. -/
lemma wavenumberSobolevSeminormOn_def : (wavenumberSobolevSeminormOn (V := V)) =
    fun Ω (ℓ : ℕ) ρ U ↦ |ρ| ^ (-(ℓ : ℤ)) * sobolevSeminormOn Ω ℓ U := by rfl

/-- Evaluation of `wavenumberSobolevSeminormOn`. -/
@[simp, grind =] lemma wavenumberSobolevSeminormOn_apply (ℓ : ℕ) (ρ : ℝ)
    (U : multiIndicesEq 3 ℓ → Euclid3 → V) :
    wavenumberSobolevSeminormOn Ω ℓ ρ U = |ρ| ^ (-(ℓ : ℤ)) * sobolevSeminormOn Ω ℓ U := by rfl

/-- Nonnegativity of `wavenumberSobolevSeminormOn`. -/
theorem wavenumberSobolevSeminormOn_nonneg (ℓ : ℕ) (ρ : ℝ)
    (U : multiIndicesEq 3 ℓ → Euclid3 → V) : 0 ≤ wavenumberSobolevSeminormOn Ω ℓ ρ U :=
  mul_nonneg (zpow_nonneg (abs_nonneg ρ) _) (sobolevSeminormOn_nonneg Ω ℓ U)

/-- Unit-wavenumber specialization of `wavenumberSobolevSeminormOn`. -/
theorem wavenumberSobolevSeminormOn_one (ℓ : ℕ) (U : multiIndicesEq 3 ℓ → Euclid3 → V) :
    wavenumberSobolevSeminormOn Ω ℓ 1 U = sobolevSeminormOn Ω ℓ U := by simp

/-- Squared wavenumber-weighted full Sobolev norm
$\sum_{\ell = 0}^{m} |\rho|^{-2\ell} |U|_{H^\ell(\Omega)}^2$. -/
noncomputable def wavenumberSobolevNormSqOn (m : ℕ) (ρ : ℝ)
    (U : multiIndicesLe 3 m → Euclid3 → V) : ℝ :=
  ∑ α : multiIndicesLe 3 m, |ρ| ^ (-(2 * (multiIndexAbs α.1 : ℤ))) *
    ((multinomialCoeff α.1 : ℝ) * lpNorm (U α) 2 (volume.restrict Ω) ^ 2)

/-- Unapplied definitional representation of `wavenumberSobolevNormSqOn`. -/
lemma wavenumberSobolevNormSqOn_def : (wavenumberSobolevNormSqOn (V := V)) = fun Ω m ρ U ↦
    ∑ α : multiIndicesLe 3 m, |ρ| ^ (-(2 * (multiIndexAbs α.1 : ℤ))) *
      ((multinomialCoeff α.1 : ℝ) * lpNorm (U α) 2 (volume.restrict Ω) ^ 2) := by rfl

/-- Evaluation of `wavenumberSobolevNormSqOn`. -/
@[simp, grind =] lemma wavenumberSobolevNormSqOn_apply (m : ℕ) (ρ : ℝ)
    (U : multiIndicesLe 3 m → Euclid3 → V) :
    wavenumberSobolevNormSqOn Ω m ρ U =
      ∑ α : multiIndicesLe 3 m, |ρ| ^ (-(2 * (multiIndexAbs α.1 : ℤ))) *
        ((multinomialCoeff α.1 : ℝ) * lpNorm (U α) 2 (volume.restrict Ω) ^ 2) := by rfl

/-- Order-by-order decomposition of `wavenumberSobolevNormSqOn` into weighted seminorm squares. -/
theorem wavenumberSobolevNormSqOn_eq_sum_seminormSq (m : ℕ) (ρ : ℝ)
    (U : multiIndicesLe 3 m → Euclid3 → V) :
    wavenumberSobolevNormSqOn Ω m ρ U = ∑ ℓ : Fin (m + 1), |ρ| ^ (-(2 * (ℓ.1 : ℤ))) *
      sobolevSeminormSqOn Ω ℓ.1 (fun α ↦ U ⟨α.1, mem_multiIndicesLe.mpr
        ((mem_multiIndicesEq.mp α.2).le.trans (Nat.lt_succ_iff.mp ℓ.2))⟩) := by
  rw [wavenumberSobolevNormSqOn_apply, sum_multiIndicesLe_eq_sum_fin]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [sobolevSeminormSqOn_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hα : multiIndexAbs α.1 = ℓ.1 := mem_multiIndicesEq.mp α.2
  simp only [hα]

/-- Nonnegativity of `wavenumberSobolevNormSqOn`. -/
theorem wavenumberSobolevNormSqOn_nonneg (m : ℕ) (ρ : ℝ) (U : multiIndicesLe 3 m → Euclid3 → V) :
    0 ≤ wavenumberSobolevNormSqOn Ω m ρ U :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (zpow_nonneg (abs_nonneg ρ) _) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- Unit-wavenumber specialization of `wavenumberSobolevNormSqOn`. -/
theorem wavenumberSobolevNormSqOn_one (m : ℕ) (U : multiIndicesLe 3 m → Euclid3 → V) :
    wavenumberSobolevNormSqOn Ω m 1 U = sobolevMultinomNormSqOn Ω m U := by simp

/-- Zero-order specialization of `wavenumberSobolevNormSqOn`. -/
theorem wavenumberSobolevNormSqOn_zero_order (ρ : ℝ) (U : multiIndicesLe 3 0 → Euclid3 → V) :
    wavenumberSobolevNormSqOn Ω 0 ρ U = lpNorm (U ⟨0, by simp⟩) 2 (volume.restrict Ω) ^ 2 := by
  rw [wavenumberSobolevNormSqOn_apply]
  have huniv : (Finset.univ : Finset (multiIndicesLe 3 0)) = {⟨0, by simp⟩} := by
    ext ⟨α, hα⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact Finset.mem_singleton.mp (multiIndicesLe_zero_eq_singleton ▸ hα)
  rw [huniv, Finset.sum_singleton]; simp

/-- Monotonicity of `wavenumberSobolevNormSqOn` in the Sobolev order $m$. -/
theorem wavenumberSobolevNormSqOn_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (ρ : ℝ)
    (U : multiIndicesLe 3 m₂ → Euclid3 → V) :
    wavenumberSobolevNormSqOn Ω m₁ ρ
        (fun α ↦ U ⟨α.1, mem_multiIndicesLe.mpr ((mem_multiIndicesLe.mp α.2).trans hm)⟩) ≤
      wavenumberSobolevNormSqOn Ω m₂ ρ U := by
  rw [wavenumberSobolevNormSqOn_apply, wavenumberSobolevNormSqOn_apply]
  let emb : multiIndicesLe 3 m₁ ↪ multiIndicesLe 3 m₂ :=
    ⟨fun α ↦ ⟨α.1, mem_multiIndicesLe.mpr ((mem_multiIndicesLe.mp α.2).trans hm)⟩,
     fun α β h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hsum :
      (∑ α : multiIndicesLe 3 m₁, |ρ| ^ (-(2 * (multiIndexAbs α.1 : ℤ))) *
        ((multinomialCoeff α.1 : ℝ) * lpNorm (U (emb α)) 2 (volume.restrict Ω) ^ 2)) =
      ∑ β ∈ Finset.univ.map emb, |ρ| ^ (-(2 * (multiIndexAbs β.1 : ℤ))) *
        ((multinomialCoeff β.1 : ℝ) * lpNorm (U β) 2 (volume.restrict Ω) ^ 2) := by
    rw [Finset.sum_map]; rfl
  refine hsum.le.trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
    mul_nonneg (zpow_nonneg (abs_nonneg ρ) _) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- Wavenumber-weighted full Sobolev norm $\|U\|_{H^m(\Omega), \rho}$. -/
noncomputable def wavenumberSobolevNormOn (m : ℕ) (ρ : ℝ)
    (U : multiIndicesLe 3 m → Euclid3 → V) : ℝ :=
  Real.sqrt (wavenumberSobolevNormSqOn Ω m ρ U)

/-- Unapplied definitional representation of `wavenumberSobolevNormOn`. -/
lemma wavenumberSobolevNormOn_def : (wavenumberSobolevNormOn (V := V)) = fun Ω m ρ U ↦
    Real.sqrt (wavenumberSobolevNormSqOn Ω m ρ U) := by rfl

/-- Evaluation of `wavenumberSobolevNormOn`. -/
@[simp, grind =] lemma wavenumberSobolevNormOn_apply (m : ℕ) (ρ : ℝ)
    (U : multiIndicesLe 3 m → Euclid3 → V) :
    wavenumberSobolevNormOn Ω m ρ U = Real.sqrt (wavenumberSobolevNormSqOn Ω m ρ U) := by rfl

/-- Nonnegativity of `wavenumberSobolevNormOn`. -/
theorem wavenumberSobolevNormOn_nonneg (m : ℕ) (ρ : ℝ) (U : multiIndicesLe 3 m → Euclid3 → V) :
    0 ≤ wavenumberSobolevNormOn Ω m ρ U := Real.sqrt_nonneg _

/-- Unit-wavenumber specialization of `wavenumberSobolevNormOn`. -/
theorem wavenumberSobolevNormOn_one (m : ℕ) (U : multiIndicesLe 3 m → Euclid3 → V) :
    wavenumberSobolevNormOn Ω m 1 U = sobolevMultinomNormOn Ω m U := by
  rw [wavenumberSobolevNormOn_apply, wavenumberSobolevNormSqOn_one, sobolevMultinomNormOn_apply]

/-- Monotonicity of `wavenumberSobolevNormOn` in the Sobolev order $m$. -/
theorem wavenumberSobolevNormOn_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (ρ : ℝ)
    (U : multiIndicesLe 3 m₂ → Euclid3 → V) :
    wavenumberSobolevNormOn Ω m₁ ρ
        (fun α ↦ U ⟨α.1, mem_multiIndicesLe.mpr ((mem_multiIndicesLe.mp α.2).trans hm)⟩) ≤
      wavenumberSobolevNormOn Ω m₂ ρ U :=
  Real.sqrt_le_sqrt (wavenumberSobolevNormSqOn_mono Ω hm ρ U)

/-- Squared wavenumber-weighted differential-operator graph norm. -/
noncomputable def wavenumberDiffOpNormSqOn (m : ℕ) (ρ : ℝ)
    (U : multiIndicesLe 3 m → Euclid3 → V) (DU : multiIndicesEq 3 m → Euclid3 → W) : ℝ :=
  |ρ| ^ (-(2 * (m : ℤ))) * sobolevSeminormSqOn Ω m DU +
    ρ ^ 2 * wavenumberSobolevNormSqOn Ω m ρ U

/-- Unapplied definitional representation of `wavenumberDiffOpNormSqOn`. -/
lemma wavenumberDiffOpNormSqOn_def : (wavenumberDiffOpNormSqOn (V := V) (W := W)) =
    fun Ω (m : ℕ) ρ U DU ↦ |ρ| ^ (-(2 * (m : ℤ))) * sobolevSeminormSqOn Ω m DU +
      ρ ^ 2 * wavenumberSobolevNormSqOn Ω m ρ U := by rfl

/-- Evaluation of `wavenumberDiffOpNormSqOn`. -/
@[simp, grind =] lemma wavenumberDiffOpNormSqOn_apply (m : ℕ) (ρ : ℝ)
    (U : multiIndicesLe 3 m → Euclid3 → V) (DU : multiIndicesEq 3 m → Euclid3 → W) :
    wavenumberDiffOpNormSqOn Ω m ρ U DU =
      |ρ| ^ (-(2 * (m : ℤ))) * sobolevSeminormSqOn Ω m DU +
        ρ ^ 2 * wavenumberSobolevNormSqOn Ω m ρ U := by rfl

/-- Nonnegativity of `wavenumberDiffOpNormSqOn`. -/
theorem wavenumberDiffOpNormSqOn_nonneg (m : ℕ) (ρ : ℝ)
    (U : multiIndicesLe 3 m → Euclid3 → V) (DU : multiIndicesEq 3 m → Euclid3 → W) :
    0 ≤ wavenumberDiffOpNormSqOn Ω m ρ U DU :=
  add_nonneg (mul_nonneg (zpow_nonneg (abs_nonneg ρ) _) (sobolevSeminormSqOn_nonneg Ω m DU))
    (mul_nonneg (sq_nonneg ρ) (wavenumberSobolevNormSqOn_nonneg Ω m ρ U))

/-- Zero-order specialization of `wavenumberDiffOpNormSqOn`. -/
theorem wavenumberDiffOpNormSqOn_zero (ρ : ℝ)
    (U : multiIndicesLe 3 0 → Euclid3 → V) (DU : multiIndicesEq 3 0 → Euclid3 → W) :
    wavenumberDiffOpNormSqOn Ω 0 ρ U DU =
      lpNorm (DU ⟨0, by simp⟩) 2 (volume.restrict Ω) ^ 2 +
        ρ ^ 2 * lpNorm (U ⟨0, by simp⟩) 2 (volume.restrict Ω) ^ 2 := by
  rw [wavenumberDiffOpNormSqOn_apply, sobolevSeminormSqOn_zero_order,
    wavenumberSobolevNormSqOn_zero_order]; simp

/-- Wavenumber-weighted differential-operator graph norm. -/
noncomputable def wavenumberDiffOpNormOn (m : ℕ) (ρ : ℝ)
    (U : multiIndicesLe 3 m → Euclid3 → V) (DU : multiIndicesEq 3 m → Euclid3 → W) : ℝ :=
  Real.sqrt (wavenumberDiffOpNormSqOn Ω m ρ U DU)

/-- Unapplied definitional representation of `wavenumberDiffOpNormOn`. -/
lemma wavenumberDiffOpNormOn_def : (wavenumberDiffOpNormOn (V := V) (W := W)) =
    fun Ω m ρ U DU ↦ Real.sqrt (wavenumberDiffOpNormSqOn Ω m ρ U DU) := by rfl

/-- Evaluation of `wavenumberDiffOpNormOn`. -/
@[simp, grind =] lemma wavenumberDiffOpNormOn_apply (m : ℕ) (ρ : ℝ)
    (U : multiIndicesLe 3 m → Euclid3 → V) (DU : multiIndicesEq 3 m → Euclid3 → W) :
    wavenumberDiffOpNormOn Ω m ρ U DU = Real.sqrt (wavenumberDiffOpNormSqOn Ω m ρ U DU) := by rfl

/-- Nonnegativity of `wavenumberDiffOpNormOn`. -/
theorem wavenumberDiffOpNormOn_nonneg (m : ℕ) (ρ : ℝ)
    (U : multiIndicesLe 3 m → Euclid3 → V) (DU : multiIndicesEq 3 m → Euclid3 → W) :
    0 ≤ wavenumberDiffOpNormOn Ω m ρ U DU := Real.sqrt_nonneg _

end WavenumberVolumeNorms

section WavenumberDualAndBoundaryNorms

/-- Wavenumber-weighted negative-order dual norm $|\rho|^m \cdot \mathrm{dualNorm}$. -/
def wavenumberDualNorm (m : ℕ) (ρ dualNorm : ℝ) : ℝ := |ρ| ^ m * dualNorm

/-- Unapplied definitional representation of `wavenumberDualNorm`. -/
lemma wavenumberDualNorm_def : wavenumberDualNorm = fun m ρ dualNorm ↦ |ρ| ^ m * dualNorm := by rfl

/-- Evaluation of `wavenumberDualNorm`. -/
@[simp, grind =] lemma wavenumberDualNorm_apply (m : ℕ) (ρ dualNorm : ℝ) :
    wavenumberDualNorm m ρ dualNorm = |ρ| ^ m * dualNorm := by rfl

/-- Nonnegativity of `wavenumberDualNorm` when `0 ≤ dualNorm`. -/
theorem wavenumberDualNorm_nonneg (m : ℕ) (ρ : ℝ) {dualNorm : ℝ} (h : 0 ≤ dualNorm) :
    0 ≤ wavenumberDualNorm m ρ dualNorm := mul_nonneg (pow_nonneg (abs_nonneg ρ) m) h

/-- Squared wavenumber-weighted half-integer boundary norm
$\sum_{\ell = 0}^{2\nu} |k|^{1 - \ell} g_\ell^2$. -/
noncomputable def wavenumberBoundaryNormSq (twoNu : ℕ) (k : ℝ) (gNorm : ℕ → ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range (twoNu + 1), |k| ^ (1 - (ℓ : ℤ)) * gNorm ℓ ^ 2

/-- Unapplied definitional representation of `wavenumberBoundaryNormSq`. -/
lemma wavenumberBoundaryNormSq_def : wavenumberBoundaryNormSq = fun twoNu k gNorm ↦
    ∑ ℓ ∈ Finset.range (twoNu + 1), |k| ^ (1 - (ℓ : ℤ)) * gNorm ℓ ^ 2 := by rfl

/-- Evaluation of `wavenumberBoundaryNormSq`. -/
@[simp, grind =] lemma wavenumberBoundaryNormSq_apply (twoNu : ℕ) (k : ℝ) (gNorm : ℕ → ℝ) :
    wavenumberBoundaryNormSq twoNu k gNorm =
      ∑ ℓ ∈ Finset.range (twoNu + 1), |k| ^ (1 - (ℓ : ℤ)) * gNorm ℓ ^ 2 := by rfl

/-- Nonnegativity of `wavenumberBoundaryNormSq`. -/
theorem wavenumberBoundaryNormSq_nonneg (twoNu : ℕ) (k : ℝ) (gNorm : ℕ → ℝ) :
    0 ≤ wavenumberBoundaryNormSq twoNu k gNorm :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (zpow_nonneg (abs_nonneg k) _) (sq_nonneg _)

/-- Zero-order specialization of `wavenumberBoundaryNormSq`. -/
theorem wavenumberBoundaryNormSq_zero (k : ℝ) (gNorm : ℕ → ℝ) :
    wavenumberBoundaryNormSq 0 k gNorm = |k| * gNorm 0 ^ 2 := by simp

/-- Monotonicity of `wavenumberBoundaryNormSq` in the order `twoNu`. -/
theorem wavenumberBoundaryNormSq_mono {twoNu₁ twoNu₂ : ℕ} (h : twoNu₁ ≤ twoNu₂)
    (k : ℝ) (gNorm : ℕ → ℝ) :
    wavenumberBoundaryNormSq twoNu₁ k gNorm ≤ wavenumberBoundaryNormSq twoNu₂ k gNorm := by
  rw [wavenumberBoundaryNormSq_apply, wavenumberBoundaryNormSq_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
    fun _ _ _ ↦ mul_nonneg (zpow_nonneg (abs_nonneg k) _) (sq_nonneg _)

/-- Wavenumber-weighted boundary Sobolev norm. -/
noncomputable def wavenumberBoundaryNorm (twoNu : ℕ) (k : ℝ) (gNorm : ℕ → ℝ) : ℝ :=
  Real.sqrt (wavenumberBoundaryNormSq twoNu k gNorm)

/-- Unapplied definitional representation of `wavenumberBoundaryNorm`. -/
lemma wavenumberBoundaryNorm_def : wavenumberBoundaryNorm = fun twoNu k gNorm ↦
    Real.sqrt (wavenumberBoundaryNormSq twoNu k gNorm) := by rfl

/-- Evaluation of `wavenumberBoundaryNorm`. -/
@[simp, grind =] lemma wavenumberBoundaryNorm_apply (twoNu : ℕ) (k : ℝ) (gNorm : ℕ → ℝ) :
    wavenumberBoundaryNorm twoNu k gNorm = Real.sqrt (wavenumberBoundaryNormSq twoNu k gNorm) := by
  rfl

/-- Nonnegativity of `wavenumberBoundaryNorm`. -/
theorem wavenumberBoundaryNorm_nonneg (twoNu : ℕ) (k : ℝ) (gNorm : ℕ → ℝ) :
    0 ≤ wavenumberBoundaryNorm twoNu k gNorm := Real.sqrt_nonneg _

/-- Zero-order specialization `wavenumberBoundaryNorm 0 k gNorm = |k| ^ (1 / 2) * |gNorm 0|`. -/
theorem wavenumberBoundaryNorm_zero (k : ℝ) (gNorm : ℕ → ℝ) :
    wavenumberBoundaryNorm 0 k gNorm = |k| ^ ((1 : ℝ) / 2) * |gNorm 0| := by
  rw [wavenumberBoundaryNorm_apply, wavenumberBoundaryNormSq_zero,
    Real.sqrt_mul (abs_nonneg k), Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow]

/-- Monotonicity of `wavenumberBoundaryNorm` in the order `twoNu`. -/
theorem wavenumberBoundaryNorm_mono {twoNu₁ twoNu₂ : ℕ} (h : twoNu₁ ≤ twoNu₂)
    (k : ℝ) (gNorm : ℕ → ℝ) :
    wavenumberBoundaryNorm twoNu₁ k gNorm ≤ wavenumberBoundaryNorm twoNu₂ k gNorm :=
  Real.sqrt_le_sqrt (wavenumberBoundaryNormSq_mono h k gNorm)

/-- Wavenumber-weighted negative-order boundary dual norm
$|k|^{\nu + 1/2} \cdot \mathrm{dualNorm}$. -/
noncomputable def wavenumberBoundaryNegNorm (nu k dualNorm : ℝ) : ℝ :=
  |k| ^ (nu + 1 / 2) * dualNorm

/-- Unapplied definitional representation of `wavenumberBoundaryNegNorm`. -/
lemma wavenumberBoundaryNegNorm_def : wavenumberBoundaryNegNorm =
    fun nu k dualNorm ↦ |k| ^ (nu + 1 / 2) * dualNorm := by rfl

/-- Evaluation of `wavenumberBoundaryNegNorm`. -/
@[simp, grind =] lemma wavenumberBoundaryNegNorm_apply (nu k dualNorm : ℝ) :
    wavenumberBoundaryNegNorm nu k dualNorm = |k| ^ (nu + 1 / 2) * dualNorm := by rfl

/-- Nonnegativity of `wavenumberBoundaryNegNorm` when `0 ≤ dualNorm`. -/
theorem wavenumberBoundaryNegNorm_nonneg (nu k : ℝ) {dualNorm : ℝ} (h : 0 ≤ dualNorm) :
    0 ≤ wavenumberBoundaryNegNorm nu k dualNorm :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg k) _) h

/-- Wavenumber-weighted boundary differential-operator norm. -/
noncomputable def wavenumberBoundaryDiffOpNorm (twoNu : ℕ) (k : ℝ) (gNorm dgNorm : ℕ → ℝ) : ℝ :=
  Real.sqrt (wavenumberBoundaryNormSq twoNu k dgNorm +
    k ^ 2 * wavenumberBoundaryNormSq twoNu k gNorm)

/-- Unapplied definitional representation of `wavenumberBoundaryDiffOpNorm`. -/
lemma wavenumberBoundaryDiffOpNorm_def : wavenumberBoundaryDiffOpNorm =
    fun twoNu k gNorm dgNorm ↦ Real.sqrt (wavenumberBoundaryNormSq twoNu k dgNorm +
      k ^ 2 * wavenumberBoundaryNormSq twoNu k gNorm) := by rfl

/-- Evaluation of `wavenumberBoundaryDiffOpNorm`. -/
@[simp, grind =] lemma wavenumberBoundaryDiffOpNorm_apply (twoNu : ℕ) (k : ℝ)
    (gNorm dgNorm : ℕ → ℝ) :
    wavenumberBoundaryDiffOpNorm twoNu k gNorm dgNorm =
      Real.sqrt (wavenumberBoundaryNormSq twoNu k dgNorm +
        k ^ 2 * wavenumberBoundaryNormSq twoNu k gNorm) := by rfl

/-- Nonnegativity of `wavenumberBoundaryDiffOpNorm`. -/
theorem wavenumberBoundaryDiffOpNorm_nonneg (twoNu : ℕ) (k : ℝ) (gNorm dgNorm : ℕ → ℝ) :
    0 ≤ wavenumberBoundaryDiffOpNorm twoNu k gNorm dgNorm := Real.sqrt_nonneg _

/-- Monotonicity of `wavenumberBoundaryDiffOpNorm` in the order `twoNu`. -/
theorem wavenumberBoundaryDiffOpNorm_mono {twoNu₁ twoNu₂ : ℕ} (h : twoNu₁ ≤ twoNu₂)
    (k : ℝ) (gNorm dgNorm : ℕ → ℝ) :
    wavenumberBoundaryDiffOpNorm twoNu₁ k gNorm dgNorm ≤
      wavenumberBoundaryDiffOpNorm twoNu₂ k gNorm dgNorm := by
  rw [wavenumberBoundaryDiffOpNorm_apply, wavenumberBoundaryDiffOpNorm_apply]
  exact Real.sqrt_le_sqrt <| add_le_add (wavenumberBoundaryNormSq_mono h k dgNorm)
    (mul_le_mul_of_nonneg_left (wavenumberBoundaryNormSq_mono h k gNorm) (sq_nonneg k))

end WavenumberDualAndBoundaryNorms

/-! ### Wavenumber-explicit analyticity classes -/

section WavenumberAnalyticClass

private lemma iterate_partialDerivReal_zero (j : Fin 3) (m : ℕ) :
    (partialDerivReal j)^[m] (0 : Euclid3 → ℝ) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; exact partialDerivReal_const j 0

private lemma iterate_partialDerivReal_const_of_pos (j : Fin 3) {m : ℕ} (hm : 0 < m) (c : ℝ) :
    (partialDerivReal j)^[m] (fun _ ↦ c) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [Function.iterate_succ_apply, partialDerivReal_const]
  exact iterate_partialDerivReal_zero j k

private lemma multiIndexPartialDeriv_zero_fun (α : Fin 3 → ℕ) :
    multiIndexPartialDeriv α (0 : Euclid3 → ℝ) = 0 := by
  rw [multiIndexPartialDeriv_def, iterate_partialDerivReal_zero,
    iterate_partialDerivReal_zero, iterate_partialDerivReal_zero]

private lemma multiIndexPartialDeriv_const_of_ne_zero {α : Fin 3 → ℕ} (hα : α ≠ 0) (c : ℝ) :
    multiIndexPartialDeriv α (fun _ ↦ c) = 0 := by
  rw [multiIndexPartialDeriv_def]
  by_cases h2 : α 2 = 0
  · rw [h2, Function.iterate_zero_apply]
    by_cases h1 : α 1 = 0
    · rw [h1, Function.iterate_zero_apply]
      have h0 : 0 < α 0 := by
        by_contra hle
        have h0' : α 0 = 0 := Nat.eq_zero_of_not_pos hle
        exact hα (funext fun j ↦ by fin_cases j <;> assumption)
      exact iterate_partialDerivReal_const_of_pos 0 h0 c
    · rw [iterate_partialDerivReal_const_of_pos 1 (Nat.pos_of_ne_zero h1) c,
        iterate_partialDerivReal_zero]
  · rw [iterate_partialDerivReal_const_of_pos 2 (Nat.pos_of_ne_zero h2) c,
      iterate_partialDerivReal_zero, iterate_partialDerivReal_zero]

/-- Complex-valued iterated classical partial derivative $\partial^\alpha \psi$ defined via real
and imaginary components. -/
noncomputable def multiIndexPartialDerivComplex (α : Fin 3 → ℕ) (ψ : Euclid3 → ℂ) :
    Euclid3 → ℂ :=
  fun x ↦ (multiIndexPartialDeriv α (fun y ↦ (ψ y).re) x : ℂ) +
    Complex.I * (multiIndexPartialDeriv α (fun y ↦ (ψ y).im) x : ℂ)

/-- Unapplied definitional representation of `multiIndexPartialDerivComplex`. -/
lemma multiIndexPartialDerivComplex_def (α : Fin 3 → ℕ) (ψ : Euclid3 → ℂ) :
    multiIndexPartialDerivComplex α ψ = fun x ↦
      (multiIndexPartialDeriv α (fun y ↦ (ψ y).re) x : ℂ) +
        Complex.I * (multiIndexPartialDeriv α (fun y ↦ (ψ y).im) x : ℂ) := by rfl

/-- Pointwise evaluation of `multiIndexPartialDerivComplex`. -/
@[simp, grind =] lemma multiIndexPartialDerivComplex_apply (α : Fin 3 → ℕ) (ψ : Euclid3 → ℂ)
    (x : Euclid3) : multiIndexPartialDerivComplex α ψ x =
      (multiIndexPartialDeriv α (fun y ↦ (ψ y).re) x : ℂ) +
        Complex.I * (multiIndexPartialDeriv α (fun y ↦ (ψ y).im) x : ℂ) := by rfl

/-- Order-zero evaluation $\partial^0 \psi = \psi$ of `multiIndexPartialDerivComplex`. -/
@[simp] theorem multiIndexPartialDerivComplex_zero (ψ : Euclid3 → ℂ) :
    multiIndexPartialDerivComplex 0 ψ = ψ := by
  ext x; simp only [multiIndexPartialDerivComplex_apply, multiIndexPartialDeriv_zero]
  rw [mul_comm Complex.I _, Complex.re_add_im]

/-- Every multi-index derivative of the zero function vanishes. -/
@[simp] theorem multiIndexPartialDerivComplex_zero_fun (α : Fin 3 → ℕ) :
    multiIndexPartialDerivComplex α 0 = 0 := by
  ext x
  change (multiIndexPartialDeriv α (0 : Euclid3 → ℝ) x : ℂ) +
      Complex.I * (multiIndexPartialDeriv α (0 : Euclid3 → ℝ) x : ℂ) = 0
  simp [multiIndexPartialDeriv_zero_fun]

/-- Every nonzero multi-index derivative of a constant complex function vanishes. -/
theorem multiIndexPartialDerivComplex_const {α : Fin 3 → ℕ} (hα : α ≠ 0) (c : ℂ) :
    multiIndexPartialDerivComplex α (fun _ ↦ c) = 0 := by
  ext x; simp [multiIndexPartialDeriv_const_of_ne_zero hα]

/-- Exact-order-$n$ classical partial-derivative jet for a $\mathbb{C}^3$-valued field $u$. -/
noncomputable def classicalVec3CJetEq (n : ℕ) (u : Euclid3 → Vec3C)
    (α : multiIndicesEq 3 n) (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j ↦ multiIndexPartialDerivComplex α.1 (fun y ↦ u y j) x

/-- Definitional `WithLp.toLp 2` representation of `classicalVec3CJetEq`. -/
lemma classicalVec3CJetEq_def (n : ℕ) (u : Euclid3 → Vec3C)
    (α : multiIndicesEq 3 n) (x : Euclid3) : classicalVec3CJetEq n u α x =
      WithLp.toLp 2 fun j ↦ multiIndexPartialDerivComplex α.1 (fun y ↦ u y j) x := by rfl

/-- Coordinate evaluation of `classicalVec3CJetEq`. -/
@[simp, grind =] lemma classicalVec3CJetEq_apply (n : ℕ) (u : Euclid3 → Vec3C)
    (α : multiIndicesEq 3 n) (x : Euclid3) (j : Fin 3) :
    classicalVec3CJetEq n u α x j = multiIndexPartialDerivComplex α.1 (fun y ↦ u y j) x := by rfl

/-- The classical jet of the zero field vanishes identically. -/
theorem classicalVec3CJetEq_zero_fun (n : ℕ) :
    classicalVec3CJetEq n (0 : Euclid3 → Vec3C) = 0 := by
  ext α x j; change multiIndexPartialDerivComplex α.1 0 x = 0
  rw [multiIndexPartialDerivComplex_zero_fun]; rfl

/-- Positive-order classical jets of any constant vector field vanish identically. -/
theorem classicalVec3CJetEq_const_of_pos {n : ℕ} (hn : 0 < n) (v : Vec3C) :
    classicalVec3CJetEq n (fun _ ↦ v) = 0 := by
  ext α x j
  have hα : α.1 ≠ 0 := by
    intro hzero
    have habs : multiIndexAbs α.1 = n := mem_multiIndicesEq.mp α.2
    rw [hzero, multiIndexAbs_zero] at habs; omega
  change multiIndexPartialDerivComplex α.1 (fun _ ↦ v j) x = 0
  rw [multiIndexPartialDerivComplex_const hα]; rfl

/-- The order-zero classical jet of $u$ recovers $u$. -/
theorem classicalVec3CJetEq_zero_order (u : Euclid3 → Vec3C) (α : multiIndicesEq 3 0) :
    classicalVec3CJetEq 0 u α = u := by
  have hα : α.1 = 0 := Finset.mem_singleton.mp (multiIndicesEq_zero_eq_singleton ▸ α.2)
  ext x j; rw [classicalVec3CJetEq_apply, hα, multiIndexPartialDerivComplex_zero]

/-- Wavenumber-explicit analyticity class $\mathcal{A}(C_1, \gamma_1, k, \omega)$ of smooth
$\mathbb{C}^3$-valued fields with square-integrable partial derivatives $\partial^\alpha u \in
L^2(\omega)$ satisfying $|u|_{H^n(\omega)} \le C_1 \gamma_1^n (\max(n + 1, |k|))^n$ for all
$n \in \mathbb{N}$. -/
def MemWavenumberAnalyticClass (C₁ γ₁ k : ℝ) (ω : Set Euclid3) (u : Euclid3 → Vec3C) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) u ω ∧
    (∀ (n : ℕ) (α : multiIndicesEq 3 n),
      MemLp (classicalVec3CJetEq n u α) 2 (volume.restrict ω)) ∧
    ∀ n : ℕ, sobolevSeminormOn ω n (classicalVec3CJetEq n u) ≤
      C₁ * γ₁ ^ n * (max ((n : ℝ) + 1) |k|) ^ n

/-- Unapplied definitional representation of `MemWavenumberAnalyticClass`. -/
lemma memWavenumberAnalyticClass_def : MemWavenumberAnalyticClass = fun C₁ γ₁ k ω u ↦
    ContDiffOn ℝ (⊤ : ℕ∞) u ω ∧
      (∀ (n : ℕ) (α : multiIndicesEq 3 n),
        MemLp (classicalVec3CJetEq n u α) 2 (volume.restrict ω)) ∧
      ∀ n : ℕ, sobolevSeminormOn ω n (classicalVec3CJetEq n u) ≤
        C₁ * γ₁ ^ n * (max ((n : ℝ) + 1) |k|) ^ n := by rfl

/-- Characterization of `MemWavenumberAnalyticClass`. -/
@[simp, grind =] lemma memWavenumberAnalyticClass_iff (C₁ γ₁ k : ℝ) (ω : Set Euclid3)
    (u : Euclid3 → Vec3C) : MemWavenumberAnalyticClass C₁ γ₁ k ω u ↔
      ContDiffOn ℝ (⊤ : ℕ∞) u ω ∧
        (∀ (n : ℕ) (α : multiIndicesEq 3 n),
          MemLp (classicalVec3CJetEq n u α) 2 (volume.restrict ω)) ∧
        ∀ n : ℕ, sobolevSeminormOn ω n (classicalVec3CJetEq n u) ≤
          C₁ * γ₁ ^ n * (max ((n : ℝ) + 1) |k|) ^ n := by exact Iff.rfl

private lemma max_nat_add_one_abs_nonneg (n : ℕ) (k : ℝ) : 0 ≤ max ((n : ℝ) + 1) |k| :=
  le_trans (by positivity) (le_max_left _ _)

/-- Monotonicity of `MemWavenumberAnalyticClass` in the amplitude constant $C_1$. -/
theorem MemWavenumberAnalyticClass.mono_const {C₁ C₂ γ₁ k : ℝ} {ω : Set Euclid3}
    {u : Euclid3 → Vec3C} (hu : MemWavenumberAnalyticClass C₁ γ₁ k ω u)
    (hC : C₁ ≤ C₂) (hγ : 0 ≤ γ₁) : MemWavenumberAnalyticClass C₂ γ₁ k ω u := by
  rw [memWavenumberAnalyticClass_iff] at hu ⊢
  refine ⟨hu.1, hu.2.1, fun n ↦ (hu.2.2 n).trans ?_⟩
  have hfac : 0 ≤ γ₁ ^ n * (max ((n : ℝ) + 1) |k|) ^ n :=
    mul_nonneg (pow_nonneg hγ n) (pow_nonneg (max_nat_add_one_abs_nonneg n k) n)
  calc C₁ * γ₁ ^ n * (max ((n : ℝ) + 1) |k|) ^ n
      = C₁ * (γ₁ ^ n * (max ((n : ℝ) + 1) |k|) ^ n) := mul_assoc _ _ _
    _ ≤ C₂ * (γ₁ ^ n * (max ((n : ℝ) + 1) |k|) ^ n) := mul_le_mul_of_nonneg_right hC hfac
    _ = C₂ * γ₁ ^ n * (max ((n : ℝ) + 1) |k|) ^ n := (mul_assoc _ _ _).symm

/-- Monotonicity of `MemWavenumberAnalyticClass` in the geometric growth rate $\gamma_1$. -/
theorem MemWavenumberAnalyticClass.mono_rate {C₁ γ₁ γ₂ k : ℝ} {ω : Set Euclid3}
    {u : Euclid3 → Vec3C} (hu : MemWavenumberAnalyticClass C₁ γ₁ k ω u)
    (hC : 0 ≤ C₁) (hγ₀ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) : MemWavenumberAnalyticClass C₁ γ₂ k ω u := by
  rw [memWavenumberAnalyticClass_iff] at hu ⊢
  refine ⟨hu.1, hu.2.1, fun n ↦ (hu.2.2 n).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ₀ hγ n) hC)
    (pow_nonneg (max_nat_add_one_abs_nonneg n k) n)

/-- Positive witness: the zero field belongs to `MemWavenumberAnalyticClass` whenever
$C_1 \ge 0$ and $\gamma_1 \ge 0$. -/
theorem memWavenumberAnalyticClass_zero {C₁ γ₁ k : ℝ} (hC : 0 ≤ C₁) (hγ : 0 ≤ γ₁)
    (ω : Set Euclid3) : MemWavenumberAnalyticClass C₁ γ₁ k ω 0 := by
  rw [memWavenumberAnalyticClass_iff]
  refine ⟨contDiffOn_const, fun n _ ↦ ?_, fun n ↦ ?_⟩
  · rw [classicalVec3CJetEq_zero_fun]; exact MemLp.zero
  · rw [classicalVec3CJetEq_zero_fun, sobolevSeminormOn_zero]
    exact mul_nonneg (mul_nonneg hC (pow_nonneg hγ n))
      (pow_nonneg (max_nat_add_one_abs_nonneg n k) n)

/-- Every constant vector field $x \mapsto v$ on a finite-measure set $\omega$ lies in
`MemWavenumberAnalyticClass` whenever $\|v\| \sqrt{\mathrm{vol}(\omega)} \le C_1$ and
$\gamma_1 \ge 0$. -/
theorem memWavenumberAnalyticClass_const {C₁ γ₁ k : ℝ} {ω : Set Euclid3} (hω : volume ω ≠ ⊤)
    (v : Vec3C) (hC : ‖v‖ * Real.sqrt (volume.real ω) ≤ C₁) (hγ : 0 ≤ γ₁) :
    MemWavenumberAnalyticClass C₁ γ₁ k ω (fun _ ↦ v) := by
  rw [memWavenumberAnalyticClass_iff]
  have : IsFiniteMeasure (volume.restrict ω) :=
    ⟨by simp [hω.lt_top]⟩
  refine ⟨contDiffOn_const, fun n α ↦ ?_, fun n ↦ ?_⟩
  · cases n with
    | zero =>
      rw [classicalVec3CJetEq_zero_order]
      exact memLp_const v
    | succ n =>
      rw [classicalVec3CJetEq_const_of_pos (Nat.succ_pos n)]
      exact MemLp.zero
  · cases n with
    | zero =>
      rw [sobolevSeminormOn_zero_order, classicalVec3CJetEq_zero_order,
        lpNorm_const' (by norm_num) (by norm_num)]
      have hvol : (volume.restrict ω).real Set.univ = volume.real ω := by simp [Measure.real_def]
      have hexp : (2 : ENNReal).toReal⁻¹ = (1 : ℝ) / 2 := by norm_num
      rw [hvol, hexp, ← Real.sqrt_eq_rpow]; simpa using hC
    | succ n =>
      rw [classicalVec3CJetEq_const_of_pos (Nat.succ_pos n), sobolevSeminormOn_zero]
      have hC0 : 0 ≤ C₁ := le_trans (mul_nonneg (norm_nonneg v) (Real.sqrt_nonneg _)) hC
      exact mul_nonneg (mul_nonneg hC0 (pow_nonneg hγ (n + 1)))
        (pow_nonneg (max_nat_add_one_abs_nonneg (n + 1) k) (n + 1))

/-- Nontrivial positive witness: the nonzero constant unit vector field $x \mapsto e_0$ lies in
`MemWavenumberAnalyticClass` on the unit ball $B(0, 1) \subset \mathbb{R}^3$ whenever
$\sqrt{\mathrm{vol}(B(0, 1))} \le C_1$ and $\gamma_1 \ge 0$. -/
theorem memWavenumberAnalyticClass_const_single_zero_ball {C₁ γ₁ k : ℝ}
    (hC : Real.sqrt (volume.real (Metric.ball (0 : Euclid3) 1)) ≤ C₁) (hγ : 0 ≤ γ₁) :
    MemWavenumberAnalyticClass C₁ γ₁ k (Metric.ball (0 : Euclid3) 1)
      (fun _ ↦ EuclideanSpace.single 0 1) := by
  refine memWavenumberAnalyticClass_const
    (Metric.isBounded_ball.measure_lt_top.ne) (EuclideanSpace.single 0 1) ?_ hγ
  have hnorm : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℂ) : Vec3C)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  simpa [hnorm] using hC

/-- Negative witness: `MemWavenumberAnalyticClass` is uninhabited whenever $C_1 < 0$. -/
theorem not_memWavenumberAnalyticClass_of_neg_const {C₁ γ₁ k : ℝ} (hC : C₁ < 0)
    (ω : Set Euclid3) (u : Euclid3 → Vec3C) : ¬ MemWavenumberAnalyticClass C₁ γ₁ k ω u := by
  intro hu
  have h0 := (memWavenumberAnalyticClass_iff C₁ γ₁ k ω u).mp hu |>.2.2 0
  have hnonneg : 0 ≤ sobolevSeminormOn ω 0 (classicalVec3CJetEq 0 u) :=
    sobolevSeminormOn_nonneg ω 0 _
  simp only [pow_zero, mul_one] at h0
  linarith

private lemma volume_univ_euclid3_eq_top : (volume : Measure Euclid3) Set.univ = ⊤ := by
  by_contra hne
  have hlt : (volume : Measure Euclid3) Set.univ < ⊤ := lt_top_iff_ne_top.mpr hne
  have hb1_pos : 0 < (volume : Measure Euclid3) (Metric.ball 0 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hb1_lt : (volume : Measure Euclid3) (Metric.ball 0 1) < ⊤ :=
    (measure_mono (Set.subset_univ _)).trans_lt hlt
  set c : ℝ := ((volume : Measure Euclid3) (Metric.ball 0 1)).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hb1_pos.ne' hb1_lt.ne
  set r : ℝ := ((volume : Measure Euclid3) Set.univ).toReal / c + 1
  have hr_pos : 0 < r := by positivity
  have hle : (volume : Measure Euclid3) (Metric.ball 0 r) ≤
      (volume : Measure Euclid3) Set.univ :=
    measure_mono (Set.subset_univ _)
  have hball : (volume : Measure Euclid3) (Metric.ball (0 : Euclid3) r) =
      ENNReal.ofReal (r ^ 3) * (volume : Measure Euclid3) (Metric.ball 0 1) := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.addHaar_ball (volume : Measure Euclid3) (0 : Euclid3) hr_pos.le
  have hreal : r ^ 3 * c ≤ ((volume : Measure Euclid3) Set.univ).toReal := by
    have := ENNReal.toReal_mono hlt.ne hle
    rw [hball, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
    exact this
  have hr1 : 1 ≤ r := by
    have hnonneg : 0 ≤ ((volume : Measure Euclid3) Set.univ).toReal / c := by positivity
    linarith
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hr3 : r ≤ r ^ 3 := by
    rw [show r ^ 3 = r * r ^ 2 by ring]
    exact le_mul_of_one_le_right hr_pos.le hr2
  have hrc : ((volume : Measure Euclid3) Set.univ).toReal < r * c := by
    rw [show r * c = ((volume : Measure Euclid3) Set.univ).toReal + c by dsimp [r]; field_simp]
    linarith
  nlinarith

/-- Negative witness: a nonzero constant unit vector field $x \mapsto e_0$ does not belong to
`MemWavenumberAnalyticClass` on the whole space $\mathbb{R}^3$, because it fails to be
square-integrable in $L^2(\mathbb{R}^3)$. -/
theorem not_memWavenumberAnalyticClass_const_single_zero_univ (C₁ γ₁ k : ℝ) :
    ¬ MemWavenumberAnalyticClass C₁ γ₁ k Set.univ
      (fun _ : Euclid3 ↦ (EuclideanSpace.single 0 (1 : ℂ) : Vec3C)) := by
  intro hu
  have hmem := (memWavenumberAnalyticClass_iff C₁ γ₁ k Set.univ _).mp hu |>.2.1 0 ⟨0, by simp⟩
  rw [classicalVec3CJetEq_zero_order, Measure.restrict_univ] at hmem
  have hel := hmem.eLpNorm_lt_top
  rw [eLpNorm_const' (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))
    (by norm_num) (by norm_num)] at hel
  have hnorm1 : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℂ) : Vec3C)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  have hnorm : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℂ) : Vec3C)‖ₑ = 1 := by
    rw [← ofReal_norm, hnorm1, ENNReal.ofReal_one]
  rw [volume_univ_euclid3_eq_top, ENNReal.top_rpow_of_pos (by norm_num), hnorm, one_mul] at hel
  exact lt_irrefl ⊤ hel

end WavenumberAnalyticClass

end MeasureTheory
