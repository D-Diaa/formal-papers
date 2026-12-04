module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Parabolic Modular Characters, Bruhat–Iwasawa Heights, and Arthur Truncation

This module formalizes block parabolic modular characters and unipotent orbital descent on
$U \trianglelefteq P$, Bruhat–Iwasawa local and global height geometry on `Matrix (Fin 2) (Fin 2) F`
with Artin's product-formula inversion bound, unipotent constant-term unfolding over Bruhat
fundamental domains, and Arthur's cusp height truncation operator $\Lambda^T$ with tail $L^2$
bounds on $(T, \infty)$ and $[T, \infty)$.

## Main declarations

- **Parabolic descent**: `AutomorphicForm.parabolicUpperPairs`, `AutomorphicForm.parabolicModChar`,
  `AutomorphicForm.parabolicModCharTwoBlock`, `AutomorphicForm.parabolicConj`,
  `AutomorphicForm.iwasawa_integral_change_of_order`, `AutomorphicForm.parabolicDescent`,
  `AutomorphicForm.parabolicDescent_conj_invariant`.
- **Bruhat–Iwasawa heights**: `AutomorphicForm.bottomRowNormSqArch`,
  `AutomorphicForm.bottomRowNormNonarch`, `AutomorphicForm.upperTriGL2`,
  `AutomorphicForm.unipotentGL2`, `AutomorphicForm.iwasawaMatrix`,
  `AutomorphicForm.symplecticWeylGL2`, `AutomorphicForm.bruhatFactorization`,
  `AutomorphicForm.localHeightArch`, `AutomorphicForm.localHeightNonarch`,
  `AutomorphicForm.localHeight`, `AutomorphicForm.globalHeight`,
  `AutomorphicForm.IsArchCompactPreserve`, `AutomorphicForm.IsNonarchCompactPreserve`,
  `AutomorphicForm.globalHeight_mul_nonBorel_le_inv`.
- **Constant term & Arthur truncation**: `AutomorphicForm.constantTerm`,
  `AutomorphicForm.intertwiningOperator`, `AutomorphicForm.eisensteinSeriesBruhat`,
  `AutomorphicForm.eisensteinConstantTerm_eq_add_intertwining_of_ae_univ`,
  `AutomorphicForm.arthurTruncatedEisenstein`,
  `AutomorphicForm.integrableOn_sq_arthurTruncatedEisenstein_Ioi`,
  `AutomorphicForm.setIntegral_sq_arthurTruncatedEisenstein_Ioi_le`.
-/

@[expose] public section

namespace AutomorphicForm

section ParabolicDescent

open Finset MeasureTheory

/-- Strict upper-triangular block index pairs $\{(i, j) \in (\mathrm{Fin}\, r)^2 \mid i < j\}$. -/
def parabolicUpperPairs (r : ℕ) : Finset (Fin r × Fin r) :=
  univ.filter fun p : Fin r × Fin r ↦ p.1 < p.2

/-- Definitional equation for `AutomorphicForm.parabolicUpperPairs`. -/
lemma parabolicUpperPairs_def (r : ℕ) :
    parabolicUpperPairs r = univ.filter fun p : Fin r × Fin r ↦ p.1 < p.2 := rfl
/-- Membership criterion for `AutomorphicForm.parabolicUpperPairs`. -/
@[simp, grind =]
lemma mem_parabolicUpperPairs {r : ℕ} {p : Fin r × Fin r} :
    p ∈ parabolicUpperPairs r ↔ p.1 < p.2 := by simp [parabolicUpperPairs]

/-- Block parabolic modular character $\delta_P(n, a) = \prod_{i < j} |a_i|^{n_j} |a_j|^{-n_i}$ for
$n : \mathrm{Fin}\, r \to \mathbb{Z}$ and $a : \mathrm{Fin}\, r \to \mathbb{R}^\times$. -/
noncomputable def parabolicModChar {r : ℕ} (n : Fin r → ℤ) (a : Fin r → ℝˣ) : ℝ :=
  ∏ p ∈ parabolicUpperPairs r, |(a p.1 : ℝ)| ^ (n p.2) * |(a p.2 : ℝ)| ^ (-n p.1)

/-- Definitional equation for `AutomorphicForm.parabolicModChar`. -/
lemma parabolicModChar_def {r : ℕ} (n : Fin r → ℤ) (a : Fin r → ℝˣ) :
    parabolicModChar n a =
      ∏ p ∈ parabolicUpperPairs r, |(a p.1 : ℝ)| ^ (n p.2) * |(a p.2 : ℝ)| ^ (-n p.1) := rfl

/-- At the identity unit tuple $1$, the block parabolic modular character evaluates to $1$. -/
@[simp, grind =]
theorem parabolicModChar_one {r : ℕ} (n : Fin r → ℤ) :
    parabolicModChar n 1 = 1 := by simp [parabolicModChar]

/-- Multiplicativity $\delta_P(n, a b) = \delta_P(n, a)\,\delta_P(n, b)$ of
`AutomorphicForm.parabolicModChar`. -/
theorem parabolicModChar_mul {r : ℕ} (n : Fin r → ℤ) (a b : Fin r → ℝˣ) :
    parabolicModChar n (a * b) = parabolicModChar n a * parabolicModChar n b := by
  simp only [parabolicModChar, Pi.mul_apply, Units.val_mul, abs_mul, mul_zpow, ← prod_mul_distrib]
  exact prod_congr rfl fun _ _ ↦ by ring

/-- Two-block parabolic modular character $|a_1|^{n_2} |a_2|^{-n_1}$ for $n_1, n_2 \in \mathbb{Z}$
and $a_1, a_2 \in \mathbb{R}^\times$. -/
noncomputable def parabolicModCharTwoBlock (n₁ n₂ : ℤ) (a₁ a₂ : ℝˣ) : ℝ :=
  |(a₁ : ℝ)| ^ n₂ * |(a₂ : ℝ)| ^ (-n₁)

/-- Definitional equation for `AutomorphicForm.parabolicModCharTwoBlock`. -/
lemma parabolicModCharTwoBlock_def (n₁ n₂ : ℤ) (a₁ a₂ : ℝˣ) :
    parabolicModCharTwoBlock n₁ n₂ a₁ a₂ = |(a₁ : ℝ)| ^ n₂ * |(a₂ : ℝ)| ^ (-n₁) := rfl
/-- At $(1, 1)$, `AutomorphicForm.parabolicModCharTwoBlock` evaluates to $1$. -/
@[simp, grind =]
lemma parabolicModCharTwoBlock_one (n₁ n₂ : ℤ) :
    parabolicModCharTwoBlock n₁ n₂ 1 1 = 1 := by simp [parabolicModCharTwoBlock]

/-- Multiplicativity of `AutomorphicForm.parabolicModCharTwoBlock` in both unit arguments. -/
theorem parabolicModCharTwoBlock_mul (n₁ n₂ : ℤ) (a₁ a₂ b₁ b₂ : ℝˣ) :
    parabolicModCharTwoBlock n₁ n₂ (a₁ * b₁) (a₂ * b₂) =
      parabolicModCharTwoBlock n₁ n₂ a₁ a₂ * parabolicModCharTwoBlock n₁ n₂ b₁ b₂ := by
  simp only [parabolicModCharTwoBlock, Units.val_mul, abs_mul, mul_zpow]; ring

/-- For $r = 2$, `AutomorphicForm.parabolicModChar` coincides with
`AutomorphicForm.parabolicModCharTwoBlock`. -/
theorem parabolicModChar_fin_two (n : Fin 2 → ℤ) (a : Fin 2 → ℝˣ) :
    parabolicModChar n a = parabolicModCharTwoBlock (n 0) (n 1) (a 0) (a 1) := by
  have h2 : parabolicUpperPairs 2 = {(0, 1)} := by decide
  rw [parabolicModChar, h2, Finset.prod_singleton, parabolicModCharTwoBlock]

/-- Conjugate element $\mathrm{conj}_P(m)(u) = m u m^{-1} \in U$ for $m \in M \le P$ and
$u \in U \trianglelefteq P$. -/
def parabolicConj {P : Type*} [Group P] {M U : Subgroup P} [U.Normal] (m : M) (u : U) : U :=
  ⟨↑m * ↑u * (↑m)⁻¹, ‹U.Normal›.conj_mem u.1 u.2 ↑m⟩

/-- Definitional equation for `AutomorphicForm.parabolicConj`. -/
lemma parabolicConj_def {P : Type*} [Group P] {M U : Subgroup P} [U.Normal] (m : M) (u : U) :
    parabolicConj m u = ⟨↑m * ↑u * (↑m)⁻¹, ‹U.Normal›.conj_mem u.1 u.2 ↑m⟩ := rfl
/-- Underlying ambient group element of `AutomorphicForm.parabolicConj m u`. -/
@[simp, grind =]
lemma coe_parabolicConj {P : Type*} [Group P] {M U : Subgroup P} [U.Normal] (m : M) (u : U) :
    ↑(parabolicConj m u) = (↑m * ↑u * (↑m)⁻¹ : P) := rfl
/-- Conjugation by $m$ fixes the identity element $1 \in U$. -/
@[simp, grind =]
lemma parabolicConj_one {P : Type*} [Group P] {M U : Subgroup P} [U.Normal] (m : M) :
    parabolicConj m (1 : U) = 1 := by ext; simp
/-- Conjugation by $m$ is multiplicative on $U$. -/
@[simp, grind =]
lemma parabolicConj_mul {P : Type*} [Group P] {M U : Subgroup P} [U.Normal] (m : M) (u v : U) :
    parabolicConj m (u * v) = parabolicConj m u * parabolicConj m v := by ext; simp [mul_assoc]
/-- Conjugation by $1 \in M$ acts as the identity on $U$. -/
@[simp, grind =]
lemma one_parabolicConj {P : Type*} [Group P] {M U : Subgroup P} [U.Normal] (u : U) :
    parabolicConj (1 : M) u = u := by ext; simp

/-- Iwasawa change-of-order identity $\int_U f(m u)\,\mathrm{d}\mu_U =
\delta_P(m) \bullet \int_U f(u m)\,\mathrm{d}\mu_U$ when $(\mathrm{conj}_P(m))_* \mu_U =
\delta_P(m)\,\mu_U$. -/
theorem iwasawa_integral_change_of_order {P E : Type*} [Group P] {M U : Subgroup P} [U.Normal]
    [MeasurableSpace U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μU : Measure U) (δP : M → NNReal) (f : P → E) (m : M)
    (h_meas : Measurable (parabolicConj m : U → U))
    (hf : AEStronglyMeasurable (fun u : U ↦ f (↑u * ↑m)) μU)
    (h_map : Measure.map (parabolicConj m : U → U) μU = (δP m : ENNReal) • μU) :
    ∫ u : U, f (↑m * ↑u) ∂μU = (δP m : ℝ) • ∫ u : U, f (↑u * ↑m) ∂μU := by
  have h_id : ∀ u : U, (↑m * ↑u : P) = ↑(parabolicConj m u) * ↑m := fun u ↦ by simp [mul_assoc]
  simp_rw [h_id]
  have hf_map : AEStronglyMeasurable (fun u : U ↦ f (↑u * ↑m))
      (Measure.map (parabolicConj m : U → U) μU) := by rw [h_map]; exact hf.smul_measure _
  rw [← integral_map h_meas.aemeasurable hf_map, h_map, integral_smul_measure, ENNReal.coe_toReal]

/-- Complex-valued specialization $\int_U f(m u)\,\mathrm{d}\mu_U(u) = \delta_P(m) \int_U
f(u m)\,\mathrm{d}\mu_U(u)$ of `AutomorphicForm.iwasawa_integral_change_of_order`. -/
theorem iwasawa_integral_change_of_order_complex {P : Type*} [Group P] {M U : Subgroup P}
    [U.Normal] [MeasurableSpace U] (μU : Measure U) (δP : M → NNReal) (f : P → ℂ) (m : M)
    (h_meas : Measurable (parabolicConj m : U → U))
    (hf : AEStronglyMeasurable (fun u : U ↦ f (↑u * ↑m)) μU)
    (h_map : Measure.map (parabolicConj m : U → U) μU = (δP m : ENNReal) • μU) :
    ∫ u : U, f (↑m * ↑u) ∂μU = (δP m : ℂ) * ∫ u : U, f (↑u * ↑m) ∂μU := by
  rw [iwasawa_integral_change_of_order μU δP f m h_meas hf h_map, Complex.real_smul]

/-- Normalized parabolic orbital descent
$(\mathcal{D}_P f)(m) = \delta_P^{1/2}(m) \int_U f(m u)\,\mathrm{d}\mu_U(u)$ at $m \in M$. -/
noncomputable def parabolicDescent {P : Type*} [Group P] {M U : Subgroup P} [MeasurableSpace U]
    (μU : Measure U) (δPSqrt : M → ℂ) (f : P → ℂ) (m : M) : ℂ :=
  δPSqrt m * ∫ u : U, f (↑m * ↑u) ∂μU

/-- Definitional equation for `AutomorphicForm.parabolicDescent`. -/
lemma parabolicDescent_def {P : Type*} [Group P] {M U : Subgroup P} [MeasurableSpace U]
    (μU : Measure U) (δPSqrt : M → ℂ) (f : P → ℂ) (m : M) :
    parabolicDescent μU δPSqrt f m = δPSqrt m * ∫ u : U, f (↑m * ↑u) ∂μU := rfl

/-- At the zero function, `AutomorphicForm.parabolicDescent` vanishes. -/
@[simp, grind =]
lemma parabolicDescent_zero {P : Type*} [Group P] {M U : Subgroup P} [MeasurableSpace U]
    (μU : Measure U) (δPSqrt : M → ℂ) (m : M) :
    parabolicDescent μU δPSqrt 0 m = 0 := by simp [parabolicDescent]

/-- Complex scalar homogeneity $(\mathcal{D}_P (c \cdot f))(m) = c\,(\mathcal{D}_P f)(m)$ of
`AutomorphicForm.parabolicDescent`. -/
@[simp, grind =]
theorem parabolicDescent_smul {P : Type*} [Group P] {M U : Subgroup P} [MeasurableSpace U]
    (μU : Measure U) (δPSqrt : M → ℂ) (c : ℂ) (f : P → ℂ) (m : M) :
    parabolicDescent μU δPSqrt (c • f) m = c * parabolicDescent μU δPSqrt f m := by
  simp only [parabolicDescent, Pi.smul_apply, smul_eq_mul, integral_const_mul]; ring

/-- Additivity of `AutomorphicForm.parabolicDescent` on functions whose $m U$-slices are
$\mu_U$-integrable. -/
theorem parabolicDescent_add {P : Type*} [Group P] {M U : Subgroup P} [MeasurableSpace U]
    (μU : Measure U) (δPSqrt : M → ℂ) (f₁ f₂ : P → ℂ) (m : M)
    (h₁ : Integrable (fun u : U ↦ f₁ (↑m * ↑u)) μU)
    (h₂ : Integrable (fun u : U ↦ f₂ (↑m * ↑u)) μU) :
    parabolicDescent μU δPSqrt (f₁ + f₂) m =
      parabolicDescent μU δPSqrt f₁ m + parabolicDescent μU δPSqrt f₂ m := by
  simp only [parabolicDescent, Pi.add_apply, integral_add h₁ h₂, mul_add]

/-- Unipotent conjugation invariance $(\mathcal{D}_P f^{u_0})(m) = (\mathcal{D}_P f)(m)$ when
$U \trianglelefteq P$ is normal and $\mu_U$ is bi-invariant on $U$. -/
theorem parabolicDescent_conj_invariant {P : Type*} [Group P] {M U : Subgroup P} [U.Normal]
    [MeasurableSpace U] [MeasurableMul U] (μU : Measure U) [μU.IsMulLeftInvariant]
    [μU.IsMulRightInvariant] (δPSqrt : M → ℂ) (f : P → ℂ) (m : M) (u₀ : U) :
    parabolicDescent μU δPSqrt (fun p ↦ f ((↑u₀)⁻¹ * p * ↑u₀)) m =
      parabolicDescent μU δPSqrt f m := by
  rw [parabolicDescent_def, parabolicDescent_def]; congr 1
  have h_id : ∀ u : U, ((↑u₀)⁻¹ * (↑m * ↑u) * ↑u₀ : P) =
      ↑m * ↑(parabolicConj m⁻¹ u₀⁻¹ * (u * u₀)) := fun u ↦ by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_parabolicConj]; group
  simp_rw [h_id]
  let g : U → ℂ := fun v ↦ f (↑m * ↑v)
  calc ∫ u : U, g (parabolicConj m⁻¹ u₀⁻¹ * (u * u₀)) ∂μU =
        ∫ u : U, g (parabolicConj m⁻¹ u₀⁻¹ * u) ∂μU :=
        integral_mul_right_eq_self (fun v ↦ g (parabolicConj m⁻¹ u₀⁻¹ * v)) u₀
    _ = ∫ u : U, g u ∂μU := integral_mul_left_eq_self g (parabolicConj m⁻¹ u₀⁻¹)

end ParabolicDescent

section GL2MatrixConstructors

/-- Archimedean bottom-row squared norm $N_\infty(v, g) = v(g_{1, 0})^2 + v(g_{1, 1})^2$ of
$g \in M_2(F)$. -/
def bottomRowNormSqArch {F : Type*} (v : F → ℝ) (g : Matrix (Fin 2) (Fin 2) F) : ℝ :=
  v (g 1 0) ^ 2 + v (g 1 1) ^ 2

/-- Definitional equation for `AutomorphicForm.bottomRowNormSqArch`. -/
lemma bottomRowNormSqArch_def {F : Type*} (v : F → ℝ) (g : Matrix (Fin 2) (Fin 2) F) :
    bottomRowNormSqArch v g = v (g 1 0) ^ 2 + v (g 1 1) ^ 2 := rfl
/-- Explicit formula for `AutomorphicForm.bottomRowNormSqArch` on a $2 \times 2$ matrix. -/
@[simp, grind =]
lemma bottomRowNormSqArch_of {F : Type*} (v : F → ℝ) (a b c d : F) :
    bottomRowNormSqArch v (Matrix.of ![![a, b], ![c, d]]) = v c ^ 2 + v d ^ 2 := rfl

/-- Non-archimedean bottom-row sup-norm $N_{\mathrm{na}}(v, g) = \max(v(g_{1, 0}), v(g_{1, 1}))$ of
$g \in M_2(F)$. -/
def bottomRowNormNonarch {F : Type*} (v : F → ℝ) (g : Matrix (Fin 2) (Fin 2) F) : ℝ :=
  max (v (g 1 0)) (v (g 1 1))

/-- Definitional equation for `AutomorphicForm.bottomRowNormNonarch`. -/
lemma bottomRowNormNonarch_def {F : Type*} (v : F → ℝ) (g : Matrix (Fin 2) (Fin 2) F) :
    bottomRowNormNonarch v g = max (v (g 1 0)) (v (g 1 1)) := rfl
/-- Explicit formula for `AutomorphicForm.bottomRowNormNonarch` on a $2 \times 2$ matrix. -/
@[simp, grind =]
lemma bottomRowNormNonarch_of {F : Type*} (v : F → ℝ) (a b c d : F) :
    bottomRowNormNonarch v (Matrix.of ![![a, b], ![c, d]]) = max (v c) (v d) := rfl

/-- Upper-triangular $2 \times 2$ matrix $\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}$. -/
def upperTriGL2 {F : Type*} [Zero F] (a b d : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of ![![a, b], ![0, d]]

/-- Definitional equation for `AutomorphicForm.upperTriGL2`. -/
lemma upperTriGL2_def {F : Type*} [Zero F] (a b d : F) :
    upperTriGL2 a b d = Matrix.of ![![a, b], ![0, d]] := rfl
/-- The $(0, 0)$ entry of `AutomorphicForm.upperTriGL2 a b d` is $a$. -/
@[simp, grind =]
lemma upperTriGL2_zero_zero {F : Type*} [Zero F] (a b d : F) : upperTriGL2 a b d 0 0 = a := rfl
/-- The $(0, 1)$ entry of `AutomorphicForm.upperTriGL2 a b d` is $b$. -/
@[simp, grind =]
lemma upperTriGL2_zero_one {F : Type*} [Zero F] (a b d : F) : upperTriGL2 a b d 0 1 = b := rfl
/-- The $(1, 0)$ entry of `AutomorphicForm.upperTriGL2 a b d` is $0$. -/
@[simp, grind =]
lemma upperTriGL2_one_zero {F : Type*} [Zero F] (a b d : F) : upperTriGL2 a b d 1 0 = 0 := rfl
/-- The $(1, 1)$ entry of `AutomorphicForm.upperTriGL2 a b d` is $d$. -/
@[simp, grind =]
lemma upperTriGL2_one_one {F : Type*} [Zero F] (a b d : F) : upperTriGL2 a b d 1 1 = d := rfl
/-- Determinant of `AutomorphicForm.upperTriGL2 a b d` is $a d$. -/
@[simp, grind =]
lemma det_upperTriGL2 {F : Type*} [CommRing F] (a b d : F) :
    (upperTriGL2 a b d).det = a * d := by simp [Matrix.det_fin_two]

/-- Unipotent $2 \times 2$ matrix $n(x) = \begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix}$. -/
def unipotentGL2 {F : Type*} [Zero F] [One F] (x : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of ![![1, x], ![0, 1]]

/-- Definitional equation for `AutomorphicForm.unipotentGL2`. -/
lemma unipotentGL2_def {F : Type*} [Zero F] [One F] (x : F) :
    unipotentGL2 x = Matrix.of ![![1, x], ![0, 1]] := rfl
/-- At $x = 0$, `AutomorphicForm.unipotentGL2` is the identity matrix. -/
@[simp, grind =]
lemma unipotentGL2_zero {F : Type*} [Semiring F] : unipotentGL2 (0 : F) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Unipotent subgroup multiplication law $n(x) n(y) = n(x + y)$ over any semiring $F$. -/
@[simp, grind =]
theorem unipotentGL2_mul {F : Type*} [Semiring F] (x y : F) :
    unipotentGL2 x * unipotentGL2 y = unipotentGL2 (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotentGL2, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Determinant of `AutomorphicForm.unipotentGL2 x` is $1$. -/
@[simp, grind =]
lemma det_unipotentGL2 {F : Type*} [CommRing F] (x : F) :
    (unipotentGL2 x).det = 1 := by simp [unipotentGL2, Matrix.det_fin_two]

/-- Iwasawa coordinate $2 \times 2$ matrix
$\mathrm{Iw}(z, x, y, k) = \begin{pmatrix} z y & z x \\ 0 & z \end{pmatrix} k$. -/
def iwasawaMatrix {F : Type*} [Semiring F] (z x y : F) (k : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F :=
  upperTriGL2 (z * y) (z * x) z * k

/-- Definitional equation for `AutomorphicForm.iwasawaMatrix`. -/
lemma iwasawaMatrix_def {F : Type*} [Semiring F] (z x y : F) (k : Matrix (Fin 2) (Fin 2) F) :
    iwasawaMatrix z x y k = upperTriGL2 (z * y) (z * x) z * k := rfl
/-- At $(z, x, y) = (1, 0, 1)$, `AutomorphicForm.iwasawaMatrix` reduces to $k$. -/
@[simp, grind =]
lemma iwasawaMatrix_one_zero_one {F : Type*} [Semiring F] (k : Matrix (Fin 2) (Fin 2) F) :
    iwasawaMatrix 1 0 1 k = k := by
  have h1 : upperTriGL2 (1 * (1 : F)) (1 * (0 : F)) (1 : F) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [iwasawaMatrix, h1, one_mul]

/-- At $k = 1$, `AutomorphicForm.iwasawaMatrix` reduces to the upper-triangular factor. -/
@[simp, grind =]
lemma iwasawaMatrix_one_right {F : Type*} [Semiring F] (z x y : F) :
    iwasawaMatrix z x y 1 = upperTriGL2 (z * y) (z * x) z := mul_one _

/-- Symplectic Weyl $2 \times 2$ matrix $w = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
def symplecticWeylGL2 {F : Type*} [Ring F] : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of ![![0, -1], ![1, 0]]

/-- Definitional equation for `AutomorphicForm.symplecticWeylGL2`. -/
lemma symplecticWeylGL2_def {F : Type*} [Ring F] :
    (symplecticWeylGL2 : Matrix (Fin 2) (Fin 2) F) = Matrix.of ![![0, -1], ![1, 0]] := rfl
/-- Determinant of `AutomorphicForm.symplecticWeylGL2` is $1$. -/
@[simp, grind =]
lemma det_symplecticWeylGL2 {F : Type*} [CommRing F] :
    (symplecticWeylGL2 : Matrix (Fin 2) (Fin 2) F).det = 1 := by
  simp [symplecticWeylGL2, Matrix.det_fin_two]

/-- Open-cell Bruhat factorization over a field $K$: every $g \in M_2(K)$ with $g_{1, 0} \neq 0$
factors as $g = \begin{pmatrix} \det(g)/g_{1, 0} & g_{0, 0} \\ 0 & g_{1, 0} \end{pmatrix} w
\begin{pmatrix} 1 & g_{1, 1}/g_{1, 0} \\ 0 & 1 \end{pmatrix}$. -/
theorem bruhatFactorization {K : Type*} [Field K] (g : Matrix (Fin 2) (Fin 2) K)
    (hc : g 1 0 ≠ 0) :
    g = upperTriGL2 (g.det / g 1 0) (g 0 0) (g 1 0) * symplecticWeylGL2 *
      unipotentGL2 (g 1 1 / g 1 0) := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [upperTriGL2, symplecticWeylGL2, unipotentGL2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, upperTriGL2, symplecticWeylGL2,
      unipotentGL2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, mul_one, zero_add, mul_neg, add_zero]
    rw [Matrix.det_fin_two]; field_simp [hc]; ring
  · simp [upperTriGL2, symplecticWeylGL2, unipotentGL2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Fin.mk_one, Fin.isValue, upperTriGL2, symplecticWeylGL2, unipotentGL2,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, mul_zero, add_zero, mul_one, zero_add]
    exact (mul_div_cancel₀ _ hc).symm

end GL2MatrixConstructors

section GL2IwasawaHeight

open Finset

variable {F : Type*} [CommRing F]

/-- Archimedean local Iwasawa height $H_\infty(v, g) = v(\det g) / N_\infty(v, g)$ of
$g \in M_2(F)$. -/
noncomputable def localHeightArch (v : F → ℝ) (g : Matrix (Fin 2) (Fin 2) F) : ℝ :=
  v g.det / bottomRowNormSqArch v g

/-- Definitional equation for `AutomorphicForm.localHeightArch`. -/
lemma localHeightArch_def (v : F → ℝ) (g : Matrix (Fin 2) (Fin 2) F) :
    localHeightArch v g = v g.det / bottomRowNormSqArch v g := rfl

/-- Non-archimedean local Iwasawa height $H_{\mathrm{na}}(v, g) = v(\det g) / N_{\mathrm{na}}(v,
g)^2$ of $g \in M_2(F)$. -/
noncomputable def localHeightNonarch (v : F → ℝ) (g : Matrix (Fin 2) (Fin 2) F) : ℝ :=
  v g.det / bottomRowNormNonarch v g ^ 2

/-- Definitional equation for `AutomorphicForm.localHeightNonarch`. -/
lemma localHeightNonarch_def (v : F → ℝ) (g : Matrix (Fin 2) (Fin 2) F) :
    localHeightNonarch v g = v g.det / bottomRowNormNonarch v g ^ 2 := rfl

/-- Unified local Iwasawa height dispatching between archimedean (`true`) and non-archimedean
(`false`) places. -/
noncomputable def localHeight (isArch : Bool) (v : F → ℝ) (g : Matrix (Fin 2) (Fin 2) F) : ℝ :=
  if isArch then localHeightArch v g else localHeightNonarch v g

/-- Definitional equation for `AutomorphicForm.localHeight`. -/
lemma localHeight_def (isArch : Bool) (v : F → ℝ) (g : Matrix (Fin 2) (Fin 2) F) :
    localHeight isArch v g = if isArch then localHeightArch v g else localHeightNonarch v g := rfl
/-- At an archimedean place (`true`), `AutomorphicForm.localHeight` is `localHeightArch`. -/
@[simp, grind =]
lemma localHeight_true (v : F → ℝ) (g : Matrix (Fin 2) (Fin 2) F) :
    localHeight true v g = localHeightArch v g := rfl
/-- At a non-archimedean place (`false`), `AutomorphicForm.localHeight` is `localHeightNonarch`. -/
@[simp, grind =]
lemma localHeight_false (v : F → ℝ) (g : Matrix (Fin 2) (Fin 2) F) :
    localHeight false v g = localHeightNonarch v g := rfl

/-- Global finite-place Iwasawa height $H_S(g) = \prod_{w \in S} H_w(v_w, g_w)$. -/
noncomputable def globalHeight {Place : Type*} (S : Finset Place) (isArch : Place → Bool)
    (v : Place → F → ℝ) (g : Place → Matrix (Fin 2) (Fin 2) F) : ℝ :=
  ∏ w ∈ S, localHeight (isArch w) (v w) (g w)

/-- Definitional equation for `AutomorphicForm.globalHeight`. -/
lemma globalHeight_def {Place : Type*} (S : Finset Place) (isArch : Place → Bool)
    (v : Place → F → ℝ) (g : Place → Matrix (Fin 2) (Fin 2) F) :
    globalHeight S isArch v g = ∏ w ∈ S, localHeight (isArch w) (v w) (g w) := rfl
/-- The global height over the empty set of places equals $1$. -/
@[simp, grind =]
lemma globalHeight_empty {Place : Type*} (isArch : Place → Bool) (v : Place → F → ℝ)
    (g : Place → Matrix (Fin 2) (Fin 2) F) :
    globalHeight ∅ isArch v g = 1 := by simp [globalHeight]
/-- The global height over a singleton place $\{w\}$ equals the local height at $w$. -/
@[simp, grind =]
lemma globalHeight_singleton {Place : Type*} (w : Place) (isArch : Place → Bool)
    (v : Place → F → ℝ) (g : Place → Matrix (Fin 2) (Fin 2) F) :
    globalHeight {w} isArch v g = localHeight (isArch w) (v w) (g w) := by simp [globalHeight]

/-- A matrix $k \in M_2(F)$ is archimedean compact-preserving with respect to $v : F \to \mathbb{R}$
if $v(\det k) = 1$ and $N_\infty(v, g k) = N_\infty(v, g)$ for all $g \in M_2(F)$. -/
def IsArchCompactPreserve (v : F → ℝ) (k : Matrix (Fin 2) (Fin 2) F) : Prop :=
  v k.det = 1 ∧ ∀ g : Matrix (Fin 2) (Fin 2) F,
    bottomRowNormSqArch v (g * k) = bottomRowNormSqArch v g

/-- Definitional equation for `AutomorphicForm.IsArchCompactPreserve`. -/
lemma isArchCompactPreserve_def (v : F → ℝ) (k : Matrix (Fin 2) (Fin 2) F) :
    IsArchCompactPreserve v k = (v k.det = 1 ∧ ∀ g : Matrix (Fin 2) (Fin 2) F,
      bottomRowNormSqArch v (g * k) = bottomRowNormSqArch v g) := rfl
/-- Characterization of `AutomorphicForm.IsArchCompactPreserve`. -/
@[simp, grind =]
lemma isArchCompactPreserve_iff (v : F → ℝ) (k : Matrix (Fin 2) (Fin 2) F) :
    IsArchCompactPreserve v k ↔ v k.det = 1 ∧ ∀ g : Matrix (Fin 2) (Fin 2) F,
      bottomRowNormSqArch v (g * k) = bottomRowNormSqArch v g := Iff.rfl

/-- A matrix $k \in M_2(F)$ is non-archimedean compact-preserving for $v$ if $v(\det k) = 1$ and
$N_{\mathrm{na}}(v, g k) = N_{\mathrm{na}}(v, g)$ for all $g \in M_2(F)$. -/
def IsNonarchCompactPreserve (v : F → ℝ) (k : Matrix (Fin 2) (Fin 2) F) : Prop :=
  v k.det = 1 ∧ ∀ g : Matrix (Fin 2) (Fin 2) F,
    bottomRowNormNonarch v (g * k) = bottomRowNormNonarch v g

/-- Definitional equation for `AutomorphicForm.IsNonarchCompactPreserve`. -/
lemma isNonarchCompactPreserve_def (v : F → ℝ) (k : Matrix (Fin 2) (Fin 2) F) :
    IsNonarchCompactPreserve v k = (v k.det = 1 ∧ ∀ g : Matrix (Fin 2) (Fin 2) F,
      bottomRowNormNonarch v (g * k) = bottomRowNormNonarch v g) := rfl
/-- Characterization of `AutomorphicForm.IsNonarchCompactPreserve`. -/
@[simp, grind =]
lemma isNonarchCompactPreserve_iff (v : F → ℝ) (k : Matrix (Fin 2) (Fin 2) F) :
    IsNonarchCompactPreserve v k ↔ v k.det = 1 ∧ ∀ g : Matrix (Fin 2) (Fin 2) F,
      bottomRowNormNonarch v (g * k) = bottomRowNormNonarch v g := Iff.rfl

/-- Right multiplication by an archimedean compact-preserving matrix preserves
`AutomorphicForm.localHeightArch` under any multiplicative map $v : F \to \mathbb{R}$. -/
theorem IsArchCompactPreserve.localHeightArch_mul {v : F → ℝ} {k : Matrix (Fin 2) (Fin 2) F}
    (hk : IsArchCompactPreserve v k) (hvmul : ∀ r s : F, v (r * s) = v r * v s)
    (g : Matrix (Fin 2) (Fin 2) F) :
    localHeightArch v (g * k) = localHeightArch v g := by
  rw [localHeightArch, Matrix.det_mul, hvmul, hk.1, mul_one, hk.2 g, localHeightArch]

/-- Right multiplication by a non-archimedean compact-preserving matrix preserves
`AutomorphicForm.localHeightNonarch` under any multiplicative map $v : F \to \mathbb{R}$. -/
theorem IsNonarchCompactPreserve.localHeightNonarch_mul {v : F → ℝ}
    {k : Matrix (Fin 2) (Fin 2) F} (hk : IsNonarchCompactPreserve v k)
    (hvmul : ∀ r s : F, v (r * s) = v r * v s) (g : Matrix (Fin 2) (Fin 2) F) :
    localHeightNonarch v (g * k) = localHeightNonarch v g := by
  rw [localHeightNonarch, Matrix.det_mul, hvmul, hk.1, mul_one, hk.2 g, localHeightNonarch]

/-- Every special orthogonal matrix $k \in \mathrm{SO}_2(\mathbb{R})$ is archimedean
compact-preserving for $v(x) = |x|$ on $\mathbb{R}$. -/
theorem isArchCompactPreserve_of_mem_specialOrthogonalGroup {k : Matrix (Fin 2) (Fin 2) ℝ}
    (hk : k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    IsArchCompactPreserve abs k := by
  have ⟨h11, h01, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hk
  have hdet : k.det = 1 := hk.2
  refine ⟨by rw [hdet, abs_one], fun g ↦ ?_⟩
  simp only [bottomRowNormSqArch, Matrix.mul_apply, Fin.sum_univ_two, sq_abs]
  rw [← h11, h01]
  have hsq' : k 0 0 ^ 2 + k 1 0 ^ 2 = 1 := by rw [h01, neg_sq] at hsq; exact hsq
  linear_combination (g 1 0 ^ 2 + g 1 1 ^ 2) * hsq'

/-- Every matrix $\begin{pmatrix} \alpha & -\gamma \\ \gamma & \alpha \end{pmatrix} \in
M_2(\mathbb{R})$ with $\alpha^2 + \gamma^2 = 1$ is archimedean compact-preserving for `abs`. -/
theorem isArchCompactPreserve_so2_of_sq_add_sq_eq_one (α γ : ℝ) (h : α ^ 2 + γ ^ 2 = 1) :
    IsArchCompactPreserve abs (Matrix.of ![![α, -γ], ![γ, α]]) :=
  isArchCompactPreserve_of_mem_specialOrthogonalGroup <|
    Matrix.mem_specialOrthogonalGroup_fin_two_iff.mpr ⟨rfl, rfl, by simpa [neg_sq] using h⟩

/-- Every planar rotation $\begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta
\end{pmatrix} \in M_2(\mathbb{R})$ satisfies `AutomorphicForm.IsArchCompactPreserve` with `abs`. -/
theorem isArchCompactPreserve_rot (θ : ℝ) :
    IsArchCompactPreserve abs
      (Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]) :=
  isArchCompactPreserve_so2_of_sq_add_sq_eq_one (Real.cos θ) (Real.sin θ)
    (Real.cos_sq_add_sin_sq θ)

/-- Non-degenerate positive witness for `AutomorphicForm.IsArchCompactPreserve` on
`Matrix (Fin 2) (Fin 2) ℝ`: the symplectic Weyl rotation $w \neq I_2$. -/
theorem exists_isArchCompactPreserve :
    ∃ k : Matrix (Fin 2) (Fin 2) ℝ, k ≠ 1 ∧ IsArchCompactPreserve abs k := by
  refine ⟨symplecticWeylGL2, fun h ↦ ?_, ?_⟩
  · have h00 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ ↦ m 0 0) h
    norm_num [symplecticWeylGL2] at h00
  · simpa [symplecticWeylGL2] using isArchCompactPreserve_so2_of_sq_add_sq_eq_one 0 1 (by norm_num)

/-- Negative witness for `AutomorphicForm.IsArchCompactPreserve` over `ℝ`. -/
theorem exists_not_isArchCompactPreserve :
    ∃ k : Matrix (Fin 2) (Fin 2) ℝ, ¬ IsArchCompactPreserve abs k := by
  refine ⟨0, fun h ↦ ?_⟩; have hdet := h.1; simp at hdet

/-- Under an ultrametric valuation $v : F \to \mathbb{R}_{\ge 0}$, every $k \in M_2(F)$ with
$v(\det k) = 1$ and $v(k_{i, j}) \le 1$ satisfies `AutomorphicForm.IsNonarchCompactPreserve`. -/
theorem isNonarchCompactPreserve_of_ultrametric (v : F → ℝ)
    (hvmul : ∀ r s : F, v (r * s) = v r * v s)
    (hultra : ∀ r s : F, v (r + s) ≤ max (v r) (v s))
    (hvneg : ∀ r : F, v (-r) = v r) (hv_nonneg : ∀ r : F, 0 ≤ v r)
    {k : Matrix (Fin 2) (Fin 2) F} (hdet : v k.det = 1)
    (hk_le : ∀ i j : Fin 2, v (k i j) ≤ 1) :
    IsNonarchCompactPreserve v k := by
  have hle : ∀ (g m : Matrix (Fin 2) (Fin 2) F), (∀ i j : Fin 2, v (m i j) ≤ 1) →
      bottomRowNormNonarch v (g * m) ≤ bottomRowNormNonarch v g := fun g m hm ↦ by
    have h_en : ∀ j : Fin 2, v ((g * m) 1 j) ≤ max (v (g 1 0)) (v (g 1 1)) := fun j ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; refine (hultra _ _).trans (max_le ?_ ?_)
      · rw [hvmul]; exact (mul_le_of_le_one_right (hv_nonneg _) (hm 0 j)).trans (le_max_left _ _)
      · rw [hvmul]; exact (mul_le_of_le_one_right (hv_nonneg _) (hm 1 j)).trans (le_max_right _ _)
    exact max_le (h_en 0) (h_en 1)
  refine ⟨hdet, fun g ↦ le_antisymm (hle g k hk_le) ?_⟩
  let adj : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![k 1 1, -k 0 1], ![-k 1 0, k 0 0]]
  have hadj_le : ∀ i j : Fin 2, v (adj i j) ≤ 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact hk_le 1 1
    · change v (-k 0 1) ≤ 1; rw [hvneg]; exact hk_le 0 1
    · change v (-k 1 0) ≤ 1; rw [hvneg]; exact hk_le 1 0
    · exact hk_le 0 0
  have hadj_mul : g * k * adj = k.det • g := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [adj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
  have hnormD : bottomRowNormNonarch v (k.det • g) = bottomRowNormNonarch v g := by
    simp only [bottomRowNormNonarch, Matrix.smul_apply, smul_eq_mul, hvmul, hdet, one_mul]
  rw [← hnormD, ← hadj_mul]; exact hle (g * k) adj hadj_le

private noncomputable def degUltrametricNorm (P : Polynomial ℚ) : ℝ :=
  if P = 0 then 0 else (2 : ℝ) ^ P.natDegree

private lemma degUltrametricNorm_of_ne_zero {P : Polynomial ℚ} (hP : P ≠ 0) :
    degUltrametricNorm P = (2 : ℝ) ^ P.natDegree := by simp [degUltrametricNorm, hP]
private lemma degUltrametricNorm_nonneg (P : Polynomial ℚ) : 0 ≤ degUltrametricNorm P := by
  by_cases hP : P = 0 <;> simp [degUltrametricNorm, hP]

private lemma degUltrametricNorm_mul (P Q : Polynomial ℚ) :
    degUltrametricNorm (P * Q) = degUltrametricNorm P * degUltrametricNorm Q := by
  by_cases hP : P = 0
  · simp [degUltrametricNorm, hP]
  by_cases hQ : Q = 0
  · simp [degUltrametricNorm, hQ]
  rw [degUltrametricNorm_of_ne_zero (mul_ne_zero hP hQ), degUltrametricNorm_of_ne_zero hP,
    degUltrametricNorm_of_ne_zero hQ, Polynomial.natDegree_mul hP hQ, pow_add]

/-- Non-degenerate positive witness for `AutomorphicForm.IsNonarchCompactPreserve` on
`Matrix (Fin 2) (Fin 2) (Polynomial ℚ)`. -/
theorem exists_isNonarchCompactPreserve :
    ∃ (v : Polynomial ℚ → ℝ) (k : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)),
      k ≠ 1 ∧ IsNonarchCompactPreserve v k := by
  have hultra (r s : Polynomial ℚ) :
      degUltrametricNorm (r + s) ≤ max (degUltrametricNorm r) (degUltrametricNorm s) := by
    by_cases hr : r = 0
    · simp [degUltrametricNorm, hr]
    by_cases hs : s = 0
    · simp [degUltrametricNorm, hs]
    by_cases hrs : r + s = 0
    · simp [degUltrametricNorm, hrs, hr]
    simp only [degUltrametricNorm_of_ne_zero hr, degUltrametricNorm_of_ne_zero hs,
      degUltrametricNorm_of_ne_zero hrs]
    rcases le_max_iff.mp (Polynomial.natDegree_add_le r s) with h1 | h2
    · exact (pow_le_pow_right₀ (by norm_num) h1).trans (le_max_left _ _)
    · exact (pow_le_pow_right₀ (by norm_num) h2).trans (le_max_right _ _)
  refine ⟨degUltrametricNorm, unipotentGL2 1, fun h ↦ ?_,
    isNonarchCompactPreserve_of_ultrametric degUltrametricNorm degUltrametricNorm_mul hultra
      (fun P ↦ by simp [degUltrametricNorm]) degUltrametricNorm_nonneg
      (by simp [degUltrametricNorm]) fun i j ↦ ?_⟩
  · have h01 := congrArg (fun m : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) ↦ m 0 1) h
    simp [unipotentGL2] at h01
  · fin_cases i <;> fin_cases j <;> simp [unipotentGL2, degUltrametricNorm]

/-- Negative witness for `AutomorphicForm.IsNonarchCompactPreserve` over `ℝ`. -/
theorem exists_not_isNonarchCompactPreserve :
    ∃ k : Matrix (Fin 2) (Fin 2) ℝ, ¬ IsNonarchCompactPreserve abs k := by
  refine ⟨0, fun h ↦ ?_⟩; have hdet := h.1; simp at hdet

/-- Archimedean local height of an upper-triangular matrix evaluates to $v(a) / v(d)$. -/
@[simp]
lemma localHeightArch_upperTriGL2 (v : F → ℝ) (hv0 : v 0 = 0)
    (hvmul : ∀ r s : F, v (r * s) = v r * v s) (a b d : F) (hd : v d ≠ 0) :
    localHeightArch v (upperTriGL2 a b d) = v a / v d := by
  simp [localHeightArch, bottomRowNormSqArch, hv0, hvmul, sq, mul_div_mul_right (v a) (v d) hd]

/-- Non-archimedean local height of an upper-triangular matrix evaluates to $v(a) / v(d)$. -/
@[simp]
lemma localHeightNonarch_upperTriGL2 (v : F → ℝ) (hv0 : v 0 = 0)
    (hvmul : ∀ r s : F, v (r * s) = v r * v s) (a b d : F) (hd : 0 < v d) :
    localHeightNonarch v (upperTriGL2 a b d) = v a / v d := by
  simp [localHeightNonarch, bottomRowNormNonarch, hv0, hvmul, max_eq_right hd.le, sq,
    mul_div_mul_right (v a) (v d) hd.ne']

/-- Archimedean local height in Iwasawa coordinates: $H_\infty(v, \mathrm{Iw}(z, x, y, k)) = v(y)$
when $v(z) \neq 0$ and $k$ is archimedean compact-preserving. -/
theorem localHeightArch_iwasawaMatrix (v : F → ℝ) (hv0 : v 0 = 0)
    (hvmul : ∀ r s : F, v (r * s) = v r * v s) (z x y : F) (hz : v z ≠ 0)
    {k : Matrix (Fin 2) (Fin 2) F} (hk : IsArchCompactPreserve v k) :
    localHeightArch v (iwasawaMatrix z x y k) = v y := by
  rw [iwasawaMatrix, hk.localHeightArch_mul hvmul,
    localHeightArch_upperTriGL2 v hv0 hvmul _ _ _ hz, hvmul, mul_div_cancel_left₀ (v y) hz]

/-- Non-archimedean local height $H_{\mathrm{na}}(v, \mathrm{Iw}(z, x, y, k)) = v(y)$ when
$v(z) > 0$ and $k$ is non-archimedean compact-preserving. -/
theorem localHeightNonarch_iwasawaMatrix (v : F → ℝ) (hv0 : v 0 = 0)
    (hvmul : ∀ r s : F, v (r * s) = v r * v s) (z x y : F) (hz : 0 < v z)
    {k : Matrix (Fin 2) (Fin 2) F} (hk : IsNonarchCompactPreserve v k) :
    localHeightNonarch v (iwasawaMatrix z x y k) = v y := by
  rw [iwasawaMatrix, hk.localHeightNonarch_mul hvmul,
    localHeightNonarch_upperTriGL2 v hv0 hvmul _ _ _ hz, hvmul, mul_div_cancel_left₀ (v y) hz.ne']

/-- Unified local height in Iwasawa coordinates: $H_w(v, \mathrm{Iw}(z, x, y, k)) = v(y)$ when
$v(z) > 0$ and $k$ is compact-preserving for `isArch`. -/
theorem localHeight_iwasawaMatrix (isArch : Bool) (v : F → ℝ) (hv0 : v 0 = 0)
    (hvmul : ∀ r s : F, v (r * s) = v r * v s) (z x y : F) (hz : 0 < v z)
    {k : Matrix (Fin 2) (Fin 2) F}
    (hk : if isArch then IsArchCompactPreserve v k else IsNonarchCompactPreserve v k) :
    localHeight isArch v (iwasawaMatrix z x y k) = v y := by
  cases isArch
  · exact localHeightNonarch_iwasawaMatrix v hv0 hvmul z x y hz hk
  · exact localHeightArch_iwasawaMatrix v hv0 hvmul z x y hz.ne' hk

private lemma det_upperTriGL2_div_le_inv (v : F → ℝ) (hv_nonneg : ∀ r : F, 0 ≤ v r)
    (hvmul : ∀ r s : F, v (r * s) = v r * v s) (γ : Matrix (Fin 2) (Fin 2) F)
    (hc : 0 < v (γ 1 0)) (z x y : F) (hz : 0 < v z) (hy : 0 < v y) {N : ℝ}
    (hnorm : (v (γ 1 0) * (v z * v y)) ^ 2 ≤ N) :
    v (γ * upperTriGL2 (z * y) (z * x) z).det / N ≤
      v γ.det * (v (γ 1 0) ^ 2)⁻¹ * (v y)⁻¹ := by
  have hdetp : v (upperTriGL2 (z * y) (z * x) z).det = v z ^ 2 * v y := by
    rw [det_upperTriGL2, hvmul, hvmul]; ring
  have hdetγ := hv_nonneg γ.det
  rw [Matrix.det_mul, hvmul, hdetp]
  calc v γ.det * (v z ^ 2 * v y) / N ≤
        v γ.det * (v z ^ 2 * v y) / (v (γ 1 0) * (v z * v y)) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hnorm
    _ = v γ.det * (v (γ 1 0) ^ 2)⁻¹ * (v y)⁻¹ := by field_simp [hz.ne', hc.ne', hy.ne']

/-- Archimedean local height bound $H_\infty(v, \gamma \cdot \mathrm{Iw}(z, x, y, k)) \le
v(\det\gamma)\,v(\gamma_{1, 0})^{-2}\,v(y)^{-1}$ when $v(\gamma_{1, 0}), v(z), v(y) > 0$. -/
theorem localHeightArch_mul_le_inv (v : F → ℝ)
    (hv_nonneg : ∀ r : F, 0 ≤ v r) (hvmul : ∀ r s : F, v (r * s) = v r * v s)
    (γ : Matrix (Fin 2) (Fin 2) F) (hc : 0 < v (γ 1 0)) (z x y : F)
    (hz : 0 < v z) (hy : 0 < v y) {k : Matrix (Fin 2) (Fin 2) F}
    (hk : IsArchCompactPreserve v k) :
    localHeightArch v (γ * iwasawaMatrix z x y k) ≤
      v γ.det * (v (γ 1 0) ^ 2)⁻¹ * (v y)⁻¹ := by
  rw [iwasawaMatrix, ← mul_assoc, hk.localHeightArch_mul hvmul, localHeightArch]
  refine det_upperTriGL2_div_le_inv v hv_nonneg hvmul γ hc z x y hz hy ?_
  simp only [bottomRowNormSqArch, Matrix.mul_apply, Fin.sum_univ_two, upperTriGL2_zero_zero,
    upperTriGL2_one_zero, mul_zero, add_zero, hvmul]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Non-archimedean local height bound $H_{\mathrm{na}}(v, \gamma \cdot \mathrm{Iw}(z, x, y, k)) \le
v(\det\gamma)\,v(\gamma_{1, 0})^{-2}\,v(y)^{-1}$ when $v(\gamma_{1, 0}), v(z), v(y) > 0$. -/
theorem localHeightNonarch_mul_le_inv (v : F → ℝ)
    (hv_nonneg : ∀ r : F, 0 ≤ v r) (hvmul : ∀ r s : F, v (r * s) = v r * v s)
    (γ : Matrix (Fin 2) (Fin 2) F) (hc : 0 < v (γ 1 0)) (z x y : F)
    (hz : 0 < v z) (hy : 0 < v y) {k : Matrix (Fin 2) (Fin 2) F}
    (hk : IsNonarchCompactPreserve v k) :
    localHeightNonarch v (γ * iwasawaMatrix z x y k) ≤
      v γ.det * (v (γ 1 0) ^ 2)⁻¹ * (v y)⁻¹ := by
  rw [iwasawaMatrix, ← mul_assoc, hk.localHeightNonarch_mul hvmul, localHeightNonarch]
  refine det_upperTriGL2_div_le_inv v hv_nonneg hvmul γ hc z x y hz hy ?_
  simp only [bottomRowNormNonarch, Matrix.mul_apply, Fin.sum_univ_two, upperTriGL2_zero_zero,
    upperTriGL2_one_zero, mul_zero, add_zero, hvmul]
  exact pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2

/-- Unified local height bound $H_w(v, \gamma \cdot \mathrm{Iw}(z, x, y, k)) \le
v(\det\gamma)\,v(\gamma_{1, 0})^{-2}\,v(y)^{-1}$ when $v(\gamma_{1, 0}), v(z), v(y) > 0$. -/
theorem localHeight_mul_le_inv (isArch : Bool) (v : F → ℝ)
    (hv_nonneg : ∀ r : F, 0 ≤ v r) (hvmul : ∀ r s : F, v (r * s) = v r * v s)
    (γ : Matrix (Fin 2) (Fin 2) F) (hc : 0 < v (γ 1 0)) (z x y : F)
    (hz : 0 < v z) (hy : 0 < v y) {k : Matrix (Fin 2) (Fin 2) F}
    (hk : if isArch then IsArchCompactPreserve v k else IsNonarchCompactPreserve v k) :
    localHeight isArch v (γ * iwasawaMatrix z x y k) ≤
      v γ.det * (v (γ 1 0) ^ 2)⁻¹ * (v y)⁻¹ := by
  cases isArch
  · exact localHeightNonarch_mul_le_inv v hv_nonneg hvmul γ hc z x y hz hy hk
  · exact localHeightArch_mul_le_inv v hv_nonneg hvmul γ hc z x y hz hy hk

/-- Global Artin height inversion bound $H_S(\gamma g) \le H_S(g)^{-1}$ under Artin's product
formulas $\prod_{w \in S} v_w(\det\gamma) = 1$ and $\prod_{w \in S} v_w(\gamma_{1, 0}) = 1$. -/
theorem globalHeight_mul_nonBorel_le_inv {Place : Type*} (S : Finset Place)
    (isArch : Place → Bool) (v : Place → F → ℝ) (hv0 : ∀ w ∈ S, v w 0 = 0)
    (hv_nonneg : ∀ w ∈ S, ∀ r : F, 0 ≤ v w r)
    (hvmul : ∀ w ∈ S, ∀ r s : F, v w (r * s) = v w r * v w s)
    (γ : Matrix (Fin 2) (Fin 2) F) (hc : ∀ w ∈ S, 0 < v w (γ 1 0)) (z x y : Place → F)
    (hz : ∀ w ∈ S, 0 < v w (z w)) (hy : ∀ w ∈ S, 0 < v w (y w))
    (k : Place → Matrix (Fin 2) (Fin 2) F)
    (hk : ∀ w ∈ S, if isArch w then IsArchCompactPreserve (v w) (k w)
      else IsNonarchCompactPreserve (v w) (k w))
    (h_artin_det : ∏ w ∈ S, v w γ.det = 1) (h_artin_c : ∏ w ∈ S, v w (γ 1 0) = 1) :
    globalHeight S isArch v (fun w ↦ γ * iwasawaMatrix (z w) (x w) (y w) (k w)) ≤
      (globalHeight S isArch v (fun w ↦ iwasawaMatrix (z w) (x w) (y w) (k w)))⁻¹ := by
  have h_loc_nonneg : ∀ w ∈ S,
      0 ≤ localHeight (isArch w) (v w) (γ * iwasawaMatrix (z w) (x w) (y w) (k w)) := fun w hw ↦ by
    cases isArch w
    · exact div_nonneg (hv_nonneg w hw _) (sq_nonneg _)
    · exact div_nonneg (hv_nonneg w hw _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  calc globalHeight S isArch v (fun w ↦ γ * iwasawaMatrix (z w) (x w) (y w) (k w)) ≤
        ∏ w ∈ S, (v w γ.det * (v w (γ 1 0) ^ 2)⁻¹ * (v w (y w))⁻¹) := by
        rw [globalHeight_def]; gcongr with w hw
        · exact h_loc_nonneg
        · exact localHeight_mul_le_inv (isArch w) (v w) (hv_nonneg w hw)
            (hvmul w hw) γ (hc w hw) (z w) (x w) (y w) (hz w hw) (hy w hw) (hk w hw)
    _ = (globalHeight S isArch v (fun w ↦ iwasawaMatrix (z w) (x w) (y w) (k w)))⁻¹ := by
        have h_c2 : ∏ w ∈ S, (v w (γ 1 0) ^ 2)⁻¹ = 1 := by
          rw [prod_inv_distrib, prod_pow, h_artin_c, one_pow, inv_one]
        rw [prod_mul_distrib, prod_mul_distrib, h_artin_det, h_c2, mul_one, one_mul,
          globalHeight_def, ← prod_inv_distrib]
        exact prod_congr rfl fun w hw ↦ congrArg Inv.inv (localHeight_iwasawaMatrix (isArch w)
          (v w) (hv0 w hw) (hvmul w hw) (z w) (x w) (y w) (hz w hw) (hk w hw)).symm

end GL2IwasawaHeight

section ConstantTermAndTruncation

open MeasureTheory Set

/-- Unipotent constant term $\varphi_N(g) = \int_F \varphi(n(x) g)\,\mathrm{d}\mu_N(x)$. -/
noncomputable def constantTerm {F : Type*} [Semiring F] [MeasurableSpace F] (μN : Measure F)
    (φ : Matrix (Fin 2) (Fin 2) F → ℂ) (g : Matrix (Fin 2) (Fin 2) F) : ℂ :=
  ∫ x, φ (unipotentGL2 x * g) ∂μN

/-- Definitional equation for `AutomorphicForm.constantTerm`. -/
lemma constantTerm_def {F : Type*} [Semiring F] [MeasurableSpace F] (μN : Measure F)
    (φ : Matrix (Fin 2) (Fin 2) F → ℂ) (g : Matrix (Fin 2) (Fin 2) F) :
    constantTerm μN φ g = ∫ x, φ (unipotentGL2 x * g) ∂μN := rfl
/-- The constant term of the zero function vanishes. -/
@[simp, grind =]
lemma constantTerm_zero {F : Type*} [Semiring F] [MeasurableSpace F] (μN : Measure F)
    (g : Matrix (Fin 2) (Fin 2) F) : constantTerm μN 0 g = 0 := by simp [constantTerm]
/-- Scalar linearity of `AutomorphicForm.constantTerm`. -/
@[simp, grind =]
lemma constantTerm_smul {F : Type*} [Semiring F] [MeasurableSpace F] (μN : Measure F)
    (c : ℂ) (φ : Matrix (Fin 2) (Fin 2) F → ℂ) (g : Matrix (Fin 2) (Fin 2) F) :
    constantTerm μN (c • φ) g = c * constantTerm μN φ g := by
  simp only [constantTerm, Pi.smul_apply, smul_eq_mul, integral_const_mul]

/-- Standard intertwining operator $(M(s) f_s)(g) = \int_F f_s(w\, n(x) g)\,\mathrm{d}\mu_N(x)$. -/
noncomputable def intertwiningOperator {F : Type*} [Ring F] [MeasurableSpace F] (μN : Measure F)
    (fs : Matrix (Fin 2) (Fin 2) F → ℂ) (g : Matrix (Fin 2) (Fin 2) F) : ℂ :=
  ∫ x, fs (symplecticWeylGL2 * (unipotentGL2 x * g)) ∂μN

/-- Definitional equation for `AutomorphicForm.intertwiningOperator`. -/
lemma intertwiningOperator_def {F : Type*} [Ring F] [MeasurableSpace F] (μN : Measure F)
    (fs : Matrix (Fin 2) (Fin 2) F → ℂ) (g : Matrix (Fin 2) (Fin 2) F) :
    intertwiningOperator μN fs g = ∫ x, fs (symplecticWeylGL2 * (unipotentGL2 x * g)) ∂μN := rfl
/-- The intertwining operator vanishes on the zero function. -/
@[simp, grind =]
lemma intertwiningOperator_zero {F : Type*} [Ring F] [MeasurableSpace F] (μN : Measure F)
    (g : Matrix (Fin 2) (Fin 2) F) :
    intertwiningOperator μN 0 g = 0 := by simp [intertwiningOperator]
/-- Scalar linearity of `AutomorphicForm.intertwiningOperator`. -/
@[simp, grind =]
lemma intertwiningOperator_smul {F : Type*} [Ring F] [MeasurableSpace F] (μN : Measure F)
    (c : ℂ) (fs : Matrix (Fin 2) (Fin 2) F → ℂ) (g : Matrix (Fin 2) (Fin 2) F) :
    intertwiningOperator μN (c • fs) g = c * intertwiningOperator μN fs g := by
  simp only [intertwiningOperator, Pi.smul_apply, smul_eq_mul, integral_const_mul]

/-- Bruhat Eisenstein decomposition $E(g) = f_s(g) + \sum_{u \in \Gamma_N} f_s(w\, n(u) g)$. -/
def eisensteinSeriesBruhat {F : Type*} [Ring F] (ΓN : Finset F)
    (fs : Matrix (Fin 2) (Fin 2) F → ℂ) (g : Matrix (Fin 2) (Fin 2) F) : ℂ :=
  fs g + ∑ u ∈ ΓN, fs (symplecticWeylGL2 * (unipotentGL2 u * g))

/-- Definitional equation for `AutomorphicForm.eisensteinSeriesBruhat`. -/
lemma eisensteinSeriesBruhat_def {F : Type*} [Ring F] (ΓN : Finset F)
    (fs : Matrix (Fin 2) (Fin 2) F → ℂ) (g : Matrix (Fin 2) (Fin 2) F) :
    eisensteinSeriesBruhat ΓN fs g =
      fs g + ∑ u ∈ ΓN, fs (symplecticWeylGL2 * (unipotentGL2 u * g)) := rfl
/-- Over the empty index set $\Gamma_N = \emptyset$, the Bruhat Eisenstein series reduces to $f_s$.
-/
@[simp, grind =]
lemma eisensteinSeriesBruhat_empty {F : Type*} [Ring F] (fs : Matrix (Fin 2) (Fin 2) F → ℂ)
    (g : Matrix (Fin 2) (Fin 2) F) :
    eisensteinSeriesBruhat ∅ fs g = fs g := by simp [eisensteinSeriesBruhat]
/-- The Bruhat Eisenstein series of the zero section vanishes. -/
@[simp, grind =]
lemma eisensteinSeriesBruhat_zero {F : Type*} [Ring F] (ΓN : Finset F)
    (g : Matrix (Fin 2) (Fin 2) F) :
    eisensteinSeriesBruhat ΓN 0 g = 0 := by simp [eisensteinSeriesBruhat]

private lemma setIntegral_biUnion_translate_finset {A E : Type*} [AddCommGroup A]
    [MeasurableSpace A] [MeasurableAdd A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μN : Measure A) [μN.IsAddLeftInvariant] {D : Set A} (hD : MeasurableSet D) (ΓN : Finset A)
    (h_disj : (ΓN : Set A).Pairwise (Function.onFun (AEDisjoint μN) fun u ↦ (u + ·) '' D))
    {φ : A → E} (h_int : IntegrableOn φ (⋃ u ∈ ΓN, (u + ·) '' D) μN) :
    ∫ x in ⋃ u ∈ ΓN, (u + ·) '' D, φ x ∂μN = ∑ u ∈ ΓN, ∫ x in D, φ (u + x) ∂μN := by
  have hmeas (u : A) : MeasurableSet ((u + ·) '' D) := by
    have heq : (u + ·) '' D = (-u + ·) ⁻¹' D := Set.ext fun x ↦
      ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx ↦ ⟨-u + x, hx, add_neg_cancel_left u x⟩⟩
    exact heq ▸ hD.preimage (measurable_const_add (-u))
  have htrans (u : A) : ∫ x in (u + ·) '' D, φ x ∂μN = ∫ x in D, φ (u + x) ∂μN := by
    have hemb : MeasurableEmbedding (u + ·) := (MeasurableEquiv.addLeft u).measurableEmbedding
    have hmap := hemb.setIntegral_map (μ := μN) φ ((u + ·) '' D)
    rwa [map_add_left_eq_self μN u, Set.preimage_image_eq D (add_right_injective u)] at hmap
  classical
  induction ΓN using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h_ae : AEDisjoint μN ((a + ·) '' D) (⋃ u ∈ s, (u + ·) '' D) := by
      rw [AEDisjoint, Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff s.countable_toSet).mpr fun u hu ↦
        h_disj (by simp) (by simp [hu]) (by rintro rfl; exact ha hu)
    have h_int_a : IntegrableOn φ ((a + ·) '' D) μN :=
      h_int.mono_set (Set.subset_iUnion₂_of_subset a (Finset.mem_insert_self a s) Set.Subset.rfl)
    have h_int_s : IntegrableOn φ (⋃ u ∈ s, (u + ·) '' D) μN :=
      h_int.mono_set (Set.biUnion_subset_biUnion_left fun u hu ↦ Finset.mem_insert_of_mem hu)
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, Finset.sum_insert ha]
    rw [setIntegral_union₀ h_ae (s.measurableSet_biUnion fun u _ ↦ hmeas u).nullMeasurableSet
      h_int_a h_int_s, htrans a, ih (h_disj.mono (by simp)) h_int_s]

private lemma integrable_openCell_translate {F : Type*} [Ring F] [MeasurableSpace F]
    [MeasurableAdd F] (μN : Measure F) [μN.IsAddLeftInvariant] {D : Set F} {ΓN : Finset F}
    {fs : Matrix (Fin 2) (Fin 2) F → ℂ} {g : Matrix (Fin 2) (Fin 2) F}
    (h_int : IntegrableOn (fun x ↦ fs (symplecticWeylGL2 * (unipotentGL2 x * g)))
      (⋃ u ∈ ΓN, (u + ·) '' D) μN) {u : F} (hu : u ∈ ΓN) :
    Integrable (fun x ↦ fs (symplecticWeylGL2 * (unipotentGL2 (u + x) * g))) (μN.restrict D) := by
  have hemb : MeasurableEmbedding (u + ·) := (MeasurableEquiv.addLeft u).measurableEmbedding
  have hiff := hemb.integrableOn_map_iff (μ := μN)
    (f := fun x ↦ fs (symplecticWeylGL2 * (unipotentGL2 x * g))) (s := (u + ·) '' D)
  rw [map_add_left_eq_self μN u, Set.preimage_image_eq D (add_right_injective u)] at hiff
  exact hiff.mp (h_int.mono_set (Set.subset_iUnion₂_of_subset u hu Set.Subset.rfl))

/-- Constant term of the Bruhat Eisenstein series over $D \subseteq F$ with $\mu_N(D) = 1$:
$\int_D E(n(x) g)\,\mathrm{d}\mu_N(x) = f_s(g) + (M_{\mu_N|_{U_{\Gamma_N}}}(s) f_s)(g)$. -/
theorem eisensteinConstantTerm_eq_add_intertwining {F : Type*} [Ring F] [MeasurableSpace F]
    [MeasurableAdd F] (μN : Measure F) [μN.IsAddLeftInvariant] {D : Set F} (hD : MeasurableSet D)
    (hD_vol : μN D = 1) (ΓN : Finset F)
    (h_disj : (ΓN : Set F).Pairwise (Function.onFun (AEDisjoint μN) fun u ↦ (u + ·) '' D))
    (fs : Matrix (Fin 2) (Fin 2) F → ℂ) (g : Matrix (Fin 2) (Fin 2) F)
    (h_invN : ∀ x : F, fs (unipotentGL2 x * g) = fs g)
    (h_int : IntegrableOn (fun x ↦ fs (symplecticWeylGL2 * (unipotentGL2 x * g)))
      (⋃ u ∈ ΓN, (u + ·) '' D) μN) :
    constantTerm (μN.restrict D) (eisensteinSeriesBruhat ΓN fs) g =
      fs g + intertwiningOperator (μN.restrict (⋃ u ∈ ΓN, (u + ·) '' D)) fs g := by
  have hprob : IsProbabilityMeasure (μN.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ, hD_vol]⟩
  rw [constantTerm_def, intertwiningOperator_def]; simp_rw [eisensteinSeriesBruhat_def, h_invN]
  have h_open_int : Integrable (fun x ↦ ∑ u ∈ ΓN,
      fs (symplecticWeylGL2 * (unipotentGL2 u * (unipotentGL2 x * g)))) (μN.restrict D) := by
    simp_rw [← mul_assoc (unipotentGL2 _), unipotentGL2_mul]
    exact integrable_finsetSum ΓN fun u hu ↦ integrable_openCell_translate μN h_int hu
  rw [integral_add (integrable_const (fs g)) h_open_int, integral_const, probReal_univ, one_smul]
  congr 1; simp_rw [← mul_assoc (unipotentGL2 _), unipotentGL2_mul]
  rw [integral_finsetSum ΓN fun u hu ↦ integrable_openCell_translate μN h_int hu,
    ← setIntegral_biUnion_translate_finset μN hD ΓN h_disj h_int]

/-- Unfolded Eisenstein constant term $\int_D E(n(x) g)\,\mathrm{d}\mu_N = f_s(g) + (M(s) f_s)(g)$
when $\mu_N(D) = 1$ and $\bigcup_{u \in \Gamma_N} (u + D)$ covers $F$ up to $\mu_N$-null sets. -/
theorem eisensteinConstantTerm_eq_add_intertwining_of_ae_univ {F : Type*} [Ring F]
    [MeasurableSpace F] [MeasurableAdd F] (μN : Measure F) [μN.IsAddLeftInvariant] {D : Set F}
    (hD : MeasurableSet D) (hD_vol : μN D = 1) (ΓN : Finset F)
    (h_disj : (ΓN : Set F).Pairwise (Function.onFun (AEDisjoint μN) fun u ↦ (u + ·) '' D))
    (h_cov : (⋃ u ∈ ΓN, (u + ·) '' D) =ᵐ[μN] Set.univ)
    (fs : Matrix (Fin 2) (Fin 2) F → ℂ) (g : Matrix (Fin 2) (Fin 2) F)
    (h_invN : ∀ x : F, fs (unipotentGL2 x * g) = fs g)
    (h_int : Integrable (fun x ↦ fs (symplecticWeylGL2 * (unipotentGL2 x * g))) μN) :
    constantTerm (μN.restrict D) (eisensteinSeriesBruhat ΓN fs) g =
      fs g + intertwiningOperator μN fs g := by
  rw [eisensteinConstantTerm_eq_add_intertwining μN hD hD_vol ΓN h_disj fs g h_invN
    h_int.integrableOn, intertwiningOperator_def, intertwiningOperator_def,
    setIntegral_congr_set h_cov, Measure.restrict_univ]

/-- Arthur's height truncation $\Lambda^T(E, E_B)(y) = E(y) - \mathbf{1}_{y > T} E_B(y)$. -/
noncomputable def arthurTruncatedEisenstein {R : Type*} [Sub R] (T : ℝ) (E EB : ℝ → R) (y : ℝ) :
    R := if T < y then E y - EB y else E y

/-- Definitional equation for `AutomorphicForm.arthurTruncatedEisenstein`. -/
lemma arthurTruncatedEisenstein_def {R : Type*} [Sub R] (T : ℝ) (E EB : ℝ → R) (y : ℝ) :
    arthurTruncatedEisenstein T E EB y = if T < y then E y - EB y else E y := rfl

/-- Below or at height $T$, `AutomorphicForm.arthurTruncatedEisenstein` coincides with $E$. -/
@[simp, grind =]
theorem arthurTruncatedEisenstein_of_le {R : Type*} [Sub R] {T y : ℝ} (hy : y ≤ T)
    (E EB : ℝ → R) :
    arthurTruncatedEisenstein T E EB y = E y := by simp [arthurTruncatedEisenstein, not_lt.mpr hy]

/-- Strictly above height $T$, `AutomorphicForm.arthurTruncatedEisenstein` subtracts $E_B$. -/
@[simp, grind =]
theorem arthurTruncatedEisenstein_of_lt {R : Type*} [Sub R] {T y : ℝ} (hy : T < y)
    (E EB : ℝ → R) :
    arthurTruncatedEisenstein T E EB y = E y - EB y := by simp [arthurTruncatedEisenstein, hy]
/-- Truncating against $E_B = 0$ leaves $E$ unchanged. -/
@[simp, grind =]
lemma arthurTruncatedEisenstein_zero_right {R : Type*} [AddGroup R] (T : ℝ) (E : ℝ → R)
    (y : ℝ) :
    arthurTruncatedEisenstein T E 0 y = E y := by simp [arthurTruncatedEisenstein]

/-- Idempotence $\Lambda^T(\Lambda^T(E, E_B), 0) = \Lambda^T(E, E_B)$ of Arthur's height
truncation operator over an additive group $R$. -/
@[simp, grind =]
theorem arthurTruncatedEisenstein_idem {R : Type*} [AddGroup R] (T : ℝ) (E EB : ℝ → R) :
    arthurTruncatedEisenstein T (arthurTruncatedEisenstein T E EB) 0 =
      arthurTruncatedEisenstein T E EB := by
  ext y; exact arthurTruncatedEisenstein_zero_right T (arthurTruncatedEisenstein T E EB) y

/-- Joint additivity of `AutomorphicForm.arthurTruncatedEisenstein` in $(E, E_B)$. -/
theorem arthurTruncatedEisenstein_add {R : Type*} [AddCommGroup R] (T : ℝ)
    (E₁ E₂ B₁ B₂ : ℝ → R) (y : ℝ) :
    arthurTruncatedEisenstein T (E₁ + E₂) (B₁ + B₂) y =
      arthurTruncatedEisenstein T E₁ B₁ y + arthurTruncatedEisenstein T E₂ B₂ y := by
  by_cases hy : T < y
  · simp only [arthurTruncatedEisenstein_of_lt hy, Pi.add_apply]; abel
  · simp [arthurTruncatedEisenstein, hy]

/-- Scalar homogeneity of `AutomorphicForm.arthurTruncatedEisenstein` in $(E, E_B)$ over an
$S$-module $R$. -/
@[simp, grind =]
theorem arthurTruncatedEisenstein_smul {S R : Type*} [Semiring S] [AddCommGroup R] [Module S R]
    (T : ℝ) (c : S) (E EB : ℝ → R) (y : ℝ) :
    arthurTruncatedEisenstein T (c • E) (c • EB) y =
      c • arthurTruncatedEisenstein T E EB y := by
  by_cases hy : T < y <;> simp [arthurTruncatedEisenstein, hy, smul_sub]

/-- Generalized idempotence of Arthur's height truncation when the residual constant-term
correction $B'$ vanishes on $(T, \infty)$. -/
theorem arthurTruncatedEisenstein_idem_of_eq_zero_of_lt {R : Type*} [AddGroup R] (T : ℝ)
    (E EB B' : ℝ → R) (hB' : ∀ y, T < y → B' y = 0) (y : ℝ) :
    arthurTruncatedEisenstein T (arthurTruncatedEisenstein T E EB) B' y =
      arthurTruncatedEisenstein T E EB y := by
  by_cases hy : T < y
  · rw [arthurTruncatedEisenstein_of_lt hy, hB' y hy, sub_zero]
  · exact arthurTruncatedEisenstein_of_le (not_lt.mp hy) _ _

/-- Square-integrability of `AutomorphicForm.arthurTruncatedEisenstein` on $(T, \infty)$ under
$|\Lambda^T(E, E_B)(y)| \le B(y)$ and $B^2$ integrable on $(T, \infty)$. -/
theorem integrableOn_sq_arthurTruncatedEisenstein_Ioi {μ : Measure ℝ} {T : ℝ}
    {E EB B : ℝ → ℝ}
    (h_meas : AEStronglyMeasurable (arthurTruncatedEisenstein T E EB) (μ.restrict (Ioi T)))
    (h_dec : ∀ y ∈ Ioi T, |arthurTruncatedEisenstein T E EB y| ≤ B y)
    (hB_int : IntegrableOn (fun y ↦ B y ^ 2) (Ioi T) μ) :
    IntegrableOn (fun y ↦ arthurTruncatedEisenstein T E EB y ^ 2) (Ioi T) μ := by
  refine hB_int.mono' (h_meas.pow 2) ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h_dec y hy) 2

/-- Tail $L^2$ set-integral bound $\int_{(T, \infty)} (\Lambda^T(E, E_B)(y))^2\,\mathrm{d}\mu \le
\int_{(T, \infty)} B(y)^2\,\mathrm{d}\mu$ on $(T, \infty)$. -/
theorem setIntegral_sq_arthurTruncatedEisenstein_Ioi_le {μ : Measure ℝ} {T : ℝ}
    {E EB B : ℝ → ℝ}
    (h_meas : AEStronglyMeasurable (arthurTruncatedEisenstein T E EB) (μ.restrict (Ioi T)))
    (h_dec : ∀ y ∈ Ioi T, |arthurTruncatedEisenstein T E EB y| ≤ B y)
    (hB_int : IntegrableOn (fun y ↦ B y ^ 2) (Ioi T) μ) :
    ∫ y in Ioi T, arthurTruncatedEisenstein T E EB y ^ 2 ∂μ ≤ ∫ y in Ioi T, B y ^ 2 ∂μ := by
  refine setIntegral_mono_on (integrableOn_sq_arthurTruncatedEisenstein_Ioi h_meas h_dec hB_int)
    hB_int measurableSet_Ioi fun y hy ↦ ?_
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h_dec y hy) 2

/-- Square-integrability of `AutomorphicForm.arthurTruncatedEisenstein` on $[T, \infty)$ whenever
$\mu(\{T\}) = 0$. -/
theorem integrableOn_sq_arthurTruncatedEisenstein_Ici_of_measure_singleton {μ : Measure ℝ}
    {T : ℝ} {E EB B : ℝ → ℝ} (hT : μ {T} = 0)
    (h_meas : AEStronglyMeasurable (arthurTruncatedEisenstein T E EB) (μ.restrict (Ioi T)))
    (h_dec : ∀ y ∈ Ioi T, |arthurTruncatedEisenstein T E EB y| ≤ B y)
    (hB_int : IntegrableOn (fun y ↦ B y ^ 2) (Ioi T) μ) :
    IntegrableOn (fun y ↦ arthurTruncatedEisenstein T E EB y ^ 2) (Ici T) μ :=
  (integrableOn_congr_set_ae (Ioi_ae_eq_Ici' hT)).mp
    (integrableOn_sq_arthurTruncatedEisenstein_Ioi h_meas h_dec hB_int)

/-- Tail $L^2$ set-integral bound $\int_{[T, \infty)} (\Lambda^T(E, E_B)(y))^2\,\mathrm{d}\mu \le
\int_{[T, \infty)} B(y)^2\,\mathrm{d}\mu$ whenever $\mu(\{T\}) = 0$. -/
theorem setIntegral_sq_arthurTruncatedEisenstein_Ici_le_of_measure_singleton {μ : Measure ℝ}
    {T : ℝ} {E EB B : ℝ → ℝ} (hT : μ {T} = 0)
    (h_meas : AEStronglyMeasurable (arthurTruncatedEisenstein T E EB) (μ.restrict (Ioi T)))
    (h_dec : ∀ y ∈ Ioi T, |arthurTruncatedEisenstein T E EB y| ≤ B y)
    (hB_int : IntegrableOn (fun y ↦ B y ^ 2) (Ioi T) μ) :
    ∫ y in Ici T, arthurTruncatedEisenstein T E EB y ^ 2 ∂μ ≤ ∫ y in Ici T, B y ^ 2 ∂μ := by
  have hae := Ioi_ae_eq_Ici' hT
  rw [← setIntegral_congr_set hae, ← setIntegral_congr_set hae]
  exact setIntegral_sq_arthurTruncatedEisenstein_Ioi_le h_meas h_dec hB_int

/-- Square-integrability of `AutomorphicForm.arthurTruncatedEisenstein` on $[T, \infty)$ for a
measure $\mu$ on $\mathbb{R}$ with `[NullSingletonClass μ]`. -/
theorem integrableOn_sq_arthurTruncatedEisenstein_Ici {μ : Measure ℝ} [NullSingletonClass μ]
    {T : ℝ} {E EB B : ℝ → ℝ}
    (h_meas : AEStronglyMeasurable (arthurTruncatedEisenstein T E EB) (μ.restrict (Ici T)))
    (h_dec : ∀ y ∈ Ioi T, |arthurTruncatedEisenstein T E EB y| ≤ B y)
    (hB_int : IntegrableOn (fun y ↦ B y ^ 2) (Ici T) μ) :
    IntegrableOn (fun y ↦ arthurTruncatedEisenstein T E EB y ^ 2) (Ici T) μ := by
  have hae : (Ioi T : Set ℝ) =ᵐ[μ] Ici T := Ioi_ae_eq_Ici
  exact integrableOn_sq_arthurTruncatedEisenstein_Ici_of_measure_singleton (measure_singleton T)
    (Measure.restrict_congr_set hae ▸ h_meas) h_dec ((integrableOn_congr_set_ae hae).mpr hB_int)

/-- Tail $L^2$ set-integral bound $\int_{[T, \infty)} (\Lambda^T(E, E_B)(y))^2\,\mathrm{d}\mu \le
\int_{[T, \infty)} B(y)^2\,\mathrm{d}\mu$ under `[NullSingletonClass μ]`. -/
theorem setIntegral_sq_arthurTruncatedEisenstein_Ici_le {μ : Measure ℝ} [NullSingletonClass μ]
    {T : ℝ} {E EB B : ℝ → ℝ}
    (h_meas : AEStronglyMeasurable (arthurTruncatedEisenstein T E EB) (μ.restrict (Ici T)))
    (h_dec : ∀ y ∈ Ioi T, |arthurTruncatedEisenstein T E EB y| ≤ B y)
    (hB_int : IntegrableOn (fun y ↦ B y ^ 2) (Ici T) μ) :
    ∫ y in Ici T, arthurTruncatedEisenstein T E EB y ^ 2 ∂μ ≤ ∫ y in Ici T, B y ^ 2 ∂μ := by
  have hae : (Ioi T : Set ℝ) =ᵐ[μ] Ici T := Ioi_ae_eq_Ici
  exact setIntegral_sq_arthurTruncatedEisenstein_Ici_le_of_measure_singleton (measure_singleton T)
    (Measure.restrict_congr_set hae ▸ h_meas) h_dec ((integrableOn_congr_set_ae hae).mpr hB_int)

end ConstantTermAndTruncation

end AutomorphicForm
